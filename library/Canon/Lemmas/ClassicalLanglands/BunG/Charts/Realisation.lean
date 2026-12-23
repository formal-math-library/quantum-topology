/-
Torsors on a curve over an affine base as two-chart families of torsor algebras.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Affine
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange

/-!
# Torsors on `X × Spec R` and families on two charts

For a two-chart cover of a curve `X` a torsor on `X × Spec R` under `Spec H` is realised by a
two-chart family of torsor algebras over `R`, every family is realised by a torsor, and base
changes of torsors along `X × Spec f` correspond bijectively to maps of families over `f`.

## Main definitions

* `ClassicalLanglands.BunG.IsRealisation`: a torsor with its restrictions to the charts.

## Main results

* `ClassicalLanglands.BunG.exists_isRealisation_family`,
  `ClassicalLanglands.BunG.exists_isRealisation_torsor`: torsors and families correspond.
* `ClassicalLanglands.BunG.IsRealisation.existsUnique_hom`,
  `ClassicalLanglands.BunG.IsRealisation.existsUnique_map`: so do their maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj TensorProduct

namespace ClassicalLanglands.BunG

open HopfAlgebra (AffineTorsor)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- A torsor on `X × Spec R` with the maps from the torsors of a two-chart family that exhibit
them as its restrictions to the charts. -/
structure IsRealisation
    (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
    (T : TwoChartTorsor H C.toTwoChartCurve R)
    (q₀ : T.P₀.torsor.tot ⟶ E.tot) (q₁ : T.P₁.torsor.tot ⟶ E.tot) : Prop where
  /-- The first torsor is the restriction to the first chart. -/
  isBaseChange₀ : IsBaseChange T.P₀.torsor E (C.chart₀ R) q₀
  /-- The second torsor is the restriction to the second chart. -/
  isBaseChange₁ : IsBaseChange T.P₁.torsor E (C.chart₁ R) q₁
  /-- The restrictions agree on the overlap. -/
  comm : T.ι₀.specMap ≫ q₀ = T.ι₁.specMap ≫ q₁

omit [IsAlgClosed k] in
/-- Every torsor restricted along a map from an affine scheme is the torsor of an algebra. -/
theorem exists_isBaseChange_torsor {B : Type u} [CommRing B] [Algebra k B]
    {Y : Over (Spec (CommRingCat.of k))}
    (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)
    (j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y) :
    ∃ (T : AffineTorsor k H B) (q : T.torsor.tot ⟶ E.tot), IsBaseChange T.torsor E j q := by
  obtain ⟨T, ⟨e⟩⟩ := AffineTorsor.exists_torsor_iso (E.pullback j)
  refine ⟨T, e.hom.hom ≫ E.pullbackFst j, ?_⟩
  have := (isBaseChange_hom e.hom).comp (isBaseChange_pullbackFst E j)
  rwa [Category.id_comp] at this

omit [IsAlgClosed k] in
/-- A base change between torsors of algebras comes from a map of algebras. -/
theorem _root_.HopfAlgebra.AffineTorsor.exists_hom_of_isBaseChange {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'} {T : AffineTorsor k H B}
    {T' : AffineTorsor k H B'} {q : T'.torsor.tot ⟶ T.torsor.tot}
    (h : IsBaseChange T'.torsor T.torsor (algHomEquivSpec φ) q) :
    ∃ f : AffineTorsor.Hom φ T T', f.specMap = q :=
  (AffineTorsor.existsUnique_hom q h.isPullback.w h.act).exists

variable (C) in
/-- **Every torsor on `X × Spec R` is realised by a family on the two charts.** -/
theorem exists_isRealisation_family (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve R) (q₀ : T.P₀.torsor.tot ⟶ E.tot)
      (q₁ : T.P₁.torsor.tot ⟶ E.tot), IsRealisation E T q₀ q₁ := by
  obtain ⟨P₀, q₀, h₀⟩ := exists_isBaseChange_torsor E (C.chart₀ R)
  obtain ⟨P₁, q₁, h₁⟩ := exists_isBaseChange_torsor E (C.chart₁ R)
  obtain ⟨P, q, h⟩ := exists_isBaseChange_torsor E
    (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R)
  obtain ⟨a₀, ha₀, e₀⟩ := h₀.exists_lift h _ rfl
  obtain ⟨a₁, ha₁, e₁⟩ := h₁.exists_lift h
    (algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k)) (C.isPullback_chart R).w.symm
  obtain ⟨f₀, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha₀
  obtain ⟨f₁, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha₁
  exact ⟨⟨P₀, P₁, P, f₀, f₁⟩, q₀, q₁, h₀, h₁, e₀.trans e₁.symm⟩

/-- **Every family on the two charts is realised by a torsor on `X × Spec R`.** -/
theorem exists_isRealisation_torsor (T : TwoChartTorsor H C.toTwoChartCurve R) :
    ∃ (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) (q₀ : T.P₀.torsor.tot ⟶ E.tot)
      (q₁ : T.P₁.torsor.tot ⟶ E.tot), IsRealisation E T q₀ q₁ := by
  obtain ⟨E, q₀, q₁, h₀, h₁, w⟩ := IsBaseChange.exists_glue T.ι₀.isBaseChange T.ι₁.isBaseChange
    (C.isPullback_chart R) (C.isOpenPair_chart R)
  exact ⟨E, q₀, q₁, h₀, h₁, w⟩

namespace IsRealisation

variable {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot}
  {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {T' : TwoChartTorsor H C.toTwoChartCurve R'} {q₀' : T'.P₀.torsor.tot ⟶ E'.tot}
  {q₁' : T'.P₁.torsor.tot ⟶ E'.tot} {f : R →ₐ[k] R'}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H] in
/-- Restriction to the overlap commutes with a change of the parameter ring. -/
theorem map_res {A₀ A : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A] [Algebra k A]
    (i : A₀ →ₐ[k] A) (f : R →ₐ[k] R') :
    (Algebra.TensorProduct.map f (AlgHom.id k A)).comp
        ((Algebra.TensorProduct.map (AlgHom.id R R) i).restrictScalars k) =
      ((Algebra.TensorProduct.map (AlgHom.id R' R') i).restrictScalars k).comp
        (Algebra.TensorProduct.map f (AlgHom.id k A₀)) :=
  Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- **A base change of realised torsors comes from a unique map of families.** -/
theorem existsUnique_hom (h : IsRealisation E T q₀ q₁) (h' : IsRealisation E' T' q₀' q₁')
    {u : E'.tot ⟶ E.tot} (hu : IsBaseChange E' E (X ◁ algHomEquivSpec f) u) :
    ∃! φ : TwoChartTorsor.Hom f T T',
      φ.hom₀.specMap ≫ q₀ = q₀' ≫ u ∧ φ.hom₁.specMap ≫ q₁ = q₁' ≫ u := by
  obtain ⟨a₀, ha₀, e₀⟩ := h.isBaseChange₀.exists_lift (h'.isBaseChange₀.comp hu) _ (C.map_chart₀ f)
  obtain ⟨a₁, ha₁, e₁⟩ := h.isBaseChange₁.exists_lift (h'.isBaseChange₁.comp hu) _ (C.map_chart₁ f)
  obtain ⟨φ₀, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha₀
  obtain ⟨φ₁, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha₁
  obtain ⟨a, ha, e⟩ := T.ι₀.isBaseChange.exists_lift
    (T'.ι₀.isBaseChange.comp φ₀.isBaseChange)
    (algHomEquivSpec (Algebra.TensorProduct.map f (AlgHom.id k C.toTwoChartCurve.A)))
    (by rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, map_res])
  obtain ⟨φ, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha
  have c₀ : φ.toAlgHom.comp T.ι₀.toAlgHom = T'.ι₀.toAlgHom.comp φ₀.toAlgHom :=
    (AffineTorsor.Hom.specMap_comm_iff _ _ _ _).2 e
  have c₁ : φ.toAlgHom.comp T.ι₁.toAlgHom = T'.ι₁.toAlgHom.comp φ₁.toAlgHom := by
    refine (AffineTorsor.Hom.specMap_comm_iff _ _ _ _).2 ?_
    refine h.isBaseChange₁.eq_of_comp_eq (φ.isBaseChange.comp T.ι₁.isBaseChange) ?_ ?_
    · rw [← algHomEquivSpec_comp, map_res, algHomEquivSpec_comp]
      exact T'.ι₁.isBaseChange.comp φ₁.isBaseChange
    · rw [Category.assoc, ← h.comm, reassoc_of% e, e₀, Category.assoc, e₁,
        reassoc_of% h'.comm]
  refine ⟨⟨φ₀.toAlgHom, φ₁.toAlgHom, φ.toAlgHom, φ₀.map_algebraMap, φ₁.map_algebraMap,
    φ.map_algebraMap, φ₀.isEquivariant, φ₁.isEquivariant, φ.isEquivariant, c₀, c₁⟩,
    ⟨e₀, e₁⟩, fun ψ hψ ↦ ?_⟩
  have u₀ : ψ.hom₀ = φ₀ := AffineTorsor.Hom.specMap_injective
    (h.isBaseChange₀.eq_of_comp_eq ψ.hom₀.isBaseChange φ₀.isBaseChange (hψ.1.trans e₀.symm))
  have u₁ : ψ.hom₁ = φ₁ := AffineTorsor.Hom.specMap_injective
    (h.isBaseChange₁.eq_of_comp_eq ψ.hom₁.isBaseChange φ₁.isBaseChange (hψ.2.trans e₁.symm))
  have u₂ : ψ.homOverlap = φ := AffineTorsor.Hom.specMap_injective
    (T.ι₀.isBaseChange.eq_of_comp_eq ψ.homOverlap.isBaseChange φ.isBaseChange (by
      rw [(AffineTorsor.Hom.specMap_comm_iff _ _ ψ.hom₀ T'.ι₀).1 ψ.comm₀, u₀, e]))
  exact TwoChartTorsor.Hom.ext (congrArg AffineTorsor.Hom.toAlgHom u₀)
    (congrArg AffineTorsor.Hom.toAlgHom u₁) (congrArg AffineTorsor.Hom.toAlgHom u₂)

/-- **A map of families gives a unique base change of the realised torsors.** -/
theorem existsUnique_map (h : IsRealisation E T q₀ q₁) (h' : IsRealisation E' T' q₀' q₁')
    (φ : TwoChartTorsor.Hom f T T') :
    ∃! u : E'.tot ⟶ E.tot, IsBaseChange E' E (X ◁ algHomEquivSpec f) u ∧
      q₀' ≫ u = φ.hom₀.specMap ≫ q₀ ∧ q₁' ≫ u = φ.hom₁.specMap ≫ q₁ := by
  refine h'.isBaseChange₀.existsUnique_desc h'.isBaseChange₁ T'.ι₀.isBaseChange
    T'.ι₁.isBaseChange (C.isPullback_chart R') h'.comm (C.isOpenPair_chart R') ?_ ?_ ?_
  · rw [← C.map_chart₀ f]
    exact φ.hom₀.isBaseChange.comp h.isBaseChange₀
  · rw [← C.map_chart₁ f]
    exact φ.hom₁.isBaseChange.comp h.isBaseChange₁
  · rw [← reassoc_of% (AffineTorsor.Hom.specMap_comm_iff T.ι₀ φ.homOverlap φ.hom₀ T'.ι₀).1
        φ.comm₀, ← reassoc_of% (AffineTorsor.Hom.specMap_comm_iff T.ι₁ φ.homOverlap φ.hom₁
        T'.ι₁).1 φ.comm₁, h.comm]

end IsRealisation

end ClassicalLanglands.BunG
