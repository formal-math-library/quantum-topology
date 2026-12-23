/-
Deformations of a bundle as lifts of a two-chart family.
-/
import Canon.ClassicalLanglands.Deformation
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Maps
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred

/-!
# Deformations of a bundle and lifts of two-chart families

Let the torsor of a point `P` of the stack of bundles be realised by a family `T₀` over `k`.  The
deformations of `P` over `k ⊕ M` are the families over `k ⊕ M` with a map to `T₀`: isomorphisms
correspond to maps over the identity and pullbacks along `f : M → N` to maps over `f`.

## Main definitions

* `ClassicalLanglands.BunG.FamilyLift`: a family over `k ⊕ M` with a map to `T₀`.
* `ClassicalLanglands.BunG.IsModel`: a lift realises a deformation.

## Main results

* `ClassicalLanglands.BunG.exists_equiv_liftClass`: classes of deformations are classes of lifts.
* `ClassicalLanglands.BunG.IsModel.familyLift_isPullback`: compatibly with pullback.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Lift

variable {C : TwoChartCurve k} (T₀ : TwoChartTorsor H C k) (M : Type u) [AddCommGroup M]
  [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]

/-- A lift of a family over `k` to `k ⊕ M`. -/
structure FamilyLift where
  /-- The lifted family. -/
  family : TwoChartTorsor H C (TrivSqZeroExt k M)
  /-- The map to the family over `k`. -/
  toClosed : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k M) family T₀

variable {T₀ M}

/-- Two lifts are isomorphic if a map over the identity commutes with the maps to the family
over `k`. -/
def FamilyLift.IsIsomorphic (L L' : FamilyLift T₀ M) : Prop :=
  ∃ φ : TwoChartTorsor.Hom (AlgHom.id k (TrivSqZeroExt k M)) L.family L'.family,
    L'.toClosed.map₀.comp φ.map₀ = L.toClosed.map₀ ∧
      L'.toClosed.map₁.comp φ.map₁ = L.toClosed.map₁ ∧ L'.toClosed.map.comp φ.map = L.toClosed.map

variable {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- The lift `L'` over `k ⊕ N` is the pullback of `L` along a linear map `f : M → N`. -/
def FamilyLift.IsPullback (L' : FamilyLift T₀ N) (f : M →ₗ[k] N) (L : FamilyLift T₀ M) : Prop :=
  ∃ φ : TwoChartTorsor.Hom (TrivSqZeroExt.map f) L.family L'.family,
    L'.toClosed.map₀.comp φ.map₀ = L.toClosed.map₀ ∧
      L'.toClosed.map₁.comp φ.map₁ = L.toClosed.map₁ ∧ L'.toClosed.map.comp φ.map = L.toClosed.map

end Lift

variable {M N : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

variable (k) in
/-- The structure map of `Spec k` over itself is the identity. -/
theorem asOver_self_hom :
    ((Spec (.of k)).asOver (Spec (.of k))).hom = 𝟙 (Spec (CommRingCat.of k)) :=
  (congrArg (fun g ↦ Spec.map g)
    (rfl : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k))).trans (Spec.map_id _)

/-- A map of `Spec k` to the point is the identity on schemes. -/
theorem left_eq_id_of_pointBase (ν : (Spec (.of k)).asOver (Spec (.of k)) ⟶ pointBase k) :
    ν.left = 𝟙 (Spec (CommRingCat.of k)) :=
  (Category.comp_id _).symm.trans ((Over.w ν).trans (asOver_self_hom k))

/-- A map of `Spec k` to the point followed by the closed point. -/
theorem comp_squareZeroPoint (ν : (Spec (.of k)).asOver (Spec (.of k)) ⟶ pointBase k) :
    ν ≫ squareZeroPoint k M = algHomEquivSpec (TrivSqZeroExt.fstHom k k M) :=
  Over.OverMorphism.ext ((congrArg (· ≫ _) (left_eq_id_of_pointBase ν)).trans (Category.id_comp _))

/-- The map of a linear map of modules as a map of spectra of algebras. -/
theorem squareZeroMap_eq_algHomEquivSpec (f : M →ₗ[k] N) :
    squareZeroMap k f = algHomEquivSpec (TrivSqZeroExt.map f) :=
  Over.OverMorphism.ext rfl

variable [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {P : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
  {E₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {r₀ : T₀.P₀.torsor.tot ⟶ E₀.tot}
  {r₁ : T₀.P₁.torsor.tot ⟶ E₀.tot} (γ : Bun.ofAlgebra E₀ ≅ P)

/-- The lift `L` realises the deformation `d`. -/
def IsModel (r₀ : T₀.P₀.torsor.tot ⟶ E₀.tot) (r₁ : T₀.P₁.torsor.tot ⟶ E₀.tot)
    (d : Deformation M Bun.toBase P) (L : FamilyLift T₀ M) : Prop :=
  ∃ (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of (TrivSqZeroExt k M))).asOver (Spec (.of k))))
    (q₀ : L.family.P₀.torsor.tot ⟶ E.tot) (q₁ : L.family.P₁.torsor.tot ⟶ E.tot)
    (e : Bun.ofAlgebra E ⟶ d.obj) (j : Bun.ofAlgebra E₀ ⟶ Bun.ofAlgebra E),
    IsRealisation E L.family q₀ q₁ ∧ Bun.toBase.IsHomLift (𝟙 (squareZeroBase k M)) e ∧
      j.base = algHomEquivSpec (TrivSqZeroExt.fstHom k k M) ∧ j ≫ e = γ.hom ≫ d.incl ∧
      IsMapOfHom q₀ q₁ r₀ r₁ j.map.hom L.toClosed

variable (h₀ : IsRealisation E₀ T₀ r₀ r₁)

include h₀ in
/-- Every deformation is realised by a lift. -/
theorem exists_isModel_lift (d : Deformation M Bun.toBase P) :
    ∃ L, IsModel γ r₀ r₁ d L := by
  obtain ⟨⟨S, E⟩, i, hi⟩ := d
  obtain rfl : S = squareZeroBase k M :=
    IsHomLift.codomain_eq Bun.toBase (squareZeroPoint k M) i
  have hP : P.base = pointBase k := IsHomLift.domain_eq Bun.toBase (squareZeroPoint k M) i
  have hb : (γ.hom ≫ i).base = algHomEquivSpec (TrivSqZeroExt.fstHom k k M) := by
    refine Eq.trans ?_ (comp_squareZeroPoint (γ.hom.base ≫ eqToHom hP))
    rw [Bun.comp_base, Category.assoc, IsHomLift.fac Bun.toBase (squareZeroPoint k M) i]
    simp
    rfl
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C E
  obtain ⟨φ, hφ⟩ := h.exists_isMapOfHom h₀ (γ.hom ≫ i) hb
  exact ⟨⟨T, φ⟩, E, q₀, q₁, 𝟙 _, γ.hom ≫ i, h, IsHomLift.map Bun.toBase (𝟙 _), hb,
    Category.comp_id _, hφ⟩

include h₀ in
/-- Every lift realises a deformation. -/
theorem exists_isModel_deformation (hP : P.base = pointBase k) (L : FamilyLift T₀ M) :
    ∃ d : Deformation M Bun.toBase P, IsModel γ r₀ r₁ d L := by
  obtain ⟨E, q₀, q₁, h⟩ := exists_isRealisation_torsor L.family
  obtain ⟨j, hj, hjL⟩ := h.exists_bunHom h₀ L.toClosed
  refine ⟨⟨Bun.ofAlgebra E, γ.inv ≫ j, ?_⟩, E, q₀, q₁, 𝟙 _, j, h,
    IsHomLift.map Bun.toBase (𝟙 _), hj, by simp, hjL⟩
  suffices Bun.toBase.IsHomLift (squareZeroPoint k M) (γ.inv ≫ j) from inferInstance
  refine IsHomLift.of_fac' Bun.toBase _ _ hP rfl ?_
  refine Eq.trans ?_ (congrArg (eqToHom hP ≫ ·) (Category.comp_id (squareZeroPoint k M)).symm)
  have : IsIso γ.hom.base := inferInstanceAs (IsIso (Bun.toBase.map γ.hom))
  refine (cancel_epi γ.hom.base).1 ?_
  refine Eq.trans ?_ ((comp_squareZeroPoint (γ.hom.base ≫ eqToHom hP)).symm.trans
    (Category.assoc _ _ _))
  refine Eq.trans ?_ hj
  show (γ.hom ≫ γ.inv ≫ j).base = j.base
  rw [Iso.hom_inv_id_assoc]

namespace IsModel

variable {γ} {d : Deformation M Bun.toBase P} {d' : Deformation N Bun.toBase P}
  {L : FamilyLift T₀ M} {L' : FamilyLift T₀ N}

include h₀ in
/-- Maps of realised deformations over `Spec g` are maps of their lifts over `g`. -/
theorem exists_map_iff (hd : IsModel γ r₀ r₁ d L) (hd' : IsModel γ r₀ r₁ d' L')
    (g : TrivSqZeroExt k M →ₐ[k] TrivSqZeroExt k N)
    (hg : (TrivSqZeroExt.fstHom k k N).comp g = TrivSqZeroExt.fstHom k k M) :
    (∃ φ : d'.obj ⟶ d.obj, Bun.toBase.IsHomLift (algHomEquivSpec g) φ ∧ d'.incl ≫ φ = d.incl) ↔
      ∃ ψ : TwoChartTorsor.Hom g L.family L'.family,
        L'.toClosed.map₀.comp ψ.map₀ = L.toClosed.map₀ ∧
          L'.toClosed.map₁.comp ψ.map₁ = L.toClosed.map₁ ∧
            L'.toClosed.map.comp ψ.map = L.toClosed.map := by
  obtain ⟨E, q₀, q₁, e, j, h, he, hj, hje, hjL⟩ := hd
  obtain ⟨E', q₀', q₁', e', j', h', he', hj', hje', hjL'⟩ := hd'
  have : IsIso e := Functor.IsStronglyCartesian.isIso_of_base_isIso Bun.toBase
    (𝟙 (squareZeroBase k M)) e
  have : IsIso e' := Functor.IsStronglyCartesian.isIso_of_base_isIso Bun.toBase
    (𝟙 (squareZeroBase k N)) e'
  refine ⟨fun ⟨φ, hφ, hφi⟩ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · have : Bun.toBase.IsHomLift (algHomEquivSpec g) (φ ≫ inv e) :=
      IsHomLift.comp_lift_id_right' Bun.toBase _ φ (squareZeroBase k M) (inv e)
    have hl : Bun.toBase.IsHomLift (algHomEquivSpec g) (e' ≫ φ ≫ inv e) :=
      IsHomLift.comp_lift_id_left' Bun.toBase (squareZeroBase k N) e' _ (φ ≫ inv e)
    have hm : (e' ≫ φ ≫ inv e).base = algHomEquivSpec g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ Bun.toBase (Bun.ofAlgebra E') (Bun.ofAlgebra E)
        (algHomEquivSpec g) (e' ≫ φ ≫ inv e) hl).symm
    obtain ⟨ψ, hψ⟩ := h.exists_isMapOfHom h' _ hm
    refine ⟨ψ, (h.comp_eq_iff h₀ hg hm hj' hj hψ hjL' hjL).1 ((cancel_mono e).1 ?_)⟩
    rw [Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      reassoc_of% hje', hφi, hje]
  · obtain ⟨m, hm, hmψ⟩ := h.exists_bunHom h' ψ
    have hc := (h.comp_eq_iff h₀ hg hm hj' hj hmψ hjL' hjL).2 hψ
    have : Bun.toBase.IsHomLift (algHomEquivSpec g) m := by
      rw [← hm]
      exact IsHomLift.map Bun.toBase m
    have : Bun.toBase.IsHomLift (algHomEquivSpec g) (m ≫ e) :=
      IsHomLift.comp_lift_id_right' Bun.toBase _ m (squareZeroBase k M) e
    refine ⟨inv e' ≫ m ≫ e,
      IsHomLift.comp_lift_id_left' Bun.toBase (squareZeroBase k N) (inv e') _ (m ≫ e),
      (cancel_epi γ.hom).1 ?_⟩
    rw [← Category.assoc, ← hje', Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, hc, hje]

include h₀ in
/-- Isomorphic deformations are those with isomorphic lifts. -/
theorem equiv_iff {d' : Deformation M Bun.toBase P} {L' : FamilyLift T₀ M}
    (hd : IsModel γ r₀ r₁ d L) (hd' : IsModel γ r₀ r₁ d' L') :
    d' ≈ d ↔ L.IsIsomorphic L' := by
  refine Iff.trans ?_ (exists_map_iff h₀ hd hd' (AlgHom.id k _) (AlgHom.comp_id _))
  rw [algHomEquivSpec_id]
  refine ⟨fun ⟨e, he, hc⟩ ↦ ⟨e.hom, he, hc⟩, fun ⟨φ, hφ, hc⟩ ↦ ?_⟩
  have : Bun.toBase.IsHomLift (𝟙 (squareZeroBase k M)) φ := hφ
  have : IsIso φ := Functor.IsStronglyCartesian.isIso_of_base_isIso Bun.toBase
    (𝟙 (squareZeroBase k M)) φ
  exact ⟨asIso φ, hφ, hc⟩

include h₀ in
/-- A pullback of deformations gives a pullback of their lifts. -/
theorem familyLift_isPullback (hd : IsModel γ r₀ r₁ d L) (hd' : IsModel γ r₀ r₁ d' L')
    {f : M →ₗ[k] N} (hf : d'.IsPullback f d) : L'.IsPullback f L := by
  obtain ⟨φ, hφ, hc⟩ := hf
  refine (exists_map_iff h₀ hd hd' (TrivSqZeroExt.map f) ?_).1
    ⟨φ, squareZeroMap_eq_algHomEquivSpec f ▸ hφ.toIsHomLift, hc⟩
  exact TrivSqZeroExt.algHom_ext fun m ↦ by simp

end IsModel

include h₀ in
/-- **Classes of deformations are classes of lifts.** -/
theorem exists_equiv_liftClass (hP : P.base = pointBase k) :
    ∃ e : DeformationClass M Bun.toBase P ≃ Quot (FamilyLift.IsIsomorphic (T₀ := T₀) (M := M)),
      ∀ d L, IsModel γ r₀ r₁ d L → e d.class = Quot.mk _ L := by
  choose D hD using exists_isModel_deformation (M := M) γ h₀ hP
  let F : Quot (FamilyLift.IsIsomorphic (T₀ := T₀) (M := M)) → DeformationClass M Bun.toBase P :=
    Quot.lift (fun L ↦ (D L).class) fun L L' hL ↦
      Quotient.sound (Setoid.symm ((IsModel.equiv_iff h₀ (hD L) (hD L')).2 hL))
  have key : ∀ d L, IsModel γ r₀ r₁ d L → F (Quot.mk _ L) = d.class := fun d L h ↦ by
    have hrefl : L.IsIsomorphic L := (IsModel.equiv_iff h₀ h h).1 (Setoid.refl d)
    exact Quotient.sound ((IsModel.equiv_iff h₀ h (hD L)).2 hrefl)
  have hF : Function.Bijective F := by
    refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
    · induction a using Quot.ind with
      | _ a =>
        induction b using Quot.ind with
        | _ b => exact Quot.sound ((IsModel.equiv_iff h₀ (hD a) (hD b)).1
            (Setoid.symm (Quotient.exact hab)))
    · induction c using Quotient.ind with
      | _ d =>
        obtain ⟨L, hL⟩ := exists_isModel_lift γ h₀ d
        exact ⟨Quot.mk _ L, key d L hL⟩
  exact ⟨(Equiv.ofBijective F hF).symm, fun d L h ↦
    (Equiv.symm_apply_eq _).2 (key d L h).symm⟩

end ClassicalLanglands.BunG
