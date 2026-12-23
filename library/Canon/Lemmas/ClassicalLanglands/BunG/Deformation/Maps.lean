/-
Maps of bundles over affine test schemes as maps of two-chart families.
-/
import Canon.ClassicalLanglands.Bun
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation

/-!
# Maps of bundles over affine test schemes

Objects of the stack of bundles over `Spec R` are realised by families on two charts of the curve.
Their morphisms over `Spec f` are the maps of families over `f`, compatibly with composition.

## Main definitions

* `ClassicalLanglands.Bun.ofAlgebra`: the object over `Spec R` of a torsor on `X × Spec R`.
* `ClassicalLanglands.BunG.IsMapOfHom`: a map of torsors restricts to a map of families.

## Main results

* `ClassicalLanglands.BunG.IsRealisation.exists_isMapOfHom`,
  `ClassicalLanglands.BunG.IsRealisation.exists_bunHom`: morphisms and maps of families.
* `ClassicalLanglands.BunG.IsRealisation.hom_ext`,
  `ClassicalLanglands.BunG.IsRealisation.bunHom_ext`: they determine each other.
* `ClassicalLanglands.BunG.IsMapOfHom.comp`: composition.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)
open scoped TensorProduct

namespace ClassicalLanglands

namespace Bun

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The object over `Spec R` of a torsor on `X × Spec R`. -/
abbrev ofAlgebra (E : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) : Bun X G :=
  ⟨(Spec (.of R)).asOver (Spec (.of k)), E⟩

/-- A morphism of bundles is a base change. -/
theorem Hom.isBaseChange {a b : Bun X G} (f : a ⟶ b) :
    IsBaseChange a.torsor b.torsor (X ◁ f.base) f.map.hom :=
  ⟨f.map.isPullback, f.map.act_hom⟩

end Bun

namespace BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R'']
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {E'' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R'')).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}
  {T'' : TwoChartTorsor H C.toTwoChartCurve R''}
  {q₀ : T.P₀.torsor.tot ⟶ E.tot} {q₁ : T.P₁.torsor.tot ⟶ E.tot}
  {q₀' : T'.P₀.torsor.tot ⟶ E'.tot} {q₁' : T'.P₁.torsor.tot ⟶ E'.tot}
  {q₀'' : T''.P₀.torsor.tot ⟶ E''.tot} {q₁'' : T''.P₁.torsor.tot ⟶ E''.tot}
  {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''}

/-- The map of torsors `u` restricts on the charts to the map of families `φ`. -/
def IsMapOfHom (q₀ : T.P₀.torsor.tot ⟶ E.tot) (q₁ : T.P₁.torsor.tot ⟶ E.tot)
    (q₀' : T'.P₀.torsor.tot ⟶ E'.tot) (q₁' : T'.P₁.torsor.tot ⟶ E'.tot)
    (u : E'.tot ⟶ E.tot) (φ : TwoChartTorsor.Hom f T T') : Prop :=
  φ.hom₀.specMap ≫ q₀ = q₀' ≫ u ∧ φ.hom₁.specMap ≫ q₁ = q₁' ≫ u

/-- The composite restricts to the composite. -/
theorem IsMapOfHom.comp {u : E'.tot ⟶ E.tot} {v : E''.tot ⟶ E'.tot}
    {φ : TwoChartTorsor.Hom f T T'} {ψ : TwoChartTorsor.Hom g T' T''}
    (h : IsMapOfHom q₀ q₁ q₀' q₁' u φ) (h' : IsMapOfHom q₀' q₁' q₀'' q₁'' v ψ) :
    IsMapOfHom q₀ q₁ q₀'' q₁'' (v ≫ u) (ψ.comp φ) := by
  have e₀ : (ψ.comp φ).hom₀.specMap = ψ.hom₀.specMap ≫ φ.hom₀.specMap := algHomEquivSpec_comp _ _
  have e₁ : (ψ.comp φ).hom₁.specMap = ψ.hom₁.specMap ≫ φ.hom₁.specMap := algHomEquivSpec_comp _ _
  exact ⟨by rw [e₀, Category.assoc, h.1, reassoc_of% h'.1],
    by rw [e₁, Category.assoc, h.2, reassoc_of% h'.2]⟩

variable (h : IsRealisation E T q₀ q₁) (h' : IsRealisation E' T' q₀' q₁')

namespace IsRealisation

include h h'

/-- A morphism of bundles over `Spec f` restricts to a map of families. -/
theorem exists_isMapOfHom (m : Bun.ofAlgebra E' ⟶ Bun.ofAlgebra E)
    (hm : m.base = algHomEquivSpec f) :
    ∃ φ : TwoChartTorsor.Hom f T T', IsMapOfHom q₀ q₁ q₀' q₁' m.map.hom φ :=
  (h.existsUnique_hom h' (hm ▸ Bun.Hom.isBaseChange m)).exists

/-- Maps of families that restrict one morphism agree. -/
theorem hom_ext {m : Bun.ofAlgebra E' ⟶ Bun.ofAlgebra E} (hm : m.base = algHomEquivSpec f)
    {φ φ' : TwoChartTorsor.Hom f T T'} (hφ : IsMapOfHom q₀ q₁ q₀' q₁' m.map.hom φ)
    (hφ' : IsMapOfHom q₀ q₁ q₀' q₁' m.map.hom φ') : φ = φ' :=
  (h.existsUnique_hom h' (hm ▸ Bun.Hom.isBaseChange m)).unique hφ hφ'

/-- A map of families is the restriction of a morphism of bundles over `Spec f`. -/
theorem exists_bunHom (φ : TwoChartTorsor.Hom f T T') :
    ∃ m : Bun.ofAlgebra E' ⟶ Bun.ofAlgebra E, m.base = algHomEquivSpec f ∧
      IsMapOfHom q₀ q₁ q₀' q₁' m.map.hom φ := by
  obtain ⟨u, ⟨hu, e₀, e₁⟩, -⟩ := h.existsUnique_map h' φ
  exact ⟨⟨algHomEquivSpec f, ⟨u, hu.isPullback, hu.act⟩⟩, rfl, e₀.symm, e₁.symm⟩

/-- Morphisms over `Spec f` with one restriction agree. -/
theorem bunHom_ext {m m' : Bun.ofAlgebra E' ⟶ Bun.ofAlgebra E}
    (hm : m.base = algHomEquivSpec f) (hm' : m'.base = algHomEquivSpec f)
    {φ : TwoChartTorsor.Hom f T T'} (hφ : IsMapOfHom q₀ q₁ q₀' q₁' m.map.hom φ)
    (hφ' : IsMapOfHom q₀ q₁ q₀' q₁' m'.map.hom φ) : m = m' :=
  Bun.Hom.ext' (hm.trans hm'.symm) ((h.existsUnique_map h' φ).unique
    ⟨hm ▸ Bun.Hom.isBaseChange m, hφ.1.symm, hφ.2.symm⟩
    ⟨hm' ▸ Bun.Hom.isBaseChange m', hφ'.1.symm, hφ'.2.symm⟩)

end IsRealisation

include h in
/-- A triangle of morphisms of bundles commutes exactly when that of maps of families does. -/
theorem IsRealisation.comp_eq_iff (h'' : IsRealisation E'' T'' q₀'' q₁'') {f' : R →ₐ[k] R''}
    (hf : g.comp f = f') {m : Bun.ofAlgebra E' ⟶ Bun.ofAlgebra E}
    {n : Bun.ofAlgebra E'' ⟶ Bun.ofAlgebra E'} {l : Bun.ofAlgebra E'' ⟶ Bun.ofAlgebra E}
    (hm : m.base = algHomEquivSpec f) (hn : n.base = algHomEquivSpec g)
    (hl : l.base = algHomEquivSpec f') {φ : TwoChartTorsor.Hom f T T'}
    {ψ : TwoChartTorsor.Hom g T' T''} {χ : TwoChartTorsor.Hom f' T T''}
    (hφ : IsMapOfHom q₀ q₁ q₀' q₁' m.map.hom φ)
    (hψ : IsMapOfHom q₀' q₁' q₀'' q₁'' n.map.hom ψ)
    (hχ : IsMapOfHom q₀ q₁ q₀'' q₁'' l.map.hom χ) :
    n ≫ m = l ↔ ψ.map₀.comp φ.map₀ = χ.map₀ ∧ ψ.map₁.comp φ.map₁ = χ.map₁ ∧
      ψ.map.comp φ.map = χ.map := by
  subst hf
  have hnm : (n ≫ m).base = algHomEquivSpec (g.comp f) := by
    rw [Bun.comp_base, hm, hn, algHomEquivSpec_comp]
  refine ⟨fun e ↦ ?_, fun ⟨e₀, e₁, e₂⟩ ↦ ?_⟩
  · have := h.hom_ext h'' hl (φ := ψ.comp φ) (e ▸ hφ.comp hψ) hχ
    exact ⟨congrArg TwoChartTorsor.Hom.map₀ this, congrArg TwoChartTorsor.Hom.map₁ this,
      congrArg TwoChartTorsor.Hom.map this⟩
  · obtain rfl : ψ.comp φ = χ := TwoChartTorsor.Hom.ext e₀ e₁ e₂
    exact h.bunHom_ext h'' hnm hl (hφ.comp hψ) hχ

end BunG

end ClassicalLanglands
