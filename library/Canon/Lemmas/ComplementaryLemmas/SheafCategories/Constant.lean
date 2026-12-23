import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.Lemmas.InfinityCat.CompactRetract

/-!
# Sheaves on points

Let `D` be a compactly generated linear infinity-category.  Regard every object of a category `C` as
a point, with `D` as its category of quasi-coherent and of ind-coherent sheaves.  This is an example
of the categories of sheaves `AlgebraicGeometry.SheafCategories`: the functors `Ψ` and `Ξ` are
identities, and both the perfect and the coherent objects are the compact ones.

## Main definitions and results

* `ComplementaryLemmas.SheafCategories.constant`: the categories of sheaves.
* `ComplementaryLemmas.SheafCategories.isCompactObject_iff_of_iso`: compactness depends on an object up to
  equivalence.
-/

universe w w' u' v u

open CategoryTheory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.SheafCategories

/-- The identity preserves finite limits and small colimits. -/
theorem isContinuousExact_id (X : SSet.{u'}) : IsContinuousExact.{w'} (𝟙 X) := by
  refine ⟨fun K _ p c hc => ?_, fun K _ p c hc => ?_⟩
  · rw [CategoryTheory.Functor.map_id, MapsToColimit, Category.comp_id]
    exact ⟨c, rfl, rfl, hc⟩
  · rw [MapsToColimit, Category.comp_id]
    exact ⟨c, rfl, rfl, hc⟩

/-- In an infinity-category an object equivalent to a compact one is compact. -/
theorem isCompactObject_iff_of_iso {X : SSet.{u'}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : Truncated.HomotopyCategory.mk (V := (truncation 2).obj _) x ≅
      Truncated.HomotopyCategory.mk y) : IsCompactObject.{w'} x ↔ IsCompactObject.{w'} y :=
  ⟨InfinityCat.isCardinalCompact_of_retract e.symm.retract,
    InfinityCat.isCardinalCompact_of_retract e.retract⟩

variable (C : Type u) [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}

/-- **Sheaves on points**: every object of `C` has the same category `D` of sheaves. -/
def constant (D : DGCat.{w'} V μ) (hD : IsCompactlyGenerated.{w'} D.carrier) :
    AlgebraicGeometry.SheafCategories.{w'} C V μ where
  qc _ := D
  pullback _ := 𝟙 _
  pullback_id _ := rfl
  pullback_comp _ _ := (Category.comp_id _).symm
  indCoh _ := D
  shriek _ := 𝟙 _
  shriek_id _ := rfl
  shriek_comp _ _ := (Category.comp_id _).symm
  isPerf F := IsCompactObject.{w'} F
  isPerf_congr e := by
    have := hD.1.1
    exact isCompactObject_iff_of_iso e
  isCoh F := IsCompactObject.{w'} F
  isCoh_iff _ := Iff.rfl
  isCompactlyGenerated _ := hD
  psi _ := 𝟙 _
  xi _ := 𝟙 _
  adj _ := Bicategory.Adjunction.id _
  isIso_unit _ := inferInstanceAs (IsIso (Bicategory.leftUnitor _).inv)
  continuousExact_psi _ := isContinuousExact_id _
  continuousExact_xi _ := isContinuousExact_id _
  isCoh_xi h := h

end ComplementaryLemmas.SheafCategories
