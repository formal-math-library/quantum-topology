import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient.StableSubcategory
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.StableColimitClosure
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Orthogonal classes in stable infinity-categories

The objects of a stable infinity-category without nonzero maps to a class of objects that is closed
under shifts span a stable subcategory closed under colimits.

## Main results

* `ComplementaryLemmas.leftOrthogonal_coconeApex`
* `ComplementaryLemmas.isStableSubcategory_leftOrthogonal`
-/

universe u w₁ w₂

open CategoryTheory Limits Pretriangulated Simplicial SSet InfinityCat SatakeTheory

noncomputable section

namespace ComplementaryLemmas

/-- An object without nonzero maps to `N` has none to the objects isomorphic to members of `N`. -/
theorem eq_zero_of_isoClosure {D : Type w₁} [Category.{w₂} D] [HasZeroMorphisms D]
    {N : ObjectProperty D} {X Y : D} (h : N.leftOrthogonal X) (hY : N.isoClosure Y) (f : X ⟶ Y) :
    f = 0 := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hY
  simpa using h (f ≫ e.hom) hZ =≫ e.inv

variable {C : SSet.{u}} {hC : IsStableCategory C} (N : ObjectProperty (StableHomotopy hC))

/-- An object has no maps to `N` if there is only one map from it to every object isomorphic to a
member of `N`. -/
theorem leftOrthogonal_iff_subsingleton {x : C _⦋0⦌} :
    N.leftOrthogonal (hoObj x) ↔ ∀ y ∈ {y : C _⦋0⦌ | N.isoClosure (hoObj y)},
      Subsingleton ((hoObj x : StableHomotopy hC) ⟶ hoObj y) := by
  refine ⟨fun h y hy => ⟨fun f g => ?_⟩, fun h Y f hY => ?_⟩
  · exact (eq_zero_of_isoClosure h hy f).trans (eq_zero_of_isoClosure h hy g).symm
  · obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact (h y (N.le_isoClosure _ hY)).elim _ _

variable [N.IsStableUnderShift ℤ]

/-- A colimit of objects without maps to `N` has no maps to `N`. -/
theorem leftOrthogonal_coconeApex {K : SSet.{u}} {p : K ⟶ C} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) (h : ∀ v, N.leftOrthogonal (hoObj (p.app _ v))) :
    N.leftOrthogonal (hoObj (coconeApex c)) := by
  have := hC.quasicategory
  refine (leftOrthogonal_iff_subsingleton N).2 fun y hy =>
    subsingleton_hom_of_isColimitCocone hC (fun y hy w hw => ?_) (exists_isSuspension_to hC)
      (isColimitCocone_of_sset hc) (fun v => ?_) hy
  · obtain ⟨e⟩ : Nonempty ((shiftFunctor (StableHomotopy hC) (1 : ℤ)).obj (hoObj w) ≅ hoObj y) :=
      letI := suspensionHasShift hC
      nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hw
    exact N.isoClosure.prop_of_iso ((shiftEquiv (StableHomotopy hC) (1 : ℤ)).unitIso.app _ ≪≫
      (shiftFunctor (StableHomotopy hC) (-1 : ℤ)).mapIso e).symm (N.isoClosure.le_shift (-1) _ hy)
  · rw [ι₀_coconeCylinder]
    exact (leftOrthogonal_iff_subsingleton N).1 (h v)

/-- The objects without maps to `N` span a stable subcategory. -/
theorem isStableSubcategory_leftOrthogonal :
    IsStableSubcategory C fun x => N.leftOrthogonal (hoObj x) := by
  refine isStableSubcategory_of_colimits.{u} hC _ (fun K hK p c hc hv =>
    leftOrthogonal_coconeApex N hc hv) fun f x z y a b i g h τ₁ τ₂ hz hp hx hy => ?_
  obtain ⟨T, hT, e₁, e₂, e₃⟩ : ∃ T ∈ distTriang (StableHomotopy hC),
      T.obj₁ = hoObj f ∧ T.obj₂ = hoObj x ∧ T.obj₃ = hoObj y := by
    let := hoPreadditive hC
    let := suspensionHasShift hC
    have := hC.quasicategory
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := additive_shiftFunctor_hoFunctor hC
    let := cofiberPretriangulated hC (suspensionShiftIso hC)
    obtain ⟨p, q, r, hT⟩ := exists_distTriang_of_isPullbackSquare hC (fun _ => Iff.rfl) τ₁ τ₂ hz hp
    exact ⟨_, hT, rfl, rfl, rfl⟩
  exact e₁ ▸ N.leftOrthogonal.ext_of_isTriangulatedClosed₁ T hT (e₂ ▸ hx) (e₃ ▸ hy)

end ComplementaryLemmas
