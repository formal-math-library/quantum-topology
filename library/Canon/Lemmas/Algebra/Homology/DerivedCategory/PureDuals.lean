import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.CategoryTheory.Triangulated.DualExtensions

/-!
# Perfect complexes whose duals have pure cohomology

Let `S` be a complex of modules over a ring `R` that is built from the free module. If all the
extensions of the cohomology of its dual by the ring are in degree `n`, the cohomology of `S` is
their contribution. So it is in degrees at least `n - b` if the cohomology of the dual is in
degrees at most `b`.

## Main result

* `DerivedCategory.isGE_of_subsingleton_ext`
-/

noncomputable section

open CategoryTheory Abelian

universe u

namespace DerivedCategory

variable {R : Type u} [Ring R] [IsNoetherianRing Rᵐᵒᵖ] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- **A complex whose dual has pure cohomology** in degrees at most `b` is in degrees at least
`n - b`. -/
theorem isGE_of_subsingleton_ext {n : ℕ} {S : DerivedCategory (ModuleCat.{u} R)}
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
      [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts], P (freeObject R) → P S)
    {b : ℤ} (hb : ∀ j, b < j → ∀ f : S ⟶ (freeObject R)⟦j⟧, f = 0)
    (hpure : ∀ (j : ℤ) (i : ℕ), i ≠ n →
      letI := PerfectCorepresentation.homModule (freeObject R) (scalarEquiv R) S j
      Subsingleton (Ext.{u} (ModuleCat.of Rᵐᵒᵖ (S ⟶ (freeObject R)⟦j⟧))
        (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i)) :
    S.IsGE (n - b) := by
  refine (isGE_iff S _).2 fun m hm => isZero_homology_of_free_shift m fun f =>
    PerfectCorepresentation.eq_zero_of_subsingleton_ext (ρ := scalarEquiv R)
      (fun _ _ => free_shift_hom_eq_zero) hS (fun i j hij => ?_) f
  rcases ne_or_eq i n with hi | rfl
  · exact hpure j i hi
  · have : Subsingleton (PerfectCorepresentation.dual (scalarEquiv R) S j) :=
      subsingleton_of_forall_eq 0 (hb j (by omega))
    have hz := ModuleCat.isZero_of_subsingleton
      (PerfectCorepresentation.dual (scalarEquiv R) S j)
    exact subsingleton_of_forall_eq 0 fun x => by
      rw [← x.mk₀_id_comp, hz.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]

end DerivedCategory

end
