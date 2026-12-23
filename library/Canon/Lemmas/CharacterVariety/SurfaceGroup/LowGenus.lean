/-
The skein algebra of the surface groups of the sphere and of the torus.
-/
import Canon.Lemmas.CharacterVariety.GroupSkeinRetract
import Canon.Lemmas.CharacterVariety.SkeinAbelian
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.PresentedGroup

/-!
# Sphere and torus: the skein algebra of the surface group is reduced

The group `⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩` is trivial for `g = 0` and free abelian
of rank two for `g = 1`.  For a commutative group the skein algebra embeds in the group algebra
(`CharacterVariety.GroupSkeinAlgebra.traceHom_diagRep_injective`), and the group algebra of a
group with unique products over a domain has no zero divisors.  Hence the skein algebra of the
surface group of genus at most one has no nilpotent elements, reducedness passing to retracts
(`CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract`).

## Main results

* `CharacterVariety.GroupSkeinAlgebra.isReduced_of_uniqueProds`: the skein algebra of a
  commutative group with unique products, over a domain in which `2` is invertible, is reduced.
* `CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator_of_le_one`: the skein algebra
  over `ℂ` of the surface group of genus at most one is reduced.
-/

namespace CharacterVariety

open Surface (surfaceRelator)

namespace GroupSkeinAlgebra

/-- The skein algebra of a commutative group with unique products, over a commutative ring
without zero divisors in which `2` is invertible, has no nilpotent elements: it embeds in the
group algebra, which has no zero divisors. -/
theorem isReduced_of_uniqueProds (k : Type*) [CommRing k] [NoZeroDivisors k] [Invertible (2 : k)]
    (Γ : Type*) [CommGroup Γ] [UniqueProds Γ] : IsReduced (GroupSkeinAlgebra k Γ) :=
  isReduced_of_injective (traceHom (R := k) (diagRep k Γ)) traceHom_diagRep_injective

end GroupSkeinAlgebra

/-- The two generators of the surface group of genus one commute. -/
theorem commute_of_surfaceRelator_one :
    Commute (PresentedGroup.of (Sum.inl 0) : PresentedGroup {surfaceRelator 1})
      (PresentedGroup.of (Sum.inr 0)) := by
  have e : surfaceRelator 1 = FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inr 0) *
      (FreeGroup.of (Sum.inl 0))⁻¹ * (FreeGroup.of (Sum.inr 0))⁻¹ := by
    rw [Surface.surfaceRelator_succ, List.ofFn_zero, List.prod_nil, mul_one]
  have h := (congrArg (PresentedGroup.mk {surfaceRelator 1}) e).symm.trans
    (PresentedGroup.one_of_mem (Set.mem_singleton _))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
  exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h)

/-- The homomorphism from the surface group of genus one to the free abelian group of rank two
that sends the two generators to the two basis vectors. -/
noncomputable def surfaceGroupOneToProd :
    PresentedGroup {surfaceRelator 1} →* Multiplicative (ℤ × ℤ) :=
  PresentedGroup.toGroup
    (f := fun x : Fin 1 ⊕ Fin 1 =>
      Sum.elim (fun _ => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) x)
    (by
      intro r hr
      rw [Set.mem_singleton_iff.1 hr, Surface.surfaceRelator_succ]
      simp [mul_comm])

/-- The homomorphism from the free abelian group of rank two to the surface group of genus one
that sends `(m, n)` to `a ^ m * b ^ n`. -/
noncomputable def prodToSurfaceGroupOne :
    Multiplicative (ℤ × ℤ) →* PresentedGroup {surfaceRelator 1} where
  toFun x := PresentedGroup.of (Sum.inl 0) ^ (Multiplicative.toAdd x).1 *
    PresentedGroup.of (Sum.inr 0) ^ (Multiplicative.toAdd x).2
  map_one' := by simp
  map_mul' x y := by
    have hc := commute_of_surfaceRelator_one
    change _ ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) *
        _ ^ ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2) = _
    rw [zpow_add, zpow_add, mul_assoc, mul_assoc,
      ← mul_assoc (_ ^ (Multiplicative.toAdd y).1),
      ((hc.zpow_zpow (Multiplicative.toAdd y).1 (Multiplicative.toAdd x).2).eq),
      mul_assoc]

/-- The homomorphism `(m, n) ↦ a ^ m * b ^ n` is a retraction of the homomorphism from the
surface group of genus one to the free abelian group of rank two. -/
theorem prodToSurfaceGroupOne_surfaceGroupOneToProd (γ : PresentedGroup {surfaceRelator 1}) :
    prodToSurfaceGroupOne (surfaceGroupOneToProd γ) = γ := by
  have h : prodToSurfaceGroupOne.comp surfaceGroupOneToProd = MonoidHom.id _ := by
    refine PresentedGroup.ext fun x => ?_
    rcases x with i | i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [surfaceGroupOneToProd, prodToSurfaceGroupOne]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [surfaceGroupOneToProd, prodToSurfaceGroupOne]
  exact DFunLike.congr_fun h γ

/-- The surface group of genus zero is trivial. -/
theorem eq_one_of_surfaceRelator_zero (γ : PresentedGroup {surfaceRelator 0}) : γ = 1 := by
  have h : MonoidHom.id (PresentedGroup {surfaceRelator 0}) = 1 :=
    PresentedGroup.ext fun x => (Sum.elim Fin.elim0 Fin.elim0 x : _)
  exact DFunLike.congr_fun h γ

/-- **Sphere and torus.**  The skein algebra over `ℂ` of the surface group of genus at most one
has no nilpotent elements: the group is trivial or free abelian of rank two, so its skein algebra
embeds in an algebra of Laurent polynomials. -/
theorem isReduced_groupSkeinAlgebra_surfaceRelator_of_le_one (g : ℕ) (hg : g ≤ 1) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {surfaceRelator g})) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have := GroupSkeinAlgebra.isReduced_of_uniqueProds ℂ (Multiplicative (ℤ × ℤ))
  interval_cases g
  · exact GroupSkeinAlgebra.isReduced_of_retract
      (1 : PresentedGroup {surfaceRelator 0} →* Multiplicative (ℤ × ℤ))
      (1 : Multiplicative (ℤ × ℤ) →* PresentedGroup {surfaceRelator 0})
      (fun a => (eq_one_of_surfaceRelator_zero a).symm) this
  · exact GroupSkeinAlgebra.isReduced_of_retract surfaceGroupOneToProd prodToSurfaceGroupOne
      prodToSurfaceGroupOne_surfaceGroupOneToProd this

end CharacterVariety
