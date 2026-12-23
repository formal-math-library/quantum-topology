/-
The degree of a cobordism as its Euler characteristic minus half the number of boundary points.
-/
import Canon.Lemmas.BarNatan.Degree
import Mathlib.Data.ZMod.Basic

/-!
# The degree of a cobordism and its Euler characteristic

The degree of a cobordism is computed component by component, each component that meets the
boundary contributing its Euler characteristic minus half the number of its vertical lines.
The two ends of an arc lie on one component, so each of these numbers is even, and the vertical
lines are shared out among the components: the halves add up to half the number of boundary
points, and the degree is the Euler characteristic of the whole surface minus that half.

## Main results

* `BarNatan.Cobordism.even_pointCount_cls`: a component has an even number of vertical lines.
* `BarNatan.Cobordism.sum_pointCount_cls`: the components share out the vertical lines.
* `BarNatan.Cobordism.degree_eq_sub`: the degree is the Euler characteristic minus half the
  number of boundary points.
-/

namespace BarNatan

namespace Cobordism

open Finset

variable {k : ℕ} {O O' : Smoothing k}

/-- A component of a cobordism has an even number of vertical lines: with the vertical line over
a boundary point it has the one over the other end of the arc of the bottom smoothing. -/
theorem even_pointCount_cls (C : Cobordism O O') (x : Port O O') :
    Even (pointCount (C.cls x)) := by
  have h : ∑ _i ∈ univ.filter fun i : Fin k => (Sum.inl i : Port O O') ∈ C.cls x,
      (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => O.pair i) (fun i _ => by decide)
      (fun i _ _ => O.pair_ne i) (fun i hi => ?_) (fun i _ => O.pair_pair i)
    rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, (mem_cls C).2 (C.rel.trans ((mem_cls C).1 hi.2) (C.rel_pair i))⟩
  rw [sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- The components of a cobordism share out its vertical lines. -/
theorem sum_pointCount_cls (C : Cobordism O O') :
    ∑ K ∈ univ.image C.cls, pointCount K = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
    (t := univ.image C.cls) (f := fun i => C.cls (Sum.inl i))
    (fun i _ => mem_image_of_mem _ (mem_univ _))
  rw [card_univ, Fintype.card_fin] at h
  refine (sum_congr rfl fun K hK => ?_).trans h.symm
  obtain ⟨x, -, rfl⟩ := mem_image.1 hK
  unfold pointCount
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact (C.cls_eq_iff_mem).symm

/-- The halves of the numbers of vertical lines of the components add up to half the number of
boundary points. -/
theorem sum_pointCount_cls_div_two (C : Cobordism O O') :
    ∑ K ∈ univ.image C.cls, pointCount K / 2 = k / 2 := by
  have h : ∑ K ∈ univ.image C.cls, pointCount K =
      2 * ∑ K ∈ univ.image C.cls, pointCount K / 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun K hK => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hK
    exact (Nat.two_mul_div_two_of_even (C.even_pointCount_cls x)).symm
  rw [sum_pointCount_cls] at h
  omega

/-- The degree of a cobordism is the Euler characteristic of its surface minus half the number
of its boundary points: a component of genus `g` bounded by `b` circles has Euler
characteristic `2 - 2 * g - b`. -/
theorem degree_eq_sub (C : Cobordism O O') :
    C.degree = ∑ K ∈ univ.image C.cls, (2 - 2 * ((K.sup C.genus : ℕ) : ℤ) - circleCount O O' K) +
      (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum - (k / 2 : ℕ) := by
  unfold degree partWeight
  rw [sum_sub_distrib, ← Nat.cast_sum, sum_pointCount_cls_div_two]
  ring

end Cobordism

/-- The number of boundary points of a smoothing is even. -/
theorem Smoothing.even {k : ℕ} (O : Smoothing k) : Even k := by
  have h := (Cobordism.id O).sum_pointCount_cls
  rw [← h]
  refine Finset.even_sum _ fun K hK => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK
  exact (Cobordism.id O).even_pointCount_cls x

end BarNatan
