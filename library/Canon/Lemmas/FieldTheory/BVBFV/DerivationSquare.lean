/-
Derivations of formal functionals with square zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation

/-!
# The square of a derivation

## Main results

* `BVBFV.derivation_derivation`: the derivation of an odd vector field whose square is zero squares
  to zero on formal functionals.
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R] {s : ℤ}

variable [Algebra ℝ R]

/-- A formal functional vanishes on a zero entry. -/
theorem apply_zero_cons {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) (j : W.Index)
    (l : List W.Point) : f (⟨j, 0⟩ :: l) = 0 := by
  simpa using hf.2.1 [] l j (0 : ℝ) 0

/-- **An odd vector field of square zero gives a derivation of square zero.** -/
theorem derivation_derivation (hs : Odd s) (L : GradedMap W W s)
    (hL : ∀ i, ∀ c ∈ L.components i, ∀ c' ∈ L.components c.1, c'.2 ∘ₗ c.2 = 0)
    {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) :
    derivation L (derivation L f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    set ε := koszulSign R s (W.degree x.1)
    have hzero : ((L.apply x).map fun y => ((L.apply y).map fun z => f (z :: l)).sum).sum = 0 :=
      List.sum_eq_zero fun r hr => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        refine List.sum_eq_zero fun r hr => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hz
        show f (⟨c'.1, (c'.2 ∘ₗ c.2) x.2⟩ :: l) = 0
        rw [hL _ c hc c' hc', LinearMap.zero_apply, apply_zero_cons hf]
    have hins : insertion x (derivation L f) =
        (fun m => ((L.apply x).map fun y => f (y :: m)).sum) +
          ε • derivation L (insertion x f) :=
      funext fun m => derivation_cons L f x m
    have hy : ((L.apply x).map fun y => derivation L f (y :: l)) =
        (L.apply x).map fun y => ((L.apply y).map fun z => f (z :: l)).sum +
          -(ε * derivation L (insertion y f) l) :=
      List.map_congr_left fun y hy => by
        rw [derivation_cons, L.degree_of_mem_apply hy, koszulSign_add_right,
          show koszulSign R s s = -1 by simp [koszulSign, Int.negOnePow_odd _ (hs.mul hs)]]
        ring
    rw [derivation_cons, hy, List.sum_map_add, hzero, hins, derivation_add,
      derivation_smul, Pi.add_apply, Pi.smul_apply, ih (insertion_mem hf x),
      derivation_sum_map_insertion]
    simp only [← neg_mul, List.sum_map_mul_left, Pi.zero_apply, smul_eq_mul]
    ring

end BVBFV

end
