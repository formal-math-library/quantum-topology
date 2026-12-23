import Canon.Algebra.FreeAlgebra.Completion
import Mathlib.Algebra.Ring.GeomSum

noncomputable section

/-- With no generators every element of `R⟨X⟩` is a constant. -/
theorem FreeAlgebra.eq_algebraMap_algebraMapInv_of_isEmpty (R : Type*) [CommRing R] (X : Type*)
    [IsEmpty X] (p : FreeAlgebra R X) : p = algebraMap R _ (FreeAlgebra.algebraMapInv p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [FreeAlgebra.algebraMap_leftInverse r]
  | grade1 x => exact isEmptyElim x
  | mul a b ha hb => rw [map_mul, map_mul, ← ha, ← hb]
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]

/-- Non-instance: not every family of truncations is a power series (compatibility is imposed). -/
theorem FreeAlgebra.completion_ne_top (X : Type*) : FreeAlgebra.completion ℤ X ≠ ⊤ := by
  intro h
  have hf : (fun n => if n = 2 then 1 else 0 : ∀ n : ℕ, FreeAlgebra.Truncation ℤ X n) ∈
      FreeAlgebra.completion ℤ X := by rw [h]; exact Algebra.mem_top
  have h1 := (FreeAlgebra.mem_completion ℤ X).1 hf 1
  have key : (1 : FreeAlgebra.Truncation ℤ X 1) ≠ 0 := by
    rw [← map_one (Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ X ^ 1)), Ne,
      Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  exact key (by simpa only [Nat.reduceAdd, ↓reduceIte, map_one, OfNat.one_ne_ofNat] using h1)

/-- Agreement: every noncommutative polynomial is a power series (its truncations are
compatible). -/
theorem FreeAlgebra.mk_mem_completion (X : Type*) (p : FreeAlgebra ℤ X) :
    (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ X ^ n) p) ∈
      FreeAlgebra.completion ℤ X :=
  (FreeAlgebra.mem_completion ℤ X).2 fun _ => Ideal.Quotient.factor_mk _ _

/-- Degenerate case: over the empty alphabet `R⟨⟨∅⟩⟩ = R`, every compatible family of
truncations is a constant. -/
theorem FreeAlgebra.completion_eq_bot_of_isEmpty (R : Type*) [CommRing R] (X : Type*)
    [IsEmpty X] : FreeAlgebra.completion R X = ⊥ := by
  have hc := FreeAlgebra.eq_algebraMap_algebraMapInv_of_isEmpty R X
  refine le_antisymm (fun f hf => ?_) bot_le
  rw [FreeAlgebra.mem_completion] at hf
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f 1)
  refine ⟨FreeAlgebra.algebraMapInv p, funext fun n => ?_⟩
  change Ideal.Quotient.mk _ (algebraMap R _ _) = f n
  have key : ∀ m : ℕ, Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ (m + 1))
      (algebraMap R _ (FreeAlgebra.algebraMapInv p)) = f (m + 1) := by
    intro m
    induction m with
    | zero => rw [← hp, ← hc]
    | succ m ih =>
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (f (m + 1 + 1))
      have h := hf (m + 1)
      rw [← hq, ← ih, Ideal.Quotient.factor_mk, hc q, Ideal.Quotient.eq, ← map_sub] at h
      have h' := Ideal.pow_le_self (I := FreeAlgebra.augmentationIdeal R X) m.succ_ne_zero h
      rw [RingHom.mem_ker, FreeAlgebra.algebraMap_leftInverse, sub_eq_zero] at h'
      rw [← hq, hc q, h']
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f 0)
    rw [← ha, Ideal.Quotient.eq, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m => exact key m

/-- `R⟨⟨X⟩⟩` holds infinite sums. For a generator `x`, the power series `1 - x` and the
geometric series `∑_{d ≥ 0} x^d` (truncated at level `n` to `∑_{d<n} x^d`) both lie in
`R⟨⟨X⟩⟩` and are mutually inverse there. In `R⟨X⟩` itself (`R` nontrivial) `1 - x` is not
invertible, so this separates power series from polynomials. -/
theorem FreeAlgebra.one_sub_ι_mul_geom_sum_completion (R : Type*) [CommRing R] (X : Type*)
    (x : X) :
    (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
        (1 - FreeAlgebra.ι R x)) ∈ FreeAlgebra.completion R X ∧
      (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
        (∑ d ∈ Finset.range n, FreeAlgebra.ι R x ^ d)) ∈ FreeAlgebra.completion R X ∧
      (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
          (1 - FreeAlgebra.ι R x)) *
        (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
          (∑ d ∈ Finset.range n, FreeAlgebra.ι R x ^ d)) = 1 ∧
      (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
          (∑ d ∈ Finset.range n, FreeAlgebra.ι R x ^ d)) *
        (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
          (1 - FreeAlgebra.ι R x)) = 1 := by
  have hx : FreeAlgebra.ι R x ∈ FreeAlgebra.augmentationIdeal R X := by
    rw [RingHom.mem_ker]; exact FreeAlgebra.lift_ι_apply _ _
  have hpow : ∀ n, Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
      (FreeAlgebra.ι R x ^ n) = 0 := fun n =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hx n)
  refine ⟨(FreeAlgebra.mem_completion R X).2 fun _ => Ideal.Quotient.factor_mk _ _,
    (FreeAlgebra.mem_completion R X).2 fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩
  · rw [Ideal.Quotient.factor_mk, Finset.sum_range_succ, map_add, hpow, add_zero]
  · rw [Pi.mul_apply, Pi.one_apply, ← map_mul, mul_neg_geom_sum, map_sub, hpow, sub_zero,
      map_one]
  · rw [Pi.mul_apply, Pi.one_apply, ← map_mul, geom_sum_mul_neg, map_sub, hpow, sub_zero,
      map_one]

/-- Over `ℤ` with one generator `x`, the augmentation ideal contains `x` and does not
contain `1`; so it is neither `⊥` nor `⊤`.
Catalogue: none; auxiliary to qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
theorem FreeAlgebra.CompletionSanity.augmentationIdeal_unit :
    FreeAlgebra.ι ℤ () ∈ FreeAlgebra.augmentationIdeal ℤ Unit ∧
      (1 : FreeAlgebra ℤ Unit) ∉ FreeAlgebra.augmentationIdeal ℤ Unit := by
  refine ⟨?_, ?_⟩
  · rw [RingHom.mem_ker]; exact FreeAlgebra.lift_ι_apply _ _
  · rw [RingHom.mem_ker, map_one]; exact one_ne_zero

/-- Over `ℤ` with one generator `x`, in the truncation `ℤ⟨x⟩ ⧸ J^2` the class of `x` is
nonzero and squares to zero. (The free algebra itself has no such element, and neither has a
trivial ring.)
Catalogue: none; auxiliary to qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
theorem FreeAlgebra.CompletionSanity.truncation_two_ι :
    (Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ Unit ^ 2) (FreeAlgebra.ι ℤ ()) :
        FreeAlgebra.Truncation ℤ Unit 2) ≠ 0 ∧
      (Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ Unit ^ 2) (FreeAlgebra.ι ℤ ()) :
        FreeAlgebra.Truncation ℤ Unit 2) ^ 2 = 0 := by
  have hx : FreeAlgebra.ι ℤ () ∈ FreeAlgebra.augmentationIdeal ℤ Unit := by
    rw [RingHom.mem_ker]; exact FreeAlgebra.lift_ι_apply _ _
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    intro h
    have hdvd : ∀ p : FreeAlgebra ℤ Unit, (2 : ℤ) ∣
        FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ)) p - FreeAlgebra.algebraMapInv p := by
      intro p
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, FreeAlgebra.algebraMap_leftInverse, Algebra.algebraMap_self,
          RingHom.id_apply, sub_self]
        exact dvd_zero 2
      | grade1 y =>
        have h0 : FreeAlgebra.algebraMapInv (FreeAlgebra.ι ℤ y) = (0 : ℤ) :=
          FreeAlgebra.lift_ι_apply _ _
        rw [FreeAlgebra.lift_ι_apply, h0, sub_zero]
      | mul a b ha hb =>
        rw [map_mul, map_mul]
        have e : FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ)) a *
              FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ)) b -
            FreeAlgebra.algebraMapInv a * FreeAlgebra.algebraMapInv b =
            FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ)) a *
                (FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ)) b - FreeAlgebra.algebraMapInv b) +
              FreeAlgebra.algebraMapInv b *
                (FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ)) a - FreeAlgebra.algebraMapInv a) := by
          ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
      | add a b ha hb =>
        rw [map_add, map_add, add_sub_add_comm]
        exact dvd_add ha hb
    have hle : FreeAlgebra.augmentationIdeal ℤ Unit ^ 2 ≤
        Ideal.comap (FreeAlgebra.lift ℤ (fun _ : Unit => (2 : ℤ))) (Ideal.span {(4 : ℤ)}) := by
      rw [Submodule.pow_succ, Submodule.pow_one, Ideal.mul_le]
      intro a ha b hb
      rw [RingHom.mem_ker] at ha hb
      have h2a := hdvd a
      have h2b := hdvd b
      rw [ha, sub_zero] at h2a
      rw [hb, sub_zero] at h2b
      obtain ⟨u, hu⟩ := h2a
      obtain ⟨v, hv⟩ := h2b
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul, hu, hv]
      exact ⟨u * v, by ring⟩
    have h4 := hle h
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, FreeAlgebra.lift_ι_apply] at h4
    norm_num at h4
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hx 2

end
