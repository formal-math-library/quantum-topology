import Canon.Models.QuantumSl2.SmallCasimir
import Canon.Bridge.Proofs.HenningsSmall.SmallWeights
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrixInverse
import Canon.Lemmas.Hopf.Drinfeld
import Mathlib.LinearAlgebra.Trace

/-!
# Quantum traces in the double braiding

Let `M = R₂₁ R` for the R-matrix of `u_q(sl₂)` and let `V` be a module with the weights and the
diagonal of a module of highest weight `n`. Contracting the first leg of `M` with the trace
weighted by `K⁻¹` gives a central element, and this element is the Chebyshev element `x_n`.
-/

noncomputable section

open UqSl2 TensorProduct

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q) in
/-- The coefficients of `E z F` from those of `z`. -/
def sandwichCoeff (p : ℕ → ZMod ℓ → k) (n : ℕ) (h : ZMod ℓ) : k :=
  (if 1 ≤ n then p (n - 1) (h - 4) else 0) +
    (quantumNumber q ((n : ZMod ℓ) + 1) * quantumNumber q (h - (n : ZMod ℓ)) +
        quantumNumber q (n : ZMod ℓ) * quantumNumber q (h - (n : ZMod ℓ) - 1)) * p n (h - 2) +
      quantumNumber q ((n : ZMod ℓ) + 1) ^ 2 * quantumNumber q (h - (n : ZMod ℓ)) ^ 2 *
        p (n + 1) h

variable [IsSmallRoot q ℓ]

/-- `E z F` for an element `z` of weight zero. -/
theorem E_mul_weightZeroElt_mul_F (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    (p : ℕ → ZMod ℓ → k) :
    (toSmall q ℓ (gen Gen.E)) * weightZeroElt q p * (toSmall q ℓ (gen Gen.F)) =
      weightZeroElt q (sandwichCoeff q p) := by
  refine weightCoeff_ext hζ fun n h c hn hc => ?_
  rw [weightCoeff_weightZeroElt hζ _ hn hc]
  simp only [weightZeroElt, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    E_mul_weightMon hζ hℓ, add_mul, weightMon_mul_F hζ hℓ, map_sum, map_smul, map_add,
    weightCoeff_weightMon hζ hn hc, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rcases eq_or_ne n c with hnc | hnc
  · subst hnc
    rw [if_pos rfl, sandwichCoeff]
    have h1 : ∑ a ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
        p a g * (if a + 1 = n ∧ g + 2 + 2 = h ∧ a + 1 = n then 1 else 0) =
          if 1 ≤ n then p (n - 1) (h - 4) else 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · rw [Finset.sum_eq_single (n - 1)
          (fun a _ ha => Finset.sum_eq_zero fun g _ => by
            rw [if_neg (fun e => ha (by omega)), mul_zero])
          (fun h' => absurd (Finset.mem_range.2 (by omega)) h'),
          Fintype.sum_eq_single (h - 4) (fun g hg => by
            rw [if_neg (fun e => hg (by rw [← e.2.1]; ring)), mul_zero]),
          if_pos ⟨by omega, by ring, by omega⟩, if_pos (show 1 ≤ n from hn0), mul_one]
    have h2 : ∑ a ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
        p a g * (quantumNumber q ((a + 1 : ℕ) : ZMod ℓ) *
          quantumNumber q (g + 2 - ((a + 1 : ℕ) : ZMod ℓ) + 1) *
          (if a = n ∧ g + 2 = h ∧ a + 1 - 1 = n then 1 else 0)) =
        quantumNumber q ((n : ZMod ℓ) + 1) * quantumNumber q (h - (n : ZMod ℓ)) * p n (h - 2) := by
      rw [Finset.sum_eq_single n (fun a _ ha => by simp [ha])
          (fun h' => absurd (Finset.mem_range.2 hn) h'),
        Fintype.sum_eq_single (h - 2) (fun g hg => by
            rw [if_neg (fun e => hg (eq_sub_of_add_eq e.2.1)), mul_zero, mul_zero]),
        if_pos ⟨rfl, sub_add_cancel _ _, Nat.add_sub_cancel _ _⟩]
      push_cast
      rw [show h - 2 + 2 - ((n : ZMod ℓ) + 1) + 1 = h - (n : ZMod ℓ) by ring]
      ring
    have h3 : ∑ a ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
        p a g * (quantumNumber q (a : ZMod ℓ) * quantumNumber q (g - (a : ZMod ℓ) + 1) *
          (if a - 1 + 1 = n ∧ g + 2 = h ∧ a = n then 1 else 0)) =
        quantumNumber q (n : ZMod ℓ) * quantumNumber q (h - (n : ZMod ℓ) - 1) * p n (h - 2) := by
      rw [Finset.sum_eq_single n (fun a _ ha => by simp [ha])
          (fun h' => absurd (Finset.mem_range.2 hn) h'),
        Fintype.sum_eq_single (h - 2) (fun g hg => by
            rw [if_neg (fun e => hg (eq_sub_of_add_eq e.2.1)), mul_zero, mul_zero])]
      rw [show h - 2 - (n : ZMod ℓ) + 1 = h - (n : ZMod ℓ) - 1 by ring]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · rw [if_pos ⟨by omega, sub_add_cancel _ _, rfl⟩]
        ring
    have h4 : ∑ a ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
        p a g * (quantumNumber q (a : ZMod ℓ) * quantumNumber q (g - (a : ZMod ℓ) + 1) *
          (quantumNumber q (a : ZMod ℓ) * quantumNumber q (g - (a : ZMod ℓ) + 1) *
            (if a - 1 = n ∧ g = h ∧ a - 1 = n then 1 else 0))) =
        quantumNumber q ((n : ZMod ℓ) + 1) ^ 2 * quantumNumber q (h - (n : ZMod ℓ)) ^ 2 *
          p (n + 1) h := by
      have hzero : ∀ a, a ≠ n + 1 → ∀ g : ZMod ℓ,
          p a g * (quantumNumber q (a : ZMod ℓ) * quantumNumber q (g - (a : ZMod ℓ) + 1) *
            (quantumNumber q (a : ZMod ℓ) * quantumNumber q (g - (a : ZMod ℓ) + 1) *
              (if a - 1 = n ∧ g = h ∧ a - 1 = n then 1 else 0))) = 0 := fun a ha g => by
        rcases Nat.eq_zero_or_pos a with rfl | ha0
        · simp
        · rw [if_neg (fun e => ha (by omega))]; simp
      rcases Nat.lt_or_ge (n + 1) ℓ with hlt | hge
      · rw [Finset.sum_eq_single (n + 1) (fun a _ ha => Finset.sum_eq_zero fun g _ => hzero a ha g)
          (fun h' => absurd (Finset.mem_range.2 hlt) h'),
          Fintype.sum_eq_single h (fun g hg => by simp [hg])]
        simp only [Nat.add_sub_cancel, and_self, if_true, mul_one, Nat.cast_add, Nat.cast_one]
        rw [show h - ((n : ZMod ℓ) + 1) + 1 = h - (n : ZMod ℓ) by ring]
        ring
      · rw [Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun g _ => hzero a (by
          rw [Finset.mem_range] at ha; omega) g]
        have e : ((n : ZMod ℓ) + 1) = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, show n + 1 = ℓ by omega, ZMod.natCast_self]
        simp [e]
    rw [h1, h2, h3, h4]
    ring
  · rw [if_neg hnc, Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero,
      Finset.sum_eq_zero]
    · simp
    all_goals
      intro a _
      refine Finset.sum_eq_zero fun g _ => ?_
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · first
          | (rw [if_neg (fun e => hnc (by omega))]; simp)
          | simp
      · rw [if_neg (fun e => hnc (by omega))]; simp

omit [IsSmallRoot q ℓ] in
/-- `E z F` has degree one more than `z`. -/
theorem InDegree.sandwich (hq : (q : k) ^ ℓ = 1) {m : ℕ} {p : ℕ → ZMod ℓ → k}
    (hd : InDegree q m p) : InDegree q (m + 1) (sandwichCoeff q p) := by
  intro n hn
  have hA : ∀ {j : ℕ} {f : ZMod ℓ → k} (c : ZMod ℓ), InWindow q j f →
      InWindow q (j + 1) fun h => quantumNumber q (h + c) * f h := fun {j f} c hf => by
    simpa only [add_comm c] using hf.mul_quantumNumber hq c
  have hz1 : m + 1 < n → ∀ h, (if 1 ≤ n then p (n - 1) (h - 4) else 0) = 0 := fun hlt h => by
    rw [if_pos (by omega), (hd (n - 1) (by omega)).2 (by omega), Pi.zero_apply]
  have hz2 : m < n → ∀ h, p n h = 0 := fun hlt h => by rw [(hd n hn).2 hlt, Pi.zero_apply]
  have hz3 : m < n + 1 → ∀ h,
      quantumNumber q ((n : ZMod ℓ) + 1) ^ 2 * p (n + 1) h = 0 := fun hlt h => by
    rcases Nat.lt_or_ge (n + 1) ℓ with hl | hl
    · rw [(hd (n + 1) hl).2 hlt, Pi.zero_apply, mul_zero]
    · have e : ((n : ZMod ℓ) + 1) = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, show n + 1 = ℓ by omega, ZMod.natCast_self]
      simp [e]
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · have e : sandwichCoeff q p n = (fun h => if 1 ≤ n then p (n - 1) (h - 4) else 0) +
        ((quantumNumber q ((n : ZMod ℓ) + 1) •
            fun h => quantumNumber q (h + -(n : ZMod ℓ)) * p n (h + -2)) +
          quantumNumber q (n : ZMod ℓ) •
            fun h => quantumNumber q (h + (-(n : ZMod ℓ) - 1)) * p n (h + -2)) +
        fun h => quantumNumber q (h + -(n : ZMod ℓ)) * (quantumNumber q (h + -(n : ZMod ℓ)) *
          (quantumNumber q ((n : ZMod ℓ) + 1) ^ 2 * p (n + 1) h)) := by
      funext h
      simp only [sandwichCoeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
      rw [show h + (-(n : ZMod ℓ) - 1) = h - (n : ZMod ℓ) - 1 by ring]
      ring
    rw [e]
    refine ((?_ : InWindow q (m + 1 - n) _).add ?_).add ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa [Pi.zero_def] using InWindow.zero (q := q) (ℓ := ℓ) (m + 1)
      · have e1 : (fun h => if 1 ≤ n then p (n - 1) (h - 4) else 0) =
            fun h => p (n - 1) (h + -4) := by
          funext h; rw [if_pos (show 1 ≤ n from hn0), ← sub_eq_add_neg]
        rw [e1, show m + 1 - n = m - (n - 1) by omega]
        exact ((hd (n - 1) (by omega)).1 (by omega)).shift hq _
    · rcases Nat.lt_or_ge m n with hlt | hge
      · simp only [hz2 hlt, mul_zero, ← Pi.zero_def, smul_zero, add_zero]
        exact InWindow.zero _
      · rw [show m + 1 - n = m - n + 1 by omega]
        exact ((hA _ (((hd n hn).1 hge).shift hq _)).smul _).add
          ((hA _ (((hd n hn).1 hge).shift hq _)).smul _)
    · rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · simp only [hz3 hlt, mul_zero]
        exact InWindow.zero _
      · rcases Nat.lt_or_ge (n + 1) ℓ with hl | hl
        · rw [show m + 1 - n = m - (n + 1) + 1 + 1 by omega]
          exact hA _ (hA _ (((hd (n + 1) hl).1 hge).smul _))
        · have e : ((n : ZMod ℓ) + 1) = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add, show n + 1 = ℓ by omega, ZMod.natCast_self]
          simp only [e, quantumNumber_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
          exact InWindow.zero _
  · funext h
    have e2 := hz3 (by omega) h
    simp only [sandwichCoeff, hz1 hlt, hz2 (by omega), mul_zero, add_zero, zero_add,
      Pi.zero_apply]
    rw [mul_right_comm, e2, zero_mul]

/-- `E ^ a g(K) F ^ a` has coefficients of degree `m + a` for `g` in the window `m`. -/
theorem exists_sandwich_pow (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) {m : ℕ}
    {g : ZMod ℓ → k} (hg : InWindow q m g) (a : ℕ) :
    ∃ p : ℕ → ZMod ℓ → k, InDegree q (m + a) p ∧
      (toSmall q ℓ (gen Gen.E)) ^ a * (∑ h : ZMod ℓ, g h • weightIdem q h) *
        (toSmall q ℓ (gen Gen.F)) ^ a = weightZeroElt q p := by
  induction a with
  | zero =>
    refine ⟨fun n => if n = 0 then g else 0, fun n _ => ⟨fun hn => ?_, fun hn => ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa using hg
      · simp only [if_neg (Nat.pos_iff_ne_zero.1 hn0)]; exact InWindow.zero _
    · simp [show n ≠ 0 by omega]
    · rw [weightZeroElt, Finset.sum_eq_single 0 (fun n _ hn => by simp [hn])
        (fun h' => absurd (Finset.mem_range.2 (NeZero.pos ℓ)) h')]
      simp [weightMon]
  | succ a ih =>
    obtain ⟨p, hd, he⟩ := ih
    refine ⟨sandwichCoeff q p, hd.sandwich hζ.pow_eq_one, ?_⟩
    rw [← E_mul_weightZeroElt_mul_F hζ hℓ, ← he, pow_succ' (toSmall q ℓ (gen Gen.E)),
      pow_succ (toSmall q ℓ (gen Gen.F))]
    simp only [mul_assoc]

/-! ### The contraction -/

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The trace on `V` weighted by `K⁻¹`. -/
def traceForm (ρ : SmallU q ℓ →ₐ[k] Module.End k V) : SmallU q ℓ →ₗ[k] k :=
  LinearMap.trace k V ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.Kinv))

/-- The trace weighted by `K⁻¹` on the first leg of the double braiding. -/
def traceElt (ρ : SmallU q ℓ →ₐ[k] Module.End k V) : SmallU q ℓ :=
  TensorProduct.lid k (SmallU q ℓ) ((traceForm ρ).rTensor _
    (TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ))

omit [NeZero ℓ] in
/-- A contraction of a tensor commuting with all coproducts by a trace weighted by `K⁻¹` is
central. -/
theorem commute_lid_rTensor_traceForm (ρ : SmallU q ℓ →ₐ[k] Module.End k V)
    (M : SmallU q ℓ ⊗[k] SmallU q ℓ)
    (hM : ∀ x, M * Coalgebra.comul (R := k) x = Coalgebra.comul (R := k) x * M)
    (x : SmallU q ℓ) :
    Commute (TensorProduct.lid k (SmallU q ℓ) ((traceForm ρ).rTensor _ M)) x := by
  set χ : SmallU q ℓ →ₗ[k] k := LinearMap.trace k V ∘ₗ ρ.toLinearMap with hχ
  have hcyc : ∀ a b, χ (a * b) = χ (b * a) := fun a b => by
    simp only [hχ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact LinearMap.trace_mul_comm k _ _
  set c : (SmallU q ℓ →ₗ[k] k) → (SmallU q ℓ ⊗[k] SmallU q ℓ →ₗ[k] SmallU q ℓ) := fun φ =>
    (TensorProduct.lid k (SmallU q ℓ)).toLinearMap ∘ₗ φ.rTensor (SmallU q ℓ) with hc
  have hr : ∀ (φ : SmallU q ℓ →ₗ[k] k) (T : SmallU q ℓ ⊗[k] SmallU q ℓ) (a b : SmallU q ℓ),
      c φ (T * (a ⊗ₜ b)) = c (φ ∘ₗ LinearMap.mulRight k a) T * b := by
    intro φ T a b
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul u w => simp [hc]
    | add u w hu hw => simp only [add_mul, map_add, hu, hw]
  have hl : ∀ (φ : SmallU q ℓ →ₗ[k] k) (T : SmallU q ℓ ⊗[k] SmallU q ℓ) (a b : SmallU q ℓ),
      c φ ((a ⊗ₜ b) * T) = b * c (φ ∘ₗ LinearMap.mulLeft k a) T := by
    intro φ T a b
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul u w => simp [hc]
    | add u w hu hw => simp only [mul_add, map_add, hu, hw]
  set P := LinearMap.mulLeft k (toSmall q ℓ (gen Gen.Kinv))
  have hz : TensorProduct.lid k (SmallU q ℓ) ((traceForm ρ).rTensor _ M) = c (χ ∘ₗ P) M := rfl
  rw [hz]
  have hKKi := SmallR.K_mul_Kinv' (q := q) (ℓ := ℓ)
  have hKiK := SmallR.Kinv_mul_K' (q := q) (ℓ := ℓ)
  have hK : Commute (c (χ ∘ₗ P) M) (toSmall q ℓ (gen Gen.K)) := by
    have e := congrArg (c (χ ∘ₗ P ∘ₗ P)) (hM (toSmall q ℓ (gen Gen.K)))
    rw [SmallR.comul_K, hr, hl] at e
    have e1 : (χ ∘ₗ P ∘ₗ P) ∘ₗ LinearMap.mulRight k (toSmall q ℓ (gen Gen.K)) = χ ∘ₗ P :=
      LinearMap.ext fun y => by
      simp only [P, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [← mul_assoc, ← mul_assoc, hcyc, ← mul_assoc, ← mul_assoc, hKKi, one_mul]
    have e2 : (χ ∘ₗ P ∘ₗ P) ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.K)) = χ ∘ₗ P :=
      LinearMap.ext fun y => by
      simp only [P, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc (toSmall q ℓ (gen Gen.Kinv)) (toSmall q ℓ (gen Gen.K)), hKiK, one_mul]
    rw [e1, e2] at e
    exact e
  have hcancel : ∀ a u w : SmallU q ℓ, a + u = a + w → u = w := fun a u w h =>
    calc u = (-1 : k) • a + (a + u) := by module
      _ = (-1 : k) • a + (a + w) := by rw [h]
      _ = w := by module
  refine SmallDrinfeld.commute_small_of_gen (fun g => ?_) x
  cases g with
  | E =>
    have e := congrArg (c (χ ∘ₗ P)) (hM (toSmall q ℓ (gen Gen.E)))
    rw [SmallR.comul_E, mul_add, add_mul, map_add, map_add, hr, hr, hl, hl] at e
    have e1 : (χ ∘ₗ P) ∘ₗ LinearMap.mulRight k 1 = χ ∘ₗ P := LinearMap.ext fun y => by simp
    have e1' : (χ ∘ₗ P) ∘ₗ LinearMap.mulLeft k 1 = χ ∘ₗ P := LinearMap.ext fun y => by simp
    have e2 : (χ ∘ₗ P) ∘ₗ LinearMap.mulRight k (toSmall q ℓ (gen Gen.E)) =
        UqSl2.qp q • ((χ ∘ₗ P) ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E))) :=
          LinearMap.ext fun y => by
      simp only [P, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.smul_apply, ← map_smul]
      rw [← mul_assoc, hcyc, ← mul_assoc,
        show (toSmall q ℓ (gen Gen.E)) * (toSmall q ℓ (gen Gen.Kinv)) =
          UqSl2.qp q • ((toSmall q ℓ (gen Gen.Kinv)) *
          (toSmall q ℓ (gen Gen.E))) by simpa using SmallR.E_pow_mul_Kinv' (q := q) (ℓ := ℓ) 1,
        smul_mul_assoc, mul_assoc]
    have e3 := congrArg (c (χ ∘ₗ P ∘ₗ P ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E)))) (hM
      (toSmall q ℓ (gen Gen.K)))
    rw [SmallR.comul_K, hr, hl] at e3
    have e4 : (χ ∘ₗ P ∘ₗ P ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E))) ∘ₗ LinearMap.mulRight
      k (toSmall q ℓ (gen Gen.K)) =
        (χ ∘ₗ P) ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E)) := LinearMap.ext fun y => by
      simp only [P, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hcyc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        hKKi, one_mul, mul_assoc]
    have e5 : (χ ∘ₗ P ∘ₗ P ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E))) ∘ₗ LinearMap.mulLeft k
      (toSmall q ℓ (gen Gen.K)) =
        UqSl2.qm q • ((χ ∘ₗ P) ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E))) :=
          LinearMap.ext fun y => by
      simp only [P, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
        ← map_smul]
      rw [← mul_assoc (toSmall q ℓ (gen Gen.E)) (toSmall q ℓ (gen Gen.K)),
        show (toSmall q ℓ (gen Gen.E)) * (toSmall q ℓ (gen Gen.K)) =
        UqSl2.qm q • ((toSmall q ℓ (gen Gen.K)) * (toSmall q ℓ (gen Gen.E))) by
        simpa using SmallR.E_mul_K_pow' (q := q) (ℓ := ℓ) 1, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, mul_assoc (toSmall q ℓ (gen Gen.K)),
          ← mul_assoc (toSmall q ℓ (gen Gen.Kinv)) (toSmall q ℓ (gen Gen.K)), hKiK, one_mul]
    rw [e4, e5] at e3
    set A := c ((χ ∘ₗ P) ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.E))) M
    have hsm : ∀ (r : k) (φ : SmallU q ℓ →ₗ[k] k), c (r • φ) M = r • c φ M := fun r φ => by
      simp [hc, LinearMap.rTensor_smul]
    rw [hsm] at e3
    rw [e1, e1', e2, hsm] at e
    have e6 : UqSl2.qp q • (A * (toSmall q ℓ (gen Gen.K))) = (toSmall q ℓ (gen Gen.K)) * A := by
      rw [e3, mul_smul_comm, smul_smul, SmallR.qp_mul_qm, one_smul]
    rw [smul_mul_assoc, e6] at e
    exact hcancel _ _ _ e
  | F =>
    have e := congrArg (c χ) (hM (toSmall q ℓ (gen Gen.F)))
    rw [SmallR.comul_F, mul_add, add_mul, map_add, map_add, hr, hr, hl, hl, mul_one, one_mul] at e
    have e1 : χ ∘ₗ LinearMap.mulRight k (toSmall q ℓ (gen Gen.F)) =
      χ ∘ₗ LinearMap.mulLeft k (toSmall q ℓ (gen Gen.F)) := LinearMap.ext fun y =>
      hcyc _ _
    have e2 : χ ∘ₗ LinearMap.mulRight k (toSmall q ℓ (gen Gen.Kinv)) = χ ∘ₗ P :=
      LinearMap.ext fun y => hcyc _ _
    rw [e1, e2] at e
    exact hcancel _ _ _ e
  | K => exact hK
  | Kinv => exact SmallDrinfeld.commute_K_of_Kinv hK

omit [NeZero ℓ] in
/-- The contraction of the double braiding is central. -/
theorem commute_traceElt (ρ : SmallU q ℓ →ₐ[k] Module.End k V) (x : SmallU q ℓ) :
    Commute (traceElt ρ) x :=
  commute_lid_rTensor_traceForm ρ _
    (fun y => (isUniversalRMatrix_rMatrix q ℓ).comm_mul_mul_comul y) x

omit [IsSmallRoot q ℓ] in
/-- The trace of a basis element vanishes off the diagonal. -/
theorem trace_weightMon_eq_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ)
    (ρ : SmallU q ℓ →ₐ[k] Module.End k V) {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) (hab : a ≠ b)
    (h : ZMod ℓ) : LinearMap.trace k V (ρ (weightMon q b h a)) = 0 := by
  have e : LinearMap.trace k V (ρ ((toSmall q ℓ (gen Gen.K)) * weightMon q b h a)) =
      LinearMap.trace k V (ρ (weightMon q b h a * (toSmall q ℓ (gen Gen.K)))) := by
    rw [map_mul ρ, map_mul ρ]
    exact LinearMap.trace_mul_comm k _ _
  rw [K_mul_weightMon hζ.pow_eq_one, weightMon_mul_K hζ.pow_eq_one, map_smul, map_smul, map_smul,
    map_smul] at e
  by_contra h0
  have e2 : rootExp q ((h - 2 * (b : ZMod ℓ)) - (h - 2 * (a : ZMod ℓ))) = 1 := by
    rw [rootExp_sub hζ.pow_eq_one, mul_right_cancel₀ h0 e, mul_inv_cancel₀ (rootExp_ne_zero _)]
  have e3 : (2 : ZMod ℓ) * ((a : ZMod ℓ) - (b : ZMod ℓ)) = 0 := by
    rw [← (rootExp_eq_one_iff hζ).1 e2]; ring
  exact hab (eq_of_natCast_eq hb (by omega)
    (sub_eq_zero.1 ((isUnit_two hodd).mul_right_eq_zero.1 e3)))

variable (q) in
/-- The exponential factor of a term of the contracted double braiding. -/
def traceWeight (a : ℕ) (h g : ZMod ℓ) : k :=
  rootExp q (g * (h - (a : ZMod ℓ))) * rootExp q ((a : ZMod ℓ) * h - 2 * (a : ZMod ℓ) ^ 2)

omit [IsSmallRoot q ℓ] in
/-- The contraction as a combination of `E ^ a g(K) F ^ a`. -/
theorem traceElt_eq (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ)
    (ρ : SmallU q ℓ →ₐ[k] Module.End k V) :
    traceElt ρ = ∑ a ∈ Finset.range ℓ, rCoeff q a ^ 2 •
      ((toSmall q ℓ (gen Gen.E)) ^ a * (∑ g : ZMod ℓ, (∑ h : ZMod ℓ,
        rootExp q (-(h - 2 * (a : ZMod ℓ))) * LinearMap.trace k V (ρ (weightMon q a h a)) *
          traceWeight q a h g) • weightIdem q g) * (toSmall q ℓ (gen Gen.F)) ^ a) := by
  have hq := hζ.pow_eq_one
  have h2 : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (isUnit_two hodd)
  have hM : TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ =
      ∑ b ∈ Finset.range ℓ, ∑ a ∈ Finset.range ℓ, ∑ h : ZMod ℓ, ∑ g : ZMod ℓ,
        (rCoeff q b * rCoeff q a * rootExp q (h * g - (b : ZMod ℓ) * g +
          (b : ZMod ℓ) * h - 2 * (b : ZMod ℓ) ^ 2)) •
          (weightMon q b h a ⊗ₜ[k] ((toSmall q ℓ (gen Gen.E)) ^ b * weightIdem q g *
            (toSmall q ℓ (gen Gen.F)) ^ a)) := by
    have hR : rMatrix q ℓ = ∑ a ∈ Finset.range ℓ, ∑ h : ZMod ℓ, ∑ g : ZMod ℓ,
        (rCoeff q a * rootExp q ((2 : ZMod ℓ)⁻¹ * h * g)) •
          ((weightIdem q h * (toSmall q ℓ (gen Gen.E)) ^ a) ⊗ₜ[k] (weightIdem q g *
            (toSmall q ℓ (gen Gen.F)) ^ a)) := by
      rw [rMatrix, cartanR_eq_weightPair hζ hodd, thetaR, weightPair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, smul_smul,
        Int.cast_one, one_mul]
    rw [hR]
    simp only [map_sum, map_smul, TensorProduct.comm_tmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
    have inner : ∀ (u v : ZMod ℓ) (a : ℕ) (h g : ZMod ℓ),
        (weightIdem q v * (toSmall q ℓ (gen Gen.F)) ^ b * (weightIdem q h *
          (toSmall q ℓ (gen Gen.E)) ^ a)) ⊗ₜ[k]
            (weightIdem q u * (toSmall q ℓ (gen Gen.E)) ^ b * (weightIdem q g *
              (toSmall q ℓ (gen Gen.F)) ^ a)) =
          if v = h - 2 * (b : ZMod ℓ) ∧ u = g + 2 * (b : ZMod ℓ) then
            weightMon q b h a ⊗ₜ[k] ((toSmall q ℓ (gen Gen.E)) ^ b * weightIdem q g *
              (toSmall q ℓ (gen Gen.F)) ^ a) else 0 := by
      intro u v a h g
      rw [show weightIdem q v * (toSmall q ℓ (gen Gen.F)) ^ b * (weightIdem q h *
        (toSmall q ℓ (gen Gen.E)) ^ a) =
          (weightIdem q v * weightIdem q (h - 2 * (b : ZMod ℓ))) * (toSmall q ℓ (gen Gen.F)) ^ b *
            (toSmall q ℓ (gen Gen.E)) ^ a by
        simp only [mul_assoc]; rw [← mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ b),
          F_pow_mul_weightIdem hq]; simp only [mul_assoc],
        show weightIdem q u * (toSmall q ℓ (gen Gen.E)) ^ b * (weightIdem q g *
          (toSmall q ℓ (gen Gen.F)) ^ a) =
          (weightIdem q u * weightIdem q (g + 2 * (b : ZMod ℓ))) * (toSmall q ℓ (gen Gen.E)) ^ b *
            (toSmall q ℓ (gen Gen.F)) ^ a by
        simp only [mul_assoc]; rw [← mul_assoc ((toSmall q ℓ (gen Gen.E)) ^ b),
          E_pow_mul_weightIdem hq]; simp only [mul_assoc],
        weightIdem_mul_weightIdem hζ, weightIdem_mul_weightIdem hζ]
      split_ifs <;> simp_all [weightMon, F_pow_mul_weightIdem hq, E_pow_mul_weightIdem hq]
    simp only [inner, smul_ite, smul_zero]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_eq_single (g + 2 * (b : ZMod ℓ)) (fun u hu => Finset.sum_eq_zero fun v _ => ?_),
      Fintype.sum_eq_single (h - 2 * (b : ZMod ℓ)) (fun v hv => ?_), if_pos ⟨rfl, rfl⟩]
    · rw [mul_mul_mul_comm, ← rootExp_add hq]
      congr 3
      linear_combination (h * g - (b : ZMod ℓ) * g + (b : ZMod ℓ) * h -
        2 * (b : ZMod ℓ) ^ 2) * h2
    · rw [if_neg fun e => hv e.1]
    · rw [if_neg fun e => hu e.2]
  rw [traceElt, hM]
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have hform : ∀ (b : ℕ) (h : ZMod ℓ), traceForm ρ (weightMon q a h b) =
      rootExp q (-(h - 2 * (a : ZMod ℓ))) * LinearMap.trace k V (ρ (weightMon q a h b)) := by
    intro b h
    have e : (toSmall q ℓ (gen Gen.Kinv)) * weightMon q a h b =
        rootExp q (-(h - 2 * (a : ZMod ℓ))) • weightMon q a h b := by
      conv_rhs => rw [← one_mul (weightMon q a h b), ← SmallR.Kinv_mul_K' (q := q) (ℓ := ℓ),
        mul_assoc, K_mul_weightMon hq, mul_smul_comm, smul_smul, ← rootExp_add hq,
        neg_add_cancel, rootExp_zero, one_smul]
    simp [traceForm, e]
  rw [Finset.sum_eq_single a (fun b hb hba => Finset.sum_eq_zero fun h _ =>
      Finset.sum_eq_zero fun g _ => by
        rw [hform, trace_weightMon_eq_zero hζ hodd ρ (Finset.mem_range.1 hb) ha hba]
        simp) (fun h' => absurd (Finset.mem_range.2 ha) h'),
    Finset.sum_comm, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hform, traceWeight, ← rootExp_add hq,
    show g * (h - (a : ZMod ℓ)) + ((a : ZMod ℓ) * h - 2 * (a : ZMod ℓ) ^ 2) =
      h * g - (a : ZMod ℓ) * g + (a : ZMod ℓ) * h - 2 * (a : ZMod ℓ) ^ 2 by ring]
  ring

/-- For a module with the diagonal of a highest weight module of weight `n`, the contraction of
the double braiding is the Chebyshev element `x_n`. -/
theorem traceElt_eq_chebyshevElt (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (ρ : SmallU q ℓ →ₐ[k] Module.End k V) {n : ℕ} (hn : n < ℓ)
    (hweight : ∀ f : ZMod ℓ → k, ∑ h, f h * LinearMap.trace k V (ρ (weightIdem q h)) =
      ∑ r ∈ Finset.range (n + 1), f ((n : ZMod ℓ) - 2 * (r : ZMod ℓ)))
    (hsupp : ∀ a < ℓ, ∀ h, LinearMap.trace k V (ρ (weightMon q a h a)) ≠ 0 →
      a ≤ n ∧ ∃ r ≤ n - a, h = (n : ZMod ℓ) - 2 * (r : ZMod ℓ)) :
    traceElt ρ = chebyshevElt q ℓ n := by
  have hq := hζ.pow_eq_one
  set G : ℕ → ZMod ℓ → k := fun a g => ∑ h : ZMod ℓ,
    rootExp q (-(h - 2 * (a : ZMod ℓ))) * LinearMap.trace k V (ρ (weightMon q a h a)) *
      traceWeight q a h g with hG
  have hwin : ∀ a < ℓ, ∃ p, InDegree q n p ∧
      (toSmall q ℓ (gen Gen.E)) ^ a * (∑ g : ZMod ℓ, G a g • weightIdem q g) *
        (toSmall q ℓ (gen Gen.F)) ^ a = weightZeroElt q p := by
    intro a ha
    by_cases hzero : ∀ h, LinearMap.trace k V (ρ (weightMon q a h a)) = 0
    · refine ⟨fun _ => 0, fun b _ => ⟨fun _ => InWindow.zero _, fun _ => rfl⟩, ?_⟩
      simp [hG, hzero, weightZeroElt]
    · push Not at hzero
      obtain ⟨h₁, hh₁⟩ := hzero
      have han := (hsupp a ha h₁ hh₁).1
      have hg : InWindow q (n - a) (G a) := by
        have e : G a = ∑ h : ZMod ℓ, (rootExp q (-(h - 2 * (a : ZMod ℓ))) *
            LinearMap.trace k V (ρ (weightMon q a h a)) *
            rootExp q ((a : ZMod ℓ) * h - 2 * (a : ZMod ℓ) ^ 2)) •
              fun g => rootExp q ((h - (a : ZMod ℓ)) * g) := by
          funext g
          simp only [hG, traceWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [mul_comm g]; ring
        rw [e]
        refine InWindow.sum _ fun h _ => ?_
        by_cases ht : LinearMap.trace k V (ρ (weightMon q a h a)) = 0
        · simpa [ht, zero_smul] using InWindow.zero (q := q) (ℓ := ℓ) (n - a)
        · obtain ⟨-, r, hr, rfl⟩ := hsupp a ha h ht
          refine InWindow.smul _ ?_
          have e2 : (n : ZMod ℓ) - 2 * (r : ZMod ℓ) - (a : ZMod ℓ) =
              ((n - a : ℕ) : ZMod ℓ) - 2 * (r : ZMod ℓ) := by
            rw [Nat.cast_sub han]; ring
          rw [e2]
          exact InWindow.rootExp_mul hζ hodd hr
      obtain ⟨p, hp, he⟩ := exists_sandwich_pow hζ hℓ hg a
      rw [Nat.sub_add_cancel han] at hp
      exact ⟨p, hp, he⟩
  choose! P hP hPe using hwin
  set p : ℕ → ZMod ℓ → k := ∑ a ∈ Finset.range ℓ, rCoeff q a ^ 2 • P a with hp
  have he : traceElt ρ = weightZeroElt q p := by
    rw [traceElt_eq hζ hodd ρ, Finset.sum_congr rfl fun a ha => by
      rw [hPe a (Finset.mem_range.1 ha)]]
    simp only [weightZeroElt, hp, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul,
      Finset.sum_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hd : InDegree q n p := fun b hb => by
    simp only [hp, Finset.sum_apply, Pi.smul_apply]
    exact ⟨fun hle => InWindow.sum _ fun a ha =>
        ((hP a (Finset.mem_range.1 ha) b hb).1 hle).smul _,
      fun hlt => Finset.sum_eq_zero fun a ha => by
        rw [(hP a (Finset.mem_range.1 ha) b hb).2 hlt, smul_zero]⟩
  have hhc : IsHarishChandra q p := IsHarishChandra.of_commute hζ hℓ (by
    rw [← he]; exact (commute_traceElt ρ _).symm)
  rw [he]
  refine eq_chebyshevElt hζ hodd hℓ hhc hn hd fun h => ?_
  have hw0 : (toSmall q ℓ (gen Gen.E)) * weightMon q 0 h (ℓ - 1) = 0 := by
    rw [E_mul_weightMon hζ hℓ, weightMon_eq_zero _ (Or.inr (by omega))]; simp
  have e0 := weightZeroElt_mul_highest hζ p 0 h (ℓ - 1) hw0
  rw [← he, Nat.cast_zero, mul_zero, sub_zero] at e0
  have elow : traceElt ρ * weightMon q (ℓ - 1) h (ℓ - 1) =
      G 0 (h + 2) • weightMon q (ℓ - 1) h (ℓ - 1) := by
    rw [traceElt_eq hζ hodd ρ, Finset.sum_mul, Finset.sum_eq_single 0]
    · simp only [SmallR.rCoeff_zero, one_pow, one_smul, pow_zero, one_mul, mul_one,
        Finset.sum_mul, smul_mul_assoc]
      rw [Fintype.sum_eq_single (h + 2) fun g hg => ?_]
      · congr 1
        · rw [weightMon, ← mul_assoc, ← mul_assoc]
          congr 1
          rw [show weightIdem q (h + 2) * (toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1) =
            (toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1) * weightIdem q h by
            rw [F_pow_mul_weightIdem hq]; congr 2
            rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring, mul_assoc,
            weightIdem_mul_weightIdem hζ, if_pos rfl]
      · rw [weightMon, ← mul_assoc, ← mul_assoc,
          show weightIdem q g * (toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1) =
            (toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1) * weightIdem q (g - 2) by
            rw [F_pow_mul_weightIdem hq]; congr 2
            rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring,
          mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1)), weightIdem_mul_weightIdem hζ,
          if_neg fun e => hg (by rw [← e]; ring)]
        simp
    · intro a _ ha
      rw [smul_mul_assoc, mul_assoc, show (toSmall q ℓ (gen Gen.F)) ^ a *
        weightMon q (ℓ - 1) h (ℓ - 1) = 0 by
        rw [weightMon, ← mul_assoc, ← mul_assoc, ← pow_add,
          pow_eq_zero_of_le (by omega : ℓ ≤ a + (ℓ - 1)) SmallR.F_pow_ell]
        simp]
      simp
    · intro h'; exact absurd (Finset.mem_range.2 (NeZero.pos ℓ)) h'
  rw [show weightMon q (ℓ - 1) h (ℓ - 1) = (toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1) *
    weightMon q 0 h (ℓ - 1) by
      simp [weightMon, mul_assoc], ← mul_assoc, (commute_traceElt ρ _).eq, mul_assoc, e0,
    mul_smul_comm, show (toSmall q ℓ (gen Gen.F)) ^ (ℓ - 1) * weightMon q 0 h (ℓ - 1) =
      weightMon q (ℓ - 1) h (ℓ - 1) by
      simp [weightMon, mul_assoc]] at elow
  have e3 := congrArg (weightCoeff hζ (ℓ - 1) h (ℓ - 1)) elow
  rw [map_smul, map_smul, weightCoeff_weightMon hζ (by omega) (by omega),
    if_pos ⟨rfl, rfl, rfl⟩, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e3
  rw [e3]
  calc G 0 (h + 2) = ∑ g : ZMod ℓ,
        rootExp q (g * (h + 1)) * LinearMap.trace k V (ρ (weightIdem q g)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [weightMon, traceWeight, pow_zero, one_mul, mul_one, Nat.cast_zero, sub_zero,
          mul_zero, zero_mul, zero_pow two_ne_zero, rootExp_zero]
        rw [mul_right_comm, ← rootExp_add hq]
        congr 2; ring
    _ = charValue q n h := hweight fun g => rootExp q (g * (h + 1))

end HenningsSmall
