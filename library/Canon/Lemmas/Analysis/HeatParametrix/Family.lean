/-
The jet of a smooth family of Laplace type operators and its leading symbols.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Expansion

/-!
# Jets of smooth families of operators

A smooth family, over a compact space of centres, of Laplace type operators that are Euclidean
at their centres has a jet with uniformly bounded remainders.  Conditions on the values and the
first derivatives of the coefficients at the centres give the filtration and the leading symbols
of the jet.
-/

open Finset AddMonoidAlgebra
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A family of functions that is smooth in the point, with all derivatives continuous in centre
and point, on a closed ball about the origin. -/
def IsSmoothFamily (R : ℝ) (f : X → (Fin d → ℝ) → A) : Prop :=
  (∀ x, ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) R, ContDiffAt ℝ ∞ (f x) z) ∧
    ∀ m : ℕ, ContinuousOn (fun q : X × (Fin d → ℝ) => iteratedFDeriv ℝ m (f q.1) q.2)
      (Set.univ ×ˢ Metric.closedBall 0 R)

/-- The value of a smooth family at a point of the ball, as a function of the centre. -/
def familyAt (R : ℝ) (f : X → (Fin d → ℝ) → A) (z : Fin d → ℝ) : C(X, A) :=
  open Classical in
  if h : Continuous fun x => f x z then (if ‖z‖ ≤ R then ⟨_, h⟩ else 0) else 0

omit [CompactSpace X] in
/-- The value of a smooth family in a point of the ball. -/
theorem IsSmoothFamily.familyAt_apply {R : ℝ} {f : X → (Fin d → ℝ) → A} (hf : IsSmoothFamily R f)
    (x : X) {z : Fin d → ℝ} (hz : z ∈ Metric.closedBall (0 : Fin d → ℝ) R) :
    familyAt R f z x = f x z := by
  have h1 : Continuous fun y : X => (y, z) := by fun_prop
  have h2 := (continuous_eval_const (0 : Fin 0 → Fin d → ℝ)).comp
    ((hf.2 0).comp_continuous h1 fun y => ⟨Set.mem_univ y, hz⟩)
  have h : Continuous fun y => f y z := by simpa [Function.comp_def] using h2
  rw [familyAt, dif_pos h, if_pos (by simpa using hz)]
  rfl

/-- The Taylor terms of a smooth family: homogeneous, uniform remainders, and their coefficients. -/
theorem IsSmoothFamily.exists_taylor [CompleteSpace A] {R : ℝ} {f : X → (Fin d → ℝ) → A}
    (hf : IsSmoothFamily R f) (hR : 0 < R) (n : ℕ) :
    ∃ p : ℕ → Poly C(X, A) d, (∀ m, IsHomog m (p m)) ∧
      (∀ m ≤ n, ∃ c : (Fin m → Fin d) → C(X, A), p m = multilinearPoly c ∧
        ∀ σ x, c σ x = (m.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ m (f x) 0 fun k => Pi.single (σ k) 1) ∧
      (∀ S : Submodule ℝ A, IsClosed (S : Set A) →
        (∀ x, ∀ᶠ z in 𝓝 0, f x z ∈ S) → ∀ m, p m ∈ CoeffsIn (pointwise S)) ∧
      ∃ C, ∀ z, ‖z‖ ≤ R →
        ‖familyAt R f z - ∑ m ∈ range (n + 1), evalAt z (p m)‖ ≤ C * ‖z‖ ^ (n + 1) :=
  exists_taylor_family hR n
    (fun x z hz => (hf.1 x z hz).of_le (mod_cast le_top)) (fun m _ => hf.2 m)
    fun x _ hz => hf.familyAt_apply x hz

omit [NormedAlgebra ℝ A] in
/-- A polynomial of degree zero is its value. -/
theorem multilinearPoly_zero (c : (Fin 0 → Fin d) → A) :
    multilinearPoly c = single 0 (c Fin.elim0) := by
  rw [multilinearPoly, Fintype.sum_unique, show default = (Fin.elim0 : Fin 0 → Fin d) from
    Subsingleton.elim _ _]
  simp [exponent]

omit [NormedAlgebra ℝ A] in
/-- A polynomial of degree one is a sum over the variables. -/
theorem multilinearPoly_one (c : (Fin 1 → Fin d) → A) :
    multilinearPoly c = ∑ j, single (Pi.single j 1) (c fun _ => j) :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm
    (fun j => single (Pi.single j 1) (c fun _ => j)) (fun σ => single (exponent σ) (c σ))
    fun j => by
      rw [show (Equiv.funUnique (Fin 1) (Fin d)).symm j = fun _ => j from rfl, exponent,
        Fin.sum_univ_one]).symm

omit [NormedAlgebra ℝ A] in
/-- A polynomial of degree two is a sum over pairs of variables. -/
theorem multilinearPoly_two (c : (Fin 2 → Fin d) → A) :
    multilinearPoly c = ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) (c ![i, j]) := by
  have key : ∀ g : Fin d → Fin d → Poly A d, ∑ i, ∑ j, g i j
      = ∑ p : Fin d × Fin d, g p.1 p.2 := fun g => by rw [Fintype.sum_prod_type]
  rw [multilinearPoly, key]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin d)).symm _ _ fun p => ?_).symm
  rw [exponent, Fin.sum_univ_two, finTwoArrowEquiv_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The conditions on the coefficients at the centres that give the leading symbols. -/
structure FamilySymbols (a : X → (Fin d → ℝ) → Fin d → Fin d → A)
    (b : X → (Fin d → ℝ) → Fin d → A) (c : X → (Fin d → ℝ) → A) (F : ℕ → Submodule ℝ A)
    (E : C(X, A)) (B Q : Fin d → Fin d → C(X, A)) : Prop where
  /-- The filtration increases. -/
  mono : Monotone F
  /-- The filtration is multiplicative. -/
  mul_mem : ∀ {i j : ℕ} {x y : A}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  /-- The unit has degree zero. -/
  one_mem : (1 : A) ∈ F 0
  /-- The steps are closed. -/
  closed : ∀ k, IsClosed (F k : Set A)
  /-- The second order coefficients are scalar. -/
  a_mem : ∀ x i j, ∀ᶠ z in 𝓝 0, a x z i j ∈ F 0
  /-- The first order coefficients at the centre are scalar. -/
  b_zero_mem : ∀ x i, b x 0 i ∈ F 0
  /-- The first order coefficients have degree at most two. -/
  b_mem : ∀ x i, ∀ᶠ z in 𝓝 0, b x z i ∈ F 2
  /-- The zeroth order coefficient has degree at most four. -/
  c_mem : ∀ x, ∀ᶠ z in 𝓝 0, c x z ∈ F 4
  /-- The zeroth order coefficient at the centre has degree at most two. -/
  c_zero_mem : ∀ x, c x 0 ∈ F 2
  /-- Its first derivatives at the centre have degree at most two. -/
  c_one_mem : ∀ x j, fderiv ℝ (c x) 0 (Pi.single j 1) ∈ F 2
  /-- The symbol `E` has degree two. -/
  E_mem : ∀ x, E x ∈ F 2
  /-- The entries of `B` have degree two. -/
  B_mem : ∀ i j x, B i j x ∈ F 2
  /-- The matrix `B` is antisymmetric. -/
  B_antisymm : ∀ i j, B j i = -B i j
  /-- The value of the zeroth order coefficient below degree two. -/
  c_zero : ∀ x, c x 0 - E x ∈ F 1
  /-- The first derivative of the first order coefficients below degree two. -/
  b_one : ∀ x i j, fderiv ℝ (fun z => b x z i) 0 (Pi.single j 1) - B i j x ∈ F 1
  /-- Half the second derivative of the zeroth order coefficient below degree four. -/
  c_two : ∀ x i j, (2⁻¹ : ℝ) • iteratedFDeriv ℝ 2 (c x) 0 ![Pi.single i 1, Pi.single j 1]
    - Q i j x ∈ F 3

/-- The jet of a smooth family of operators, Euclidean at the centres, with uniform remainders
and with the leading symbols given by the values and derivatives at the centres. -/
theorem exists_hasExpansion_hasSymbols [CompleteSpace A] {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 4 ≤ N)
    {a : X → (Fin d → ℝ) → Fin d → Fin d → A} {b : X → (Fin d → ℝ) → Fin d → A}
    {c : X → (Fin d → ℝ) → A} (ha : ∀ i j, IsSmoothFamily R fun x z => a x z i j)
    (hb : ∀ i, IsSmoothFamily R fun x z => b x z i) (hc : IsSmoothFamily R c)
    (hδ : ∀ x i j, a x 0 i j = if i = j then 1 else 0) {F : ℕ → Submodule ℝ A} {E : C(X, A)}
    {B Q : Fin d → Fin d → C(X, A)} (h : FamilySymbols a b c F E B Q) :
    ∃ J : Jet C(X, A) d,
      HasExpansion J N R (fun z i j => familyAt R (fun x z => a x z i j) z)
        (fun z i => familyAt R (fun x z => b x z i) z) (familyAt R c) ∧
      J.HasSymbols (fun k => pointwise (F k)) E B Q := by
  choose pa hpaH hpaC hpaS hpaR using fun i j => (ha i j).exists_taylor hR N
  choose pb hpbH hpbC hpbS hpbR using fun i => (hb i).exists_taylor hR (N - 1)
  obtain ⟨pc, hpcH, hpcC, hpcS, hpcR⟩ := hc.exists_taylor hR (N - 2)
  choose Ca hCa using hpaR
  choose Cb hCb using hpbR
  obtain ⟨Cc, hCc⟩ := hpcR
  have hmem : ∀ {k : ℕ} {g : C(X, A)}, (∀ x, g x ∈ F k) → g ∈ pointwise (X := X) (F k) :=
    fun h => h
  refine ⟨⟨pa, pb, pc⟩, ⟨⟨fun i j => ?_, hpaH, hpbH, hpcH⟩, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨k, hk, hkv⟩ := hpaC i j 0 (Nat.zero_le _)
    show pa i j 0 = _
    rw [hk, multilinearPoly_zero]
    have : k Fin.elim0 = if i = j then (1 : C(X, A)) else 0 := by
      ext x
      rw [hkv]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, hδ]
      split <;> rfl
    rw [this]
    split <;> simp [AddMonoidAlgebra.one_def]
  · refine ⟨∑ i, ∑ j, |Ca i j|, fun z hz i j => (hCa i j z hz).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
    exact (single_le_sum (fun j _ => abs_nonneg (Ca i j)) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |Ca i j|) (fun i _ => sum_nonneg fun j _ => abs_nonneg _)
        (mem_univ i))
  · refine ⟨∑ i, |Cb i|, fun z hz i => ?_⟩
    have hb' := hCb i z hz
    rw [show N - 1 + 1 = N by omega] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (Cb i)) (mem_univ i))) (by positivity))
  · refine ⟨Cc, fun z hz => ?_⟩
    have hc' := hCc z hz
    rw [show N - 2 + 1 = N - 1 by omega] at hc'
    exact hc'
  refine
    { mono := fun k l hkl g hg x => h.mono hkl (hg x)
      mul_mem := fun hx hy z => h.mul_mem (hx z) (hy z)
      one_mem := fun _ => h.one_mem
      a_mem := fun i j m => hpaS i j _ (h.closed 0) (fun x => h.a_mem x i j) m
      b_zero_mem := fun i => ?_
      b_mem := fun i m => hpbS i _ (h.closed 2) (fun x => h.b_mem x i) m
      c_low_mem := fun m hm => ?_
      c_mem := fun m => hpcS _ (h.closed 4) h.c_mem m
      E_mem := hmem h.E_mem
      B_mem := fun i j => hmem (h.B_mem i j)
      B_antisymm := h.B_antisymm
      c_zero := ?_
      b_one := fun i => ?_
      c_two := ?_ }
  · obtain ⟨k, hk, hkv⟩ := hpbC i 0 (Nat.zero_le _)
    show pb i 0 ∈ _
    rw [hk, multilinearPoly_zero]
    exact single_mem_coeffsIn fun x => by rw [hkv]; simpa using h.b_zero_mem x i
  · show pc m ∈ _
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain ⟨k, hk, hkv⟩ := hpcC 0 (Nat.zero_le _)
      rw [hk, multilinearPoly_zero]
      exact single_mem_coeffsIn fun x => by rw [hkv]; simpa using h.c_zero_mem x
    · obtain ⟨k, hk, hkv⟩ := hpcC 1 (by omega)
      rw [hk, multilinearPoly_one]
      exact sum_mem fun j _ => single_mem_coeffsIn fun x => by
        rw [hkv]; simpa using h.c_one_mem x j
  · obtain ⟨k, hk, hkv⟩ := hpcC 0 (Nat.zero_le _)
    show pc 0 - _ ∈ _
    rw [hk, multilinearPoly_zero, ← single_sub]
    exact single_mem_coeffsIn fun x => by
      rw [ContinuousMap.sub_apply, hkv]; simpa using h.c_zero x
  · obtain ⟨k, hk, hkv⟩ := hpbC i 1 (by omega)
    show pb i 1 - _ ∈ _
    rw [hk, multilinearPoly_one, ← sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [← single_sub]
    exact single_mem_coeffsIn fun x => by
      rw [ContinuousMap.sub_apply, hkv]; simpa using h.b_one x i j
  · obtain ⟨k, hk, hkv⟩ := hpcC 2 (by omega)
    show pc 2 - _ ∈ _
    rw [hk, multilinearPoly_two, ← sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [← single_sub]
    refine single_mem_coeffsIn fun x => ?_
    rw [ContinuousMap.sub_apply, hkv]
    simpa [show (fun k : Fin 2 => (Pi.single (![i, j] k) 1 : Fin d → ℝ))
      = ![Pi.single i 1, Pi.single j 1] from funext fun k => by fin_cases k <;> rfl]
      using h.c_two x i j

end HeatParametrix
