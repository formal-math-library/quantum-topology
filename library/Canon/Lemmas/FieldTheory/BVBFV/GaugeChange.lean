/-
Changes of the kernels and representatives of a solution of the master equation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Exactness

/-!
# Changes of gauge

Let `G` solve the master equation `Q G = 0`, `Q = c₁ Δ + c₂ D`.  If `Q (N X) = U X` on a class of
solutions which is preserved by `U`, then `exp U · G - G` is `Q` of `N Φ` for an explicit series
`Φ`.  For a closed `N = A` of the boundary fields `U = c₂ DA` changes a kernel by an exact one;
for `N = b (x, ·) A` and `∂ₓ G = K G` the term `U = ± c₁ A K ± c₂ b (x, ·) DA` changes the
representative paired with `x` by an exact form, with the change of the kernel that goes with it.

## Main results

* `BVBFV.exists_master_eq_exp_mul_sub`: the series.
* `BVBFV.master_step_boundary`: exact changes of kernels.
* `BVBFV.master_step_residual`: exact changes of representatives.
-/

universe u w

noncomputable section

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]
  {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
  {c₁ c₂ : R}

omit [Algebra ℝ R] in
/-- A derivation only sees lists of the same length. -/
theorem derivation_congr {W : GradedSpace.{u}} {s : ℤ} (M : GradedMap W W s)
    {f f' : List W.Point → R} (l : List W.Point)
    (h : ∀ m, m.length ≤ l.length → f m = f' m) : derivation M f l = derivation M f' l := by
  induction l generalizing f f' with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, derivation_cons,
      ih (f := insertion x f) (f' := insertion x f') fun m hm => h (x :: m) (Nat.succ_le_succ hm)]
    exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun y _ => h _ le_rfl))

/-- The operator `Q` only sees lists at most two entries longer. -/
theorem master_congr {f f' : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (l : List ((GradedSpace.ofDegrees V).prod B).Point)
    (h : ∀ m, m.length ≤ l.length + 2 → f m = f' m) :
    (c₁ • laplacian b f + c₂ • derivation L f) l =
      (c₁ • laplacian b f' + c₂ • derivation L f') l := by
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [derivation_congr L l fun m hm => h m (by omega)]
  congr 2
  exact congrArg _ (finsum_congr fun g => finsum_congr fun i => h _ le_rfl)

/-- The operator `Q` as a linear map. -/
def masterHom (hb : IsOddSymplectic b)
    (L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1))
    (c₁ c₂ : R) :
    (List ((GradedSpace.ofDegrees V).prod B).Point → R) →ₗ[R]
      (List ((GradedSpace.ofDegrees V).prod B).Point → R) where
  toFun f := c₁ • laplacian b f + c₂ • derivation L f
  map_add' f f' := by
    rw [laplacian_add hb, derivation_add, smul_add, smul_add, add_add_add_comm]
  map_smul' c f := by
    rw [laplacian_smul hb, derivation_smul, RingHom.id_apply, smul_add, smul_comm c₁,
      smul_comm c₂]

omit [Algebra ℝ R] in
/-- A list of finite sums, summed in the other order. -/
theorem sum_map_finset_sum {α ι : Type*} (l : List α) (s : Finset ι) (F : ι → α → R) :
    (l.map fun a => ∑ i ∈ s, F i a).sum = ∑ i ∈ s, (l.map (F i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

omit [Algebra ℝ R] in
/-- A product with a power of a functional without constant term vanishes on shorter lists. -/
theorem mul_pow_apply_of_lt {W : GradedSpace.{u}} {U : List W.Point → R} (hU : U [] = 0)
    (G : List W.Point → R) (m : ℕ) (l : List W.Point) (h : l.length < m) :
    mul (pow U m) G l = 0 := by
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have hlen := (length_and_degree_of_mem_splits hs).1
  simp [pow_apply_of_lt hU m s.1 (by omega)]

/-- The series `∑ Uᵐ G / (m + 1)!`. -/
def expSeries (U G : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    List ((GradedSpace.ofDegrees V).prod B).Point → R := fun l =>
  ∑ m ∈ Finset.range (l.length + 1), ((m + 1).factorial : ℝ)⁻¹ • mul (pow U m) G l

/-- The exponential times a functional, as a finite sum on each list. -/
theorem exp_mul_apply {U : List ((GradedSpace.ofDegrees V).prod B).Point → R} (hU : U [] = 0)
    (G : List ((GradedSpace.ofDegrees V).prod B).Point → R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) {M : ℕ} (hM : l.length < M) :
    mul (exp U) G l = ∑ m ∈ Finset.range M, ((m.factorial : ℝ)⁻¹) • mul (pow U m) G l := by
  have hU0 : (fun k => if k.length = 0 then 0 else U k) = U := by
    funext k
    rcases k with _ | ⟨y, k⟩
    · simp [hU]
    · simp
  simp only [mul, Algebra.smul_def, ← List.sum_map_mul_left]
  rw [← sum_map_finset_sum]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  have hlen := (length_and_degree_of_mem_splits hs).1
  simp only [exp]
  rw [hU0, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_subset (Finset.range_mono (show s.1.length + 1 ≤ M by omega)) fun m _ hm => by
      rw [pow_apply_of_lt hU m s.1 (by simp only [Finset.mem_range] at hm; omega)]
      simp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def]
  ring

/-- **The series of a gauge change.**  If `Q (N X) = U X` on a class `P` of functionals that
contains `G` and is preserved by `U`, then `exp U · G - G` is `Q` of `N Φ`. -/
theorem exists_master_eq_exp_mul_sub (hb : IsOddSymplectic b)
    {P : (List ((GradedSpace.ofDegrees V).prod B).Point → R) → Prop}
    {N U G : List ((GradedSpace.ofDegrees V).prod B).Point → R} (hU : U [] = 0) (hG : P G)
    (hstep : ∀ X, P X → c₁ • laplacian b (mul N X) + c₂ • derivation L (mul N X) = mul U X ∧
      P (mul U X)) :
    c₁ • laplacian b (mul N (expSeries U G)) + c₂ • derivation L (mul N (expSeries U G)) =
      mul (exp U) G - G := by
  have hP : ∀ m, P (mul (pow U m) G) := fun m => by
    induction m with
    | zero => rwa [show pow U 0 = one from rfl, one_mul']
    | succ m ih =>
      rw [show pow U (m + 1) = mul U (pow U m) from rfl, mul_assoc']
      exact (hstep _ ih).2
  funext l
  set M := l.length + 3
  set ΦM : List ((GradedSpace.ofDegrees V).prod B).Point → R :=
    ∑ m ∈ Finset.range M, algebraMap ℝ R ((m + 1).factorial : ℝ)⁻¹ • mul (pow U m) G
  have hΦ : ∀ k, k.length ≤ l.length + 2 → expSeries U G k = ΦM k := fun k hk => by
    rw [expSeries, show ΦM k = _ from Finset.sum_apply k _ _]
    simp only [Pi.smul_apply, algebraMap_smul]
    exact Finset.sum_subset (Finset.range_mono (show k.length + 1 ≤ M by omega)) fun m _ hm => by
      rw [mul_pow_apply_of_lt hU G m k (by simp only [Finset.mem_range] at hm; omega), smul_zero]
  rw [master_congr (f' := mul N ΦM) l fun m hm =>
    mul_congr_right N m fun k hk => hΦ k (hk.trans hm)]
  show masterHom hb L c₁ c₂ (mulLeftHom N ΦM) l = _
  simp only [ΦM, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
  rw [exp_mul_apply hU G l (show l.length < M + 1 by omega), Finset.sum_range_succ' _ M,
    show pow U 0 = one from rfl, one_mul', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  show _ • (masterHom hb L c₁ c₂ (mulLeftHom N (mul (pow U m) G))) l = _
  rw [show masterHom hb L c₁ c₂ (mulLeftHom N (mul (pow U m) G)) = mul U (mul (pow U m) G) from
    (hstep _ (hP m)).1, ← mul_assoc', show mul U (pow U m) = pow U (m + 1) from rfl,
    algebraMap_smul]

/-- **Exact changes of a kernel**: for `A` of the boundary fields with closed derivative. -/
theorem master_step_boundary (hb : IsOddSymplectic b)
    {A : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hA : ∀ a, twist a A = koszulSign R a 1 • A)
    (h0 : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) A = 0)
    (hdd : derivation L (derivation L A) = 0)
    (hdA : ∀ a, twist a (derivation L A) = koszulSign R a 0 • derivation L A)
    (h0d : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) (derivation L A) = 0)
    {X : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hX : c₁ • laplacian b X + c₂ • derivation L X = 0) :
    c₁ • laplacian b (mul A X) + c₂ • derivation L (mul A X) =
        mul (c₂ • derivation L A) X ∧
      c₁ • laplacian b (mul (c₂ • derivation L A) X) +
        c₂ • derivation L (mul (c₂ • derivation L A) X) = 0 := by
  refine ⟨?_, ?_⟩
  · have h : mul A (c₁ • laplacian b X) + mul A (c₂ • derivation L X) = 0 := by
      rw [← mul_add', hX, mul_zero']
    rw [laplacian_mul_of_insertion_eq_zero hb hA h0, derivation_mul, hA, smul_mul',
      koszulSign_neg_one, smul_mul', smul_add, smul_comm c₁, smul_comm c₂ (koszulSign R 1 1),
      add_left_comm, ← smul_add, ← mul_smul' c₁ A, ← mul_smul' c₂ A, h, smul_zero, add_zero]
  · rw [smul_mul', laplacian_smul hb, derivation_smul, smul_comm c₁, smul_comm c₂ c₂, ← smul_add,
      master_mul_of_closed hb hdA h0d hdd, hX, mul_zero', smul_zero, smul_zero]

/-- **Exact changes of a representative**: for a linear function `b (x, ·)` of a residual field
and `A` of the boundary fields, on solutions with derivative `K` times themselves along `x`. -/
theorem master_step_residual (hb : IsOddSymplectic b)
    (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i) {g : ℤ} (x : V g)
    {A K : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hA : ∀ a, twist a A = koszulSign R a g • A)
    (h0A : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) A = 0)
    (hA' : ∀ a, twist a (derivation L A) = koszulSign R a (g - 1) • derivation L A)
    (h0A' : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) (derivation L A) = 0)
    (hdd : derivation L (derivation L A) = 0)
    (hK : ∀ a, twist a K = koszulSign R a g • K)
    (h0K : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) K = 0) (hdK : derivation L K = 0)
    {X : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hX : c₁ • laplacian b X + c₂ • derivation L X = 0)
    (hlin : ∀ g, IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) X)
    (hxX : insertion (leftPoint B x) X = mul K X) :
    let Z := pairingFunctional (R := R) b B x
    let U := (c₁ * koszulSign R g g) • mul A K +
      (c₂ * koszulSign R 1 (-1 - g)) • mul Z (derivation L A)
    c₁ • laplacian b (mul (mul Z A) X) + c₂ • derivation L (mul (mul Z A) X) = mul U X ∧
      c₁ • laplacian b (mul U X) + c₂ • derivation L (mul U X) = 0 ∧
      (∀ g, IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) (mul U X)) ∧
      insertion (leftPoint B x) (mul U X) = mul K (mul U X) := by
  intro Z U
  set Q := masterHom hb L c₁ c₂
  -- the two elementary commutators
  have hLA : ∀ (Y : List ((GradedSpace.ofDegrees V).prod B).Point → R),
      (∀ h, IsLinearMap ℝ fun v : V h => insertion (leftPoint B v) Y) →
      Q (mul Z Y) = c₁ • insertion (leftPoint B x) Y + koszulSign R 1 (-1 - g) • mul Z (Q Y) := by
    intro Y hY
    show c₁ • laplacian b (mul Z Y) + c₂ • derivation L (mul Z Y) = _ + _ • mul Z (_ + _)
    rw [laplacian_pairingFunctional_mul hb x hY, derivation_mul,
      derivation_pairingFunctional hL, zero_mul', zero_add, twist_pairingFunctional hb,
      koszulSign_neg_one, smul_mul', smul_add, mul_add', mul_smul', mul_smul', smul_add,
      smul_comm c₁ (koszulSign R 1 (-1 - g)), smul_comm c₂ (koszulSign R 1 (-1 - g)), ← add_assoc]
  have hQX : Q X = 0 := hX
  have hQA : Q (mul A X) = c₂ • mul (derivation L A) X := by
    have h1 : mul A (c₁ • laplacian b X) + mul A (c₂ • derivation L X) = 0 := by
      rw [← mul_add', hX, mul_zero']
    show c₁ • laplacian b (mul A X) + c₂ • derivation L (mul A X) = _
    rw [laplacian_mul_of_insertion_eq_zero hb hA h0A, derivation_mul, hA, koszulSign_neg_one,
      smul_mul', smul_add, smul_comm c₁, smul_comm c₂ (koszulSign R 1 g), add_left_comm,
      ← smul_add, ← mul_smul' c₁ A, ← mul_smul' c₂ A, h1, smul_zero, add_zero]
  have hQA' : Q (mul (derivation L A) X) = 0 := by
    show c₁ • laplacian b (mul _ X) + c₂ • derivation L (mul _ X) = 0
    rw [master_mul_of_closed hb hA' h0A' hdd, hX, mul_zero', smul_zero]
  have hQK : Q (mul K X) = 0 := by
    show c₁ • laplacian b (mul _ X) + c₂ • derivation L (mul _ X) = 0
    rw [master_mul_of_closed hb hK h0K hdK, hX, mul_zero', smul_zero]
  have hQAK : Q (mul A (mul K X)) = c₂ • mul (derivation L A) (mul K X) := by
    have h1 : mul A (c₁ • laplacian b (mul K X)) + mul A (c₂ • derivation L (mul K X)) = 0 := by
      rw [← mul_add', show c₁ • laplacian b (mul K X) + c₂ • derivation L (mul K X) = 0 from hQK,
        mul_zero']
    show c₁ • laplacian b (mul A _) + c₂ • derivation L (mul A _) = _
    rw [laplacian_mul_of_insertion_eq_zero hb hA h0A, derivation_mul, hA, koszulSign_neg_one,
      smul_mul', smul_add, smul_comm c₁, smul_comm c₂ (koszulSign R 1 g), add_left_comm,
      ← smul_add, ← mul_smul' c₁ A, ← mul_smul' c₂ A, h1, smul_zero, add_zero]
  -- linearity of the inserted residual vector, and the derivative along `x`
  have hclin : ∀ {C Y : List ((GradedSpace.ofDegrees V).prod B).Point → R},
      (∀ (h : ℤ) (v : V h), insertion (leftPoint B v) C = 0) →
      (∀ h, IsLinearMap ℝ fun v : V h => insertion (leftPoint B v) Y) →
      ∀ h, IsLinearMap ℝ fun v : V h => insertion (leftPoint B v) (mul C Y) := by
    intro C Y hC hY h
    have e : ∀ v : V h, insertion (leftPoint B v) (mul C Y) =
        mulLeftHom (twist h C) (insertion (leftPoint B v) Y) := fun v => by
      funext l
      show mul C Y (leftPoint B v :: l) = _
      rw [mul_cons, hC, zero_mul', Pi.zero_apply, zero_add]
      rfl
    exact ⟨fun v w => by simp only [e, (hY h).map_add, map_add],
      fun r v => by simp only [e, (hY h).map_smul, LinearMap.map_smul_of_tower]⟩
  have hcins : ∀ {C Y : List ((GradedSpace.ofDegrees V).prod B).Point → R} {c : ℤ},
      (∀ a, twist a C = koszulSign R a c • C) →
      (∀ (h : ℤ) (v : V h), insertion (leftPoint B v) C = 0) →
      insertion (leftPoint B x) (mul C Y) =
        koszulSign R g c • mul C (insertion (leftPoint B x) Y) := by
    intro C Y c hc hC
    funext l
    show mul C Y (leftPoint B x :: l) = _
    rw [mul_cons, hC, zero_mul', Pi.zero_apply, zero_add,
      show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B x).1 = g from rfl, hc, smul_mul']
  have hlinAX := hclin h0A hlin
  have hlinA'X := hclin h0A' hlin
  have hsq : koszulSign R g g = koszulSign R 1 g := by
    have h : (g * g).negOnePow = (1 * g).negOnePow := by
      rw [Int.negOnePow_eq_iff, show g * g - 1 * g = g * (g - 1) by ring]
      exact Int.even_mul_pred_self g
    rw [koszulSign, koszulSign, h]
  have hone : koszulSign R g (g - 1) = 1 := koszulSign_of_even_mul (Int.even_mul_pred_self g)
  have hopp : koszulSign R 1 (-1 - g) = -koszulSign R 1 g := by
    have h : (1 * (-1 - g)).negOnePow = -(1 * g).negOnePow := by
      rw [one_mul, one_mul, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
      exact ⟨-1 - g, by ring⟩
    rw [koszulSign, koszulSign, h]
    simp
  -- the first commutator
  have hZAX : Q (mul (mul Z A) X) = mul U X := by
    rw [mul_assoc', hLA _ hlinAX, hQA, mul_smul', hcins hA h0A, hxX, ← mul_assoc' A K,
      ← mul_assoc' Z (derivation L A), add_mul', smul_mul', smul_mul', smul_smul, smul_smul,
      mul_comm (koszulSign R 1 (-1 - g)) c₂]
  refine ⟨hZAX, ?_, ?_, ?_⟩
  · show Q (mul U X) = 0
    rw [add_mul', smul_mul', smul_mul', map_add, map_smul, map_smul, mul_assoc', hQAK, mul_assoc',
      hLA _ hlinA'X, hQA', mul_zero', smul_zero, add_zero, hcins hA' h0A', hxX, hone, one_smul,
      smul_smul, smul_smul, ← add_smul, hopp, hsq]
    rw [show c₁ * koszulSign R 1 g * c₂ + c₂ * -koszulSign R 1 g * c₁ = 0 by ring, zero_smul]
  · intro h
    have e : ∀ v : V h, insertion (leftPoint B v) (mul U X) =
        (c₁ * koszulSign R g g) • insertion (leftPoint B v) (mul (mul A K) X) +
          (c₂ * koszulSign R 1 (-1 - g)) •
            insertion (leftPoint B v) (mul Z (mul (derivation L A) X)) := fun v => by
      rw [add_mul', smul_mul', smul_mul', mul_assoc' Z]
      rfl
    have h1 := hclin (C := mul A K) (fun k w => by
      funext l
      show mul A K (leftPoint B w :: l) = 0
      rw [mul_cons, h0A, zero_mul', h0K, mul_zero']
      simp) hlin h
    have h2 : IsLinearMap ℝ fun v : V h =>
        insertion (leftPoint B v) (mul Z (mul (derivation L A) X)) := by
      have e2 : ∀ v : V h, insertion (leftPoint B v) (mul Z (mul (derivation L A) X)) =
          algebraMap ℝ R (b g h x v) • mul (derivation L A) X +
            mulLeftHom (twist h Z) (insertion (leftPoint B v) (mul (derivation L A) X)) := by
        intro v
        funext l
        show mul Z _ (leftPoint B v :: l) = _
        rw [mul_cons, insertion_pairingFunctional, smul_mul', one_mul']
        rfl
      exact ⟨fun v w => by
          simp only [e2, map_add, (hlinA'X h).map_add, add_smul]
          abel,
        fun r v => by
          simp only [e2, map_smul, (hlinA'X h).map_smul, LinearMap.map_smul_of_tower, smul_eq_mul,
            map_mul, mul_smul, algebraMap_smul, smul_add]⟩
    exact ⟨fun v w => by
        simp only [e, h1.map_add, h2.map_add, smul_add]
        abel,
      fun r v => by simp only [e, h1.map_smul, h2.map_smul, smul_add, smul_comm r]⟩
  · have hxx : b g g x x = 0 := by rw [hb.2.2.1 g g (by omega)]; rfl
    have hxU : insertion (leftPoint B x) U = 0 := by
      funext l
      show (c₁ * koszulSign R g g) * mul A K (leftPoint B x :: l) +
        (c₂ * koszulSign R 1 (-1 - g)) * mul Z (derivation L A) (leftPoint B x :: l) = 0
      rw [mul_cons, mul_cons, h0A, h0A', h0K, insertion_pairingFunctional, hxx, map_zero,
        zero_smul, zero_mul', zero_mul', mul_zero', mul_zero']
      simp
    have hUe : ∀ a, twist a U = U := fun a => by
      have e : twist a U = (c₁ * koszulSign R g g) • twist a (mul A K) +
          (c₂ * koszulSign R 1 (-1 - g)) • twist a (mul Z (derivation L A)) := by
        funext l
        simp only [U, twist, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e, twist_mul, twist_mul, hA, hK, hA', twist_pairingFunctional hb, smul_mul', smul_mul',
        mul_smul', mul_smul', smul_smul, smul_smul, smul_smul, smul_smul,
        mul_assoc (c₁ * koszulSign R g g), mul_assoc (c₂ * koszulSign R 1 (-1 - g)),
        ← koszulSign_add_right, ← koszulSign_add_right,
        koszulSign_of_even a (⟨g, rfl⟩ : Even (g + g)),
        koszulSign_of_even a (⟨-1, by ring⟩ : Even (-1 - g + (g - 1))), mul_one, mul_one]
    funext l
    show mul U X (leftPoint B x :: l) = _
    rw [mul_cons, hxU, zero_mul', Pi.zero_apply, zero_add, hUe, hxX, ← mul_assoc',
      mul_comm_of_even hUe K, mul_assoc']

end BVBFV
