/-
Four copies of a balanced hermitian form over a number field are hyperbolic.
-/
import Canon.Lemmas.AlgebraicConcordance.Hermitian
import Canon.Lemmas.AlgebraicConcordance.RealPlaces
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Fourfold multiples of balanced hermitian forms

Let `E` be a number field with an involution `σ` and `s ≠ 0` with `σ s = - s`.  A diagonal
hermitian form is balanced if at each embedding turning `σ` into complex conjugation half of its
entries are positive.  If the totally positive elements of the fixed field are sums of four
squares, then four copies of a balanced form have an isotropic subspace of half the dimension.
The proof splits off pairs `⟨a, b⟩` with `a`, `b` of opposite signs at those embeddings; then
`-a / b` is a norm times a sum of four squares, so a multiplier of a quaternion similitude.

## Main results

* `AlgConc.posCount_eq_of_isometry`: the number of positive entries is an isometry invariant.
* `AlgConc.isFourSplit_of_balanced`: four copies of a balanced form are hyperbolic.

This file contains lemmas and auxiliary definitions only.
-/

open Module ComplexConjugate NumberField

namespace AlgConc

variable {E : Type*} [Field E] {σ : E ≃+* E}

/-- Four copies of the diagonal form have an isotropic subspace of half the dimension. -/
def IsFourSplit (σ : E ≃+* E) {ι : Type*} [Fintype ι] (c : ι → E) : Prop :=
  ∃ T : (ι × Fin 2 → E) →ₗ[E] (ι × Fin 4 → E), Function.Injective T ∧
    ∀ u v, diagValue σ (fun p => c p.1) (T u) (T v) = 0

/-- The diagonal form of several copies, as a sum over the copies. -/
theorem diagValue_fst {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → E) (x y : ι × κ → E) :
    diagValue σ (fun p => c p.1) x y =
      ∑ k, diagValue σ c (fun i => x (i, k)) (fun i => y (i, k)) := by
  simp only [diagValue]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Being four split transports along isometries. -/
theorem IsFourSplit.congr {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → E} {c' : κ → E}
    (h : IsFourSplit σ c') (e : ι ≃ κ) (f : (κ → E) →ₗ[E] (ι → E)) (hf : Function.Injective f)
    (hiso : ∀ u v, diagValue σ c (f u) (f v) = diagValue σ c' u v) : IsFourSplit σ c := by
  obtain ⟨T, hT, h0⟩ := h
  let pre : (ι × Fin 2 → E) →ₗ[E] (κ × Fin 2 → E) :=
    LinearMap.funLeft E E (fun p : κ × Fin 2 => (e.symm p.1, p.2))
  let post : (κ × Fin 4 → E) →ₗ[E] (ι × Fin 4 → E) := LinearMap.pi fun p =>
    (LinearMap.proj p.1).comp (f.comp (LinearMap.funLeft E E fun j : κ => (j, p.2)))
  have hpre : Function.Injective pre := fun u v huv => funext fun p => by
    simpa [pre] using congrFun huv (e p.1, p.2)
  have hpost : Function.Injective post := fun u v huv => funext fun p => by
    have : f (fun j => u (j, p.2)) = f (fun j => v (j, p.2)) :=
      funext fun i => congrFun huv (i, p.2)
    exact congrFun (hf this) p.1
  refine ⟨post.comp (T.comp pre), hpost.comp (hT.comp hpre), fun u v => ?_⟩
  rw [← h0 (pre u) (pre v), diagValue_fst, diagValue_fst]
  exact Finset.sum_congr rfl fun k _ =>
    hiso (fun i => T (pre u) (i, k)) (fun i => T (pre v) (i, k))

/-- An orthogonal sum of four split forms is four split. -/
theorem IsFourSplit.sum {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → E} {d : κ → E}
    (h : IsFourSplit σ c) (h' : IsFourSplit σ d) : IsFourSplit σ (Sum.elim c d) := by
  obtain ⟨S, hS, h0⟩ := h
  obtain ⟨T, hT, h0'⟩ := h'
  let L : ((ι ⊕ κ) × Fin 2 → E) →ₗ[E] (ι × Fin 2 → E) :=
    LinearMap.funLeft E E (fun p => (Sum.inl p.1, p.2))
  let R : ((ι ⊕ κ) × Fin 2 → E) →ₗ[E] (κ × Fin 2 → E) :=
    LinearMap.funLeft E E (fun p => (Sum.inr p.1, p.2))
  let U : ((ι ⊕ κ) × Fin 2 → E) →ₗ[E] ((ι ⊕ κ) × Fin 4 → E) := LinearMap.pi fun p =>
    Sum.elim (fun i => (LinearMap.proj (i, p.2)).comp (S.comp L))
      (fun j => (LinearMap.proj (j, p.2)).comp (T.comp R)) p.1
  refine ⟨U, fun u v huv => ?_, fun u v => ?_⟩
  · have hl : L u = L v := hS (funext fun p => congrFun huv (Sum.inl p.1, p.2))
    have hr : R u = R v := hT (funext fun p => congrFun huv (Sum.inr p.1, p.2))
    funext p
    obtain ⟨i | j, l⟩ := p
    · exact congrFun hl (i, l)
    · exact congrFun hr (j, l)
  · calc diagValue σ (fun p => Sum.elim c d p.1) (U u) (U v)
        = diagValue σ (fun p => c p.1) (S (L u)) (S (L v)) +
            diagValue σ (fun p => d p.1) (T (R u)) (T (R v)) := by
          simp only [diagValue, Fintype.sum_prod_type, Fintype.sum_sum_type]
          rfl
      _ = 0 := by rw [h0, h0', add_zero]

/-- The number of entries of a diagonal form that are positive under an embedding. -/
noncomputable def posCount (φ : E →+* ℂ) {ι : Type*} [Fintype ι] (c : ι → E) : ℕ :=
  ∑ i, if 0 < (φ (c i)).re then 1 else 0

/-- The count of positive entries of an orthogonal sum. -/
theorem posCount_sum (φ : E →+* ℂ) {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → E) (d : κ → E) :
    posCount φ (Sum.elim c d) = posCount φ c + posCount φ d := by
  rw [posCount, Fintype.sum_sum_type]
  rfl

/-- An invariant element has a real image under an imaginary embedding. -/
theorem map_eq_re {φ : E →+* ℂ} (hφ : IsImaginary σ φ) {a : E} (ha : σ a = a) :
    φ a = ((φ a).re : ℂ) :=
  (Complex.conj_eq_iff_re.1 (by rw [← hφ, ha])).symm

/-- A nonzero invariant element has nonzero real part under an imaginary embedding. -/
theorem re_ne_zero {φ : E →+* ℂ} (hφ : IsImaginary σ φ) {a : E} (ha : σ a = a) (ha0 : a ≠ 0) :
    (φ a).re ≠ 0 := fun h => ha0 (φ.injective (by rw [map_zero, map_eq_re hφ ha, h]; simp))

section Inertia

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → E} {c' : κ → E}

/-- An isometric map does not increase the count of positive entries. -/
theorem posCount_le_of_isometry {φ : E →+* ℂ} (hφ : IsImaginary σ φ)
    (hc : ∀ i, σ (c i) = c i) (hc0 : ∀ i, c i ≠ 0) (hc' : ∀ k, σ (c' k) = c' k)
    (f : (κ → E) →ₗ[E] (ι → E)) (hiso : ∀ u v, diagValue σ c (f u) (f v) = diagValue σ c' u v) :
    posCount φ c' ≤ posCount φ c := by
  classical
  let K := {k : κ // 0 < (φ (c' k)).re}
  let A : Matrix ι K ℂ := fun i k => φ (f (Pi.single k.1 1) i)
  have hA : ∀ k l : K, ∑ i, φ (c i) * A i k * conj (A i l) =
      if k = l then φ (c' l) else 0 := by
    intro k l
    have := congrArg φ (hiso (Pi.single k.1 1) (Pi.single l.1 1))
    rw [diagValue_single] at this
    simp only [diagValue, map_sum, map_mul, hφ _] at this
    rw [this]
    rcases eq_or_ne k l with rfl | h
    · simp
    · simp [h, Pi.single_eq_of_ne (Subtype.coe_injective.ne h.symm)]
  have key : ∀ u : K → ℂ, (∑ i, φ (c i) * A.mulVec u i * conj (A.mulVec u i)) =
      ∑ k : K, φ (c' k) * u k * conj (u k) := by
    intro u
    calc ∑ i, φ (c i) * A.mulVec u i * conj (A.mulVec u i)
        = ∑ k, ∑ l, u k * conj (u l) * ∑ i, φ (c i) * A i k * conj (A i l) := by
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm) ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_eq_single k (fun l _ hl => by simp [hA, Ne.symm hl]) (by simp), hA,
            if_pos rfl]
          ring
  have hval : ∀ u : K → ℂ, ∑ i, (φ (c i)).re * Complex.normSq (A.mulVec u i) =
      ∑ k : K, (φ (c' k)).re * Complex.normSq (u k) := by
    intro u
    have h := key u
    simp only [mul_assoc, Complex.mul_conj] at h
    have hl : ∀ i, φ (c i) = ((φ (c i)).re : ℂ) := fun i => map_eq_re hφ (hc i)
    have hr : ∀ k, φ (c' k) = ((φ (c' k)).re : ℂ) := fun k => map_eq_re hφ (hc' k)
    rw [Finset.sum_congr rfl fun i _ => by rw [hl i],
      Finset.sum_congr rfl fun (k : K) _ => by rw [hr k.1]] at h
    exact_mod_cast h
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h := hval u
    rw [Matrix.mulVecLin_apply] at hu
    simp only [hu, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero] at h
    funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun (k : K) _ =>
      mul_nonneg k.2.le (Complex.normSq_nonneg (u k))).1 h.symm k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 this).resolve_left k.2.ne')
  have := finrank_le_card_nonpos (fun i => -(φ (c i)).re) A.mulVecLin hinj fun u => by
    simp only [Matrix.mulVecLin_apply, neg_mul, Finset.sum_neg_distrib, hval, neg_nonpos]
    exact Finset.sum_nonneg fun k _ => mul_nonneg k.2.le (Complex.normSq_nonneg _)
  calc posCount φ c' = Fintype.card K := by
        rw [Fintype.card_subtype, Finset.card_filter]; rfl
    _ ≤ Fintype.card {i // -(φ (c i)).re ≤ 0} := this
    _ = posCount φ c := by
        rw [Fintype.card_subtype, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := re_ne_zero hφ (hc i) (hc0 i)
        simp only [neg_nonpos]
        rcases lt_or_gt_of_ne this with h | h
        · rw [if_neg (not_le.2 h), if_neg (not_lt.2 h.le)]
        · rw [if_pos h.le, if_pos h]

/-- The positive entries of a form and of its negative make up all entries. -/
theorem posCount_neg {φ : E →+* ℂ} (hφ : IsImaginary σ φ) (hc : ∀ i, σ (c i) = c i)
    (hc0 : ∀ i, c i ≠ 0) : posCount φ (fun i => -c i) + posCount φ c = Fintype.card ι := by
  rw [posCount, posCount, ← Finset.sum_add_distrib, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_neg, Complex.neg_re, neg_pos]
  rcases lt_or_gt_of_ne (re_ne_zero hφ (hc i) (hc0 i)) with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le)]
  · rw [if_neg (not_lt.2 h.le), if_pos h]

/-- **Inertia.**  Isometric diagonal forms of the same size have as many positive entries. -/
theorem posCount_eq_of_isometry {φ : E →+* ℂ} (hφ : IsImaginary σ φ)
    (hc : ∀ i, σ (c i) = c i) (hc0 : ∀ i, c i ≠ 0) (hc' : ∀ k, σ (c' k) = c' k)
    (hc'0 : ∀ k, c' k ≠ 0) (hcard : Fintype.card ι = Fintype.card κ)
    (f : (κ → E) →ₗ[E] (ι → E)) (hiso : ∀ u v, diagValue σ c (f u) (f v) = diagValue σ c' u v) :
    posCount φ c' = posCount φ c := by
  have h1 := posCount_le_of_isometry hφ hc hc0 hc' f hiso
  have h2 : posCount φ (fun k => -c' k) ≤ posCount φ (fun i => -c i) :=
    posCount_le_of_isometry hφ (fun i => by rw [map_neg, hc]) (fun i => neg_ne_zero.2 (hc0 i))
      (fun k => by rw [map_neg, hc']) f fun u v => by
        simpa [diagValue] using congrArg Neg.neg (hiso u v)
  have h3 := posCount_neg hφ hc hc0
  have h4 := posCount_neg hφ hc' hc'0
  omega

end Inertia

section NumberField

variable [NumberField E] {s : E} (hσ : ∀ a, σ (σ a) = a) (hs : σ s = -s) (hs0 : s ≠ 0)

/-- A positive lower bound of finitely many positive reals. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    ∃ ε > 0, ∀ i, ε ≤ e i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, isEmptyElim⟩
  · exact ⟨_, he _, (Finite.exists_min e).choose_spec⟩

include hσ hs hs0 in
/-- An invariant element positive at all imaginary embeddings is a norm times a sum of four
squares. -/
theorem exists_norm_mul_squares
    (hFS : ∀ x : fixedSubfield σ, (∀ v : fixedSubfield σ →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    {u : E} (hu : σ u = u) (hu0 : u ≠ 0) (hpos : ∀ φ, IsImaginary σ φ → 0 < (φ u).re) :
    ∃ w t₀ t₁ t₂ t₃ : E, σ t₀ = t₀ ∧ σ t₁ = t₁ ∧ σ t₂ = t₂ ∧ σ t₃ = t₃ ∧
      u = w * σ w * (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2) := by
  classical
  let := numberField_fixedSubfield σ
  let δ : fixedSubfield σ := ⟨s * s, sq_mem_fixedSubfield hs⟩
  let U : fixedSubfield σ := ⟨u, hu⟩
  have hU : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hδ : δ ≠ 0 := fun h => hs0 (mul_self_eq_zero.1 (congrArg Subtype.val h))
  have hneg : ∀ v : fixedSubfield σ →+* ℝ, v δ < 0 → 0 < v U := by
    intro v hv
    obtain ⟨φ, hφ, hval⟩ := exists_imaginary_extend hσ hs hs0 v hv
    simpa [show φ u = (v U : ℂ) from hval U] using hpos φ hφ
  have hloc : ∀ v : fixedSubfield σ →+* ℝ, ∃ (N : ℕ) (e : ℝ), 0 < e ∧
      ∀ y : ℝ, |y - N| < e → 0 < v U / (1 - y ^ 2 * v δ) := by
    intro v
    have hd : v δ ≠ 0 := fun h => hδ (v.injective (h.trans v.map_zero.symm))
    rcases lt_or_gt_of_ne hd with hd | hd
    · refine ⟨0, 1, one_pos, fun y _ => div_pos (hneg v hd) ?_⟩
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hd.le]
    · rcases lt_or_gt_of_ne (fun h => hU (v.injective (h.trans v.map_zero.symm)) : v U ≠ 0) with
        hU' | hU'
      · obtain ⟨N, hN⟩ := exists_nat_ge (1 / v δ + 2)
        refine ⟨N, 1, one_pos, fun y hy => div_pos_of_neg_of_neg hU' ?_⟩
        have h1 : 1 / v δ + 1 < y := by linarith [(abs_lt.1 hy).1]
        have h2 : 0 < 1 / v δ := by positivity
        have h3 : 1 / v δ + 1 < y ^ 2 := by nlinarith
        have h4 : 1 / v δ * v δ = 1 := one_div_mul_cancel hd.ne'
        nlinarith
      · refine ⟨0, min 1 (1 / v δ), by positivity, fun y hy => div_pos hU' ?_⟩
        rw [Nat.cast_zero, sub_zero, lt_min_iff] at hy
        have h1 : y ^ 2 ≤ |y| := by nlinarith [sq_abs y, abs_nonneg y]
        have h4 : 1 / v δ * v δ = 1 := one_div_mul_cancel hd.ne'
        nlinarith
  choose N e he hN using hloc
  obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le e he
  obtain ⟨y, hy⟩ := exists_forall_abs_sub_lt (fun v => (N v : fixedSubfield σ)) hε
  have hx : ∀ v : fixedSubfield σ →+* ℝ, 0 < v (U / (1 - y ^ 2 * δ)) := by
    intro v
    rw [map_div₀, map_sub, map_one, map_mul, map_pow]
    exact hN v (v y) (lt_of_lt_of_le (by simpa using hy v) (hεle v))
  obtain ⟨a, b, c, d, habcd⟩ := hFS _ hx
  have hw : (1 + (y : E) * s) ≠ 0 := by
    intro h
    have h' := congrArg σ h
    rw [map_add, map_one, map_mul, hs, show σ (y : E) = y from y.2, map_zero] at h'
    exact (two_ne_zero : (2 : E) ≠ 0) (by linear_combination h + h')
  have hw' : σ (1 + (y : E) * s) = 1 - (y : E) * s := by
    rw [map_add, map_one, map_mul, hs, show σ (y : E) = y from y.2, mul_neg, sub_eq_add_neg]
  refine ⟨1 + (y : E) * s, a, b, c, d, a.2, b.2, c.2, d.2, ?_⟩
  have h := congrArg (Subtype.val : fixedSubfield σ → E) habcd
  push_cast at h
  rw [← h, hw', show (1 + (y : E) * s) * (1 - y * s) = 1 - (y : E) ^ 2 * (s * s) by ring]
  have hne : (1 : E) - (y : E) ^ 2 * (s * s) ≠ 0 := by
    have h1 : (1 : E) - y * s ≠ 0 := hw' ▸ (map_ne_zero σ).2 hw
    simpa [show (1 : E) - (y : E) ^ 2 * (s * s) = (1 + y * s) * (1 - y * s) by ring] using
      mul_ne_zero hw h1
  exact (mul_div_cancel₀ u hne).symm

include hσ hs hs0 in
/-- A pair of entries of opposite signs at all imaginary embeddings is four split. -/
theorem isFourSplit_pair
    (hFS : ∀ x : fixedSubfield σ, (∀ v : fixedSubfield σ →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    {a b : E} (ha : σ a = a) (hb : σ b = b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : ∀ φ, IsImaginary σ φ → (φ a).re * (φ b).re < 0) : IsFourSplit σ ![a, b] := by
  have hpos : ∀ φ, IsImaginary σ φ → 0 < (φ (-a / b)).re := by
    intro φ hφ
    rw [map_div₀, map_neg, map_eq_re hφ ha, map_eq_re hφ hb, ← Complex.ofReal_neg,
      ← Complex.ofReal_div, Complex.ofReal_re, neg_div]
    have hb' := re_ne_zero hφ hb hb0
    have : (φ a).re / (φ b).re = (φ a).re * (φ b).re / ((φ b).re * (φ b).re) :=
      (mul_div_mul_right _ _ hb').symm
    rw [this, neg_pos]
    exact div_neg_of_neg_of_pos (hab φ hφ) (mul_self_pos.2 hb')
  obtain ⟨w, t₀, t₁, t₂, t₃, h₀, h₁, h₂, h₃, hu⟩ := exists_norm_mul_squares hσ hs hs0 hFS
    (by rw [map_div₀, map_neg, ha, hb]) (div_ne_zero (neg_ne_zero.2 ha0) hb0) hpos
  let Q : Matrix (Fin 4) (Fin 4) E :=
    w • !![t₀, -t₁, -t₂, -t₃; t₁, t₀, -t₃, t₂; t₂, t₃, t₀, -t₁; t₃, -t₂, t₁, t₀]
  have hQ : ∀ z z' : Fin 4 → E,
      ∑ k, Q.mulVec z k * σ (Q.mulVec z' k) = -a / b * ∑ k, z k * σ (z' k) := by
    intro z z'
    rw [hu]
    simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
    simp [map_add, map_mul, map_neg, h₀, h₁, h₂, h₃]
    ring
  let Z : (Fin 2 × Fin 2 → E) →ₗ[E] (Fin 4 → E) :=
    LinearMap.funLeft E E ((finProdFinEquiv (m := 2) (n := 2)).symm : Fin 4 → Fin 2 × Fin 2)
  let T : (Fin 2 × Fin 2 → E) →ₗ[E] (Fin 2 × Fin 4 → E) := LinearMap.pi fun p =>
    (LinearMap.proj p.2).comp ((![LinearMap.id, Q.mulVecLin] p.1).comp Z)
  refine ⟨T, fun u v huv => funext fun p => ?_, fun u v => ?_⟩
  · have h : Z u (finProdFinEquiv p) = Z v (finProdFinEquiv p) :=
      congrFun huv ((0 : Fin 2), finProdFinEquiv p)
    simpa [Z] using h
  · have h : ∀ x y : Fin 2 × Fin 4 → E, diagValue σ (fun p => ![a, b] p.1) x y =
        a * ∑ k, x (0, k) * σ (y (0, k)) + b * ∑ k, x (1, k) * σ (y (1, k)) := fun x y => by
      simp only [diagValue, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
    rw [h]
    change a * ∑ k, Z u k * σ (Z v k) + b * ∑ k, Q.mulVec (Z u) k * σ (Q.mulVec (Z v) k) = 0
    rw [hQ, ← mul_assoc, mul_div_cancel₀ _ hb0]
    ring

include hσ hs hs0 in
/-- Without imaginary embeddings every diagonal form is four split. -/
theorem isFourSplit_of_forall_not
    (hFS : ∀ x : fixedSubfield σ, (∀ v : fixedSubfield σ →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (hno : ∀ φ, ¬ IsImaginary σ φ) {ι : Type*} [Fintype ι] (c : ι → E) : IsFourSplit σ c := by
  let δ : fixedSubfield σ := ⟨s * s, sq_mem_fixedSubfield hs⟩
  have hpos : ∀ v : fixedSubfield σ →+* ℝ, 0 < v δ := by
    intro v
    rcases lt_trichotomy (v δ) 0 with h | h | h
    · obtain ⟨φ, hφ, -⟩ := exists_imaginary_extend hσ hs hs0 v h
      exact absurd hφ (hno φ)
    · exact absurd (mul_self_eq_zero.1 (congrArg Subtype.val
        (v.injective (h.trans v.map_zero.symm) : δ = 0))) hs0
    · exact h
  obtain ⟨a, b, a₂, a₃, hsq⟩ := hFS δ hpos
  have hsq' : s * s = (a : E) ^ 2 + (b : E) ^ 2 + (a₂ : E) ^ 2 + (a₃ : E) ^ 2 := by
    simpa [δ] using congrArg Subtype.val hsq
  have ha : σ (a : E) = a := a.2
  have hb : σ (b : E) = b := b.2
  have ha2 : σ (a₂ : E) = a₂ := a₂.2
  have ha3 : σ (a₃ : E) = a₃ := a₃.2
  let z : E := a + s
  have hσz : σ z = a - s := by simp [z, ha, hs, sub_eq_add_neg]
  have hz : z ≠ 0 := by
    intro h
    have h' : σ z = 0 := by rw [h, map_zero]
    rw [hσz] at h'
    exact mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hs0 (by linear_combination h - h')
  obtain ⟨M, hM, hMinj⟩ : ∃ M : Matrix (Fin 4) (Fin 2) E,
      (∀ u v, ∑ k, M.mulVec u k * σ (M.mulVec v k) = 0) ∧ ∀ u, M.mulVec u = 0 → u = 0 := by
    by_cases hN : z * σ z + (b : E) * b = 0
    · refine ⟨!![z, 0; b, 0; 0, z; 0, b], fun u v => ?_, fun u hu => ?_⟩
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, hb]
        linear_combination (u 0 * σ (v 0) + u 1 * σ (v 1)) * hN
      · have h0 : z * u 0 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 0
        have h1 : z * u 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 2
        funext i
        fin_cases i
        · exact (mul_eq_zero.1 h0).resolve_left hz
        · exact (mul_eq_zero.1 h1).resolve_left hz
    · refine ⟨!![z, -b; b, σ z; a₂, -a₃; a₃, a₂], fun u v => ?_, fun u hu => ?_⟩
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, hb, ha2, ha3, hσ]
        rw [hσz]
        simp only [z]
        linear_combination -(u 0 * σ (v 0) + u 1 * σ (v 1)) * hsq'
      · have h0 : z * u 0 + -(b : E) * u 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 0
        have h1 : (b : E) * u 0 + σ z * u 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu 1
        funext i
        induction i using Fin.cases with
        | zero =>
          refine (mul_eq_zero.1 ?_).resolve_left hN
          linear_combination σ z * h0 + (b : E) * h1
        | succ i =>
          rw [Subsingleton.elim i 0]
          show u 1 = 0
          refine (mul_eq_zero.1 ?_).resolve_left hN
          linear_combination z * h1 - (b : E) * h0
  let T : (ι × Fin 2 → E) →ₗ[E] (ι × Fin 4 → E) := LinearMap.pi fun p =>
    (LinearMap.proj p.2).comp (M.mulVecLin.comp (LinearMap.funLeft E E fun l => (p.1, l)))
  refine ⟨T, ?_, fun u v => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    funext p
    exact congrFun (hMinj (fun l => u (p.1, l)) (funext fun k => congrFun hu (p.1, k))) p.2
  · rw [diagValue, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hM _ _)

include hσ hs hs0 in
/-- Among entries that are, at each imaginary embedding, somewhere of sign opposite to a given
element, some value of the form has opposite sign at every imaginary embedding. -/
theorem exists_value_opposite {n : ℕ} {a : E} (c : Fin n → E) (ha : σ a = a)
    (hc : ∀ i, σ (c i) = c i)
    (h : ∀ φ, IsImaginary σ φ → ∃ i, (φ a).re * (φ (c i)).re < 0) :
    ∃ x : Fin n → E, ∀ φ, IsImaginary σ φ → (φ a).re * (φ (diagValue σ c x x)).re < 0 := by
  classical
  let := numberField_fixedSubfield σ
  let δ : fixedSubfield σ := ⟨s * s, sq_mem_fixedSubfield hs⟩
  let A : fixedSubfield σ := ⟨a, ha⟩
  let C : Fin n → fixedSubfield σ := fun i => ⟨c i, hc i⟩
  have hloc : ∀ v : fixedSubfield σ →+* ℝ, ∃ (z : Fin n → ℕ) (e : ℝ), 0 < e ∧ (v δ < 0 →
      ∀ y : Fin n → ℝ, (∀ j, |y j - z j| < e) → v A * ∑ j, v (C j) * y j ^ 2 < 0) := by
    intro v
    by_cases hv : v δ < 0
    · obtain ⟨φ, hφ, hval⟩ := exists_imaginary_extend hσ hs hs0 v hv
      obtain ⟨i, hi⟩ := h φ hφ
      rw [show φ a = (v A : ℂ) from hval A, show φ (c i) = (v (C i) : ℂ) from hval (C i),
        Complex.ofReal_re, Complex.ofReal_re] at hi
      let g : (Fin n → ℝ) → ℝ := fun y => v A * ∑ j, v (C j) * y j ^ 2
      have hg : Continuous g := by fun_prop
      let z : Fin n → ℕ := fun j => if j = i then 1 else 0
      have hgz : g (fun j => (z j : ℝ)) = v A * v (C i) := by
        simp [g, z, Finset.sum_ite_eq', apply_ite (Nat.cast : ℕ → ℝ)]
      obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
        ((isOpen_lt hg continuous_const).mem_nhds
          (show g (fun j => (z j : ℝ)) < 0 by rw [hgz]; exact hi))
      refine ⟨z, e, he, fun _ y hy => hball ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff he]
      exact fun j => by rw [Real.dist_eq]; exact hy j
    · exact ⟨0, 1, one_pos, fun h => absurd h hv⟩
  choose z e he hz using hloc
  obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le e he
  choose y hy using fun j => exists_forall_abs_sub_lt (fun v => (z v j : fixedSubfield σ)) hε
  refine ⟨fun j => y j, fun φ hφ => ?_⟩
  obtain ⟨v, hval⟩ := exists_real_restrict hφ
  have hδ : v δ < 0 := by
    have h1 : φ s * φ s = (v δ : ℂ) := by rw [← hval, ← map_mul]
    have h2 := congrArg Complex.re h1
    have h3 : conj (φ s) = -φ s := by rw [← hφ, hs, map_neg]
    have hre : (φ s).re = 0 := by
      have := congrArg Complex.re h3
      rw [Complex.conj_re, Complex.neg_re] at this
      linarith
    have him : (φ s).im ≠ 0 := fun h =>
      hs0 (φ.injective (by rw [map_zero]; exact Complex.ext hre h))
    rw [Complex.mul_re, hre, Complex.ofReal_re] at h2
    nlinarith [mul_self_pos.2 him]
  have hsum : diagValue σ c (fun j => y j) (fun j => y j) =
      ((∑ j, C j * y j ^ 2 : fixedSubfield σ) : E) := by
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      rw [show σ (y j : E) = y j from (y j).2, mul_assoc, sq]
  rw [hsum, hval, show φ a = (v A : ℂ) from hval A, Complex.ofReal_re, Complex.ofReal_re,
    map_sum]
  simp only [map_mul, map_pow]
  exact hz v hδ _ fun j => lt_of_lt_of_le (by simpa using hy j v) (hεle v)

include hσ hs hs0 in
/-- **Four copies of a balanced form are hyperbolic.** -/
theorem isFourSplit_of_balanced
    (hFS : ∀ x : fixedSubfield σ, (∀ v : fixedSubfield σ →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    {n : ℕ} (c : Fin n → E) (hc : ∀ i, σ (c i) = c i) (hc0 : ∀ i, c i ≠ 0)
    (hbal : ∀ φ, IsImaginary σ φ → 2 * posCount φ c = n) : IsFourSplit σ c := by
  by_cases hno : ∀ φ, ¬ IsImaginary σ φ
  · exact isFourSplit_of_forall_not hσ hs hs0 hFS hno c
  obtain ⟨φ₀, hφ₀⟩ := not_forall_not.1 hno
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, c, hc, hc0, hbal with
    | 0, c, _, _, _ =>
      exact ⟨0, Function.injective_of_subsingleton _, fun u v => by simp [diagValue]⟩
    | 1, c, _, _, hbal => have := hbal φ₀ hφ₀; omega
    | m + 2, c, hc, hc0, hbal =>
      have hopp : ∀ φ, IsImaginary σ φ →
          ∃ i : Fin (m + 1), (φ (c 0)).re * (φ (c i.succ)).re < 0 := by
        intro φ hφ
        by_contra! hsame
        have hb := hbal φ hφ
        have h0 := re_ne_zero hφ (hc 0) (hc0 0)
        have hi : ∀ i : Fin (m + 1), 0 < (φ (c i.succ)).re ↔ 0 < (φ (c 0)).re := by
          intro i
          have h1 := hsame i
          have h2 := re_ne_zero hφ (hc i.succ) (hc0 i.succ)
          constructor <;> intro h <;> by_contra h' <;>
            nlinarith [lt_of_le_of_ne (not_lt.1 h') (by assumption)]
        rw [posCount, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_congr (hi i) rfl rfl,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hb
        split_ifs at hb
        all_goals simp at hb
        omega
      obtain ⟨x, hx⟩ := exists_value_opposite hσ hs hs0 (a := c 0) (fun i : Fin (m + 1) => c i.succ)
        (hc 0) (fun i => hc _) hopp
      let b := diagValue σ (fun i : Fin (m + 1) => c i.succ) x x
      have hb0 : b ≠ 0 := fun h => by
        have h' : φ₀ b = 0 := by rw [h, map_zero]
        simpa [b, show φ₀ (diagValue σ (fun i : Fin (m + 1) => c i.succ) x x) = 0 from h'] using
          hx φ₀ hφ₀
      have hb : σ b = b := map_diagValue hσ (fun i => hc _) x x
      obtain ⟨d, P, hd, hd0, hP⟩ := exists_congr_cons hσ hs hs0 two_ne_zero _ (fun i => hc _)
        (fun i => hc0 _) x hb0
      let c' : Fin 2 ⊕ Fin m → E := Sum.elim ![c 0, b] d
      let f : (Fin 2 ⊕ Fin m → E) →ₗ[E] (Fin (m + 2) → E) := LinearMap.pi
        (Fin.cons (LinearMap.proj (Sum.inl 0)) fun i =>
          (LinearMap.proj i).comp (P.toLinearMap.comp (LinearMap.pi
            (Fin.cons (LinearMap.proj (Sum.inl 1)) fun j => LinearMap.proj (Sum.inr j)))))
      have hf0 : ∀ u, f u 0 = u (Sum.inl 0) := fun u => rfl
      have hf1 : ∀ u (i : Fin (m + 1)),
          f u i.succ = P (Fin.cons (u (Sum.inl 1)) fun j => u (Sum.inr j)) i := by
        intro u i
        refine congrFun (congrArg P (funext fun j => ?_)) i
        induction j using Fin.cases <;> rfl
      have hiso : ∀ u v, diagValue σ c (f u) (f v) = diagValue σ c' u v := by
        intro u v
        rw [diagValue, Fin.sum_univ_succ]
        simp only [hf0, hf1]
        rw [show ∑ i : Fin (m + 1), c i.succ *
              P (Fin.cons (u (Sum.inl 1)) fun j => u (Sum.inr j)) i *
              σ (P (Fin.cons (v (Sum.inl 1)) fun j => v (Sum.inr j)) i) = _ from hP _ _]
        simp [diagValue, c', b, Fin.sum_univ_succ]
        ring
      have hinj : Function.Injective f := by
        intro u v huv
        have h0 : u (Sum.inl 0) = v (Sum.inl 0) :=
          ((hf0 u).symm.trans (congrFun huv 0)).trans (hf0 v)
        have h1 : (Fin.cons (u (Sum.inl 1)) fun j => u (Sum.inr j) : Fin (m + 1) → E) =
            Fin.cons (v (Sum.inl 1)) fun j => v (Sum.inr j) :=
          P.injective (funext fun i => by rw [← hf1, huv, hf1])
        obtain ⟨h11, h12⟩ := Fin.cons_inj.1 h1
        funext p
        rcases p with i | j
        · fin_cases i
          · exact h0
          · exact h11
        · exact congrFun h12 j
      let e : Fin (m + 2) ≃ Fin 2 ⊕ Fin m := (finCongr (add_comm m 2)).trans finSumFinEquiv.symm
      have hc' : ∀ k, σ (c' k) = c' k := by
        rintro (i | j)
        · fin_cases i
          · exact hc 0
          · exact hb
        · exact hd j
      have hc'0 : ∀ k, c' k ≠ 0 := by
        rintro (i | j)
        · fin_cases i
          · exact hc0 0
          · exact hb0
        · exact hd0 j
      refine IsFourSplit.congr ?_ e f hinj hiso
      refine (isFourSplit_pair hσ hs hs0 hFS (hc 0) hb (hc0 0) hb0 hx).sum
        (ih m (by omega) d hd hd0 fun φ hφ => ?_)
      have hb' := hbal φ hφ
      have heq := posCount_eq_of_isometry hφ hc hc0 hc' hc'0 (Fintype.card_congr e) f hiso
      rw [posCount_sum] at heq
      have hone : posCount φ ![c 0, b] = 1 := by
        rw [posCount, Fin.sum_univ_two]
        show (if 0 < (φ (c 0)).re then 1 else 0) + (if 0 < (φ b).re then 1 else 0) = 1
        rcases mul_neg_iff.1 (hx φ hφ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, if_neg (not_lt.2 h2.le)]
        · rw [if_neg (not_lt.2 h1.le), if_pos h2]
      omega

end NumberField

end AlgConc
