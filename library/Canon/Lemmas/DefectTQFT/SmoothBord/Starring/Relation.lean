/-
Points with one affine relation.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.LinearCoordinates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev

/-!
# Points with one affine relation

Two more points than the dimension of the space, in general position, have one affine relation. The
weights with which they give a point are determined up to multiples of the relation; the convex
ones form a segment. Its ends change with the point at a known speed.

## Main definitions

* `DefectTQFT.Linear.IsRelation`: the relation.
* `DefectTQFT.Linear.IsDual`: the weights which are orthogonal to the relation.
* `DefectTQFT.Linear.GrowsIn`: bounds for the growth of a function along a vector.
* `DefectTQFT.Linear.IsEnd`: an end of the segments of weights.
-/

open Set Filter Topology Module

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The points `p i`, `i ∈ Q`, are two more than the dimension of the space and have the relation
`c`. -/
structure IsRelation (p : Fin N → E) (Q : Finset (Fin N)) (c : Fin N → ℝ) : Prop where
  card_eq : Q.card = finrank ℝ E + 2
  ne_zero_iff : ∀ i, c i ≠ 0 ↔ i ∈ Q
  sum_eq_zero : ∑ i, c i = 0
  sum_smul_eq_zero : ∑ i, c i • p i = 0
  affineIndependent : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => p j

namespace IsRelation

variable {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ} (h : IsRelation p Q c)

include h

theorem nonempty : Q.Nonempty := Finset.card_pos.1 (by rw [h.card_eq]; omega)

theorem eq_zero {i : Fin N} (hi : i ∉ Q) : c i = 0 := by
  by_contra hne
  exact hi ((h.ne_zero_iff i).1 hne)

/-- Combinations of the points that are zero are multiples of the relation. -/
theorem exists_eq_smul {w : Fin N → ℝ} (hw : ∀ i ∉ Q, w i = 0) (hw₀ : ∑ i, w i = 0)
    (hwp : ∑ i, w i • p i = 0) : ∃ r : ℝ, w = r • c :=
  Linear.exists_eq_smul h.nonempty h.ne_zero_iff h.sum_eq_zero h.sum_smul_eq_zero
    h.affineIndependent hw hw₀ hwp

theorem sum_sq_pos : 0 < ∑ i, c i ^ 2 := by
  obtain ⟨k, hk⟩ := h.nonempty
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ _, by
    have := (h.ne_zero_iff k).2 hk; positivity⟩

/-- Linear weights on the points for each vector, orthogonal to the relation. -/
theorem exists_dual [FiniteDimensional ℝ E] : ∃ a : Fin N → E →L[ℝ] ℝ, (∀ i ∉ Q, a i = 0) ∧
    ∑ i, a i = 0 ∧ ∑ i, c i • a i = 0 ∧ ∀ z, ∑ i, a i z • p i = z := by
  classical
  obtain ⟨k, hk⟩ := h.nonempty
  have hcard : Fintype.card (Q.erase k) = finrank ℝ E + 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hk, h.card_eq]; rfl
  let b : AffineBasis (Q.erase k) ℝ E := ⟨fun j => p j, h.affineIndependent k hk,
    (h.affineIndependent k hk).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 hcard⟩
  let f : Fin N → E →L[ℝ] ℝ := fun i =>
    if hi : i ∈ Q.erase k then LinearMap.toContinuousLinearMap (b.coord ⟨i, hi⟩).linear else 0
  have hf : ∀ j : Q.erase k, ∀ z, f j z = (b.coord j).linear z := fun j z => by
    simp only [f, dif_pos j.2]; rfl
  have hf₀ : ∀ i ∉ Q.erase k, f i = 0 := fun i hi => dif_neg hi
  have hlin : ∀ j : Q.erase k, ∀ z, f j z = b.coord j z - b.coord j 0 := fun j z => by
    rw [hf, ← vsub_eq_sub, ← AffineMap.linearMap_vsub, vsub_eq_sub, sub_zero]
  have h₁ : ∀ z, ∑ i, f i z = 0 := fun z => by
    have : ∑ i, f i z = ∑ j : Q.erase k, f j z := by
      rw [Finset.univ_eq_attach, Finset.sum_attach _ fun i => f i z]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [hf₀ i hi]; rfl).symm
    rw [this, Finset.sum_congr rfl fun j _ => hlin j z, Finset.sum_sub_distrib,
      b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  have h₂ : ∀ z, ∑ i, f i z • p i = z := fun z => by
    have : ∑ i, f i z • p i = ∑ j : Q.erase k, f j z • p j := by
      rw [Finset.univ_eq_attach, Finset.sum_attach _ fun i => f i z • p i]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [hf₀ i hi]; simp).symm
    rw [this, Finset.sum_congr rfl fun j _ => by rw [hlin j z, sub_smul],
      Finset.sum_sub_distrib]
    have h₃ : ∀ y, ∑ j, b.coord j y • p j = y := fun y => b.linear_combination_coord_eq_self y
    rw [h₃, h₃, sub_zero]
  set C := ∑ i, c i ^ 2 with hC
  have hC₀ := h.sum_sq_pos
  refine ⟨fun i => f i - (c i / C) • ∑ j, c j • f j, fun i hi => ?_, ?_, ?_, fun z => ?_⟩
  · simp [hf₀ i fun hi' => hi (Finset.mem_of_mem_erase hi'), h.eq_zero hi]
  · ext z
    simp [Finset.sum_sub_distrib, h₁ z, ← Finset.sum_mul, ← Finset.sum_div, h.sum_eq_zero]
  · ext z
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    have : ∑ i, c i * (c i / C) = 1 := by
      rw [← div_self hC₀.ne', Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, one_smul, sub_self]
  · have h₄ : ∑ i, ((c i / C) • ∑ j, c j • f j) z • p i = 0 := by
      have : ∀ i, ((c i / C) • ∑ j, c j • f j) z • p i =
          ((∑ j, c j • f j) z / C) • c i • p i := fun i => by
        simp only [smul_apply, smul_eq_mul, smul_smul]
        congr 1; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, h.sum_smul_eq_zero, smul_zero]
    simp only [sub_apply, sub_smul, Finset.sum_sub_distrib, h₂ z, h₄, sub_zero]

end IsRelation

/-- The centre of the points. -/
def centre (p : Fin N → E) (Q : Finset (Fin N)) : E := (Q.card : ℝ)⁻¹ • ∑ i ∈ Q, p i

/-- The weights on the points for the vector `z` that are given by the linear functions `a`. -/
def weight (p : Fin N → E) (Q : Finset (Fin N)) (a : Fin N → E →L[ℝ] ℝ) (z : E) (i : Fin N) : ℝ :=
  (if i ∈ Q then (Q.card : ℝ)⁻¹ else 0) + a i (z - centre p Q)

section Weight

variable {p : Fin N → E} {Q : Finset (Fin N)} {a : Fin N → E →L[ℝ] ℝ}

theorem weight_add (y u : E) (t : ℝ) (i : Fin N) :
    weight p Q a (y + t • u) i = weight p Q a y i + t * a i u := by
  simp only [weight, add_sub_right_comm, map_add, map_smul, smul_eq_mul]
  ring

theorem weight_centre {i : Fin N} (hi : i ∈ Q) : weight p Q a (centre p Q) i = (Q.card : ℝ)⁻¹ := by
  simp [weight, hi]

theorem continuous_weight (i : Fin N) : Continuous fun z => weight p Q a z i := by
  unfold weight
  fun_prop

end Weight

/-- The linear functions `a` are weights on the points for each vector, orthogonal to the
relation. -/
structure IsDual (p : Fin N → E) (Q : Finset (Fin N)) (c : Fin N → ℝ) (a : Fin N → E →L[ℝ] ℝ) :
    Prop extends IsRelation p Q c where
  apply_eq_zero : ∀ i ∉ Q, a i = 0
  sum_apply : ∑ i, a i = 0
  sum_smul_apply : ∑ i, c i • a i = 0
  sum_apply_smul : ∀ z, ∑ i, a i z • p i = z

namespace IsDual

variable {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ} {a : Fin N → E →L[ℝ] ℝ}
  (h : IsDual p Q c a)

include h

theorem card_pos : (0 : ℝ) < Q.card := Nat.cast_pos.2 h.nonempty.card_pos

theorem sum_apply_eq_zero (z : E) : ∑ i, a i z = 0 := by
  simpa using congrArg (fun f : E →L[ℝ] ℝ => f z) h.sum_apply

theorem sum_mul_apply_eq_zero (z : E) : ∑ i, c i * a i z = 0 := by
  simpa using congrArg (fun f : E →L[ℝ] ℝ => f z) h.sum_smul_apply

theorem weight_of_notMem (z : E) {i : Fin N} (hi : i ∉ Q) : weight p Q a z i = 0 := by
  simp [weight, hi, h.apply_eq_zero i hi]

theorem sum_weight (z : E) : ∑ i, weight p Q a z i = 1 := by
  simp only [weight, Finset.sum_add_distrib, h.sum_apply_eq_zero, add_zero]
  simp [h.card_pos.ne']

theorem sum_weight_smul (z : E) : ∑ i, weight p Q a z i • p i = z := by
  simp only [weight, add_smul, Finset.sum_add_distrib, h.sum_apply_smul, ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum]
  exact add_sub_cancel _ _

theorem sum_mul_weight (z : E) : ∑ i, c i * weight p Q a z i = 0 := by
  have h₂ : ∑ i ∈ Q, c i = 0 := by
    rw [← h.sum_eq_zero]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h.eq_zero hi
  simp only [weight, mul_add, Finset.sum_add_distrib, h.sum_mul_apply_eq_zero, mul_ite, mul_zero,
    add_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, h₂, zero_mul]

/-- All weights for a vector. -/
theorem exists_eq_add {z : E} {w : Fin N → ℝ} (hw : ∀ i ∉ Q, w i = 0) (hw₁ : ∑ i, w i = 1)
    (hwp : ∑ i, w i • p i = z) : ∃ r : ℝ, w = weight p Q a z + r • c := by
  obtain ⟨r, hr⟩ := h.exists_eq_smul (w := w - weight p Q a z)
    (fun i hi => by simp [hw i hi, h.weight_of_notMem z hi])
    (by simp [Finset.sum_sub_distrib, hw₁, h.sum_weight])
    (by simp [sub_smul, Finset.sum_sub_distrib, hwp, h.sum_weight_smul])
  exact ⟨r, by rw [← hr]; abel⟩

/-- The linear weights for a combination of the points. -/
theorem apply_sum_smul {e : Fin N → ℝ} (he : ∀ i ∉ Q, e i = 0) (he₀ : ∑ i, e i = 0) (i : Fin N) :
    a i (∑ j, e j • p j) = e i - (∑ j, e j * c j) / (∑ j, c j ^ 2) * c i := by
  set u := ∑ j, e j • p j with hu
  obtain ⟨r, hr⟩ := h.exists_eq_smul (w := (fun i => a i u) - e)
    (fun i hi => by simp [he i hi, h.apply_eq_zero i hi])
    (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, he₀, h.sum_apply_eq_zero, sub_zero])
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h.sum_apply_smul, hu, sub_self])
  have h₁ : ∀ i, a i u = e i + r * c i := fun i => by
    have := congrFun hr i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have h₃ : ∑ j, e j * c j + r * ∑ j, c j ^ 2 = 0 := by
    rw [← h.sum_mul_apply_eq_zero u, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h₁ i]; ring
  have h₄ := h.sum_sq_pos
  have h₅ : r = -((∑ j, e j * c j) / ∑ j, c j ^ 2) := by
    field_simp
    linarith
  rw [h₁ i, h₅]
  ring

end IsDual

/-- A combination of points that does not use all of them is not close to a multiple of their
relation. -/
theorem IsRelation.exists_bound {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ}
    (h : IsRelation p Q c) : ∃ K₀ > (0 : ℝ), ∀ K : ℝ, 0 ≤ K → K ≤ K₀ → ∀ e : Fin N → ℝ, e ≠ 0 →
      (∀ i ∉ Q, e i = 0) → (∃ i ∈ Q, e i = 0) →
      K * ‖∑ i, e i • p i‖ * |∑ i, e i * c i| <
        ∑ i, e i ^ 2 - (∑ i, e i * c i) ^ 2 / ∑ i, c i ^ 2 := by
  classical
  obtain ⟨k, hk, hmin⟩ := Q.exists_min_image (fun i => c i ^ 2) h.nonempty
  set C := ∑ i, c i ^ 2 with hC
  have hC₀ : 0 < C := h.sum_sq_pos
  have hm : 0 < c k ^ 2 := by
    have := (h.ne_zero_iff k).2 hk
    positivity
  set M : ℝ := N * ((∑ i, ‖p i‖) * ∑ i, |c i|) + 1 with hM
  have hM₀ : 0 < M := by positivity
  refine ⟨c k ^ 2 / C / (2 * M), by positivity, fun K hK hK₀ e he heQ ⟨i, hi, hei⟩ => ?_⟩
  set S := ∑ i, e i ^ 2 with hS
  have hS₀ : 0 < S := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 he
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by
      have : e j ≠ 0 := hj
      positivity⟩
  -- the norms
  have h₁ : ‖∑ i, e i • p i‖ ≤ (∑ i, |e i|) * ∑ i, ‖p i‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ‖p i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j))
      (abs_nonneg _)
  have h₂ : |∑ i, e i * c i| ≤ (∑ i, |e i|) * ∑ i, |c i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
      (abs_nonneg _)
  have h₃ : (∑ i, |e i|) ^ 2 ≤ N * S := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |e i|)
    simpa [sq_abs] using this
  have h₄ : ‖∑ i, e i • p i‖ * |∑ i, e i * c i| ≤ M * S := by
    calc _ ≤ ((∑ i, |e i|) * ∑ i, ‖p i‖) * ((∑ i, |e i|) * ∑ i, |c i|) :=
          mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      _ = (∑ i, |e i|) ^ 2 * ((∑ i, ‖p i‖) * ∑ i, |c i|) := by ring
      _ ≤ N * S * ((∑ i, ‖p i‖) * ∑ i, |c i|) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ ≤ M * S := by rw [hM]; nlinarith
  -- Cauchy's inequality without the coordinate `i`
  have h₅ : (∑ j, e j * c j) ^ 2 ≤ S * (C - c i ^ 2) := by
    have h₆ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) e c
    have h₇ : ∑ j ∈ Finset.univ.erase i, e j * c j = ∑ j, e j * c j := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hei, zero_mul, sub_zero]
    have h₈ : ∑ j ∈ Finset.univ.erase i, e j ^ 2 = S := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hei, zero_pow two_ne_zero, sub_zero]
    rwa [h₇, h₈, Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h₆
  have h₆ : S * (c k ^ 2 / C) ≤ S - (∑ j, e j * c j) ^ 2 / C := by
    have h₇ : (∑ j, e j * c j) ^ 2 / C ≤ S * (C - c k ^ 2) / C := by
      gcongr
      exact h₅.trans (mul_le_mul_of_nonneg_left (by linarith [hmin i hi]) hS₀.le)
    have h₈ : S * (C - c k ^ 2) / C = S - S * (c k ^ 2 / C) := by field_simp
    linarith
  refine lt_of_lt_of_le ?_ h₆
  have h₇ : K * ‖∑ i, e i • p i‖ * |∑ i, e i * c i| ≤ c k ^ 2 / C / (2 * M) * (M * S) := by
    rw [mul_assoc]
    exact mul_le_mul hK₀ h₄ (by positivity) (by positivity)
  have h₈ : c k ^ 2 / C / (2 * M) * (M * S) = S * (c k ^ 2 / C) / 2 := by field_simp
  have h₉ : 0 < S * (c k ^ 2 / C) := by positivity
  linarith

theorem sum_extend_smul {V : Type*} [AddCommMonoid V] [Module ℝ V] {R : Finset (Fin N)}
    {s : Finset R} {w : R → ℝ} (f : Fin N → V) :
    ∑ j, (if hj : j ∈ R then if ⟨j, hj⟩ ∈ s then w ⟨j, hj⟩ else 0 else 0 : ℝ) • f j =
      ∑ j ∈ s, w j • f j := by
  rw [← Finset.sum_subset (Finset.subset_univ R) fun j _ hj => by rw [dif_neg hj, zero_smul],
    ← Finset.sum_coe_sort]
  simp only [Finset.coe_mem, dif_pos, Subtype.coe_eta, ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Any of the linear functions but one are independent. -/
theorem IsDual.affineIndependent_apply {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ}
    {a : Fin N → E →L[ℝ] ℝ} (h : IsDual p Q c a) :
    ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => a j := by
  classical
  obtain ⟨K₀, hK₀, hK⟩ := h.toIsRelation.exists_bound
  intro i hi
  refine affineIndependent_iff.2 fun s w hw₀ hw => ?_
  let e : Fin N → ℝ := fun j =>
    if hj : j ∈ Q.erase i then if ⟨j, hj⟩ ∈ s then w ⟨j, hj⟩ else 0 else 0
  have he : ∀ j : Q.erase i, e j = if j ∈ s then w j else 0 := fun j => dif_pos j.2
  have he' : ∀ j ∉ Q.erase i, e j = 0 := fun j hj => dif_neg hj
  have heQ : ∀ j ∉ Q, e j = 0 := fun j hj => he' j fun h => hj (Finset.mem_of_mem_erase h)
  have he₀ : ∑ j, e j = 0 := by
    have := sum_extend_smul (s := s) (w := w) fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one, hw₀] at this
    exact this
  have hea : ∑ j, e j • a j = 0 := (sum_extend_smul a).trans hw
  by_cases hne : e = 0
  · intro j hj
    have := he j
    rw [if_pos hj, hne] at this
    exact this.symm
  · exfalso
    have h₁ := hK 0 le_rfl hK₀.le e hne heQ ⟨i, hi, he' i fun h => Finset.ne_of_mem_erase h rfl⟩
    have h₂ : ∑ j, e j * a j (∑ k, e k • p k) = 0 := by
      have := congrArg (fun f : E →L[ℝ] ℝ => f (∑ k, e k • p k)) hea
      simpa only [_root_.sum_apply, smul_apply, smul_eq_mul, zero_apply] using this
    have h₃ : ∀ j, e j * a j (∑ k, e k • p k) =
        e j ^ 2 - (∑ k, e k * c k) / (∑ k, c k ^ 2) * (e j * c j) := fun j => by
      rw [h.apply_sum_smul heQ he₀]; ring
    rw [Finset.sum_congr rfl fun j _ => h₃ j, Finset.sum_sub_distrib, ← Finset.mul_sum] at h₂
    rw [zero_mul, zero_mul] at h₁
    apply h₁.ne'
    rw [← h₂]
    ring

/-! ### Growth of largest and smallest functions -/

/-- Along the vector `u` the function `f` grows near `x` with a speed between `l` and `r`. -/
def GrowsIn (f : E → ℝ) (x u : E) (l r : ℝ) : Prop :=
  ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, f (q.1 + q.2 • u) - f q.1 ∈ Icc (q.2 * l) (q.2 * r)

section GrowsIn

variable {f g : E → ℝ} {x u : E} {l r : ℝ}

theorem tendsto_add_smul (x u : E) :
    Tendsto (fun q : E × ℝ => q.1 + q.2 • u) (𝓝 (x, 0)) (𝓝 x) := by
  have : Continuous fun q : E × ℝ => q.1 + q.2 • u := by fun_prop
  simpa using this.tendsto (x, 0)

omit [NormedSpace ℝ E] in
theorem prod_le_nhds (x : E) : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, 0) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono le_rfl nhdsWithin_le_nhds

theorem GrowsIn.mono {l' r' : ℝ} (h : GrowsIn f x u l r) (hl : l' ≤ l) (hr : r ≤ r') :
    GrowsIn f x u l' r' := by
  have h₀ : ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, 0 < q.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h, h₀] with q hq hq₀
  exact ⟨(mul_le_mul_of_nonneg_left hl hq₀.le).trans hq.1,
    hq.2.trans (mul_le_mul_of_nonneg_left hr hq₀.le)⟩

theorem GrowsIn.congr (h : GrowsIn f x u l r) (hfg : f =ᶠ[𝓝 x] g) : GrowsIn g x u l r := by
  filter_upwards [h, tendsto_fst.eventually hfg,
    ((tendsto_add_smul x u).mono_left (prod_le_nhds x)).eventually hfg] with q hq h₁ h₂
  rwa [← h₁, ← h₂]

/-- The larger one of two functions grows as those do that are largest. -/
theorem GrowsIn.max (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h₁ : g x ≤ f x → GrowsIn f x u l r) (h₂ : f x ≤ g x → GrowsIn g x u l r) :
    GrowsIn (fun z => max (f z) (g z)) x u l r := by
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · refine (h₂ h.le).congr ?_
    filter_upwards [hf.eventually_lt hg h] with z hz
    exact (max_eq_right hz.le).symm
  · filter_upwards [h₁ h.ge, h₂ h.le] with q hq hq'
    simp only [mem_Icc] at hq hq' ⊢
    constructor
    · rcases max_cases (f q.1) (g q.1) with h | h
      · linarith [le_max_left (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u))]
      · linarith [le_max_right (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u))]
    · rcases max_cases (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u)) with h | h
      · linarith [le_max_left (f q.1) (g q.1)]
      · linarith [le_max_right (f q.1) (g q.1)]
  · refine (h₁ h.le).congr ?_
    filter_upwards [hg.eventually_lt hf h] with z hz
    exact (max_eq_left hz.le).symm

/-- The smaller one of two functions grows as those do that are smallest. -/
theorem GrowsIn.min (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h₁ : f x ≤ g x → GrowsIn f x u l r) (h₂ : g x ≤ f x → GrowsIn g x u l r) :
    GrowsIn (fun z => min (f z) (g z)) x u l r := by
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · refine (h₁ h.le).congr ?_
    filter_upwards [hf.eventually_lt hg h] with z hz
    exact (min_eq_left hz.le).symm
  · filter_upwards [h₁ h.le, h₂ h.ge] with q hq hq'
    simp only [mem_Icc] at hq hq' ⊢
    constructor
    · rcases min_cases (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u)) with h | h
      · linarith [min_le_left (f q.1) (g q.1)]
      · linarith [min_le_right (f q.1) (g q.1)]
    · rcases min_cases (f q.1) (g q.1) with h | h
      · linarith [min_le_left (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u))]
      · linarith [min_le_right (f (q.1 + q.2 • u)) (g (q.1 + q.2 • u))]
  · refine (h₂ h.le).congr ?_
    filter_upwards [hg.eventually_lt hf h] with z hz
    exact (min_eq_right hz.le).symm

theorem growsIn_of_lipschitzWith {K : NNReal} (hf : LipschitzWith K f) :
    GrowsIn f x u (-(K * ‖u‖)) (K * ‖u‖) := by
  have h₀ : ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, 0 < q.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h₀] with q hq
  have := hf.dist_le_mul (q.1 + q.2 • u) q.1
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hq.le,
    abs_le] at this
  constructor <;> nlinarith [this.1, this.2]

theorem growsIn_of_eventually (h : ∀ᶠ q : E × ℝ in 𝓝 (x, 0), f (q.1 + q.2 • u) = f q.1 + q.2 * r) :
    GrowsIn f x u r r := by
  filter_upwards [prod_le_nhds x h] with q hq
  rw [hq, add_sub_cancel_left]
  exact ⟨le_rfl, le_rfl⟩

end GrowsIn

/-! ### Ends of the segments of weights -/

/-- The weights `m z + f z • c` are the last ones in the direction `-c` whose coordinates with
positive `c i` are not negative. -/
structure IsEnd (m : E → Fin N → ℝ) (c : Fin N → ℝ) (f : E → ℝ) : Prop where
  nonneg : ∀ z i, 0 < c i → 0 ≤ m z i + f z * c i
  exists_eq_zero : ∀ z, ∃ i, 0 < c i ∧ m z i + f z * c i = 0

/-- The end of the segment moves along a vector at the speed `r` if its vanishing coordinates do. -/
theorem IsEnd.eventually_add {m : E → Fin N → ℝ} {c : Fin N → ℝ} {f : E → ℝ} (hf : IsEnd m c f)
    (hfc : Continuous f) (hm : ∀ i, Continuous fun z => m z i) {x u : E} {a : Fin N → ℝ}
    (ha : ∀ y (t : ℝ) i, m (y + t • u) i = m y i + t * a i) {r : ℝ}
    (hr : ∀ i, 0 < c i → m x i + f x * c i = 0 → a i = -r * c i) :
    ∀ᶠ q : E × ℝ in 𝓝 (x, 0), f (q.1 + q.2 • u) = f q.1 + q.2 * r := by
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ i, m y i + f y * c i = 0 → m x i + f x * c i = 0 := by
    refine eventually_all.2 fun i => ?_
    by_cases h : m x i + f x * c i = 0
    · exact .of_forall fun _ _ => h
    · have : Continuous fun y => m y i + f y * c i := (hm i).add (hfc.mul continuous_const)
      filter_upwards [this.continuousAt.eventually_ne h] with y hy hy'
      exact (hy hy').elim
  have h₂ : Tendsto (fun q : E × ℝ => q.1) (𝓝 (x, 0)) (𝓝 x) := continuous_fst.tendsto (x, (0 : ℝ))
  filter_upwards [h₂.eventually h₁, (tendsto_add_smul x u).eventually h₁] with q hq hq'
  obtain ⟨i, hi, hi₀⟩ := hf.exists_eq_zero (q.1 + q.2 • u)
  obtain ⟨j, hj, hj₀⟩ := hf.exists_eq_zero q.1
  have h₃ := hr i hi (hq' i hi₀)
  have h₄ := hr j hj (hq j hj₀)
  have h₅ := hf.nonneg q.1 i hi
  have h₆ := hf.nonneg (q.1 + q.2 • u) j hj
  rw [ha, h₃] at hi₀
  rw [ha, h₄] at h₆
  apply le_antisymm
  · refine le_of_mul_le_mul_right ?_ hi
    linarith
  · refine le_of_mul_le_mul_right ?_ hj
    linarith

omit [NormedSpace ℝ E] in
/-- Ends exist. -/
theorem exists_isEnd {m : E → Fin N → ℝ} {c : Fin N → ℝ}
    (hm : ∀ i, ∃ K, LipschitzWith K fun z => m z i) (hc : ∃ i, 0 < c i) :
    ∃ f, (∃ K, LipschitzWith K f) ∧ IsEnd m c f := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun i => 0 < c i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by simpa [s] using hi⟩
  let g : Fin N → E → ℝ := fun i z => -(c i)⁻¹ * m z i
  refine ⟨s.sup' hs g, ?_, fun z i hi => ?_, fun z => ?_⟩
  · refine Finset.sup'_induction hs g (p := fun f => ∃ K, LipschitzWith K f) ?_ fun i _ => ?_
    · rintro f ⟨K, hf⟩ f' ⟨K', hf'⟩
      exact ⟨_, hf.max hf'⟩
    · obtain ⟨K, hK⟩ := hm i
      exact ⟨_, ((-(c i)⁻¹) • ContinuousLinearMap.id ℝ ℝ).lipschitz.comp hK⟩
  · have h₁ : g i z ≤ s.sup' hs g z := by
      rw [Finset.sup'_apply]
      exact Finset.le_sup' (fun i => g i z) (by simpa [s] using hi)
    have h₂ : g i z * c i = -m z i := by
      simp only [g]
      field_simp
    nlinarith
  · obtain ⟨i, hi, hi'⟩ := s.exists_mem_eq_sup' hs fun i => g i z
    have hi₀ : 0 < c i := by simpa [s] using hi
    refine ⟨i, hi₀, ?_⟩
    rw [Finset.sup'_apply, hi']
    simp only [g]
    field_simp
    ring

end DefectTQFT.Linear
