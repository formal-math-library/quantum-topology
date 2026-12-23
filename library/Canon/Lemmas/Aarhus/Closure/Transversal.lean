/-
Making a closure picture cross the faces of the box transversally.
-/
import Canon.Lemmas.Aarhus.Closure.Picture
import Canon.Lemmas.Tangle.JunctionTilt

/-!
# Transversal closure pictures

At the two ends of its part in the box a curve of a closure picture goes downwards, possibly with
horizontal velocity in the plane `y = 0`. A small shear `(x, y, z) ↦ (x, y, z + l g)`, where `g`
is near each of these points a multiple of `x - p i` that decreases along the curve, makes the
crossings transversal and changes neither of the two defining conditions.

* `Aarhus.Closure.IsClosurePicture.exists_transversal`: the sheared picture.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- The height of a curve. -/
def height (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ := (γ t).2.2

theorem contDiff_height {γ : ℝ → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (height γ) :=
  (contDiff_snd.comp contDiff_snd).comp h

/-- The velocity of the height is the height of the velocity. -/
theorem deriv_height {γ : ℝ → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (height γ) t = (deriv γ t).2.2 :=
  (TangleB.hasDerivAt_coords ((h.differentiable (by simp)) t).hasDerivAt).2.2.deriv

/-- A function with negative right derivative bound stays below zero: if `Z` and `G` vanish at `τ`,
`Z` is negative just after `τ`, the derivative of `G` is nonpositive and one of the two derivatives
is negative, then `Z + u G` is negative just after `τ` for all `u` of `[0, 1]`. -/
theorem eventually_add_mul_neg {Z G : ℝ → ℝ} {τ z' g' : ℝ} (hZ : HasDerivAt Z z' τ)
    (hG : HasDerivAt G g' τ) (hZ0 : Z τ = 0) (hG0 : G τ = 0) (hg : g' ≤ 0)
    (hne : z' < 0 ∨ g' < 0) (hneg : ∀ᶠ t in 𝓝[>] τ, Z t < 0) :
    ∀ᶠ t in 𝓝[>] τ, ∀ u ∈ Icc (0 : ℝ) 1, Z t + u * G t < 0 := by
  have hsG := (hasDerivAt_iff_tendsto_slope.1 hG).mono_left (nhdsGT_le_nhdsNE τ)
  rcases hne with hz | hg'
  · have hsZ := (hasDerivAt_iff_tendsto_slope.1 hZ).mono_left (nhdsGT_le_nhdsNE τ)
    filter_upwards [hsZ.eventually_lt_const (show z' < z' / 2 by linarith),
      hsG.eventually_lt_const (show g' < -z' / 4 by linarith),
      self_mem_nhdsWithin] with t h1 h2 ht u hu
    have hd : 0 < t - τ := sub_pos.2 ht
    rw [slope_def_field, hZ0, sub_zero, div_lt_iff₀ hd] at h1
    rw [slope_def_field, hG0, sub_zero, div_lt_iff₀ hd] at h2
    nlinarith [mul_le_mul_of_nonneg_left h2.le hu.1,
      mul_nonneg (sub_nonneg.2 hu.2) (mul_nonneg (neg_nonneg.2 hz.le) hd.le),
      mul_pos (neg_pos.2 hz) hd]
  · filter_upwards [hsG.eventually_lt_const hg', hneg, self_mem_nhdsWithin]
      with t h1 h2 ht u hu
    rw [slope_def_field, hG0, sub_zero, div_lt_iff₀ (sub_pos.2 ht), zero_mul] at h1
    nlinarith [hu.1]

/-- The same before `τ`, with positive values. -/
theorem eventually_add_mul_pos {Z G : ℝ → ℝ} {τ z' g' : ℝ} (hZ : HasDerivAt Z z' τ)
    (hG : HasDerivAt G g' τ) (hZ0 : Z τ = 0) (hG0 : G τ = 0) (hg : g' ≤ 0)
    (hne : z' < 0 ∨ g' < 0) (hpos : ∀ᶠ t in 𝓝[<] τ, 0 < Z t) :
    ∀ᶠ t in 𝓝[<] τ, ∀ u ∈ Icc (0 : ℝ) 1, 0 < Z t + u * G t := by
  have e : 2 * τ - τ = τ := by ring
  have hr : ∀ (F : ℝ → ℝ) (f' : ℝ), HasDerivAt F f' τ →
      HasDerivAt (fun t => -F (2 * τ - t)) f' τ := fun F f' hF => by
    have h1 := (e.symm ▸ hF : HasDerivAt F f' (2 * τ - τ)).comp_const_sub (2 * τ) τ
    simpa using h1.fun_neg
  have hmap : ∀ {l : Filter ℝ}, l ≤ 𝓝 τ → Tendsto (fun t => 2 * τ - t) l (𝓝 τ) := fun hl =>
    ((continuous_const.sub continuous_id).tendsto' τ τ e).mono_left hl
  have htoR : Tendsto (fun t => 2 * τ - t) (𝓝[<] τ) (𝓝[>] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨hmap nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : t < τ) => show τ < 2 * τ - t by linarith⟩
  have htoL : Tendsto (fun t => 2 * τ - t) (𝓝[>] τ) (𝓝[<] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨hmap nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : τ < t) => show 2 * τ - t < τ by linarith⟩
  have h := htoR.eventually (eventually_add_mul_neg (hr Z z' hZ) (hr G g' hG)
    (by rw [e, hZ0, neg_zero]) (by rw [e, hG0, neg_zero]) hg hne
    ((htoL.eventually hpos).mono fun t ht => neg_lt_zero.2 ht))
  filter_upwards [h] with t ht u hu
  have := ht u hu
  simp only [sub_sub_cancel] at this
  linarith

/-- The horizontal velocity across the plane vanishes at the two crossings. -/
theorem IsClosurePicture.deriv_y_eq_zero {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}
    {a b : Fin n → ℝ} (hP : IsClosurePicture p h γ a b) (i : Fin n) :
    (deriv (γ i) (a i)).2.1 = 0 ∧ (deriv (γ i) (b i)).2.1 = 0 := by
  have hc := hP.isLink.contDiff i
  have hcont : Continuous fun t => (deriv (γ i) t).2.1 :=
    continuous_fst.comp (continuous_snd.comp (hc.continuous_deriv (by simp)))
  have hz : EqOn (fun t => (deriv (γ i) t).2.1) (fun _ => 0) (Ioo (b i) (a i + 2 * π)) := by
    intro t ht
    have hd := (TangleB.hasDerivAt_coords ((hc.differentiable (by simp)) t).hasDerivAt).2.1
    have hev : (fun s => (γ i s).2.1) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hP.outside i s hs).1
    exact hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const t 0))
  have hz' := hz.closure hcont continuous_const
  rw [closure_Ioo (hP.b_lt i).ne] at hz'
  refine ⟨?_, hz' (left_mem_Icc.2 (hP.b_lt i).le)⟩
  rw [← deriv_periodic (hP.isLink.periodic i) (a i)]
  exact hz' (right_mem_Icc.2 (hP.b_lt i).le)

namespace IsClosurePicture

variable {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {a b : Fin n → ℝ}

/-- Near a crossing the curve lies over the open segment `0 < x < 1`. -/
theorem eventually_fst_mem (hP : IsClosurePicture p h γ a b) (i : Fin n) {τ : ℝ} {z : ℝ}
    (hτ : γ i τ = (p i, 0, z)) : ∀ᶠ t in 𝓝 τ, (γ i t).1 ∈ Ioo (0 : ℝ) 1 :=
  (continuous_fst.comp (hP.isLink.contDiff i).continuous).continuousAt.eventually_mem
    (Ioo_mem_nhds (show 0 < (γ i τ).1 by rw [hτ]; exact (hP.mem i).1)
      (show (γ i τ).1 < 1 by rw [hτ]; exact (hP.mem i).2))

/-- A closure picture is isotopic to one that crosses the faces of the box transversally. -/
theorem exists_transversal (hP : IsClosurePicture p h γ a b) :
    ∃ (γ' : Fin n → ℝ → ℝ × ℝ × ℝ) (hP' : IsClosurePicture p h γ' a b),
      hP.tangle.FixedEndIsotopic hP'.tangle ∧ CurveIsotopic γ γ' ∧
        ∀ i, deriv (height (γ' i)) (a i) < 0 ∧ deriv (height (γ' i)) (b i) < 0 := by
  classical
  set E : Fin n × Bool → ℝ × ℝ × ℝ := fun e => bif e.2 then (p e.1, 0, 0) else (p e.1, 0, h) with hE
  set τ : Fin n × Bool → ℝ := fun e => bif e.2 then b e.1 else a e.1 with hτ
  have hEτ : ∀ e, γ e.1 (τ e) = E e := by
    rintro ⟨i, _ | _⟩
    exacts [hP.top i, hP.bottom i]
  have hEinj : Injective E := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ he <;> simp only [hE, cond_false, cond_true, Prod.mk.injEq] at he
    · rw [hP.inj he.1]
    · exact absurd he.2.2 hP.height_pos.ne'
    · exact absurd he.2.2.symm hP.height_pos.ne'
    · rw [hP.inj he.1]
  obtain ⟨g, hg, ⟨C, hC, hgC⟩, hgE, hgd⟩ := TangleB.exists_linearField hEinj
    fun e => (-(deriv (γ e.1) (τ e)).1, 0)
  set Z : Fin n → ℝ → ℝ := fun i => height (γ i) with hZ
  set G : Fin n → ℝ → ℝ := fun i t => g (γ i t) with hG
  have hγd : ∀ i t, HasDerivAt (γ i) (deriv (γ i) t) t := fun i t =>
    (((hP.isLink.contDiff i).differentiable (by simp)) t).hasDerivAt
  have hZd : ∀ i t, HasDerivAt (Z i) (deriv (γ i) t).2.2 t := fun i t =>
    (TangleB.hasDerivAt_coords (hγd i t)).2.2
  have hGd : ∀ i t, HasDerivAt (G i) (fderiv ℝ g (γ i t) (deriv (γ i) t)) t := fun i t =>
    ((hg.differentiable (by simp)) (γ i t)).hasFDerivAt.comp_hasDerivAt t (hγd i t)
  have hGend : ∀ e, fderiv ℝ g (γ e.1 (τ e)) (deriv (γ e.1) (τ e)) =
      -(deriv (γ e.1) (τ e)).1 ^ 2 := fun e => by
    rw [← (hGd e.1 (τ e)).deriv, hgd e (γ e.1) (τ e) (hγd e.1 (τ e)).differentiableAt (hEτ e)]
    ring
  -- going downwards at the crossings
  have hzle : ∀ i, (deriv (γ i) (a i)).2.2 ≤ 0 ∧ (deriv (γ i) (b i)).2.2 ≤ 0 := by
    intro i
    constructor
    · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hZd i (a i))).mono_left
        (nhdsGT_le_nhdsNE _)) ?_
      filter_upwards [Ioo_mem_nhdsGT (hP.a_lt_b i)] with t ht
      rw [slope_def_field]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.2 ht.1).le
      obtain ⟨-, -, -, -, -, h6⟩ := hP.inside i t ht
      simp only [hZ, height, hP.top i]
      linarith
    · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hZd i (b i))).mono_left
        (nhdsLT_le_nhdsNE _)) ?_
      filter_upwards [Ioo_mem_nhdsLT (hP.a_lt_b i)] with t ht
      rw [slope_def_field]
      refine div_nonpos_of_nonneg_of_nonpos ?_ (sub_neg.2 ht.2).le
      obtain ⟨-, -, -, -, h5, -⟩ := hP.inside i t ht
      simp only [hZ, height, hP.bottom i]
      linarith
  have hsign : ∀ e, fderiv ℝ g (γ e.1 (τ e)) (deriv (γ e.1) (τ e)) ≤ 0 ∧
      ((deriv (γ e.1) (τ e)).2.2 < 0 ∨ fderiv ℝ g (γ e.1 (τ e)) (deriv (γ e.1) (τ e)) < 0) := by
    intro e
    rw [hGend e]
    refine ⟨neg_nonpos.2 (sq_nonneg _), ?_⟩
    have hle : (deriv (γ e.1) (τ e)).2.2 ≤ 0 := by
      obtain ⟨i, _ | _⟩ := e
      exacts [(hzle i).1, (hzle i).2]
    have hy : (deriv (γ e.1) (τ e)).2.1 = 0 := by
      obtain ⟨i, _ | _⟩ := e
      exacts [(hP.deriv_y_eq_zero i).1, (hP.deriv_y_eq_zero i).2]
    by_cases hx : (deriv (γ e.1) (τ e)).1 = 0
    · exact Or.inl (hle.lt_of_ne fun hz => hP.isLink.deriv_ne e.1 (τ e)
        (Prod.ext hx (Prod.ext hy hz)))
    · exact Or.inr (neg_lt_zero.2 (sq_pos_of_ne_zero hx))
  have hGz : ∀ e, G e.1 (τ e) = 0 := fun e => by simp only [hG, hEτ, hgE]
  -- near the crossings
  have hbR : ∀ i, ∀ᶠ t in 𝓝[>] b i, ∀ u ∈ Icc (0 : ℝ) 1, Z i t + u * G i t < 0 := by
    intro i
    refine eventually_add_mul_neg (hZd i (b i)) (hGd i (b i))
      (by simp [hZ, height, hP.bottom]) (hGz (i, true)) (hsign (i, true)).1 (hsign (i, true)).2 ?_
    filter_upwards [Ioo_mem_nhdsGT (hP.b_lt i),
      (hP.eventually_fst_mem i (hP.bottom i)).filter_mono nhdsWithin_le_nhds,
      ((hZd i (b i)).continuousAt.eventually_lt_const
        (show Z i (b i) < h by simp [hZ, height, hP.bottom, hP.height_pos])).filter_mono
        nhdsWithin_le_nhds] with t ht hx hz
    by_contra hcon
    exact (hP.outside i t ht).2 ⟨Ioo_subset_Icc_self hx, not_lt.1 hcon, hz.le⟩
  have hbL : ∀ i, ∀ᶠ t in 𝓝[<] b i, ∀ u ∈ Icc (0 : ℝ) 1, 0 < Z i t + u * G i t := by
    intro i
    refine eventually_add_mul_pos (hZd i (b i)) (hGd i (b i))
      (by simp [hZ, height, hP.bottom]) (hGz (i, true)) (hsign (i, true)).1 (hsign (i, true)).2 ?_
    filter_upwards [Ioo_mem_nhdsLT (hP.a_lt_b i)] with t ht
    exact (hP.inside i t ht).2.2.2.2.1
  have hZa : ∀ i, HasDerivAt (fun t => Z i t - h) (deriv (γ i) (a i)).2.2 (a i) :=
    fun i => (hZd i (a i)).sub_const h
  have haR : ∀ i, ∀ᶠ t in 𝓝[>] a i, ∀ u ∈ Icc (0 : ℝ) 1, Z i t - h + u * G i t < 0 := by
    intro i
    refine eventually_add_mul_neg (hZa i) (hGd i (a i))
      (by simp [hZ, height, hP.top]) (hGz (i, false)) (hsign (i, false)).1 (hsign (i, false)).2 ?_
    filter_upwards [Ioo_mem_nhdsGT (hP.a_lt_b i)] with t ht
    exact sub_neg.2 (hP.inside i t ht).2.2.2.2.2
  have haL : ∀ i, ∀ᶠ t in 𝓝[<] a i, ∀ u ∈ Icc (0 : ℝ) 1, 0 < Z i t - h + u * G i t := by
    intro i
    refine eventually_add_mul_pos (hZa i) (hGd i (a i))
      (by simp [hZ, height, hP.top]) (hGz (i, false)) (hsign (i, false)).1 (hsign (i, false)).2 ?_
    filter_upwards [Ioo_mem_nhdsLT (show b i - 2 * π < a i by linarith [hP.b_lt i]),
      (hP.eventually_fst_mem i (hP.top i)).filter_mono nhdsWithin_le_nhds,
      ((hZd i (a i)).continuousAt.eventually_const_lt
        (show 0 < Z i (a i) by simp [hZ, height, hP.top, hP.height_pos])).filter_mono
        nhdsWithin_le_nhds] with t ht hx hz
    have ho := hP.outside i (t + 2 * π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hP.isLink.periodic i t] at ho
    by_contra hcon
    exact ho.2 ⟨Ioo_subset_Icc_self hx, hz.le, sub_nonpos.1 (not_lt.1 hcon)⟩
  -- away from the crossings
  have hcZ : ∀ i, Continuous (Z i) := fun i =>
    (contDiff_height (hP.isLink.contDiff i)).continuous
  have hcG : ∀ i, Continuous (G i) := fun i => hg.continuous.comp (hP.isLink.contDiff i).continuous
  have hcS : ∀ i, Continuous fun q : ℝ × ℝ => Z i q.2 + q.1 * G i q.2 := fun i =>
    ((hcZ i).comp continuous_snd).add (continuous_fst.mul ((hcG i).comp continuous_snd))
  have hkey : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ i,
      (∀ t ∈ Ioo (a i) (b i), l ∈ Icc (0 : ℝ) 1 →
        Z i t + l * G i t ∈ Ioo 0 h) ∧
      ∀ t ∈ Ioo (b i) (a i + 2 * π), l ∈ Icc (0 : ℝ) 1 →
        ¬((γ i t).1 ∈ Icc 0 1 ∧ Z i t + l * G i t ∈ Icc 0 h) := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨u₁, hu₁, hu₁'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (haR i)
    obtain ⟨u₂, hu₂, hu₂'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hbL i)
    obtain ⟨u₃, hu₃, hu₃'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hbR i)
    obtain ⟨u₄, hu₄, hu₄'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (haL i)
    rw [mem_Ioi] at hu₁ hu₃
    rw [mem_Iio] at hu₂ hu₄
    have hlow : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ t ∈ Icc (max (a i) u₁) (b i), Z i t + l * G i t < h := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine (hcS i).continuousAt.eventually_lt_const ?_
      simp only [zero_mul, add_zero]
      rcases ht.2.eq_or_lt with rfl | htb
      · simp [hZ, height, hP.bottom, hP.height_pos]
      · exact (hP.inside i t ⟨hu₁.trans_le ((le_max_right _ _).trans ht.1), htb⟩).2.2.2.2.2
    have hhigh : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ t ∈ Icc (a i) (min (b i) u₂), 0 < Z i t + l * G i t := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine (hcS i).continuousAt.eventually_const_lt ?_
      simp only [zero_mul, add_zero]
      rcases ht.1.eq_or_lt with rfl | hta
      · simp [hZ, height, hP.top, hP.height_pos]
      · exact (hP.inside i t ⟨hta, (ht.2.trans (min_le_right _ _)).trans_lt hu₂⟩).2.2.2.2.1
    have hout : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ t ∈ Icc u₃ (u₄ + 2 * π) ∩ Icc (b i) (a i + 2 * π),
        ¬((γ i t).1 ∈ Icc 0 1 ∧ Z i t + l * G i t ∈ Icc 0 h) := by
      refine (isCompact_Icc.inter isCompact_Icc).eventually_forall_of_forall_eventually
        fun t ht => ?_
      have hopen : IsOpen {q : ℝ × ℝ |
          ¬((γ i q.2).1 ∈ Icc 0 1 ∧ Z i q.2 + q.1 * G i q.2 ∈ Icc 0 h)} :=
        ((isClosed_Icc.preimage (continuous_fst.comp
          ((hP.isLink.contDiff i).continuous.comp continuous_snd))).inter
          (isClosed_Icc.preimage (hcS i))).isOpen_compl
      refine hopen.mem_nhds (show ¬_ from ?_)
      simp only [zero_mul, add_zero]
      exact (hP.outside i t ⟨hu₃.trans_le ht.1.1, by linarith [ht.1.2]⟩).2
    filter_upwards [hlow, hhigh, hout] with l h1 h2 h3
    refine ⟨fun t ht hl => ⟨?_, ?_⟩, fun t ht hl hcon => ?_⟩
    · by_cases htu : t ≤ min (b i) u₂
      · exact h2 t ⟨ht.1.le, htu⟩
      · exact hu₂' ⟨by
          rcases min_lt_iff.1 (not_le.1 htu) with h' | h'
          exacts [absurd ht.2 h'.le.not_gt, h'], ht.2⟩ l hl
    · by_cases htu : max (a i) u₁ ≤ t
      · exact h1 t ⟨htu, ht.2.le⟩
      · refine sub_neg.1 ?_
        rw [add_sub_right_comm]
        exact hu₁' ⟨ht.1, by
          rcases lt_max_iff.1 (not_le.1 htu) with h' | h'
          exacts [absurd ht.1 h'.le.not_gt, h']⟩ l hl
    · by_cases hl3 : t < u₃
      · exact absurd (hu₃' ⟨ht.1, hl3⟩ l hl) (not_lt.2 hcon.2.1)
      · by_cases hl4 : u₄ + 2 * π < t
        · have := hu₄' (show t - 2 * π ∈ Ioo u₄ (a i) from
            ⟨by linarith, by linarith [ht.2]⟩) l hl
          have e1 : γ i (t - 2 * π) = γ i t := (hP.isLink.periodic i).sub_eq t
          simp only [hZ, hG, height, e1] at this hcon
          linarith [hcon.2.2]
        · exact h3 t ⟨⟨not_lt.1 hl3, not_lt.1 hl4⟩, ⟨ht.1.le, ht.2.le⟩⟩ hcon
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hkey
  obtain ⟨l, hl0, hlε, hl1, hlC⟩ : ∃ l : ℝ, 0 < l ∧ l < ε ∧ l ≤ 1 ∧ l * C < 1 := by
    refine ⟨min (ε / 2) (1 / (C + 1)), by positivity, (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans (by rw [div_le_one (by linarith)]; linarith), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  set Γ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ :=
    fun u i t => ((γ i t).1, (γ i t).2.1, Z i t + u * l * G i t) with hΓ
  have hΓc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    (contDiff_fst.comp ((hP.isLink.contDiff i).comp contDiff_snd)).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp ((hP.isLink.contDiff i).comp contDiff_snd))).prodMk
        (((contDiff_height (hP.isLink.contDiff i)).comp contDiff_snd).add
          ((contDiff_fst.mul contDiff_const).mul
            ((hg.comp (hP.isLink.contDiff i)).comp contDiff_snd))))
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, u * l ∈ Icc (0 : ℝ) 1 ∧ u * l * C < 1 := fun u hu =>
    ⟨⟨mul_nonneg hu.1 hl0.le, mul_le_one₀ hu.2 hl0.le hl1⟩,
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl0.le hu.2) hC).trans_lt hlC⟩
  have hpic : ∀ u ∈ Icc (0 : ℝ) 1, IsClosurePicture p h (Γ u) a b := by
    intro u hu
    obtain ⟨hul, hulC⟩ := hmem u hu
    have hk := hball (show dist (u * l) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hul.1]
      exact (mul_le_of_le_one_left hl0.le hu.2).trans_lt hlε)
    refine ⟨⟨fun i => (hΓc i).comp (contDiff_const.prodMk contDiff_id),
      fun i t => by simp only [hΓ, hZ, hG, height, hP.isLink.periodic i t], fun i t hd => ?_,
      fun i j s t he => ?_⟩, hP.height_pos, hP.inj, hP.mem, hP.a_lt_b, hP.b_lt,
      fun i => by simp [hΓ, hZ, hG, height, hP.top, show g (p i, 0, h) = 0 from hgE (i, false)],
      fun i => by simp [hΓ, hZ, hG, height, hP.bottom, show g (p i, 0, 0) = 0 from hgE (i, true)],
      fun i t ht => ?_, fun i t ht => ?_⟩
    · have hD : HasDerivAt (Γ u i) ((deriv (γ i) t).1, (deriv (γ i) t).2.1,
          (deriv (γ i) t).2.2 + u * l * fderiv ℝ g (γ i t) (deriv (γ i) t)) t :=
        ((TangleB.hasDerivAt_coords (hγd i t)).1).prodMk
          ((TangleB.hasDerivAt_coords (hγd i t)).2.1.prodMk
            ((hZd i t).add ((hGd i t).const_mul (u * l))))
      rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
      obtain ⟨h1, h2, h3⟩ := hd
      simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
      refine hP.isLink.deriv_ne i t (Prod.ext h1 (Prod.ext h2 ?_))
      have hn : ‖fderiv ℝ g (γ i t)‖ ≤ C.toNNReal := norm_fderiv_le_of_lipschitz ℝ
        (LipschitzWith.of_dist_le_mul fun x y => by
          rw [Real.coe_toNNReal C hC, Real.dist_eq]; exact hgC x y)
      rw [Real.coe_toNNReal C hC] at hn
      have hv : ‖deriv (γ i) t‖ = |(deriv (γ i) t).2.2| := by
        rw [Prod.norm_def, Prod.norm_def, h1, h2]
        simp [Real.norm_eq_abs]
      have hle := ((fderiv ℝ g (γ i t)).le_opNorm (deriv (γ i) t)).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      rw [hv, Real.norm_eq_abs] at hle
      have hz : |(deriv (γ i) t).2.2| = u * l * |fderiv ℝ g (γ i t) (deriv (γ i) t)| := by
        rw [eq_neg_of_add_eq_zero_left h3, abs_neg, abs_mul, abs_of_nonneg hul.1]
      have : |(deriv (γ i) t).2.2| ≤ u * l * C * |(deriv (γ i) t).2.2| :=
        hz.le.trans ((mul_le_mul_of_nonneg_left hle hul.1).trans_eq (by ring))
      exact abs_eq_zero.1 (by nlinarith [abs_nonneg (deriv (γ i) t).2.2])
    · simp only [hΓ, hZ, hG, height, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      refine hP.isLink.injective i j s t ?_
      have hd := hgC (γ i s) (γ j t)
      have hn : dist (γ i s) (γ j t) = |(γ i s).2.2 - (γ j t).2.2| := by
        rw [Prod.dist_eq, Prod.dist_eq, h1, h2]
        simp [Real.dist_eq]
      rw [hn] at hd
      have hz : |(γ i s).2.2 - (γ j t).2.2| = u * l * |g (γ i s) - g (γ j t)| := by
        rw [show (γ i s).2.2 - (γ j t).2.2 = -(u * l * (g (γ i s) - g (γ j t))) by linarith,
          abs_neg, abs_mul, abs_of_nonneg hul.1]
      have : |(γ i s).2.2 - (γ j t).2.2| ≤ u * l * C * |(γ i s).2.2 - (γ j t).2.2| :=
        hz.le.trans ((mul_le_mul_of_nonneg_left hd hul.1).trans_eq (by ring))
      have h4 : |(γ i s).2.2 - (γ j t).2.2| = 0 := by
        nlinarith [abs_nonneg ((γ i s).2.2 - (γ j t).2.2)]
      exact Prod.ext h1 (Prod.ext h2 (sub_eq_zero.1 (abs_eq_zero.1 h4)))
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := hP.inside i t ht
      obtain ⟨h5, h6⟩ := (hk i).1 t ht hul
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · exact ⟨(hP.outside i t ht).1, (hk i).2 t ht hul⟩
  obtain ⟨hT, hI⟩ := IsClosurePicture.isotopic_of_family hΓc hpic
  have h00 : Γ 0 = γ := by
    funext i t
    simp [hΓ, hZ, height]
  have hstart : hP.tangle.IsReparam (hpic 0 ⟨le_rfl, zero_le_one⟩).tangle :=
    TangleB.isReparam_of_eqOn rfl rfl
      (fun i t _ => by simp only [IsClosurePicture.tangle_arc, h00]) fun j => j.elim0
  refine ⟨Γ 1, hpic 1 ⟨zero_le_one, le_rfl⟩, hstart.fixedEndIsotopic.trans hT, h00 ▸ hI,
    fun i => ?_⟩
  have hneg : ∀ e : Fin n × Bool, deriv (height (Γ 1 e.1)) (τ e) < 0 := by
    intro e
    have hD : HasDerivAt (height (Γ 1 e.1)) ((deriv (γ e.1) (τ e)).2.2 +
        1 * l * fderiv ℝ g (γ e.1 (τ e)) (deriv (γ e.1) (τ e))) (τ e) :=
      (hZd e.1 (τ e)).add ((hGd e.1 (τ e)).const_mul (1 * l))
    rw [hD.deriv, one_mul]
    have hle : (deriv (γ e.1) (τ e)).2.2 ≤ 0 := by
      obtain ⟨i, _ | _⟩ := e
      exacts [(hzle i).1, (hzle i).2]
    obtain ⟨h1, h2 | h2⟩ := hsign e <;> nlinarith
  exact ⟨hneg (i, false), hneg (i, true)⟩

end IsClosurePicture

end Aarhus.Closure

end
