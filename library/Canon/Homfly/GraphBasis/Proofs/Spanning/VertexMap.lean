/-
A map onto a thin slab round the standard square that straightens given graphs.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexSlab
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# A slab map for graphs over the height

Given graphs over the height that start on the bases of the standard square, there is a positive
embedding of space into a given neighbourhood of the square that fixes it and carries curves which
run straight to given places of the middle line onto the graphs, with a given slope of the
horizontal direction.  It is found for the top base first.  Near the square it squashes space and
does nothing else, so that it can be joined to a map for the bottom base, which is one for the top
base turned by half a turn.

## Main definitions

* `SkeinStructure.GraphBasis.turn`: the half turn about the middle line of the square.
* `SkeinStructure.GraphBasis.heightAt`: heights counted from the middle to both sides.

## Main results

* `SkeinStructure.GraphBasis.eventually_exists_slabMap`: graphs over the top base.
* `SkeinStructure.GraphBasis.exists_slabMap`: graphs over both bases.
-/

open RibbonGraphB Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- A step from `0` to `1` between two heights. -/
theorem exists_step {a b : ℝ} (h : a < b) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t, s t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ a, s t = 0) ∧
      ∀ t, b ≤ t → s t = 1 :=
  ⟨fun t => Real.smoothTransition ((t - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun _ ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun _ ht => Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))⟩

/-- A convex combination of two increasing families is increasing. -/
theorem strictMono_segment {n : ℕ} {p q : Fin n → ℝ} (hp : StrictMono p) (hq : StrictMono q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono fun i => p i + t * (q i - p i) := by
  intro i j hij
  have h1 := hp hij
  have h2 := hq hij
  rcases ht.1.eq_or_lt with rfl | h
  · simpa using h1
  · nlinarith [mul_pos h (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h1).le]

/-- The product with a factor in the unit interval. -/
theorem abs_mul_le_of_mem {s v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |s * v| ≤ |v| := by
  rw [abs_mul, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

/-- A squash of the line into the interval from `l` to `r` that fixes the points from `lo` to
`hi`. -/
structure IsSquash (l lo hi r : ℝ) (p : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ p
  deriv_pos : ∀ t, 0 < deriv p t
  mem : ∀ t, p t ∈ Ioo l r
  eq_self : ∀ t ∈ Icc lo hi, p t = t

/-- **The sizes.**  Near the height `2 / 3` the graphs are near their ends and the slope is
bounded; so the slab and the shifts can be taken small. -/
theorem eventually_sizes {n : ℕ} {X Y S : Fin n → ℝ → ℝ} {y₀ : Fin n → ℝ}
    (hX : ∀ i, Continuous (X i)) (hY : ∀ i, Continuous (Y i)) (hS : ∀ i, Continuous (S i))
    (hX0 : ∀ i, X i (2 / 3) = 1 / 2) (hY0 : ∀ i, Y i (2 / 3) = y₀ i) {R B κ : ℝ} (hR : 0 < R)
    (hκ : 0 < κ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ εx in 𝓝[>] (0 : ℝ), (0 < εx ∧ εx < 1 / 4) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), (0 < e ∧ e < εx ∧ e < κ ∧ n * B * (e + 2 * εx * K) < 1 ∧ n * (e + 2 * εx * K) ≤ R / 2 ∧
        εx + n * e < R) ∧ ∀ᶠ εz in 𝓝[>] (0 : ℝ), (0 < εz ∧ εz ≤ R) ∧
        ∀ ζ ∈ Icc (2 / 3 : ℝ) (2 / 3 + εz), ∀ i,
          |X i ζ - 1 / 2| < e ∧ |Y i ζ - y₀ i| < e ∧ |S i ζ| ≤ K := by
  have hK : ∀ i, ∃ K, ∀ ζ ∈ Icc (2 / 3 : ℝ) (2 / 3 + 1), |S i ζ| ≤ K := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (hS i).continuousOn
  choose K' hK' using hK
  set K := ∑ i, |K' i|
  have hsmall : ∀ c d : ℝ, 0 < d → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t < d := fun c d hd =>
    (((continuous_const_mul c).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hd
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine ⟨K, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  filter_upwards [hpos, hsmall 1 (R / 4) (by linarith),
    hsmall (n * B * 2 * K) (1 / 2) (by norm_num), hsmall (n * 2 * K) (R / 4) (by linarith),
    hsmall 1 (1 / 4) (by norm_num)] with εx hεx h1 h2 h3 h0
  refine ⟨⟨hεx, by linarith⟩, ?_⟩
  filter_upwards [hpos, hsmall 1 εx hεx, hsmall 1 κ hκ, hsmall (n * B) (1 / 2) (by norm_num),
    hsmall n (R / 4) (by linarith)] with e he h4 h5 h6 h7
  have hnear : ∀ i, ∀ᶠ ζ in 𝓝 (2 / 3 : ℝ), |X i ζ - 1 / 2| < e ∧ |Y i ζ - y₀ i| < e := fun i =>
    (((hX i).sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
      (by simpa [hX0] using he)).and
    (((hY i).sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
      (by simpa [hY0] using he))
  obtain ⟨d, hd, hdm⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (eventually_all.2 hnear)
  refine ⟨⟨he, by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  filter_upwards [hpos, hsmall 1 d hd, hsmall 1 R hR, hsmall 1 1 one_pos] with εz hεz h8 h9 h10
  refine ⟨⟨hεz, by linarith⟩, fun ζ hζ i => ?_⟩
  have hζd : ζ ∈ Metric.closedBall (2 / 3 : ℝ) d := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hζ.1, hζ.2]
  exact ⟨(hdm hζd i).1, (hdm hζd i).2, (hK' i ζ ⟨hζ.1, by linarith [hζ.2]⟩).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (K' j))
      (Finset.mem_univ i)))⟩

/-- The derivative in a horizontal direction of a map known near a point of a horizontal line. -/
theorem fderiv_apply_eq_of_line {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p v w : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (h : HasDerivAt (fun t : ℝ => F (p + t • v)) w 0) :
    fderiv ℝ F p v = w := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact (hp.comp_hasDerivAt 0 hl).unique h

/-- **A slab map for graphs over the top base.**  It squashes space into a thin slab, and below the
height `3 / 4` it does nothing else. -/
theorem eventually_exists_slabMap {n : ℕ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hxm : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (hym : ∀ i, y i ∈ Ioo (0 : ℝ) 1) {X Y S : Fin n → ℝ → ℝ}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hX0 : ∀ i, X i (2 / 3) = 1 / 2) (hX'0 : ∀ i, deriv (X i) (2 / 3) = 0)
    (hY0 : ∀ i, Y i (2 / 3) = 1 / 4 + x i / 2) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ εx in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ εz in 𝓝[>] (0 : ℝ), ∀ {A Q C : ℝ → ℝ},
      IsSquash (1 / 2 - εx) (1 / 2 - e) (1 / 2 + e) (1 / 2 + εx) A →
      IsSquash (1 / 4 - R / 2) (1 / 4) (3 / 4) (3 / 4 + R / 2) Q →
      IsSquash (1 / 3 - εz) (1 / 3) (2 / 3) (2 / 3 + εz) C →
      ∃ (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (a b σ : Fin n → ℝ → ℝ), ContDiff ℝ ∞ F ∧ Injective F ∧
        (∀ p, 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0))
          (fderiv ℝ F p (0, 0, 1))) ∧
        (∀ p, F p ∈ Metric.thickening R (RibbonDiagramB.square '' unitSquare)) ∧
        (∀ p, (F p).2.2 = C p.2.2) ∧
        (∀ p, p.2.2 ≤ 3 / 4 → F p = (A p.1, Q p.2.1, C p.2.2)) ∧
        (∀ i, ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (b i) ∧ ContDiff ℝ ∞ (σ i)) ∧
        (∀ i, a i (2 / 3) = 1 / 2 ∧ deriv (a i) (2 / 3) = 0 ∧ b i (2 / 3) = 1 / 4 + x i / 2) ∧
        (∀ i, ∀ z ∈ Icc (2 / 3 : ℝ) 2, a i z ∈ Ioo (0 : ℝ) 1 ∧ b i z ∈ Ioo (0 : ℝ) 1 ∧
          F (a i z, b i z, z) = (X i (C z), Y i (C z), C z) ∧
          fderiv ℝ F (a i z, b i z, z) (1, σ i z, 0) = (1, S i (C z), 0)) ∧
        (∀ z ∈ Icc (2 / 3 : ℝ) 2, StrictMono fun i => b i z) ∧
        ∀ i, ∀ z ∈ Icc (11 / 12 : ℝ) 2, a i z = 1 / 2 ∧ b i z = y i ∧ σ i z = 0 := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin n → ℝ, ∀ i, y₀ i = 1 / 4 + x i / 2 := ⟨_, fun _ => rfl⟩
  have hy₀s : StrictMono y₀ := fun i j h => by rw [hy₀, hy₀]; linarith [hx h]
  have hy₀m : ∀ i, y₀ i ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun i => by
    rw [hy₀]; constructor <;> linarith [(hxm i).1, (hxm i).2]
  obtain ⟨κ, β, B, hκ, -, hκi, hκij, hβ, hone⟩ := exists_bumps (d := fun i => min (x i) (1 - x i))
    hy₀s.injective fun i => lt_min (hxm i).1 (sub_pos.2 (hxm i).2)
  obtain ⟨K, hK0, hsizes⟩ := eventually_sizes (fun i => (hX i).continuous)
    (fun i => (hY i).continuous) (fun i => (hS i).continuous) hX0
    (fun i => (hY0 i).trans (hy₀ i).symm) hR hκ (B := B)
  filter_upwards [hsizes] with εx ⟨⟨hεx, hεx4⟩, hsizes⟩
  filter_upwards [hsizes] with e ⟨⟨he, heεx, heκ, hB1, hB2, hB3⟩, hsizes⟩
  filter_upwards [hsizes] with εz ⟨⟨hεz, hεzR⟩, hm⟩ A Q C ⟨hA, hA', hAm, hAid⟩ ⟨hQ, hQ', hQm, hQid⟩
    ⟨hC, hC', hCm, hCid⟩
  have hCmono := strictMono_of_deriv_pos hC'
  have hC23 : C (2 / 3) = 2 / 3 := hCid _ ⟨by norm_num, le_rfl⟩
  have hab : C (3 / 4) < C (5 / 6) := hCmono (by norm_num)
  have hbc : C (5 / 6) < C (11 / 12) := hCmono (by norm_num)
  have ha0 : 2 / 3 < C (3 / 4) := hC23 ▸ hCmono (by norm_num)
  obtain ⟨s, hs, hsm, hs0, hs1⟩ := exists_step hab
  obtain ⟨u, hu, hum, hu0, hu1⟩ := exists_step hbc
  have hphase : ∀ ζ, s ζ = 1 ∨ u ζ = 0 := fun ζ =>
    (le_total ζ (C (5 / 6))).elim (fun h => Or.inr (hu0 ζ h)) fun h => Or.inl (hs1 ζ h)
  have hslab : ∀ z, s (C z) ≠ 0 → C z ∈ Icc (2 / 3 : ℝ) (2 / 3 + εz) := fun z h =>
    ⟨le_of_not_gt fun h' => h (hs0 _ (h'.trans ha0).le), (hCm z).2.le⟩
  -- the motion of the middle line
  obtain ⟨Γ, D, hΓ, hD, hDd, hDp, hΓ0, hΓq, hΓm⟩ := exists_middleMotion
    (q := fun i t => Q (y₀ i + t * (y i - y₀ i))) (fun i => hQ.comp (by fun_prop))
    (fun t ht => (strictMono_of_deriv_pos hQ').injective.comp
      (strictMono_segment hy₀s hy ht).injective)
    (l := 1 / 4 - R / 2) (r := 3 / 4 + R / 2) (by linarith) fun i t => hQm _
  -- the paths
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ → ℝ, ∀ i ζ, a i ζ = 1 / 2 + (1 - s ζ) * (X i ζ - 1 / 2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n → ℝ → ℝ,
      ∀ i ζ, b i ζ = y₀ i + u ζ * (y i - y₀ i) + (1 - s ζ) * (Y i ζ - y₀ i) := ⟨_, fun _ _ => rfl⟩
  have hac : ∀ i, ContDiff ℝ ∞ (a i) := fun i => by
    rw [funext (ha i)]
    exact contDiff_const.add ((contDiff_const.sub hs).mul ((hX i).sub contDiff_const))
  have hbc' : ∀ i, ContDiff ℝ ∞ (b i) := fun i => by
    rw [funext (hb i)]
    exact (contDiff_const.add (hu.mul contDiff_const)).add
      ((contDiff_const.sub hs).mul ((hY i).sub contDiff_const))
  have h1s : ∀ ζ, 1 - s ζ ∈ Icc (0 : ℝ) 1 := fun ζ =>
    ⟨by linarith [(hsm ζ).2], by linarith [(hsm ζ).1]⟩
  have hae : ∀ i, ∀ ζ ∈ Icc (2 / 3 : ℝ) (2 / 3 + εz), |a i ζ - 1 / 2| < e := fun i ζ hζ => by
    rw [ha, add_sub_cancel_left]
    exact (abs_mul_le_of_mem (h1s ζ)).trans_lt (hm ζ hζ i).1
  -- the map
  have hWc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Γ (u (C p.2.2)) (Q p.2.1) :=
    hΓ.comp ((hu.comp (hC.comp contDiff_snd.snd)).prodMk (hQ.comp contDiff_snd.fst))
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ × ℝ → ℝ, ∀ i r, c i r = s (C r.2) * (Y i (C r.2) - y₀ i) +
      (A r.1 - a i (C r.2)) * (s (C r.2) * S i (C r.2)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ → ℝ, ∀ i ζ, d i ζ = s ζ * (X i ζ - 1 / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨F, hFc, hFinj, hFdet, hFm, hF⟩ := exists_shiftMap (A := A) (C := C)
    (W := fun p => Γ (u (C p.2.2)) (Q p.2.1)) (β := β) (c := c) (d := d) (R := R) (B := B)
    (e₁ := e + 2 * εx * K) (e₂ := e) (ε := εx) hA hC hWc hA' hC'
    (fun t => abs_le.2 ⟨by linarith [(hAm t).1], by linarith [(hAm t).2]⟩)
    (fun t => ⟨by linarith [(hCm t).1], by linarith [(hCm t).2]⟩)
    (fun p => by
      have h := ((hDd (u (C p.2.2)) (Q p.2.1)).comp p.2.1
        (hQ.differentiable (by simp) p.2.1).hasDerivAt)
      have hl := (hWc.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2.1
        ((hasDerivAt_const p.2.1 p.1).prodMk
          ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
      exact (mul_pos (hDp _ _) (hQ' _)).trans_eq (hl.unique h).symm)
    (fun p => hΓm _ (hum _) _ (hQm _)) hβ
    (fun i => by
      rw [funext (hc i)]
      have hz : ContDiff ℝ ∞ fun r : ℝ × ℝ => C r.2 := hC.comp contDiff_snd
      exact ((hs.comp hz).mul (((hY i).comp hz).sub contDiff_const)).add
        (((hA.comp contDiff_fst).sub ((hac i).comp hz)).mul ((hs.comp hz).mul ((hS i).comp hz))))
    (fun i => by rw [funext (hd i)]; exact hs.mul ((hX i).sub contDiff_const))
    (fun i r => by
      rw [hc]
      by_cases h : s (C r.2) = 0
      · rw [h]
        simp only [zero_mul, mul_zero, add_zero, abs_zero]
        positivity
      obtain ⟨-, h2, h3⟩ := hm _ (hslab _ h) i
      have h4 := abs_lt.1 (hae i _ (hslab _ h))
      have h5 : |A r.1 - a i (C r.2)| ≤ 2 * εx :=
        abs_le.2 ⟨by linarith [(hAm r.1).1, h4.2], by linarith [(hAm r.1).2, h4.1]⟩
      refine (abs_add_le _ _).trans (add_le_add ((abs_mul_le_of_mem (hsm _)).trans h2.le) ?_)
      rw [abs_mul]
      exact mul_le_mul h5 ((abs_mul_le_of_mem (hsm _)).trans h3) (abs_nonneg _) (by positivity))
    (fun i t => by
      rw [hd]
      by_cases h : s (C t) = 0
      · simp [h, he.le]
      · exact (abs_mul_le_of_mem (hsm _)).trans (hm _ (hslab _ h) i).1.le)
    hB1 hB2 hB3
  -- along a graph
  have hbm : ∀ i, ∀ ζ ∈ Icc (2 / 3 : ℝ) (2 / 3 + εz),
      |(1 - s ζ) * (Y i ζ - y₀ i)| < κ ∧
        Γ (u ζ) (Q (b i ζ)) = y₀ i + (1 - s ζ) * (Y i ζ - y₀ i) ∧ b i ζ ∈ Ioo (0 : ℝ) 1 :=
    fun i ζ hζ => by
      have h6 : |(1 - s ζ) * (Y i ζ - y₀ i)| < κ :=
        (abs_mul_le_of_mem (h1s ζ)).trans_lt ((hm ζ hζ i).2.1.trans heκ)
      refine ⟨h6, ?_⟩
      have h7 := abs_lt.1 h6
      have h8 := (hκi i).trans_le (min_le_left _ _)
      have h9 := (hκi i).trans_le (min_le_right _ _)
      have h10 := hy₀ i
      rcases hphase ζ with h | h
      · rw [hb, h, sub_self, zero_mul, add_zero, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hΓq _ (hum ζ) i, zero_mul, add_zero]
          exact hQid _ (hy₀m i)
        · obtain ⟨h11, h12⟩ := hum ζ
          constructor <;> nlinarith [(hym i).1, (hym i).2, (hy₀m i).1, (hy₀m i).2]
      · rw [hb, h, zero_mul, add_zero, hΓ0]
        refine ⟨hQid _ ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hCI : ∀ z ∈ Icc (2 / 3 : ℝ) 2, C z ∈ Icc (2 / 3 : ℝ) (2 / 3 + εz) := fun z hz =>
    ⟨hC23 ▸ hCmono.monotone hz.1, (hCm z).2.le⟩
  have hQd : ContDiff ℝ ∞ (deriv Q) := hQ.deriv' (n := ∞)
  refine ⟨F, fun i z => a i (C z), fun i z => b i (C z),
    fun i z => (1 - s (C z)) * S i (C z) / (D (u (C z), Q (b i (C z))) * deriv Q (b i (C z))),
    hFc, hFinj, hFdet, hFm, fun p => by rw [hF], fun p hp => ?_,
    fun i => ⟨(hac i).comp hC, (hbc' i).comp hC, ((contDiff_const.sub (hs.comp hC)).mul
      ((hS i).comp hC)).div ((hD.comp ((hu.comp hC).prodMk (hQ.comp ((hbc' i).comp hC)))).mul
        (hQd.comp ((hbc' i).comp hC))) fun z => (mul_pos (hDp _ _) (hQ' _)).ne'⟩,
    fun i => ?_, fun i z hz => ?_, fun z hz i j hij => ?_, fun i z hz => ?_⟩
  · have hsz : s (C p.2.2) = 0 := hs0 _ (hCmono.monotone hp)
    have huz : u (C p.2.2) = 0 := hu0 _ ((hCmono.monotone hp).trans hab.le)
    simp [hF, hc, hd, hsz, huz, hΓ0]
  · have h0 : s (2 / 3) = 0 := hs0 _ ha0.le
    have h0' : u (2 / 3) = 0 := hu0 _ (ha0.trans hab).le
    refine ⟨by simp [ha, hC23, h0, hX0], ?_, by simp [hb, hC23, h0, h0', hY0, hy₀]⟩
    have hev : (fun z => a i (C z)) =ᶠ[𝓝 (2 / 3)] fun z => X i (C z) :=
      eventually_of_mem ((isOpen_Iio.preimage hC.continuous).mem_nhds
        (show C (2 / 3) < C (3 / 4) by rw [hC23]; exact ha0)) fun z (hz : C z < C (3 / 4)) => by
          simp [ha, hs0 _ hz.le]
    rw [hev.deriv_eq, show (fun z => X i (C z)) = X i ∘ C from rfl,
      deriv_comp _ ((hX i).differentiable (by simp) _) (hC.differentiable (by simp) _), hC23,
      hX'0, zero_mul]
  · have hζ := hCI z hz
    obtain ⟨hwk, hwe, hbI⟩ := hbm i (C z) hζ
    obtain ⟨hXe, hYe, -⟩ := hm _ hζ i
    have ha' := abs_lt.1 (hae i _ hζ)
    refine ⟨⟨by linarith, by linarith⟩, hbI, ?_⟩
    set v : ℝ × ℝ × ℝ := (1, (1 - s (C z)) * S i (C z) /
      (D (u (C z), Q (b i (C z))) * deriv Q (b i (C z))), 0) with hv
    set p : ℝ × ℝ × ℝ := (a i (C z), b i (C z), z) with hp
    obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ t, w t = Γ (u (C z)) (Q (b i (C z) + t * v.2.1)) :=
      ⟨_, fun _ => rfl⟩
    have hw0 : w 0 = y₀ i + (1 - s (C z)) * (Y i (C z) - y₀ i) := by
      rw [hw, zero_mul, add_zero, hwe]
    have hwd : HasDerivAt w ((1 - s (C z)) * S i (C z)) 0 := by
      have h1 : HasDerivAt (fun t => b i (C z) + t * v.2.1) v.2.1 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add _).congr_deriv (one_mul _)
      rw [funext hw]
      refine ((hDd (u (C z)) _).comp (0 : ℝ)
        ((hQ.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) h1)).congr_deriv ?_
      have := (hDp (u (C z)) (Q (b i (C z)))).ne'
      have := (hQ' (b i (C z))).ne'
      simp only [hv, zero_mul, add_zero, Function.comp_apply]
      field_simp
    have hline : (fun t : ℝ => F (p + t • v)) =ᶠ[𝓝 0] fun t =>
        (a i (C z) + t + s (C z) * (X i (C z) - 1 / 2),
          w t + (s (C z) * (Y i (C z) - y₀ i) + t * (s (C z) * S i (C z))), C z) := by
      have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), |a i (C z) + t - 1 / 2| < e :=
        (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const
          (by simpa using hae i _ hζ)
      have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), |w t - y₀ i| < κ :=
        ((hwd.continuousAt).sub continuousAt_const).abs.eventually_lt continuousAt_const
          (by simp only [Pi.sub_apply]; rw [hw0, add_sub_cancel_left]; exact hwk)
      have hev3 : ∀ᶠ t in 𝓝 (0 : ℝ),
          |w t + (s (C z) * (Y i (C z) - y₀ i) + t * (s (C z) * S i (C z))) - y₀ i| < κ := by
        refine (((hwd.continuousAt).add (continuousAt_const.add
          (continuousAt_id.mul continuousAt_const))).sub continuousAt_const).abs.eventually_lt
          continuousAt_const ?_
        show |w 0 + (s (C z) * (Y i (C z) - y₀ i) + 0 * (s (C z) * S i (C z))) - y₀ i| < κ
        rw [hw0, show y₀ i + (1 - s (C z)) * (Y i (C z) - y₀ i) + (s (C z) * (Y i (C z) - y₀ i) +
          0 * (s (C z) * S i (C z))) - y₀ i = Y i (C z) - y₀ i by ring]
        exact hYe.trans heκ
      filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
      have hAa : A (a i (C z) + t) = a i (C z) + t :=
        hAid _ ⟨by linarith [(abs_lt.1 ht1).1], by linarith [(abs_lt.1 ht1).2]⟩
      have hpt : p + t • v = (a i (C z) + t, b i (C z) + t * v.2.1, z) := by
        simp [hp, hv]
      rw [hF, hpt]
      simp only [← hw, hone i _ _ ht2.le, hc, hAa, add_sub_cancel_left, hd, hone i _ _ ht3.le]
    refine ⟨?_, ?_⟩
    · have h := hline.self_of_nhds
      simp only at h
      rw [show p + (0 : ℝ) • v = p by simp, hw0] at h
      rw [h]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [ha] <;> ring
    · refine fderiv_apply_eq_of_line (hFc.differentiable (by simp) _) ?_
      refine (((((hasDerivAt_id (0 : ℝ)).const_add _).add_const _).prodMk
        ((hwd.add (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _)).prodMk
          (hasDerivAt_const (0 : ℝ) (C z)))).congr_of_eventuallyEq hline).congr_deriv ?_
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show (1 - s (C z)) * S i (C z) + 1 * (s (C z) * S i (C z)) = S i (C z)
      ring
  · show b i (C z) < b j (C z)
    rw [hb, hb]
    rcases hphase (C z) with h | h
    · rw [h]
      simpa using strictMono_segment hy₀s hy (hum (C z)) hij
    · rw [h]
      have h1 := hκij i j hij.ne
      rw [abs_of_neg (sub_neg.2 (hy₀s hij))] at h1
      linarith [abs_lt.1 (hbm i _ (hCI z hz)).1, abs_lt.1 (hbm j _ (hCI z hz)).1]
  · have hge : C (11 / 12) ≤ C z := hCmono.monotone hz.1
    simp [ha, hb, hs1 _ (hbc.le.trans hge), hu1 _ hge]

/-- Space turned by half a turn about the middle line of the standard square, or not. -/
def turn (top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if top then p else (1 - p.1, p.2.1, 1 - p.2.2)

/-- The linear part of the turn. -/
def turnL (top : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  if top then ContinuousLinearMap.id ℝ _ else
    (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The height of a point of a column at the height `z` over the middle, or as far below it. -/
def heightAt (top : Bool) (z : ℝ) : ℝ :=
  if top then z else 1 - z

theorem turn_turn (top : Bool) (p : ℝ × ℝ × ℝ) : turn top (turn top p) = p := by
  cases top <;> simp [turn]

theorem turnL_apply (top : Bool) (v : ℝ × ℝ × ℝ) :
    turnL top v = if top then v else (-v.1, v.2.1, -v.2.2) := by
  cases top <;> simp [turnL]

theorem hasFDerivAt_turn (top : Bool) (p : ℝ × ℝ × ℝ) : HasFDerivAt (turn top) (turnL top) p := by
  cases top
  · have h : turn false = fun p => ((1, 0, 1) : ℝ × ℝ × ℝ) + turnL false p := funext fun p => by
      simp [turn, turnL_apply, sub_eq_add_neg]
    rw [h]
    exact (turnL false).hasFDerivAt.const_add _
  · exact hasFDerivAt_id p

theorem contDiff_turn (top : Bool) : ContDiff ℝ ∞ (turn top) := by
  cases top
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((1 - p.1, p.2.1, 1 - p.2.2) : ℝ × ℝ × ℝ)
    fun_prop
  · exact contDiff_id

theorem turn_square (top : Bool) (q : ℝ × ℝ) : turn top (RibbonDiagramB.square q) =
    RibbonDiagramB.square (q.1, if top then q.2 else 1 - q.2) := by
  cases top
  · simp only [turn, RibbonDiagramB.square, Bool.false_eq_true, if_false]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring
  · rfl

theorem dist_turn (top : Bool) (p q : ℝ × ℝ × ℝ) : dist (turn top p) (turn top q) = dist p q := by
  cases top
  · simp only [turn, Prod.dist_eq, Real.dist_eq, Bool.false_eq_true, if_false]
    rw [show 1 - p.1 - (1 - q.1) = -(p.1 - q.1) by ring,
      show 1 - p.2.2 - (1 - q.2.2) = -(p.2.2 - q.2.2) by ring, abs_neg, abs_neg]
  · rfl

theorem det3_turnL (top : Bool) (a b c : ℝ × ℝ × ℝ) :
    det3 (turnL top a) (turnL top b) (turnL top c) = det3 a b c := by
  cases top
  · simp only [det3, turnL_apply, Bool.false_eq_true, if_false]
    ring
  · rfl

/-- **A slab map for graphs over both bases.** -/
theorem exists_slabMap {n : Bool → ℕ} {x y : ∀ top, Fin (n top) → ℝ}
    (hx : ∀ top, StrictMono (x top)) (hy : ∀ top, StrictMono (y top))
    (hxm : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1) (hym : ∀ top i, y top i ∈ Ioo (0 : ℝ) 1)
    {X Y S : ∀ top, Fin (n top) → ℝ → ℝ} (hX : ∀ top i, ContDiff ℝ ∞ (X top i))
    (hY : ∀ top i, ContDiff ℝ ∞ (Y top i)) (hS : ∀ top i, ContDiff ℝ ∞ (S top i))
    (hX0 : ∀ top i, X top i (2 / 3) = 1 / 2) (hX'0 : ∀ top i, deriv (X top i) (2 / 3) = 0)
    (hY0 : ∀ top i, Y top i (2 / 3) = 1 / 4 + x top i / 2) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (G : Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (C : Bool → ℝ → ℝ)
      (a b σ : ∀ top, Fin (n top) → ℝ → ℝ), ContDiff ℝ ∞ F ∧ Injective F ∧
      (∀ p, 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0))
        (fderiv ℝ F p (0, 0, 1))) ∧
      (∀ p, F p ∈ Metric.thickening R (RibbonDiagramB.square '' unitSquare)) ∧
      (∀ q ∈ unitSquare, F (RibbonDiagramB.square q) = RibbonDiagramB.square q) ∧
      ∀ top, (∀ p, 1 / 4 < p.2.2 → F (turn top p) = turn top (G top p)) ∧ ContDiff ℝ ∞ (G top) ∧
        (∀ p, (turn top (F (turn top p))).2.2 = C top p.2.2) ∧ ContDiff ℝ ∞ (C top) ∧
        (∀ t, 0 < deriv (C top) t) ∧ C top (2 / 3) = 2 / 3 ∧ (∀ t, C top t ≤ 2 / 3 + ρ) ∧
        (∀ i, ContDiff ℝ ∞ (a top i) ∧ ContDiff ℝ ∞ (b top i) ∧ ContDiff ℝ ∞ (σ top i)) ∧
        (∀ i, a top i (2 / 3) = 1 / 2 ∧ deriv (a top i) (2 / 3) = 0 ∧
          b top i (2 / 3) = 1 / 4 + x top i / 2) ∧
        (∀ i, ∀ z ∈ Icc (2 / 3 : ℝ) 2, a top i z ∈ Ioo (0 : ℝ) 1 ∧ b top i z ∈ Ioo (0 : ℝ) 1 ∧
          G top (a top i z, b top i z, z) =
            (X top i (C top z), Y top i (C top z), C top z) ∧
          fderiv ℝ (G top) (a top i z, b top i z, z) (1, σ top i z, 0) =
            (1, S top i (C top z), 0)) ∧
        (∀ z ∈ Icc (2 / 3 : ℝ) 2, StrictMono fun i => b top i z) ∧
        ∀ i, ∀ z ∈ Icc (11 / 12 : ℝ) 2, a top i z = 1 / 2 ∧ b top i z = y top i ∧
          σ top i z = 0 := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ d : ℝ, 0 < d → ∀ᶠ t in 𝓝[>] (0 : ℝ), t < d := fun d hd =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hd)
  obtain ⟨εx, hεx, h⟩ := (hpos.and (eventually_all.2 fun top => eventually_exists_slabMap (hx top)
    (hy top) (hxm top) (hym top) (hX top) (hY top) (hS top) (hX0 top) (hX'0 top) (hY0 top)
      hR)).exists
  obtain ⟨e, ⟨he, heεx⟩, h⟩ := ((hpos.and (hlt εx hεx)).and (eventually_all.2 h)).exists
  obtain ⟨εz, ⟨hεz, hεzρ⟩, h⟩ := ((hpos.and (hlt ρ hρ)).and (eventually_all.2 h)).exists
  obtain ⟨A, hA⟩ : ∃ A, IsSquash (1 / 2 - εx) (1 / 2 - e) (1 / 2 + e) (1 / 2 + εx) A := by
    obtain ⟨A, h1, h2, h3, h4⟩ := Skein.Bigon.exists_compressLineIcc (l := 1 / 2 - εx)
      (lo := 1 / 2 - e) (hi := 1 / 2 + e) (r := 1 / 2 + εx) (by linarith) (by linarith)
        (by linarith)
    exact ⟨A, h1, h2, h3, h4⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, IsSquash (1 / 4 - R / 2) (1 / 4) (3 / 4) (3 / 4 + R / 2) Q := by
    obtain ⟨Q, h1, h2, h3, h4⟩ := Skein.Bigon.exists_compressLineIcc (l := 1 / 4 - R / 2)
      (lo := 1 / 4) (hi := 3 / 4) (r := 3 / 4 + R / 2) (by linarith) (by norm_num) (by linarith)
    exact ⟨Q, h1, h2, h3, h4⟩
  obtain ⟨C, hC⟩ : ∃ C, IsSquash (1 / 3 - εz) (1 / 3) (2 / 3) (2 / 3 + εz) C := by
    obtain ⟨C, h1, h2, h3, h4⟩ := Skein.Bigon.exists_compressLineIcc (l := 1 / 3 - εz)
      (lo := 1 / 3) (hi := 2 / 3) (r := 2 / 3 + εz) (by linarith) (by norm_num) (by linarith)
    exact ⟨C, h1, h2, h3, h4⟩
  -- the squashes turned
  let rev (top : Bool) (A : ℝ → ℝ) (t : ℝ) : ℝ := if top then A t else 1 - A (1 - t)
  have hrev : ∀ top {l lo hi r : ℝ} {A : ℝ → ℝ}, IsSquash l lo hi r A → l = 1 - r → lo = 1 - hi →
      IsSquash l lo hi r (rev top A) := fun top l lo hi r A hA hl hlo => by
    cases top
    · have hd : ∀ t, HasDerivAt (rev false A) (deriv A (1 - t)) t := fun t => by
        have h := ((hA.contDiff.differentiable (by simp) (1 - t)).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub 1)).const_sub 1
        simpa [rev] using h
      exact ⟨contDiff_const.sub (hA.contDiff.comp (contDiff_const.sub contDiff_id)),
        fun t => (hA.deriv_pos _).trans_eq (hd t).deriv.symm,
        fun t => ⟨by linarith [(hA.mem (1 - t)).2, show rev false A t = 1 - A (1 - t) from rfl],
          by linarith [(hA.mem (1 - t)).1, show rev false A t = 1 - A (1 - t) from rfl]⟩,
        fun t ht => by
          show 1 - A (1 - t) = t
          rw [hA.eq_self (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
          ring⟩
    · exact hA
  choose G a b σ hG hGinj hGdet hGm hGz hGlow habσ hbase hgraph hord hend using fun top =>
    h top (hrev top hA (by ring) (by ring)) hQ (hrev top hC (by ring) (by ring))
  -- the two maps agree round the square
  have hag : ∀ p : ℝ × ℝ × ℝ, 1 / 4 ≤ p.2.2 → p.2.2 ≤ 3 / 4 →
      turn false (G false (turn false p)) = G true p := fun p h1 h2 => by
    rw [hGlow true p h2, hGlow false (turn false p) (by
      show 1 - p.2.2 ≤ 3 / 4
      linarith)]
    simp [turn, rev]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∀ p, F p =
      if p.2.2 ≤ 1 / 2 then turn false (G false (turn false p)) else G true p := ⟨_, fun _ => rfl⟩
  have hF1 : ∀ p : ℝ × ℝ × ℝ, 1 / 4 < p.2.2 → F p = G true p := fun p hp => by
    rw [hFdef]
    split_ifs with h'
    · exact hag p hp.le (h'.trans (by norm_num))
    · rfl
  have hF0 : ∀ p : ℝ × ℝ × ℝ, p.2.2 < 3 / 4 → F p = turn false (G false (turn false p)) :=
    fun p hp => by
      rw [hFdef]
      split_ifs with h'
      · rfl
      · exact (hag p (by linarith [not_le.1 h']) hp.le).symm
  have hFz : ∀ p, (F p).2.2 = C p.2.2 := fun p => by
    rw [hFdef]
    split_ifs with h'
    · have h1 := hGz false (turn false p)
      simp only [turn, rev, Bool.false_eq_true, if_false] at h1 ⊢
      rw [h1]
      ring_nf
    · exact hGz true p
  have hev : ∀ p : ℝ × ℝ × ℝ, F =ᶠ[𝓝 p] G true ∨
      F =ᶠ[𝓝 p] fun p => turn false (G false (turn false p)) := fun p => by
    have hc : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
    rcases lt_or_ge (1 / 4) p.2.2 with h' | h'
    · exact Or.inl (eventually_of_mem ((isOpen_lt continuous_const hc).mem_nhds h') hF1)
    · exact Or.inr (eventually_of_mem ((isOpen_lt hc continuous_const).mem_nhds
        (show p.2.2 < 3 / 4 by linarith)) hF0)
  refine ⟨F, G, fun top => rev top C, a, b, σ, contDiff_iff_contDiffAt.2 fun p => ?_, ?_,
    fun p => ?_, fun p => ?_, fun q hq => ?_, fun top => ⟨fun p hp => ?_, hG top, fun p => ?_,
      (hrev top hC (by ring) (by ring)).contDiff, (hrev top hC (by ring) (by ring)).deriv_pos,
      (hrev top hC (by ring) (by ring)).eq_self _ ⟨by norm_num, le_rfl⟩,
      fun t => ((hrev top hC (by ring) (by ring)).mem t).2.le.trans (by linarith), habσ top,
      hbase top, hgraph top, hord top, hend top⟩⟩
  · rcases hev p with h' | h'
    · exact (hG true).contDiffAt.congr_of_eventuallyEq h'
    · exact ((contDiff_turn false).comp ((hG false).comp
        (contDiff_turn false))).contDiffAt.congr_of_eventuallyEq h'
  · intro p q hpq
    have hz : p.2.2 = q.2.2 := (strictMono_of_deriv_pos hC.deriv_pos).injective
      (by rw [← hFz, ← hFz, hpq])
    rw [hFdef, hFdef, hz] at hpq
    split_ifs at hpq with h'
    · have h1 := congrArg (turn false) hpq
      rw [turn_turn, turn_turn] at h1
      have h2 := congrArg (turn false) (hGinj false h1)
      rwa [turn_turn, turn_turn] at h2
    · exact hGinj true hpq
  · rcases hev p with h' | h'
    · rw [h'.fderiv_eq]
      exact hGdet true p
    · have hd := (hasFDerivAt_turn false _).comp p
        (((hG false).differentiable (by simp) _).hasFDerivAt.comp p (hasFDerivAt_turn false p))
      have h1 : fderiv ℝ F p = _ := h'.fderiv_eq.trans hd.fderiv
      rw [h1]
      simp only [ContinuousLinearMap.comp_apply]
      rw [det3_turnL, det3_map, det3_turnL]
      exact mul_pos (hGdet false _) (by norm_num [det3])
  · rw [hFdef]
    split_ifs with h'
    · obtain ⟨_, ⟨q, hq, rfl⟩, hd⟩ := Metric.mem_thickening_iff.1 (hGm false (turn false p))
      refine Metric.mem_thickening_iff.2 ⟨_, ⟨(q.1, 1 - q.2), ⟨hq.1, by linarith [hq.2.2],
        by linarith [hq.2.1]⟩, (turn_square false q).symm⟩, ?_⟩
      rwa [dist_turn]
    · exact hGm true p
  · have h1 : (RibbonDiagramB.square q).2.2 = 1 / 3 + q.2 / 3 := rfl
    rw [hF1 _ (by rw [h1]; linarith [hq.2.1]), hGlow true _ (by rw [h1]; linarith [hq.2.2])]
    refine Prod.ext (hA.eq_self _ ⟨?_, ?_⟩) (Prod.ext (hQ.eq_self _ ⟨?_, ?_⟩)
      (hC.eq_self _ ⟨?_, ?_⟩)) <;> simp only [RibbonDiagramB.square] <;>
      linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  · cases top
    · rw [hF0 _ (show 1 - p.2.2 < 3 / 4 by linarith), turn_turn]
    · exact hF1 p hp
  · cases top
    · exact congrArg (1 - ·) (hFz (turn false p))
    · exact hFz p

end SkeinStructure.GraphBasis

end
