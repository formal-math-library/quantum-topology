/-
Straight neighbourhoods of arcs which cross a surface in space.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeTheory
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straight neighbourhoods of arcs

Let an arc in space cross a surface at each common point.  Then the arc has a neighbourhood with
coordinates in which the arc is a line and the surface consists of finitely many parallel planes,
which the line crosses at the integers from `1` to `m`.

## Main definitions

* `RefinedNotions.EmbeddedLocal.CrossesAt U v p`: the vector `v` crosses the surface `U` at `p`.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_lineWindow`: the neighbourhood of an arc between two points of
  the surface.
-/

open Set Function Metric Topology Filter FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Near a point where the derivative along the last coordinate does not vanish the zero set of a
smooth function is the graph of a smooth function. -/
theorem exists_graph_of_fderiv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {V : Set (E × ℝ)} {f : E × ℝ → ℝ} {p : E × ℝ}
    (hV : IsOpen V) (hpV : p ∈ V) (hf : ContDiffOn ℝ ∞ f V) (h0 : f p = 0)
    (hd : fderiv ℝ f p (0, 1) ≠ 0) :
    ∃ u : E → ℝ, u p.1 = p.2 ∧ (∀ᶠ b in 𝓝 p.1, ContDiffAt ℝ ∞ u b) ∧
      ∀ᶠ q in 𝓝 p, f q = 0 ↔ u q.1 = q.2 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfp : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hV.mem_nhds hpV)
  have hinv : (fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ContinuousLinearMap.ext_ring (by simp)⟩
  set u := hfp.implicitFunction hn hinv with hu
  have hup : u p.1 = p.2 := hfp.implicitFunction_apply_self hn hinv
  have hus : ContDiffAt ℝ ∞ u p.1 := hfp.contDiffAt_implicitFunction hn hinv
  have hiff : ∀ᶠ q in 𝓝 p, f q = 0 ↔ u q.1 = q.2 := by
    simpa only [h0] using hfp.eventually_apply_eq_iff_implicitFunction hn hinv
  refine ⟨u, hup, ?_, hiff⟩
  have hzero : ∀ᶠ b in 𝓝 p.1, f (b, u b) = 0 := by
    simpa only [h0] using hfp.eventually_apply_implicitFunction hn hinv
  have hc1 : ∀ᶠ b in 𝓝 p.1, ContDiffAt ℝ 1 u b :=
    (hus.of_le (by simp)).eventually (by simp)
  have hto : Tendsto (fun b => (b, u b)) (𝓝 p.1) (𝓝 p) := by
    have := (continuousAt_id (x := p.1)).prodMk hus.continuousAt
    simpa only [ContinuousAt, id, hup] using this
  have hder : ∀ᶠ q in 𝓝 p, q ∈ V ∧ fderiv ℝ f q (0, 1) ≠ 0 := by
    refine (hV.eventually_mem hpV).and ?_
    exact (((hf.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt
      (hV.mem_nhds hpV)).clm_apply continuousAt_const).eventually_ne hd
  filter_upwards [hto.eventually hder, hc1, hzero.eventually_nhds] with b hb hb1 hb0
  have hfb : ContDiffAt ℝ ∞ f (b, u b) := hf.contDiffAt (hV.mem_nhds hb.1)
  have h1 : HasDerivAt (fun t => f (b, t)) (fderiv ℝ f (b, u b) (0, 1)) (u b) :=
    (hfb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (u b)
      ((hasDerivAt_const (u b) b).prodMk (hasDerivAt_id (u b)))
  exact (Manifold.contMDiffAt_root (F := fun t x => f (x, t)) (I := 𝓘(ℝ, E))
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hfb.comp (u b, b) (contDiffAt_snd.prodMk contDiffAt_fst)).contMDiffAt)
    h1 hb.2 hb1.continuousAt hb0).contDiffAt

/-- The points of a finite set between `a` and `c` in their order, with `a` and `c` at the ends. -/
theorem exists_enumeration {Z : Set ℝ} (hZ : Z.Finite) {a c : ℝ} (hac : a < c) (h : Z ⊆ Ioo a c) :
    ∃ (m : ℕ) (x : ℕ → ℝ), x 0 = a ∧ x (m + 1) = c ∧ (∀ i ≤ m, x i < x (i + 1)) ∧
      ∀ y, y ∈ Z ↔ ∃ i, 1 ≤ i ∧ i ≤ m ∧ x i = y := by
  classical
  set m := hZ.toFinset.card with hm
  let z : Fin m ↪o ℝ := hZ.toFinset.orderEmbOfFin hm.symm
  have hz : ∀ i, z i ∈ Z := fun i => hZ.mem_toFinset.1 (hZ.toFinset.orderEmbOfFin_mem hm.symm i)
  let x : ℕ → ℝ := fun i => if i = 0 then a else if h : i - 1 < m then z ⟨i - 1, h⟩ else c
  have hx : ∀ i (h : i < m), x (i + 1) = z ⟨i, h⟩ := fun i h => by simp [x, h]
  have hxm : x (m + 1) = c := by simp [x]
  refine ⟨m, x, by simp [x], hxm, fun i hi => ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have h1 : ∀ j, 0 < j → j ≤ m + 1 → a < x j := fun j hj hjm => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rcases (Nat.le_of_succ_le_succ hjm).lt_or_eq with h2 | rfl
      · exact (hx j h2).symm ▸ (h (hz _)).1
      · exact hxm.symm ▸ hac
    rcases i with - | i
    · exact (show x 0 = a by simp [x]) ▸ h1 1 one_pos (by omega)
    · rw [hx i hi]
      rcases hi.lt_or_eq with h2 | h2
      · rw [hx (i + 1) h2]
        exact z.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      · rw [h2, hxm]
        exact (h (hz _)).2
  · have h1 : y ∈ Set.range z := by
      simpa [z, Finset.range_orderEmbOfFin] using hy
    obtain ⟨i, rfl⟩ := h1
    exact ⟨i + 1, by omega, i.2, hx i i.2⟩
  · rintro ⟨i, hi1, him, rfl⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hi1)
    exact (hx i him).symm ▸ hz _

/-- A smooth increasing embedding of the line into an interval that does not move the points of a
smaller interval. -/
theorem exists_increasing_embedding (p : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ (∀ y, g y ∈ Ioo (p - R) (p + R)) ∧
      ∀ y ∈ Icc (p - r) (p + r), g y = y := by
  obtain ⟨g, hg, hgi, hgd, hgR, hgr⟩ := exists_embedding_ball p hr hrR
  rw [Real.ball_eq_Ioo] at hgR
  rw [Real.closedBall_eq_Icc] at hgr
  refine ⟨g, hg, fun y => ?_, fun y => hgR ⟨y, rfl⟩, hgr⟩
  have h1 : StrictMono g := by
    refine (hg.continuous.strictMono_of_inj hgi).resolve_right fun h => ?_
    have h2 : p < p + r := by linarith
    have h3 := h h2
    rw [hgr _ ⟨by linarith, h2.le⟩, hgr _ ⟨by linarith, le_rfl⟩] at h3
    exact h2.not_gt h3
  refine h1.monotone.deriv_nonneg.lt_of_ne fun h => ?_
  have h2 : fderiv ℝ g y 1 = fderiv ℝ g y 0 := by simp [← h]
  exact one_ne_zero ((hgd y).1 h2)

/-- **Smooth interpolation.**  The points of a finite sequence in increasing order are the values at
the integers of a smooth increasing function. -/
theorem exists_interpolation {m : ℕ} {x : ℕ → ℝ} (hx : ∀ i ≤ m, x i < x (i + 1)) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, 0 < deriv h y) ∧ (∀ y, h y ∈ Ioo (x 0) (x (m + 1))) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m → h i = x i := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨g, hg, hgd, hgR, hgi⟩ := exists_increasing_embedding (((m : ℝ) + 1) / 2)
    (r := (2 * m + 1) / 4) (R := ((m : ℝ) + 1) / 2) (by positivity) (by linarith)
  rw [sub_self, add_halves] at hgR
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ i ∈ Finset.range (m + 1), δ < x (i + 1) - x i := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (m + 1), δ < x (i + 1) - x i := by
      rw [eventually_all_finset]
      intro i hi
      have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hx i hi))] with δ hδ using hδ.2
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  let h : ℝ → ℝ := fun y => x 0 + δ * g y +
    ∑ i ∈ Finset.range (m + 1), (x (i + 1) - x i - δ) * Real.smoothTransition (y - i)
  have hpos : ∀ i ∈ Finset.range (m + 1), 0 ≤ x (i + 1) - x i - δ := fun i hi =>
    sub_nonneg.2 (hgap i hi).le
  have hsum : ∀ j, ∑ i ∈ Finset.range j, (x (i + 1) - x i - δ) = x j - x 0 - j * δ := by
    intro j
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub]
    simp
  refine ⟨h, ?_, fun y => ?_, fun y => ⟨?_, ?_⟩, fun j h1 h2 => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul hg)).add (ContDiff.sum fun i _ =>
      contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  · have h2 : HasDerivAt h (δ * deriv g y + ∑ i ∈ Finset.range (m + 1),
        (x (i + 1) - x i - δ) * deriv Real.smoothTransition (y - i)) y := by
      refine (((hg.differentiable (by simp) y).hasDerivAt.const_mul δ).const_add (x 0)).add
        (HasDerivAt.fun_sum fun i _ => ?_)
      exact ((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)
        (y - i)).hasDerivAt.comp_sub_const y (i : ℝ)).const_mul (x (i + 1) - x i - δ)
    rw [h2.deriv]
    exact add_pos_of_pos_of_nonneg (mul_pos hδ (hgd _)) (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hpos i hi) Real.smoothTransition.monotone.deriv_nonneg)
  · have h1 : 0 ≤ ∑ i ∈ Finset.range (m + 1),
        (x (i + 1) - x i - δ) * Real.smoothTransition (y - i) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hpos i hi) (Real.smoothTransition.nonneg _)
    have h2 := mul_pos hδ (hgR y).1
    simp only [h]
    linarith
  · have h1 : ∑ i ∈ Finset.range (m + 1), (x (i + 1) - x i - δ) * Real.smoothTransition (y - i) ≤
        x (m + 1) - x 0 - (m + 1) * δ := by
      refine (Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hpos i hi)
        (Real.smoothTransition.le_one _)).trans_eq ?_
      rw [hsum]
      push_cast
      ring
    have h2 := mul_lt_mul_of_pos_left (hgR y).2 hδ
    simp only [h]
    linarith
  · have h3 : ∑ i ∈ Finset.range (m + 1), (x (i + 1) - x i - δ) *
        Real.smoothTransition ((j : ℝ) - i) = x j - x 0 - j * δ := by
      rw [← hsum, ← Finset.sum_subset (Finset.range_subset_range.2 (show j ≤ m + 1 by omega))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
        rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
      · intro i _ hi
        have : (j : ℝ) ≤ i := by exact_mod_cast not_lt.1 (fun h => hi (Finset.mem_range.2 h))
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    have h4 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have h5 : (j : ℝ) ≤ m := by exact_mod_cast h2
    simp only [h]
    rw [h3, hgi j ⟨by linarith, by linarith⟩]
    ring

/-- The vector `v` crosses the set `U` at the point `p`: near `p` the set is the zero set of a
smooth function whose derivative at `p` in the direction `v` is not `0`. -/
def CrossesAt (U : Set (ℂ × ℝ)) (v p : ℂ × ℝ) : Prop :=
  ∃ (V : Set (ℂ × ℝ)) (f : ℂ × ℝ → ℝ), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ f V ∧
    (∀ q ∈ V, q ∈ U ↔ f q = 0) ∧ fderiv ℝ f p v ≠ 0

/-- Near a segment of the last axis which a set crosses at each common point the set consists of
finitely many graphs. -/
theorem exists_sheets {S : Set (ℂ × ℝ)} {a c : ℝ}
    (hoff : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∉ S → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∉ S)
    (hon : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ S → CrossesAt S (0, 1) (0, x)) :
    {x ∈ Icc a c | ((0 : ℂ), x) ∈ S}.Finite ∧ ∃ G : ℝ → ℂ → ℝ, (∀ x, G x 0 = x) ∧
      (∀ x, ∀ᶠ b in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (G x) b) ∧
      (∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ S → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∈ S ↔ G x q.1 = q.2) ∧
      ∀ᶠ b in 𝓝 (0 : ℂ), ∀ x ∈ Icc a c,
        (b, x) ∈ S ↔ ∃ y ∈ Icc a c, ((0 : ℂ), y) ∈ S ∧ G y b = x := by
  set Z : Set ℝ := {x ∈ Icc a c | ((0 : ℂ), x) ∈ S} with hZ
  -- the graph at each point
  have hG : ∀ x : ℝ, ∃ u : ℂ → ℝ, u 0 = x ∧ (∀ᶠ b in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ u b) ∧
      (x ∈ Z → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∈ S ↔ u q.1 = q.2) := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨V, f, hV, hxV, hf, hSf, hd⟩ := hon x hx.1 hx.2
      obtain ⟨u, h1, h2, h3⟩ := exists_graph_of_fderiv_ne_zero hV hxV hf ((hSf _ hxV).1 hx.2) hd
      refine ⟨u, h1, h2, fun _ => ?_⟩
      filter_upwards [h3, hV.mem_nhds hxV] with q hq hqV
      rw [hSf q hqV, hq]
    · exact ⟨fun _ => x, rfl, Eventually.of_forall fun _ => contDiffAt_const, fun h => absurd h hx⟩
  choose G hG0 hGs hGS using hG
  have hfin : Z.Finite := by
    by_contra h
    obtain ⟨x, hx, hacc⟩ := (show Z.Infinite from h).exists_accPt_of_subset_isCompact isCompact_Icc
      fun y hy => hy.1
    rw [accPt_iff_frequently] at hacc
    have hto : Tendsto (fun y : ℝ => ((0 : ℂ), y)) (𝓝 x) (𝓝 (0, x)) :=
      (Continuous.prodMk_right (0 : ℂ)).tendsto x
    refine hacc ?_
    by_cases hxZ : x ∈ Z
    · filter_upwards [hto.eventually (hGS x hxZ)] with y hy h
      exact h.1 ((hG0 x).symm.trans (hy.1 h.2.2)).symm
    · filter_upwards [hto.eventually (hoff x hx fun h => hxZ ⟨hx, h⟩)] with y hy h using hy h.2.2
  refine ⟨hfin, G, hG0, hGs, fun x hx hxS => hGS x ⟨hx, hxS⟩, ?_⟩
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
  -- near a point all other sheets are away
  have haway : ∀ᶠ q in 𝓝 ((0 : ℂ), y), ∀ x ∈ Z, x ≠ y → G x q.1 ≠ q.2 := by
    rw [hfin.eventually_all]
    intro x _
    by_cases hx : x = y
    · exact Eventually.of_forall fun q h => absurd hx h
    have h1 : ContinuousAt (fun q : ℂ × ℝ => G x q.1 - q.2) (0, y) :=
      (ContinuousAt.comp (f := Prod.fst) (g := G x) (x := ((0 : ℂ), y))
        (hGs _).self_of_nhds.continuousAt continuousAt_fst).sub continuousAt_snd
    filter_upwards [h1.eventually_ne (show G x 0 - y ≠ 0 by
      simpa only [hG0, sub_ne_zero] using hx)] with q hq _
    exact sub_ne_zero.1 hq
  by_cases hyZ : y ∈ Z
  · filter_upwards [haway, hGS _ hyZ] with q hq hqS
    refine hqS.trans ⟨fun h => ⟨y, hyZ.1, hyZ.2, h⟩, ?_⟩
    rintro ⟨x, hx, hxS, h⟩
    by_cases hxy : x = y
    · rwa [hxy] at h
    · exact absurd h (hq x ⟨hx, hxS⟩ hxy)
  · filter_upwards [haway, hoff y hy fun h => hyZ ⟨hy, h⟩] with q hq hqS
    refine iff_of_false hqS ?_
    rintro ⟨x, hx, hxS, h⟩
    exact hq x ⟨hx, hxS⟩ (fun h => hyZ (h ▸ ⟨hx, hxS⟩)) h

/-- The derivative along the last axis is the derivative of the restriction to it. -/
theorem hasDerivAt_vertical {f : ℂ × ℝ → ℝ} (b : ℂ) {y : ℝ} (hf : DifferentiableAt ℝ f (b, y)) :
    HasDerivAt (fun t => f (b, t)) (fderiv ℝ f (b, y) (0, 1)) y := by
  have h : HasDerivAt (fun t : ℝ => (b, t)) ((0 : ℂ), (1 : ℝ)) y :=
    (hasDerivAt_const y b).prodMk (hasDerivAt_id y)
  exact hf.hasFDerivAt.comp_hasDerivAt y h

/-- A function with positive derivative along the last axis increases along all its parallels. -/
theorem strictMono_vertical {T : ℂ × ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hTd : ∀ q, 0 < fderiv ℝ T q (0, 1)) (b : ℂ) : StrictMono fun y => T (b, y) :=
  strictMono_of_deriv_pos fun y =>
    (hasDerivAt_vertical b (hT.differentiable (by simp) (b, y))).deriv ▸ hTd _

/-- A map of space which embeds the horizontal planes, and increases along the vertical lines, is an
embedding. -/
theorem isWindow_of_fderiv_pos {D : Set (ℂ × ℝ)} {σ : ℂ → ℂ} {T : ℂ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσi : Injective σ) (hσd : ∀ b, Bijective (fderiv ℝ σ b)) (hT : ContDiff ℝ ∞ T)
    (hTd : ∀ q, 0 < fderiv ℝ T q (0, 1)) (hD : ∀ q : ℂ × ℝ, (σ q.1, T q) ∈ D) :
    IsWindow D fun q => (σ q.1, T q) := by
  refine ⟨(hσ.comp contDiff_fst).prodMk hT, ?_, fun q => ?_, ?_⟩
  · rintro ⟨b, y⟩ ⟨b', y'⟩ h
    obtain rfl : b = b' := hσi (congrArg Prod.fst h)
    exact Prod.ext rfl ((strictMono_vertical hT hTd b).injective (congrArg Prod.snd h))
  · have h1 : HasFDerivAt (fun q : ℂ × ℝ => (σ q.1, T q))
        (((fderiv ℝ σ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod (fderiv ℝ T q)) q :=
      ((hσ.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
        (hT.differentiable (by simp) q).hasFDerivAt
    have h2 : Injective (fderiv ℝ (fun q : ℂ × ℝ => (σ q.1, T q)) q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [h1.fderiv] at hv
      have h3 : v.1 = 0 := (hσd q.1).1 ((congrArg Prod.fst hv).trans (map_zero _).symm)
      have h4 : fderiv ℝ T q v = v.2 * fderiv ℝ T q (0, 1) := by
        rw [← smul_eq_mul, ← map_smul]
        exact congrArg _ (Prod.ext (by simp [h3]) (by simp))
      have h5 : fderiv ℝ T q v = 0 := congrArg Prod.snd hv
      exact Prod.ext h3 ((mul_eq_zero.1 (h4.symm.trans h5)).resolve_right (hTd q).ne')
    exact ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩
  · rintro _ ⟨q, rfl⟩
    exact hD q

/-- **Straight neighbourhoods of a segment.**  Let a set cross the segment of the last coordinate
axis between `a` and `c` at each common point, and let these be the values at the integers from `1`
to `m` of an increasing function.  Then the segment has a neighbourhood with coordinates in which
the set consists of parallel planes. -/
theorem exists_axisWindow {S D : Set (ℂ × ℝ)} {a c : ℝ} {m : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, 0 < deriv h y) (hhI : ∀ y, h y ∈ Icc a c) (hD : IsOpen D)
    (haD : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ D)
    (hoff : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∉ S → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∉ S)
    (hon : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ S → CrossesAt S (0, 1) (0, x))
    (hS : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ S ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ h i = x) :
    ∃ (δ : ℝ) (f : ℂ × ℝ → ℂ × ℝ), 0 < δ ∧ IsWindow D f ∧
      (∀ q, f q ∈ S ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ q.2 = i) ∧ (∀ y, f (0, y) = (0, h y)) ∧
      (∀ q, ‖q.1‖ ≤ 2 → (f q).1 = δ • q.1) ∧
      ∀ q : ℂ × ℝ, (∀ i : ℕ, 1 ≤ i → i ≤ m → |q.2 - i| < 1 / 3 →
        ∀ᶠ p in 𝓝 ((0 : ℂ), h i), p ∈ S ↔ p.2 = h i) → (f q).2 = h q.2 := by
  obtain ⟨-, G, hG0, hGs, hGS, hGn⟩ := exists_sheets hoff hon
  -- a bump function, and how fast the function rises
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ0 : ∀ y : ℝ, 1 / 3 ≤ |y| → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by simpa [χ] using hy)
  obtain ⟨C, hC⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  obtain ⟨r, hr, hrh⟩ : ∃ r > 0, ∀ y ∈ Icc (0 : ℝ) (m + 1), r ≤ deriv h y := by
    obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ) (m + 1))
      ⟨0, le_rfl, by positivity⟩ (hh.continuous_deriv (by simp)).continuousOn
    exact ⟨deriv h y, hh' y, fun z hz => hy hz⟩
  have hSi : ∀ i ∈ Finset.Icc 1 m, ((0 : ℂ), h i) ∈ S := fun i hi =>
    (hS _ (hhI i)).2 ⟨i, (Finset.mem_Icc.1 hi).1, (Finset.mem_Icc.1 hi).2, rfl⟩
  have hnear : ∀ᶠ b in 𝓝 (0 : ℂ), (∀ i ∈ Finset.Icc 1 m, ContDiffAt ℝ ∞ (G (h i)) b ∧
      C * |G (h i) b - h i| < r / (m + 1) ∧
      ((∀ᶠ p in 𝓝 ((0 : ℂ), h i), p ∈ S ↔ p.2 = h i) → G (h i) b = h i)) ∧
      (∀ x ∈ Icc a c, (b, x) ∈ S ↔ ∃ y ∈ Icc a c, ((0 : ℂ), y) ∈ S ∧ G y b = x) ∧
      ∀ x ∈ Icc a c, (b, x) ∈ D := by
    refine ((eventually_all_finset _).2 fun i hi => ?_).and (hGn.and
      (isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => hD.mem_nhds (haD x hx)))
    refine (hGs (h i)).and (Eventually.and ?_ ?_)
    · have h1 : ContinuousAt (fun b => C * |G (h i) b - h i|) 0 :=
        continuousAt_const.mul ((hGs _).self_of_nhds.continuousAt.sub continuousAt_const).abs
      refine h1.eventually (gt_mem_nhds ?_)
      simp only [hG0, sub_self, abs_zero, mul_zero]
      positivity
    · by_cases hi' : ∀ᶠ p in 𝓝 ((0 : ℂ), h i), p ∈ S ↔ p.2 = h i
      · have h1 : Tendsto (fun b : ℂ => (b, h i)) (𝓝 0) (𝓝 (0, h i)) :=
          (Continuous.prodMk_left (h i)).tendsto 0
        filter_upwards [h1.eventually hi', h1.eventually (hGS _ (hhI i) (hSi i hi))] with b h2 h3 _
          using h3.1 (h2.2 rfl)
      · exact Eventually.of_forall fun b h => absurd h hi'
  obtain ⟨ε, hε, hεn⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  -- the planes are squeezed into small discs
  obtain ⟨ψ, hψ, hψi, hψd, hψR, hψr⟩ :=
    exists_embedding_ball (0 : ℂ) (half_pos hε) (half_lt_self hε)
  have hδ : 0 < ε / 4 := by positivity
  let σ : ℂ → ℂ := fun b => ψ ((ε / 4) • b)
  have hσ : ContDiff ℝ ∞ σ := hψ.comp (contDiff_const_smul _)
  have hσi : Injective σ := hψi.comp (smul_right_injective ℂ hδ.ne')
  have hσd : ∀ b, Bijective (fderiv ℝ σ b) := fun b => by
    have h1 : fderiv ℝ σ b = (ε / 4) • fderiv ℝ ψ ((ε / 4) • b) := fderiv_comp_smul (ε / 4)
    rw [h1]
    exact (MulAction.bijective (Units.mk0 _ hδ.ne')).comp (hψd _)
  have hσ2 : ∀ b, ‖b‖ ≤ 2 → σ b = (ε / 4) • b := fun b hb => hψr _ <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith
  have hσ0 : σ 0 = 0 := by rw [hσ2 0 (by simp), smul_zero]
  have hσn := fun b => hεn (σ b) (hψR ⟨_, rfl⟩)
  -- the heights
  let T : ℂ × ℝ → ℝ := fun q =>
    h q.2 + ∑ i ∈ Finset.Icc 1 m, χ (q.2 - i) * (G (h i) (σ q.1) - h i)
  have hT : ContDiff ℝ ∞ T := by
    refine (hh.comp contDiff_snd).add (ContDiff.sum fun i hi => ?_)
    refine (hχ.comp (contDiff_snd.sub contDiff_const)).mul (ContDiff.sub ?_ contDiff_const)
    exact (contDiff_iff_contDiffAt.2 fun b => (((hσn b).1 i hi).1).comp b hσ.contDiffAt).comp
      contDiff_fst
  have hTh : ∀ (b : ℂ) (y : ℝ), (∀ i ∈ Finset.Icc 1 m, |y - i| < 1 / 3 → G (h i) (σ b) = h i) →
      T (b, y) = h y := fun b y hy => by
    have h1 : ∑ i ∈ Finset.Icc 1 m, χ (y - i) * (G (h i) (σ b) - h i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases lt_or_ge |y - i| (1 / 3) with h2 | h2
      · rw [hy i hi h2, sub_self, mul_zero]
      · rw [hχ0 _ h2, zero_mul]
    simp only [T, h1, add_zero]
  have hfar : ∀ y : ℝ, y ∉ Ioo (0 : ℝ) (m + 1) → ∀ i ∈ Finset.Icc 1 m, 1 ≤ |y - i| := by
    intro y hy i hi
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
    have h2 : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
    rw [le_abs]
    rcases hy with h | h
    · right; linarith
    · left; linarith
  have hTd : ∀ q, 0 < fderiv ℝ T q (0, 1) := by
    rintro ⟨b, y⟩
    have h1 : HasDerivAt (fun t => T (b, t))
        (deriv h y + ∑ i ∈ Finset.Icc 1 m, deriv χ (y - i) * (G (h i) (σ b) - h i)) y := by
      refine (hh.differentiable (by simp) y).hasDerivAt.add (HasDerivAt.fun_sum fun i _ => ?_)
      exact ((hχ.differentiable (by simp) (y - i)).hasDerivAt.comp_sub_const y (i : ℝ)).mul_const
        (G (h i) (σ b) - h i)
    rw [(hasDerivAt_vertical b (hT.differentiable (by simp) (b, y))).unique h1]
    by_cases hy : y ∈ Ioo (0 : ℝ) (m + 1)
    · have h2 : ∀ i ∈ Finset.Icc 1 m,
          -(r / (m + 1)) ≤ deriv χ (y - i) * (G (h i) (σ b) - h i) := fun i hi => by
        refine (neg_le_neg ?_).trans (neg_abs_le _)
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)).trans ((hσn b).1 i hi).2.1.le
      have h3 := Finset.card_nsmul_le_sum _ _ _ h2
      have h4 := hrh y (Ioo_subset_Icc_self hy)
      rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_neg, ← mul_div_assoc] at h3
      have h5 : m * r / (m + 1) < r := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · rw [Finset.sum_eq_zero, add_zero]
      · exact hh' y
      · intro i hi
        have h2 : (χ : ℝ → ℝ) =ᶠ[𝓝 (y - i)] fun _ => 0 := by
          filter_upwards [continuous_abs.continuousAt.eventually
            (lt_mem_nhds (show 1 / 3 < |y - i| by linarith [hfar y hy i hi]))] with z hz
          exact hχ0 z hz.le
        rw [h2.deriv_eq, deriv_const, zero_mul]
  have hTI : ∀ q, T q ∈ Icc a c := by
    rintro ⟨b, y⟩
    have h1 : ∀ y : ℝ, y ∉ Ioo (0 : ℝ) (m + 1) → T (b, y) = h y := fun y hy =>
      hTh b y fun i hi h2 => absurd h2 (by linarith [hfar y hy i hi])
    by_cases hy : y ∈ Ioo (0 : ℝ) (m + 1)
    · have h2 := (strictMono_vertical hT hTd b hy.1).le
      have h3 := (strictMono_vertical hT hTd b hy.2).le
      simp only at h2 h3
      rw [h1 0 (by simp)] at h2
      rw [h1 (m + 1) (by simp)] at h3
      exact ⟨(hhI 0).1.trans h2, h3.trans (hhI _).2⟩
    · exact h1 y hy ▸ hhI y
  refine ⟨ε / 4, fun q => (σ q.1, T q), hδ, isWindow_of_fderiv_pos hσ hσi hσd hT hTd fun q =>
    (hσn q.1).2.2 _ (hTI q), fun q => ?_, fun y => ?_, fun q hq => hσ2 _ hq, fun q hq => ?_⟩
  · have h1 : ∀ i ∈ Finset.Icc 1 m, T (q.1, i) = G (h i) (σ q.1) := fun i hi => by
      have h2 : ∑ j ∈ Finset.Icc 1 m, χ ((i : ℝ) - j) * (G (h j) (σ q.1) - h j) =
          G (h i) (σ q.1) - h i := by
        rw [Finset.sum_eq_single_of_mem i hi]
        · rw [sub_self, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), one_mul]
        · intro j _ hji
          have h3 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hji.symm))
          rw [hχ0 _ (by linarith), zero_mul]
      simp only [T, h2, add_sub_cancel]
    rw [(hσn q.1).2.1 _ (hTI q)]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxS, hGx⟩
      obtain ⟨i, hi1, him, rfl⟩ := (hS x hx).1 hxS
      rw [← h1 i (Finset.mem_Icc.2 ⟨hi1, him⟩)] at hGx
      exact ⟨i, hi1, him, ((strictMono_vertical hT hTd q.1).injective hGx).symm⟩
    · rintro ⟨i, hi1, him, hqi⟩
      have hi := Finset.mem_Icc.2 ⟨hi1, him⟩
      exact ⟨h i, hhI i, hSi i hi, by rw [← h1 i hi, ← hqi]⟩
  · exact Prod.ext hσ0 (hTh 0 y fun i _ _ => by rw [hσ0, hG0])
  · exact hTh q.1 q.2 fun i hi hqi => (((hσn q.1).1 i hi).2.2)
      (hq i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 hqi)

/-- The common points of the segment of the last axis between `a` and `c` with a set that crosses it
are the values at the integers from `1` to `m` of an increasing function. -/
theorem exists_heights {S : Set (ℂ × ℝ)} {a c : ℝ} (hac : a < c)
    (hoff : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∉ S → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∉ S)
    (hon : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ S → CrossesAt S (0, 1) (0, x))
    (ha : ((0 : ℂ), a) ∉ S) (hc : ((0 : ℂ), c) ∉ S) :
    ∃ (m : ℕ) (h : ℝ → ℝ), ContDiff ℝ ∞ h ∧ (∀ y, 0 < deriv h y) ∧ (∀ y, h y ∈ Ioo a c) ∧
      ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ S ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ h i = x := by
  obtain ⟨m, x, hx0, hxm, hlt, hx⟩ := exists_enumeration (exists_sheets hoff hon).1 hac fun y hy =>
    ⟨hy.1.1.lt_of_ne fun h => ha (h ▸ hy.2), hy.1.2.lt_of_ne fun h => hc (h ▸ hy.2)⟩
  obtain ⟨h, hh, hh', hhI, hhi⟩ := exists_interpolation hlt
  rw [hx0, hxm] at hhI
  refine ⟨m, h, hh, hh', hhI, fun y hy => ?_⟩
  have h1 : ((0 : ℂ), y) ∈ S ↔ ∃ i, 1 ≤ i ∧ i ≤ m ∧ x i = y := by
    rw [← hx y]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  rw [h1]
  exact exists_congr fun i => and_congr_right fun h2 => and_congr_right fun h3 => by
    rw [hhi i h2 h3]

/-- The linear involution of space which exchanges the first and the last coordinate. -/
def swapAxes : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight Complex.I).prod
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))

theorem swapAxes_apply (q : ℂ × ℝ) : swapAxes q = ((q.2 : ℂ) + q.1.im * Complex.I, q.1.re) := by
  simp [swapAxes]

theorem swapAxes_swapAxes (q : ℂ × ℝ) : swapAxes (swapAxes q) = q := by
  simp [swapAxes_apply]

/-- The preimage of a set is crossed by the vectors whose images cross the set. -/
theorem CrossesAt.preimage {U : Set (ℂ × ℝ)} {H : ℂ × ℝ → ℂ × ℝ} (hH : ContDiff ℝ ∞ H)
    {v q : ℂ × ℝ} (h : CrossesAt U (fderiv ℝ H q v) (H q)) : CrossesAt (H ⁻¹' U) v q := by
  obtain ⟨V, f, hV, hqV, hf, hU, hd⟩ := h
  refine ⟨H ⁻¹' V, f ∘ H, hV.preimage hH.continuous, hqV, hf.comp hH.contDiffOn fun q hq => hq,
    fun q hq => hU _ hq, ?_⟩
  rwa [fderiv_comp _ ((hf.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp))
    (hH.differentiable (by simp) _)]

/-- A set which a vector crosses at a point of it contains no other near points of the line. -/
theorem CrossesAt.eventually_notMem {S : Set (ℂ × ℝ)} {x : ℝ} (h : CrossesAt S (0, 1) (0, x)) :
    ∀ᶠ y in 𝓝[≠] x, ((0 : ℂ), y) ∉ S := by
  obtain ⟨V, f, hV, hxV, hf, hS, hd⟩ := h
  have h0 : HasDerivAt (fun t : ℝ => ((0 : ℂ), t)) ((0 : ℂ), (1 : ℝ)) x :=
    (hasDerivAt_const x (0 : ℂ)).prodMk (hasDerivAt_id x)
  have h1 : HasDerivAt (fun t => f (0, t)) (fderiv ℝ f (0, x) (0, 1)) x :=
    ((hf.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x h0
  filter_upwards [h1.eventually_ne (c := 0) hd,
    nhdsWithin_le_nhds (h0.continuousAt.eventually (hV.mem_nhds hxV))] with y hy hyV
  rwa [hS _ hyV]

/-- **Straight neighbourhoods, with a formula.**  Let the curve `G (x, 0)`, where `G` is an
embedding of the space, run inside the open set `Ω` and cross the surface `U` at each common point,
for `x` between `a` and `c`, and let its ends lie on `U`.  Then there is a window in which it runs
from the first to the last of finitely many parallel planes, and these are the surface.  Near the
axis it is `G` after a map which shrinks the planes and moves them along the axis; off the planes of
the surface they are not bent. -/
theorem exists_lineWindow_formula {Ω U : Set (ℂ × ℝ)} {G : ℂ × ℝ → ℂ × ℝ} (hG : IsWindow univ G)
    (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) {a c : ℝ} (hac : a ≤ c)
    (hGΩ : ∀ x ∈ Icc a c, G ((x : ℂ), (0 : ℝ)) ∈ Ω)
    (hon : ∀ x ∈ Icc a c, G ((x : ℂ), (0 : ℝ)) ∈ U →
      CrossesAt U (fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0)) (G ((x : ℂ), (0 : ℝ))))
    (ha : G ((a : ℂ), (0 : ℝ)) ∈ U) (hc : G ((c : ℂ), (0 : ℝ)) ∈ U) :
    ∃ (m : ℕ) (f : ℂ × ℝ → ℂ × ℝ) (φ : ℝ → ℝ) (δ : ℝ) (T : ℂ × ℝ → ℝ), IsWindow Ω f ∧
      f ⁻¹' U = planes (m + 1) ∧ StrictMono φ ∧ φ 1 = a ∧ φ (m + 1) = c ∧
      (∀ x : ℝ, f ((x : ℂ), (0 : ℝ)) = G ((φ x : ℂ), (0 : ℝ))) ∧ 0 < δ ∧
      (∀ q : ℂ × ℝ, q.1.im ^ 2 + q.2 ^ 2 ≤ 4 →
        f q = G ((T q : ℂ) + (δ * q.1.im : ℝ) * Complex.I, δ * q.2)) ∧
      ∀ q : ℂ × ℝ, (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → 1 / 3 ≤ |q.1.re - i|) → T q = φ q.1.re := by
  have hs0 : ∀ x : ℝ, swapAxes (0, x) = ((x : ℂ), (0 : ℝ)) := fun x => by simp [swapAxes_apply]
  set H : ℂ × ℝ → ℂ × ℝ := G ∘ swapAxes with hH
  have hHw : IsWindow univ H := hG.comp_of_inverse swapAxes.contDiff swapAxes.contDiff
    swapAxes_swapAxes swapAxes_swapAxes
  have hH0 : ∀ x : ℝ, H (0, x) = G ((x : ℂ), (0 : ℝ)) := fun x => congrArg G (hs0 x)
  have hHc := hHw.contDiff.continuous
  -- the surface in the coordinates crosses the last axis
  have hcross : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ H ⁻¹' U → CrossesAt (H ⁻¹' U) (0, 1) (0, x) := by
    intro x hx hxU
    refine CrossesAt.preimage hHw.contDiff ?_
    have h1 : fderiv ℝ H (0, x) (0, 1) = fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0) := by
      rw [hH, fderiv_comp _ (hG.contDiff.differentiable (by simp) _) swapAxes.differentiableAt,
        swapAxes.fderiv, hs0]
      simp [swapAxes_apply]
    rw [h1, hH0]
    exact hon x hx (by rwa [mem_preimage, hH0] at hxU)
  have hD : IsOpen (H ⁻¹' Ω) := hΩ.preimage hHc
  have hline : Continuous fun x : ℝ => ((0 : ℂ), x) := Continuous.prodMk_right 0
  have ha' : H (0, a) ∈ U := (hH0 a).symm ▸ ha
  have hc' : H (0, c) ∈ U := (hH0 c).symm ▸ hc
  have hnear : ∀ x ∈ Icc a c, ((0 : ℂ), x) ∈ H ⁻¹' U →
      ∀ᶠ y in 𝓝[≠] x, ((0 : ℂ), y) ∈ H ⁻¹' Ω ∧ ((0 : ℂ), y) ∉ H ⁻¹' U := fun x hx hxU => by
    have h1 : H (0, x) ∈ Ω := (hH0 x).symm ▸ hGΩ x hx
    filter_upwards [nhdsWithin_le_nhds (hline.continuousAt.eventually (hD.mem_nhds h1)),
      (hcross x hx hxU).eventually_notMem] with y h2 h3 using ⟨h2, h3⟩
  obtain ⟨a₁, ha₁, ha₂⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
    (nhdsWithin_mono a (fun x (hx : x < a) => hx.ne) (hnear a (left_mem_Icc.2 hac) ha'))
  obtain ⟨c₁, hc₁, hc₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (nhdsWithin_mono c (fun x (hx : c < x) => hx.ne') (hnear c (right_mem_Icc.2 hac) hc'))
  have hcases : ∀ x ∈ Icc a₁ c₁, x ∈ Icc a c ∨
      (((0 : ℂ), x) ∈ H ⁻¹' Ω ∧ ((0 : ℂ), x) ∉ H ⁻¹' U) := fun x hx => by
    rcases lt_or_ge x a with h1 | h1
    · exact Or.inr (ha₂ ⟨hx.1, h1⟩)
    rcases lt_or_ge c x with h2 | h2
    · exact Or.inr (hc₂ ⟨h2, hx.2⟩)
    · exact Or.inl ⟨h1, h2⟩
  have hxΩ : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∈ H ⁻¹' Ω := fun x hx => by
    rcases hcases x hx with h | h
    exacts [show H (0, x) ∈ Ω from (hH0 x).symm ▸ hGΩ x h, h.1]
  have hoff : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∉ H ⁻¹' U → ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∉ H ⁻¹' U :=
    fun x hx hxU => by
      filter_upwards [(hU.preimage hHc).mem_nhds (show _ ∈ H ⁻¹' (Ω \ U) from ⟨hxΩ x hx, hxU⟩)]
        with q hq using hq.2
  have hon' : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∈ H ⁻¹' U → CrossesAt (H ⁻¹' U) (0, 1) (0, x) :=
    fun x hx hxU => hcross x ((hcases x hx).resolve_right fun h => h.2 hxU) hxU
  obtain ⟨m, φ, hφs, hφ', hφI, hφS⟩ := exists_heights (ha₁.trans_le (hac.trans hc₁.le)) hoff hon'
    (ha₂ ⟨le_rfl, ha₁⟩).2 (hc₂ ⟨hc₁, le_rfl⟩).2
  have hφI' := fun y => Ioo_subset_Icc_self (hφI y)
  have hφ : StrictMono φ := strictMono_of_deriv_pos hφ'
  obtain ⟨δ, f, hδ, hf, hfU, hf0, hfδ, hfT⟩ :=
    exists_axisWindow hφs hφ' hφI' hD hxΩ hoff hon' hφS
  obtain ⟨i, hi1, him, hia⟩ := (hφS a ⟨ha₁.le, hac.trans hc₁.le⟩).1 ha'
  obtain ⟨j, hj1, hjm, hjc⟩ := (hφS c ⟨ha₁.le.trans hac, hc₁.le⟩).1 hc'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hmem : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → φ k ∈ Icc a c := fun k h1 h2 =>
    (hcases (φ k) (hφI' k)).resolve_right fun h => h.2 ((hφS _ (hφI' k)).2 ⟨k, h1, h2, rfl⟩)
  have h1a : φ 1 = a := by
    have h1 := hmem 1 le_rfl (by omega)
    rw [Nat.cast_one] at h1
    exact le_antisymm (hia ▸ hφ.monotone (by exact_mod_cast hi1)) h1.1
  have hmc : φ (m + 1) = c := by
    have h1 := hmem (m + 1) (by omega) le_rfl
    push_cast at h1
    exact le_antisymm h1.2 (hjc ▸ hφ.monotone (by exact_mod_cast hjm))
  refine ⟨m, H ∘ f ∘ swapAxes, φ, δ, fun q => (f (swapAxes q)).2, ?_, ?_, hφ, h1a, hmc, fun x => ?_,
    hδ, fun q hq => ?_, fun q hq => ?_⟩
  · exact (ComparisonTheorems.WehrliEmbedded.isWindow_comp hf hD hHw.contDiff.contDiffOn
      hHw.injective.injOn (fun x _ => hHw.bijective_fderiv x) fun q hq => hq).comp_of_inverse
        swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes
  · ext q
    refine (hfU (swapAxes q)).trans ⟨?_, ?_⟩
    · rintro ⟨k, h1, h2, h3⟩
      refine ⟨⟨k - 1, by omega⟩, h3.trans ?_⟩
      push_cast [Nat.cast_sub h1]
      ring
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by omega, by omega, by push_cast; exact hk⟩
  · have h1 : swapAxes ((x : ℂ), (0 : ℝ)) = (0, x) := by simp [swapAxes_apply]
    rw [comp_apply, comp_apply, h1, hf0, hH0]
  · have h1 : ‖(swapAxes q).1‖ ≤ 2 := by
      rw [swapAxes_apply, Complex.norm_add_mul_I]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have h2 : (f (swapAxes q)).1.im = δ * q.1.im := by rw [hfδ _ h1]; simp [swapAxes_apply]
    have h3 : (f (swapAxes q)).1.re = δ * q.2 := by rw [hfδ _ h1]; simp [swapAxes_apply]
    show G (swapAxes (f (swapAxes q))) = _
    rw [swapAxes_apply, h2, h3]
  · refine hfT (swapAxes q) fun k h1 h2 h3 => absurd h3 (not_lt.2 (hq k h1 h2))

/-- **Straight neighbourhoods.**  Let the curve `G (x, 0)`, where `G` is an embedding of the space,
run inside the open set `Ω` and cross the surface `U` at each common point, for `x` between `a` and
`c`.  If its ends lie on `U`, then it has a neighbourhood with coordinates in which it runs from the
first to the last of finitely many parallel planes, and these are the surface. -/
theorem exists_lineWindow {Ω U : Set (ℂ × ℝ)} {G : ℂ × ℝ → ℂ × ℝ} (hG : IsWindow univ G)
    (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) {a c : ℝ} (hac : a ≤ c)
    (hGΩ : ∀ x ∈ Icc a c, G ((x : ℂ), (0 : ℝ)) ∈ Ω)
    (hon : ∀ x ∈ Icc a c, G ((x : ℂ), (0 : ℝ)) ∈ U →
      CrossesAt U (fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0)) (G ((x : ℂ), (0 : ℝ))))
    (ha : G ((a : ℂ), (0 : ℝ)) ∈ U) (hc : G ((c : ℂ), (0 : ℝ)) ∈ U) :
    ∃ (m : ℕ) (f : ℂ × ℝ → ℂ × ℝ), IsWindow Ω f ∧ f ⁻¹' U = planes (m + 1) ∧
      ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ 1 = a ∧ φ (m + 1) = c ∧
        ∀ x : ℝ, f ((x : ℂ), (0 : ℝ)) = G ((φ x : ℂ), (0 : ℝ)) := by
  obtain ⟨m, f, φ, -, -, hf, hfU, hφ, h1, hm, h, -⟩ :=
    exists_lineWindow_formula hG hΩ hU hac hGΩ hon ha hc
  exact ⟨m, f, hf, hfU, φ, hφ, h1, hm, h⟩

end RefinedNotions.EmbeddedLocal
