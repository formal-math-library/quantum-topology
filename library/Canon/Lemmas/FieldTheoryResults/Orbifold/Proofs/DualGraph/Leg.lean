/-
The smooth framed line from a coupon to a face.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.FieldAlong
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.RoughLeg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The line from a coupon to a face

The rough line is smoothed beyond the coupon.  A smooth framing on the positive side of the sheets,
in front of the coupon at its foot, is found by a vector field along the line and is carried over
into that of the germ at the face.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.IsLeg`: a line from a coupon to a face.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_isLeg`: there is one for every germ.
* `FieldTheoryResults.Orbifold.Dual.IsLeg.injOn`: it is embedded.
-/

open Set Filter Function RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}
  {s : T.Simplex 3} {e : ℝ} {i : Fin 4} {Q : CouponSquare s e}
  {P L : ℝ → TangentBundle (𝓡∂ (2 + 1)) M}

/-- A smooth framed line over `[0, 1]` from the square `Q` to the face without the vertex `i`,
ending as the germ `P` read backwards: it stays in its quarter beside the square, the opposite
coordinate falls along it and it is framed on the positive side of the sheets, at its foot in
front of the square. -/
structure IsLeg (Q : CouponSquare s e) (i : Fin 4)
    (P L : ℝ → TangentBundle (𝓡∂ (2 + 1)) M) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ L (Icc 0 1)
  /-- It leaves the square straight. -/
  stretch : ∀ u ∈ Icc (0 : ℝ) (1 / 4), (L u).1 = Q.square (legStart e i u)
  /-- It ends as the germ. -/
  final : ∃ c < (1 : ℝ), ∀ u ∈ Icc c 1, L u = P (1 - u)
  /-- It runs inside the tetrahedron. -/
  mem : ∀ u ∈ Ico (0 : ℝ) 1, (L u).1 ∈ cellInterior s
  /-- The opposite coordinate falls. -/
  falls : ∀ u ∈ Icc (0 : ℝ) 1, rate (cellVelocity T s (germVelocity L 1 u)) i < 0
  /-- The framing is on the positive side of the sheets. -/
  sheets : ∀ u ∈ Icc (0 : ℝ) 1, (-1 : ℝ) ^ (i : ℕ) *
    det3 (cellVelocity T s (germVelocity L 1 u)) (sheetRow i) (cellVelocity T s (L u)) < 0
  /-- The front is up at the foot. -/
  front_up : (-1 : ℝ) ^ (i : ℕ) *
    det3 (cellVelocity T s (germVelocity L 1 0)) (sheetRow i) (-1, 1, 1) < 0
  /-- The framing at the foot is in front of the square. -/
  front : 0 < e * det3 (fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i 0) (1, 0))
    (fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i 0) (0, 1)) (cellVelocity T s (L 0))
  /-- It stays in its quarter. -/
  quarter : ∀ u ∈ Icc (0 : ℝ) 1, InQuarter i (bary (cellCoord T s (L u).1))
  /-- Beyond its straight stretch it is higher than the square. -/
  above : ∀ u ∈ Icc (0 : ℝ) 1, 1 / 4 < u → Q.threshold < height i (cellCoord T s (L u).1)

omit [T2Space M] [CompactSpace M] in
/-- The coordinates of the velocity of a curve are the derivative of its coordinates. -/
theorem cellVelocity_eq_of_hasDerivWithinAt (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {h : ℝ → M}
    (hh : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ h (Icc 0 1))
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ T.simplex s.1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {S : Set ℝ} (hS : S ⊆ Icc 0 1) (hSu : UniqueDiffWithinAt ℝ S u) {d : ℝ × ℝ × ℝ}
    (hd : HasDerivWithinAt (cellCoord T s ∘ h) d S u) :
    cellVelocity T s (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨u, (1 : ℝ)⟩) = d := by
  have h1 := (hasDerivWithinAt_cellCoord hT
    ((hh u hu).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    (fun w hw => hin w hw) (hin u hu)).mono hS
  exact hSu.eq_deriv _ h1 hd

/-- **The curve of the line.** -/
theorem exists_legCurve (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (Q : CouponSquare s e)
    (he : e = 1 ∨ e = -1) {δ : ℝ} (hg : IsGerm T s i P δ) :
    ∃ (h : ℝ → M) (b : ℝ), 1 / 2 < b ∧ b < 1 ∧ 1 - b < δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ h (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) (1 / 4), h u = Q.square (legStart e i u)) ∧
      (∀ u ∈ Icc b 1, h u = (P (1 - u)).1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, h u ∈ cellInterior s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, rate (cellVelocity T s
        (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨u, (1 : ℝ)⟩)) i < 0) ∧
      (∀ u ∈ Icc b 1, cellVelocity T s
        (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨u, (1 : ℝ)⟩) =
          -cellVelocity T s (germVelocity P δ (1 - u))) ∧
      cellVelocity T s (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨0, (1 : ℝ)⟩) =
        fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i 0) (0, legSide e i) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, InQuarter i (bary (cellCoord T s (h u))) ∧
        (1 / 4 < u → Q.threshold < height i (cellCoord T s (h u))) := by
  classical
  obtain ⟨γ, d, hd0, hd4, hdδ, hd, hγ, hγQ, hγP, hγΩ⟩ := exists_roughLeg hT Q he hg
  obtain ⟨O, hO, hwO, hsm⟩ := Q.smooth
  have hwide : ∀ u ∈ Ioc (-1 / 4 : ℝ) (3 / 8), legStart e i u ∈ wideSquare := fun u hu => by
    obtain ⟨A', hA, -⟩ := exists_stretch hT Q he i
    exact (hA u hu).2
  have hls : ContDiff ℝ ∞ (legStart e i) :=
    contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul (contDiff_const.add contDiff_id)))
  have hQsm : ∀ u ∈ Ioc (-1 / 4 : ℝ) (3 / 8),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (Q.square ∘ legStart e i) u := fun u hu =>
    (hsm.contMDiffAt (hO.mem_nhds (hwO (hwide u hu)))).comp u hls.contMDiff.contMDiffAt
  have hPsub : MapsTo (fun u : ℝ => 1 - u) (Icc (1 - d) 1) (Icc 0 δ) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hPsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun u => (P (1 - u)).1) (Icc (1 - d) 1) :=
    (contMDiffOn_proj hg.smooth).comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hPsub
  have hends : ∀ u ∈ Ioo (-1 / 4 : ℝ) 1 \ Icc (3 / 8) (1 - d),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ γ u := fun u ⟨hu, hu'⟩ => by
    rcases lt_or_ge u (3 / 8) with h | h
    · exact (hQsm u ⟨hu.1, h.le⟩).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hu.1 h) fun w hw => hγQ w ⟨hw.1, hw.2.le⟩)
    · have h' : 1 - d < u := not_le.1 fun hc => hu' ⟨h, hc⟩
      exact ((hPsm u ⟨h'.le, hu.2.le⟩).contMDiffAt (Icc_mem_nhds h' hu.2)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h' hu.2) fun w hw => hγP w ⟨hw.1.le, hw.2⟩)
  set b := 1 - d / 2 with hb
  have hb1 : b < 1 := by linarith
  have hUs : Icc (5 / 16 : ℝ) b ⊆ Ioo (-1 / 4) 1 := fun u hu =>
    ⟨by linarith [hu.1], hu.2.trans_lt hb1⟩
  obtain ⟨γ', hγ', hout, hΩ⟩ := exists_smooth_curve isOpen_Ioo hγ
    (show (5 / 16 : ℝ) < 3 / 8 by norm_num) (show (3 / 8 : ℝ) ≤ 1 - d by linarith)
    (show 1 - d < b by linarith) hUs
    (fun u hu => cellInterior_subset_interior hT s (hγΩ u hu).1)
    (isOpen_legJets hT s i Q.threshold) hγΩ hends
  set h : ℝ → M := fun u => if u < b then γ' u else (P (1 - u)).1
  have hhU : ∀ u ∈ Ioo (-1 / 4 : ℝ) 1, h u = γ' u := fun u hu => by
    by_cases hc : u < b
    · exact if_pos hc
    · rw [show h u = (P (1 - u)).1 from if_neg hc, hout u fun hm => hc hm.2,
        hγP u ⟨by linarith [not_lt.1 hc], hu.2⟩]
  have hhb : ∀ u ∈ Icc b 1, h u = (P (1 - u)).1 := fun u hu => if_neg (not_lt.2 hu.1)
  have hhQ : ∀ u ∈ Ioc (-1 / 4 : ℝ) (5 / 16), h u = Q.square (legStart e i u) := fun u hu => by
    rw [hhU u ⟨hu.1, by linarith [hu.2]⟩, hout u fun hm => by linarith [hm.1, hu.2],
      hγQ u ⟨hu.1, by linarith [hu.2]⟩]
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ h (Icc 0 1) := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | hu1
    · refine ((hPsm 1 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
        ?_ (hhb 1 ⟨hb1.le, le_rfl⟩)
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (show 1 - d < (1 : ℝ) by linarith))] with w hw hw'
          using ⟨hw'.le, hw.2⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hb1)] with w hw hw'
          using hhb w ⟨hw'.le, hw.2⟩
    · have huU : u ∈ Ioo (-1 / 4 : ℝ) 1 := ⟨by linarith [hu.1], hu1⟩
      exact ((hγ'.contMDiffAt (isOpen_Ioo.mem_nhds huU)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds huU) hhU)).contMDiffWithinAt
  have hin : ∀ u ∈ Ico (0 : ℝ) 1, h u ∈ cellInterior s := fun u hu => by
    rcases le_or_gt u (5 / 16) with h' | h'
    · rw [hhQ u ⟨by linarith [hu.1], h'⟩]
      exact Q.mem_cellInterior _ (hwide u ⟨by linarith [hu.1], by linarith⟩)
    rcases le_or_gt u b with h'' | h''
    · rw [hhU u ⟨by linarith, hu.2⟩]
      exact (hΩ u ⟨h'.le, h''⟩).1
    · rw [hhb u ⟨h''.le, hu.2.le⟩]
      exact hg.mem _ ⟨by linarith [hu.2], by linarith⟩
  have hins : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ T.simplex s.1 := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [hhb 1 ⟨hb1.le, le_rfl⟩, sub_self, hg.base]
      exact cellPoint_mem s _
    · exact cellInterior_subset s (hin u ⟨hu.1, hu1⟩)
  have hPin : ∀ τ ∈ Icc 0 δ, (P τ).1 ∈ T.simplex s.1 := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h'
    · exact hg.base ▸ cellPoint_mem s _
    · exact cellInterior_subset s (hg.mem τ ⟨h', hτ.2⟩)
  have hvelQ : ∀ u ∈ Ico (0 : ℝ) (5 / 16), cellVelocity T s
      (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨u, (1 : ℝ)⟩) =
        fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i u) (0, legSide e i) := fun u hu => by
    have hlu : HasDerivAt (legStart e i) ((0 : ℝ), legSide e i) u :=
      ((hasDerivAt_const u (legPlace i)).prodMk ((((hasDerivAt_id u).const_add
        (1 / 2 : ℝ)).const_mul (legSide e i)).const_add (1 / 2 : ℝ))).congr_deriv (by simp)
    refine cellVelocity_eq_of_hasDerivWithinAt hT hsmooth hins ⟨hu.1, by linarith [hu.2]⟩
      (S := Icc 0 (5 / 16)) (Icc_subset_Icc le_rfl (by norm_num))
      ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 5 / 16)) u ⟨hu.1, hu.2.le⟩) ?_
    exact (((Q.differentiableAt _ (hwide u ⟨by linarith [hu.1], by linarith [hu.2]⟩)).hasFDerivAt
      ).comp_hasDerivAt u hlu).hasDerivWithinAt.congr
      (fun w hw => congrArg (cellCoord T s) (hhQ w ⟨by linarith [hw.1], hw.2⟩))
      (congrArg (cellCoord T s) (hhQ u ⟨by linarith [hu.1], hu.2.le⟩))
  have hvelP : ∀ u ∈ Icc b 1, cellVelocity T s
      (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨u, (1 : ℝ)⟩) =
        -cellVelocity T s (germVelocity P δ (1 - u)) := fun u hu => by
    have hsub : MapsTo (fun w : ℝ => 1 - w) (Icc b 1) (Icc 0 δ) := fun w hw =>
      hPsub ⟨by linarith [hw.1], hw.2⟩
    refine cellVelocity_eq_of_hasDerivWithinAt hT hsmooth hins ⟨by linarith [hu.1], hu.2⟩
      (S := Icc b 1) (Icc_subset_Icc (by linarith) le_rfl) ((uniqueDiffOn_Icc hb1) u hu) ?_
    have h1 := hasDerivWithinAt_germ hT hg.smooth (hsub hu) hPin
    exact ((h1.scomp u ((hasDerivAt_id' u).const_sub 1).hasDerivWithinAt hsub).congr_deriv
      (by simp)).congr (fun w hw => congrArg (cellCoord T s) (hhb w hw))
      (congrArg (cellCoord T s) (hhb u hu))
  refine ⟨h, b, by linarith, hb1, by linarith, hsmooth,
    fun u hu => hhQ u ⟨by linarith [hu.1], by linarith [hu.2]⟩, hhb, hin, fun u hu => ?_, hvelP,
    hvelQ 0 ⟨le_rfl, by norm_num⟩, fun u hu => ?_⟩
  · rcases lt_or_ge u (5 / 16) with h' | h'
    · rw [hvelQ u ⟨hu.1, h'⟩]
      exact Q.falls i u ⟨hu.1, by linarith⟩
    rcases le_or_gt b u with h'' | h''
    · rw [hvelP u ⟨h'', hu.2⟩, map_neg, Pi.neg_apply, neg_lt_zero]
      exact hg.rises _ ⟨by linarith [hu.2], by linarith⟩
    · have huU : u ∈ Ioo (-1 / 4 : ℝ) 1 := ⟨by linarith, h''.trans hb1⟩
      have hev := eventually_of_mem (isOpen_Ioo.mem_nhds huU) hhU
      have hat := ((hγ'.contMDiffAt (isOpen_Ioo.mem_nhds huU)).congr_of_eventuallyEq
        hev).mdifferentiableAt (by simp)
      rw [tangentMapWithin_eq_tangentMap
        ((uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)) u hu) hat]
      have hj := (hΩ u ⟨h', h''.le⟩).2.2
      rwa [← jet_congr hev] at hj
  · rcases le_or_gt u (5 / 16) with h' | h'
    · rw [hhQ u ⟨by linarith [hu.1], h'⟩]
      exact ⟨Q.inQuarter i u ⟨hu.1, by linarith⟩,
        fun h4 => Q.lt_height i u ⟨h4.le, by linarith⟩⟩
    rcases le_or_gt b u with h'' | h''
    · rw [hhb u ⟨h'', hu.2⟩]
      have := hd (1 - u) ⟨by linarith [hu.2], by linarith⟩
      exact ⟨this.1, fun _ => this.2⟩
    · rw [hhU u ⟨by linarith, h''.trans hb1⟩]
      have := (hΩ u ⟨h'.le, h''.le⟩).2.1
      exact ⟨this.2.1, fun _ => this.2.2⟩

/-- **The line from a coupon to a face** ending as a given germ. -/
theorem exists_isLeg (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (Q : CouponSquare s e)
    (he : e = 1 ∨ e = -1) {δ : ℝ} (hg : IsGerm T s i P δ) : ∃ L, IsLeg Q i P L := by
  classical
  obtain ⟨h, b, hb, hb1, hbδ, hh, hhQ, hhb, hin, hfall, hvelP, hvel0, hqh⟩ :=
    exists_legCurve hT Q he hg
  have hins : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ T.simplex s.1 := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [hhb 1 ⟨hb1.le, le_rfl⟩, sub_self, hg.base]
      exact cellPoint_mem s _
    · exact cellInterior_subset s (hin u ⟨hu.1, hu1⟩)
  set V : ℝ → ℝ × ℝ × ℝ := fun u => cellVelocity T s
    (tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) h (Icc 0 1) ⟨u, (1 : ℝ)⟩)
  have hVc : ContinuousOn V (Icc 0 1) :=
    continuousOn_germVelocity (P := fun u => (⟨h u, (0 : EuclideanSpace ℝ (Fin (2 + 1)))⟩ :
      TangentBundle (𝓡∂ (2 + 1)) M)) hT hh zero_lt_one hins
  set b₁ := (1 + b) / 2
  have hbb₁ : b < b₁ := by simp only [b₁]; linarith
  have hb₁1 : b₁ < 1 := by simp only [b₁]; linarith
  have hK : Icc 0 b₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hb₁1.le
  have hb₁0 : (0 : ℝ) ≤ b₁ := by linarith
  set a : ℝ → ℝ × ℝ × ℝ := fun u => V (projIcc 0 b₁ hb₁0 u)
  have ha : Continuous a := (hVc.mono hK).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc 0 b₁ hb₁0 u).2
  set R₀ := fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i 0) (1, 0)
  set U₀ := fderiv ℝ (cellCoord T s ∘ Q.square) (legStart e i 0) (0, 1)
  set Ω : Set (ℝ × TangentBundle (𝓡∂ (2 + 1)) M) := {z | z.2.1 ∈ cellInterior s ∧
    (-1 : ℝ) ^ (i : ℕ) * det3 (a z.1) (sheetRow i) (cellVelocity T s z.2) < 0 ∧
    (0 < z.1 ∨ 0 < e * det3 R₀ U₀ (cellVelocity T s z.2))}
  have hp : Continuous fun z : ℝ × TangentBundle (𝓡∂ (2 + 1)) M => z.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hΩ : IsOpen Ω := by
    have hcv : ContinuousOn (fun z : ℝ × TangentBundle (𝓡∂ (2 + 1)) M =>
        (z.1, cellVelocity T s z.2)) ((fun z => z.2.1) ⁻¹' cellInterior s) :=
      continuous_fst.continuousOn.prodMk ((continuousOn_cellVelocity hT s).comp
        continuous_snd.continuousOn fun z hz => cellInterior_subset s hz)
    have hd3 : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        det3 p.1 p.2.1 p.2.2 := by
      unfold det3
      fun_prop
    have hW : IsOpen {p : ℝ × ℝ × ℝ × ℝ |
        (-1 : ℝ) ^ (i : ℕ) * det3 (a p.1) (sheetRow i) p.2 < 0 ∧
          (0 < p.1 ∨ 0 < e * det3 R₀ U₀ p.2)} := by
      simp only [ofPred_and, ofPred_or]
      refine (isOpen_lt (continuous_const.mul (hd3.comp ((ha.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)))) continuous_const).inter
        ((isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const
          (continuous_const.mul (hd3.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_snd))))))
    exact hcv.isOpen_inter_preimage ((isOpen_cellInterior s).preimage hp) hW
  have hdet : ∀ (c c' : ℝ) (x y w w' : ℝ × ℝ × ℝ),
      det3 x y (c • w + c' • w') = c * det3 x y w + c' * det3 x y w' := fun c c' x y w w' => by
    simp [det3]
    ring
  have hlin : ∀ (x : M) (c c' : ℝ) (v v' : EuclideanSpace ℝ (Fin (2 + 1))),
      cellVelocity T s ⟨x, c • v + c' • v'⟩ =
        c • cellVelocity T s ⟨x, v⟩ + c' • cellVelocity T s ⟨x, v'⟩ := fun x c c' v v' => by
    rw [cellVelocity_add, cellVelocity_smul, cellVelocity_smul]
  have hneg : ∀ {A B c c' : ℝ}, A < 0 → B < 0 → 0 ≤ c → 0 ≤ c' → c + c' = 1 →
      c * A + c' * B < 0 := fun {A B c c'} hA hB hc hc' hcc =>
    mem_Iio.1 (convex_Iio (𝕜 := ℝ) 0 (mem_Iio.2 hA) (mem_Iio.2 hB) hc hc' hcc)
  have hconv : ∀ u x, Convex ℝ {v : TangentSpace (𝓡∂ (2 + 1)) x |
      (u, (⟨x, v⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) ∈ Ω} := fun u x v hv v' hv' c c' hc hc' hcc => by
    obtain ⟨hx, hs, hf⟩ := hv
    obtain ⟨-, hs', hf'⟩ := hv'
    have e1 : cellVelocity T s ⟨x, c • v + c' • v'⟩ =
        c • cellVelocity T s ⟨x, v⟩ + c' • cellVelocity T s ⟨x, v'⟩ := hlin x c c' v v'
    refine ⟨hx, ?_, ?_⟩
    · show _ * det3 _ _ (cellVelocity T s ⟨x, c • v + c' • v'⟩) < 0
      rw [e1, hdet, mul_add, mul_left_comm, mul_left_comm _ c']
      exact hneg hs hs' hc hc' hcc
    · rcases hf with hf | hf
      · exact Or.inl hf
      rcases hf' with hf' | hf'
      · exact Or.inl hf'
      refine Or.inr ?_
      show 0 < e * det3 _ _ (cellVelocity T s ⟨x, c • v + c' • v'⟩)
      rw [e1, hdet, mul_add, mul_left_comm, mul_left_comm _ c']
      exact mem_Ioi.1 (convex_Ioi (𝕜 := ℝ) 0 (mem_Ioi.2 hf) (mem_Ioi.2 hf') hc hc' hcc)
  have hu1 : ∀ {u}, u ∈ Icc 0 b₁ → u ∈ Ico (0 : ℝ) 1 := fun {u} hu =>
    ⟨hu.1, hu.2.trans_lt hb₁1⟩
  have hau : ∀ {u}, u ∈ Icc 0 b₁ → a u = V u := fun {u} hu => by
    simp only [a, projIcc_of_mem hb₁0 hu]
  have hanti : StrictAntiOn (fun u => bary (cellCoord T s (h u)) i) (Icc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun u => rate (V u) i) (convex_Icc _ _)
      (((continuous_apply i).comp (continuous_bary.comp (continuous_cellCoord s))).comp_continuousOn
        hh.continuousOn) (fun u hu => ?_) fun u hu => hfall u (interior_subset hu)
    have h1 := hasDerivWithinAt_cellCoord hT
      ((hh u (interior_subset hu)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      (fun w hw => hins w hw) (hins u (interior_subset hu))
    exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      rate).hasFDerivAt.comp_hasDerivWithinAt u h1).const_add _).mono interior_subset
  obtain ⟨X, hX⟩ := exists_field_along (K := Icc 0 b₁) isCompact_Icc (hh.continuousOn.mono hK)
    (fun u hu w hw e' => hanti.injOn (hK hu) (hK hw)
      (congrArg (fun y => bary (cellCoord T s y) i) e')) hΩ hconv fun u hu => by
    have hx := hin u (hu1 hu)
    refine ⟨cellFrame T s (cellCoord T s (h u)) (faceStep i), hx, ?_, ?_⟩
    all_goals
      have hz : cellVelocity T s ⟨h u, cellFrame T s (cellCoord T s (h u)) (faceStep i)⟩ =
          faceStep i := by
        have := cellVelocity_cellFrame hT s (cellCoord_mem (hins u (hK hu))) (faceStep i)
        rwa [cellPoint_cellCoord (hins u (hK hu))] at this
    · show _ * det3 (a u) _ _ < 0
      rw [hau hu, hz, ← add_zero (faceStep i), ← zero_smul ℝ (V u), det3_sheets]
      exact mul_neg_of_pos_of_neg two_pos (hfall u (hK hu))
    · rcases hu.1.eq_or_lt with rfl | hpos
      · refine Or.inr ?_
        show 0 < e * det3 R₀ U₀ _
        rw [hz]
        exact Q.faceStep_front i
      · exact Or.inl hpos
  -- blend into the framing of the germ
  set c := (b + b₁) / 2
  have hbc : b < c := by simp only [c]; linarith
  have hcb : c < b₁ := by simp only [c]; linarith
  set χ : ℝ → ℝ := fun u => Real.smoothTransition ((u - c) / (b₁ - c))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ u ≤ c, χ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) (sub_pos.2 hcb).le)
  have hχ1 : ∀ u, b₁ ≤ u → χ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hcb)).2 (by linarith))
  let Xh : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun u => X (h u)
  let Pv : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun u => (P (1 - u)).2
  let F : ℝ → TangentBundle (𝓡∂ (2 + 1)) M := fun u => ⟨h u, (1 - χ u) • Xh u + χ u • Pv u⟩
  have hlow : ∀ u ≤ c, F u = ⟨h u, X (h u)⟩ := fun u hu => by
    show (⟨h u, (1 - χ u) • Xh u + χ u • Pv u⟩ : TangentBundle (𝓡∂ (2 + 1)) M) = ⟨h u, Xh u⟩
    rw [hχ0 u hu, sub_zero, one_smul, zero_smul, add_zero]
  have hPh : ∀ u ∈ Icc b 1, (⟨h u, ((P (1 - u)).2 : EuclideanSpace ℝ (Fin (2 + 1)))⟩ :
      TangentBundle (𝓡∂ (2 + 1)) M) = P (1 - u) := fun u hu =>
    Bundle.TotalSpace.ext (hhb u hu) HEq.rfl
  have hXh : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun u => (⟨h u, X (h u)⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) (Icc 0 1) :=
    X.contMDiff.comp_contMDiffOn hh
  have hF : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ F (Icc 0 1) := fun u hu => by
    rcases lt_or_ge u c with h' | h'
    · refine (hXh u hu).congr_of_eventuallyEq ?_ (hlow u h'.le)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h')] with w hw using hlow w (le_of_lt hw)
    · have hmem : Icc b 1 ∈ 𝓝[Icc 0 1] u := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (hbc.trans_le h'))] with w hw hw'
          using ⟨le_of_lt hw', hw.2⟩
      have hP' : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ (fun w => (⟨h w,
          ((P (1 - w)).2 : EuclideanSpace ℝ (Fin (2 + 1)))⟩ : TangentBundle (𝓡∂ (2 + 1)) M))
          (Icc 0 1) u := by
        refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hmem
        refine (((hg.smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
          fun w (hw : w ∈ Icc b 1) => ?_) : ContMDiffOn _ _ _ (fun w => P (1 - w)) _).congr hPh)
          u ⟨(hbc.le.trans h'), hu.2⟩
        exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
      exact contMDiffWithinAt_combination
        ((contDiff_const.sub hχ).contMDiff u).contMDiffWithinAt
        (hχ.contMDiff u).contMDiffWithinAt
        (hXh u hu) hP'
  refine ⟨F, hF, hhQ, ⟨b₁, hb₁1, fun u hu => ?_⟩, hin, hfall, fun u hu => ?_, ?_, ?_,
    fun u hu => (hqh u hu).1, fun u hu => (hqh u hu).2⟩
  · rw [← hPh u ⟨hbb₁.le.trans hu.1, hu.2⟩]
    show (⟨h u, (1 - χ u) • Xh u + χ u • Pv u⟩ : TangentBundle (𝓡∂ (2 + 1)) M) = ⟨h u, Pv u⟩
    rw [hχ1 u hu.1, sub_self, zero_smul, one_smul, zero_add]
  · show _ * det3 (V u) (sheetRow i) (cellVelocity T s ⟨h u, _⟩) < 0
    rw [hlin, hdet, mul_add, mul_left_comm, mul_left_comm _ (χ u)]
    have hA : u ∈ Icc 0 b₁ →
        (-1 : ℝ) ^ (i : ℕ) * det3 (V u) (sheetRow i) (cellVelocity T s ⟨h u, X (h u)⟩) < 0 :=
      fun h' => hau h' ▸ (hX u h').2.1
    have hB : b ≤ u → (-1 : ℝ) ^ (i : ℕ) * det3 (V u) (sheetRow i)
        (cellVelocity T s ⟨h u, ((P (1 - u)).2 : EuclideanSpace ℝ (Fin (2 + 1)))⟩) < 0 :=
      fun h' => by
      rw [hPh u ⟨h', hu.2⟩, show V u = -cellVelocity T s (germVelocity P δ (1 - u)) from
        hvelP u ⟨h', hu.2⟩]
      have := hg.sheets (1 - u) ⟨by linarith [hu.2], by linarith⟩
      have e' : ∀ x y z : ℝ × ℝ × ℝ, det3 (-x) y z = -det3 x y z := fun x y z => by
        simp [det3]; ring
      rw [e', mul_neg]
      linarith
    rcases le_or_gt u c with h' | h'
    · rw [hχ0 u h', sub_zero, one_mul, zero_mul, add_zero]
      exact hA ⟨hu.1, h'.trans hcb.le⟩
    rcases le_or_gt b₁ u with h'' | h''
    · rw [hχ1 u h'', sub_self, zero_mul, zero_add, one_mul]
      exact hB (hbb₁.le.trans h'')
    · exact hneg (hA ⟨hu.1, h''.le⟩) (hB (hbc.le.trans h'.le))
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
        (sub_add_cancel 1 _)
  · show _ * det3 (V 0) (sheetRow i) (-1, 1, 1) < 0
    rw [show V 0 = _ from hvel0]
    exact Q.front_up i 0 ⟨le_rfl, by norm_num⟩
  · rw [hlow 0 (by linarith)]
    exact ((hX 0 ⟨le_rfl, hb₁0⟩).2.2).resolve_left (lt_irrefl 0)

omit [T2Space M] [CompactSpace M] in
/-- A line is neither in front of nor behind the square but at its foot. -/
theorem IsLeg.beside (hL : IsLeg Q i P L) (he : e = 1 ∨ e = -1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (heq : shadow (cellCoord T s (L u).1) = shadow (cellCoord T s (Q.square q))) :
    u = 0 ∧ q = legStart e i 0 := by
  rcases le_or_gt u (1 / 4) with h' | h'
  · rw [hL.stretch u ⟨hu.1, h'⟩] at heq
    have hqu := Q.injOn_shadow (legStart_mem he i ⟨hu.1, by linarith⟩)
      (unitSquare_subset_wideSquare hq) heq
    have h2 := hqu ▸ hq.2
    have hu0 : u = 0 := by
      simp only [legStart] at h2
      rcases legSide_eq he i with hs | hs <;> rw [hs] at h2 <;> linarith [h2.1, h2.2, hu.1]
    exact ⟨hu0, by rw [← hqu, hu0]⟩
  · exfalso
    have h1 := hL.above u hu h'
    have h2 := Q.height_le q hq i
    have e1 := congrArg Prod.snd heq
    simp only [shadow_apply] at e1
    rw [height_eq] at h1 h2
    rw [show (1 / 2 - (cellCoord T s (Q.square q)).1 - (cellCoord T s (Q.square q)).2.2) =
      1 / 2 - (cellCoord T s (L u).1).1 - (cellCoord T s (L u).1).2.2 by linarith] at h2
    linarith

/-- A line runs in its tetrahedron. -/
theorem IsLeg.mem_simplex (hL : IsLeg Q i P L) {δ : ℝ} (hg : IsGerm T s i P δ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (L u).1 ∈ T.simplex s.1 := by
  rcases hu.2.eq_or_lt with rfl | hu1
  · obtain ⟨c, hc, hfin⟩ := hL.final
    rw [hfin 1 ⟨hc.le, le_rfl⟩, sub_self, hg.base]
    exact cellPoint_mem s _
  · exact cellInterior_subset s (hL.mem u ⟨hu.1, hu1⟩)

/-- The opposite coordinate falls along a line. -/
theorem IsLeg.strictAntiOn (hL : IsLeg Q i P L) (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {δ : ℝ}
    (hg : IsGerm T s i P δ) :
    StrictAntiOn (fun u => bary (cellCoord T s (L u).1) i) (Icc 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun u => rate (cellVelocity T s (germVelocity L 1 u)) i) (convex_Icc _ _)
    (((continuous_apply i).comp (continuous_bary.comp (continuous_cellCoord s))).comp_continuousOn
      (contMDiffOn_proj hL.smooth).continuousOn) (fun u hu => ?_)
    fun u hu => hL.falls u (interior_subset hu)
  exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
    rate).hasFDerivAt.comp_hasDerivWithinAt u
      (hasDerivWithinAt_germ hT hL.smooth (interior_subset hu)
        fun _ => hL.mem_simplex hg)).const_add _).mono interior_subset

/-- A line is embedded. -/
theorem IsLeg.injOn (hL : IsLeg Q i P L) (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {δ : ℝ}
    (hg : IsGerm T s i P δ) : InjOn (fun u => (L u).1) (Icc 0 1) := fun _ hu _ hw e' =>
  (hL.strictAntiOn hT hg).injOn hu hw (congrArg (fun y => bary (cellCoord T s y) i) e')

end FieldTheoryResults.Orbifold.Dual

end
