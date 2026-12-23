/-
The discs over the arcs and the loops of the equator in the cover branched along bridge data.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.LinkSet
import Canon.Lemmas.BranchedCover.Disc

/-!
# Discs in the two sides of the cover

In either hemisphere the curtain under a bridge is a half disc which meets the link exactly in
the bridge, so it lifts to a disc whose boundary is the preimage of the arc.  Over a disc of the
plane whose interior holds some of the arcs, a low dome passes above their bridges, misses the
link and lifts to two discs, bounded by the two lifts of the boundary loop.

## Main results

* `BranchedCover.BridgeModel.BridgeData.exists_disc_of_arc`: the disc over an arc.
* `BranchedCover.BridgeModel.BridgeData.exists_discs_of_loop`: the discs over a loop.
-/

open Set Metric Manifold Manifold3 Topology Filter

noncomputable section

namespace BranchedCover.BridgeModel

/-- The point of the ball at the radius `r` under a plane point. -/
def rayPoint (r : ℝ) (hr : |r| ≤ 1) (z : ℂ) : ClosedBall 3 :=
  ClosedBall.mk (r • dir z) (by rw [norm_smul, norm_dir, mul_one]; exact hr)

/-- The point of the equator of the 3-sphere over a plane point. -/
def equatorPoint (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ClosedBall.hemisphere 1 (ClosedBall.mk (dir z) (norm_dir z).le)

theorem hemisphere_eq_equatorPoint (ε : ℤˣ) {x : ClosedBall 3} {z : ℂ} (hx : x.val = dir z) :
    ClosedBall.hemisphere ε x = equatorPoint z :=
  ClosedBall.hemisphere_eq_iff.2 ⟨ClosedBall.ext hx, Or.inr (by rw [hx, norm_dir])⟩

theorem hemisphere_mem_range_iff {ε ε' : ℤˣ} (hne : ε ≠ ε') (x : ClosedBall 3) :
    ClosedBall.hemisphere ε x ∈ range (ClosedBall.hemisphere (n := 3) ε') ↔ ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨rfl, h | h⟩ := ClosedBall.hemisphere_eq_iff.1 hy
    · exact absurd h.symm hne
    · exact h
  · exact fun h => ⟨x, (ClosedBall.hemisphere_eq_iff.2 ⟨rfl, Or.inr h⟩).symm⟩

theorem equatorPoint_injective : Function.Injective equatorPoint := fun _ _ e =>
  dir_injective (congrArg ClosedBall.val (ClosedBall.hemisphere_injective 1 e) :)

theorem continuous_equatorPoint : Continuous equatorPoint :=
  (ClosedBall.continuous_hemisphere 1).comp
    (continuous_induced_rng.2 (show Continuous fun z => dir z from continuous_dir))

namespace BridgeData

variable {k : ℕ} (D : BridgeData k)

theorem isClosed_points : IsClosed D.points := (finite_range _).isClosed

theorem bridgeHeight_pos {z : ℂ} (hz : dir z ∉ D.points) (hne : D.points.Nonempty) :
    0 < bridgeHeight D.points (dir z) :=
  (bridgeHeight_mem_Ico _ _).1.lt_of_ne' fun h =>
    hz ((bridgeHeight_eq_zero_iff D.isClosed_points hne _).1 h)

theorem mem_bridges_iff (A : Fin k → Set ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    r • dir z ∈ D.bridges A ↔ (∃ i, z ∈ A i) ∧ r = 1 - bridgeHeight D.points (dir z) := by
  simp only [bridges, bridgeSet, image_image, image_iUnion, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, w, hw, e⟩
    have hlt : 0 < 1 - bridgeHeight D.points (dir w) :=
      sub_pos.2 (bridgeHeight_mem_Ico _ _).2
    have hn := congrArg norm e
    rw [norm_smul, norm_smul, norm_dir, norm_dir, mul_one, mul_one, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hlt.le] at hn
    rw [hn, smul_right_inj hr.ne'] at e
    obtain rfl := dir_injective e
    exact ⟨⟨i, hw⟩, hn.symm⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, z, hi, rfl⟩

theorem points_eq_lower : D.points = range fun e : Fin k × Bool => dir (D.lowerEnd e.1 e.2) := by
  have := congrArg (fun s => dir '' s) D.ends_eq
  simpa only [points, ← range_comp, Function.comp_def] using this

/-- A point of the arcs is one of the ends only as an end of its own arc. -/
theorem dir_mem_range_iff {A : Fin k → Set ℂ} {u : Fin k → Bool → ℂ}
    (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {i : Fin k} {z : ℂ} (hz : z ∈ A i) :
    dir z ∈ range (fun e : Fin k × Bool => dir (u e.1 e.2)) ↔ z = u i false ∨ z = u i true := by
  constructor
  · rintro ⟨⟨j, b⟩, e⟩
    obtain rfl : u j b = z := dir_injective e
    have hj : u j b ∈ A j := by
      cases b
      exacts [(hA j).left_mem, (hA j).right_mem]
    obtain rfl : j = i := by
      by_contra h
      exact disjoint_left.1 (hd h) hj hz
    cases b <;> simp
  · rintro (rfl | rfl)
    exacts [⟨(i, false), rfl⟩, ⟨(i, true), rfl⟩]

theorem norm_eq_one_of_mem_points {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D.points) : ‖x‖ = 1 := by
  obtain ⟨e, rfl⟩ := hx
  exact norm_dir _

/-- The bridges meet the equator in the points. -/
theorem mem_points_of_mem_bridges {A : Fin k → Set ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hne : D.points.Nonempty) (hx : x ∈ D.bridges A) (h1 : ‖x‖ = 1) : x ∈ D.points := by
  obtain ⟨σ, ⟨z, -, rfl⟩, rfl⟩ := hx
  simp only [norm_smul, norm_dir, mul_one, Real.norm_eq_abs,
    abs_of_pos (sub_pos.2 (bridgeHeight_mem_Ico D.points (dir z)).2), sub_eq_self] at h1
  show (1 - bridgeHeight D.points (dir z)) • dir z ∈ D.points
  rw [h1, sub_zero, one_smul]
  exact (bridgeHeight_eq_zero_iff D.isClosed_points hne _).1 h1

theorem points_subset_bridges {A : Fin k → Set ℂ} {u : Fin k → Bool → ℂ}
    (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hP : D.points = range fun e : Fin k × Bool => dir (u e.1 e.2)) :
    D.points ⊆ D.bridges A := by
  intro x hx
  have h0 := (bridgeHeight_eq_zero_iff D.isClosed_points ⟨x, hx⟩ x).2 hx
  obtain ⟨⟨i, b⟩, rfl⟩ := hP ▸ hx
  refine ⟨dir (u i b), ⟨u i b, mem_iUnion.2 ⟨i, ?_⟩, rfl⟩, ?_⟩
  · cases b
    exacts [(hA i).left_mem, (hA i).right_mem]
  · show (1 - bridgeHeight D.points (dir (u i b))) • dir (u i b) = dir (u i b)
    rw [h0, sub_zero, one_smul]

/-- In the upper hemisphere the link is the upper bridges. -/
theorem hemisphere_one_mem_carrier_iff (x : ClosedBall 3) :
    ClosedBall.hemisphere 1 x ∈ D.carrier ↔ x.val ∈ D.bridges D.upper := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
  · exact (ClosedBall.hemisphere_eq_iff.1 e).1 ▸ hy
  · obtain ⟨rfl, h | h⟩ := ClosedBall.hemisphere_eq_iff.1 e
    · exact absurd h (by decide)
    · obtain ⟨σ, ⟨z, hz, rfl⟩, e'⟩ := id hy
      obtain ⟨i, -⟩ := mem_iUnion.1 hz
      exact D.points_subset_bridges D.isArc_upper rfl
        (D.mem_points_of_mem_bridges ⟨_, (i, false), rfl⟩ hy h)

/-- In the lower hemisphere the link is the lower bridges. -/
theorem hemisphere_neg_one_mem_carrier_iff (x : ClosedBall 3) :
    ClosedBall.hemisphere (-1) x ∈ D.carrier ↔ x.val ∈ D.bridges D.lower := by
  refine ⟨?_, fun h => Or.inr ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
  · obtain ⟨rfl, h | h⟩ := ClosedBall.hemisphere_eq_iff.1 e
    · exact absurd h (by decide)
    · obtain ⟨σ, ⟨z, hz, rfl⟩, e'⟩ := id hy
      obtain ⟨i, -⟩ := mem_iUnion.1 hz
      exact D.points_subset_bridges D.isArc_lower D.points_eq_lower
        (D.mem_points_of_mem_bridges ⟨_, (i, false), rfl⟩ hy h)
  · exact (ClosedBall.hemisphere_eq_iff.1 e).1 ▸ hy

/-- The equator meets the link in the points. -/
theorem equatorPoint_mem_carrier_iff (hk : 0 < k) (z : ℂ) :
    equatorPoint z ∈ D.carrier ↔ dir z ∈ D.points := by
  rw [equatorPoint, hemisphere_one_mem_carrier_iff, ClosedBall.val_mk]
  refine ⟨fun h => D.mem_points_of_mem_bridges ⟨_, (⟨0, hk⟩, false), rfl⟩ h (norm_dir z), fun h =>
    D.points_subset_bridges D.isArc_upper rfl h⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The disc over an arc.**  On the side `ε`, where the link is the bridges over the arcs `A`,
the preimage of an arc bounds a disc which meets the other side only in its boundary. -/
theorem exists_disc_of_arc (hπ : IsDoubleBranchedCover π D.carrier) {ε ε' : ℤˣ} (hne : ε ≠ ε')
    {A : Fin k → Set ℂ} {u : Fin k → Bool → ℂ}
    (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hP : D.points = range fun e : Fin k × Bool => dir (u e.1 e.2))
    (hcar : ∀ x, ClosedBall.hemisphere ε x ∈ D.carrier ↔ x.val ∈ D.bridges A) (i : Fin k) :
    ∃ F : closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧
      range F ⊆ π ⁻¹' range (ClosedBall.hemisphere ε) ∧
      (∀ z, F z ∈ π ⁻¹' range (ClosedBall.hemisphere ε') ↔ ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = π ⁻¹' (equatorPoint '' A i) := by
  classical
  obtain ⟨γ, hγc, hγi, hγA, hγ0, hγ1⟩ := hA i
  set h : ℂ → ℝ := fun z => bridgeHeight D.points (dir z)
  have hh : Continuous h := (continuous_bridgeHeight _).comp continuous_dir
  set x : ℂ → ℝ := fun z => (z.re + 1) / 2
  have hx : ∀ z ∈ halfDisc, x z ∈ Icc (0 : ℝ) 1 := fun z hz => by
    have := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1)
    constructor <;> simp only [x] <;> linarith
  set w : ℂ → ℝ := fun z => √(1 - z.re ^ 2)
  have hw : ∀ z ∈ halfDisc, z.im ≤ w z := fun z hz => by
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    nlinarith
  have hw1 : ∀ z ∈ halfDisc, (‖z‖ = 1 ↔ z.im = w z) := fun z hz => by
    have h2 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    constructor
    · intro h1
      rw [h1, one_pow] at h2
      show z.im = √_
      rw [show (1 : ℝ) - z.re ^ 2 = z.im ^ 2 by linear_combination h2, Real.sqrt_sq hz.2]
    · intro h1
      have h3 : z.im ^ 2 = 1 - z.re ^ 2 := by
        rw [h1]
        exact Real.sq_sqrt (by nlinarith [pow_le_one₀ (n := 2) (norm_nonneg z) hz.1])
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, h2]
      linear_combination h3
  have hγA' : ∀ z ∈ halfDisc, γ (x z) ∈ A i := fun z hz => hγA ▸ mem_image_of_mem γ (hx z hz)
  have hPne : D.points.Nonempty := hP ▸ ⟨_, (i, false), rfl⟩
  -- the height vanishes at the two ends alone
  have hh0 : ∀ z ∈ halfDisc, h (γ (x z)) = 0 → z.im = 0 ∧ w z = 0 := fun z hz h0 => by
    have hmem := (bridgeHeight_eq_zero_iff D.isClosed_points hPne _).1 h0
    rw [hP, dir_mem_range_iff hA hd (hγA' z hz), ← hγ0, ← hγ1] at hmem
    have hre : z.re ^ 2 = 1 := by
      rcases hmem with e | e
      · have := hγi (hx z hz) (left_mem_Icc.2 zero_le_one) e
        simp only [x] at this
        rw [show z.re = -1 by linarith]; norm_num
      · have := hγi (hx z hz) (right_mem_Icc.2 zero_le_one) e
        simp only [x] at this
        rw [show z.re = 1 by linarith]; norm_num
    have hw0 : w z = 0 := by simp [w, hre]
    exact ⟨le_antisymm ((hw z hz).trans hw0.le) hz.2, hw0⟩
  have hwh : ∀ z ∈ halfDisc, w z = 0 → h (γ (x z)) = 0 := fun z hz hwz => by
    have hre : z.re ^ 2 = 1 := le_antisymm
      (by nlinarith [abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1)])
      (by linarith [Real.sqrt_eq_zero'.1 hwz])
    rw [bridgeHeight_eq_zero_iff D.isClosed_points hPne, hP,
      dir_mem_range_iff hA hd (hγA' z hz), ← hγ0, ← hγ1]
    rcases sq_eq_one_iff.1 hre with e | e
    · exact Or.inr (by simp [x, e])
    · exact Or.inl (by simp [x, e])
  set r : ℂ → ℝ := fun z => 1 - h (γ (x z)) * (1 - z.im / w z)
  have hq : ∀ z ∈ halfDisc, z.im / w z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨div_nonneg hz.2 (Real.sqrt_nonneg _), div_le_one_of_le₀ (hw z hz) (Real.sqrt_nonneg _)⟩
  have hr : ∀ z ∈ halfDisc, 0 < r z ∧ r z ≤ 1 := fun z hz => by
    have h1 := bridgeHeight_mem_Ico D.points (dir (γ (x z)))
    have h2 := hq z hz
    constructor <;> simp only [r, h] <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hγx : ContinuousOn (fun z => γ (x z)) halfDisc :=
    hγc.comp (by fun_prop : Continuous x).continuousOn hx
  have hrc : ContinuousOn r halfDisc := by
    refine continuousOn_const.sub fun z hz => ?_
    by_cases hwz : w z = 0
    · have h0 := hwh z hz hwz
      have hlim : Tendsto (fun v => h (γ (x v))) (𝓝[halfDisc] z) (𝓝 0) :=
        h0 ▸ hh.continuousAt.comp_continuousWithinAt (hγx z hz)
      have hbound : ∀ᶠ v in 𝓝[halfDisc] z,
          ‖h (γ (x v)) * (1 - v.im / w v)‖ ≤ h (γ (x v)) := by
        filter_upwards [self_mem_nhdsWithin] with v hv
        have h1 : 0 ≤ h (γ (x v)) := (bridgeHeight_mem_Ico _ _).1
        rw [Real.norm_of_nonneg (mul_nonneg h1 (sub_nonneg.2 (hq v hv).2))]
        exact mul_le_of_le_one_right h1 (sub_le_self _ (hq v hv).1)
      show Tendsto _ _ (𝓝 _)
      simp only [h0, zero_mul]
      exact squeeze_zero_norm' hbound hlim
    · exact (hh.continuousAt.comp_continuousWithinAt (hγx z hz)).mul
        (continuousWithinAt_const.sub (Complex.continuous_im.continuousWithinAt.div
          (by fun_prop : Continuous w).continuousWithinAt hwz))
  -- the curtain
  let φ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    if hz : z ∈ halfDisc then ClosedBall.hemisphere ε
      (rayPoint (r z) ((abs_of_pos (hr z hz).1).le.trans (hr z hz).2) (γ (x z))) else equatorPoint 0
  have hφ : ∀ z, ∀ hz : z ∈ halfDisc, φ z = ClosedBall.hemisphere ε
      (rayPoint (r z) ((abs_of_pos (hr z hz).1).le.trans (hr z hz).2) (γ (x z))) :=
    fun z hz => dif_pos hz
  have hφc : ContinuousOn φ halfDisc := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ((ClosedBall.continuous_hemisphere ε).comp (?_ : Continuous
      fun z : halfDisc => rayPoint (r z) ((abs_of_pos (hr z z.2).1).le.trans (hr z z.2).2)
        (γ (x z)))) fun z => (hφ z z.2).symm
    refine continuous_induced_rng.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1
      (hrc.smul (continuous_dir.comp_continuousOn hγx)) :)
  have hinj : InjOn φ halfDisc := by
    intro z hz z' hz' e
    rw [hφ z hz, hφ z' hz'] at e
    have e1 : r z • dir (γ (x z)) = r z' • dir (γ (x z')) :=
      congrArg ClosedBall.val (ClosedBall.hemisphere_injective ε e)
    have hn := congrArg norm e1
    rw [norm_smul, norm_smul, norm_dir, norm_dir, mul_one, mul_one,
      Real.norm_of_nonneg (hr z hz).1.le, Real.norm_of_nonneg (hr z' hz').1.le] at hn
    rw [hn, smul_right_inj (hr z' hz').1.ne'] at e1
    have ex := hγi (hx z hz) (hx z' hz') (dir_injective e1)
    have hre : z.re = z'.re := by simp only [x] at ex; linarith
    have hwe : w z = w z' := by simp only [w, hre]
    refine Complex.ext hre ?_
    by_cases h0 : h (γ (x z)) = 0
    · rw [(hh0 z hz h0).1, (hh0 z' hz' (ex ▸ h0)).1]
    · have hw0 : w z ≠ 0 := fun e0 => h0 (hwh z hz e0)
      simp only [r, ← ex, ← hwe] at hn
      have h3 := mul_left_cancel₀ h0 (sub_right_injective hn)
      exact (div_left_inj' hw0).1 (sub_right_injective h3)
  have hB : ∀ z ∈ halfDisc, φ z ∈ D.carrier ↔ z.im = 0 := fun z hz => by
    rw [hφ z hz, hcar]
    show r z • dir (γ (x z)) ∈ _ ↔ _
    rw [D.mem_bridges_iff A (hr z hz).1, and_iff_right ⟨i, hγA' z hz⟩]
    constructor
    · intro e
      have e' : h (γ (x z)) * (z.im / w z) = 0 := by simp only [r, h] at e ⊢; linarith
      rcases mul_eq_zero.1 e' with h0 | h0
      · exact (hh0 z hz h0).1
      · rcases div_eq_zero_iff.1 h0 with h0 | h0
        exacts [h0, le_antisymm ((hw z hz).trans h0.le) hz.2]
    · intro h0
      simp [r, h, h0]
  obtain ⟨F, hFe, hFp, -⟩ := exists_disc_of_halfDisc hπ hφc hinj hB
  have hside : ∀ z, π (F z) ∈ range (ClosedBall.hemisphere ε) := fun z => by
    rw [hFp, hφ _ (fold_mem_halfDisc (mem_closedBall_zero_iff.1 z.2))]
    exact mem_range_self _
  have hone : ∀ z ∈ halfDisc, r z = 1 ↔ ‖z‖ = 1 := fun z hz => by
    rw [hw1 z hz]
    constructor
    · intro e
      have e' : h (γ (x z)) * (1 - z.im / w z) = 0 := by simp only [r] at e; linarith
      rcases mul_eq_zero.1 e' with h0 | h0
      · rw [(hh0 z hz h0).1, (hh0 z hz h0).2]
      · exact eq_of_div_eq_one (sub_eq_zero.1 h0).symm
    · intro e
      by_cases h0 : w z = 0
      · have := hwh z hz h0
        simp [r, this]
      · simp [r, e, h0]
  refine ⟨F, hFe, range_subset_iff.2 hside, fun z => ?_, ?_⟩
  · have hz := fold_mem_halfDisc (mem_closedBall_zero_iff.1 z.2)
    rw [mem_preimage, hFp, hφ _ hz, hemisphere_mem_range_iff hne, rayPoint, ClosedBall.val_mk,
      norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (hr _ hz).1.le, hone _ hz, norm_fold]
  · have hrim : ∀ z, ∀ hz : z ∈ halfDisc, ‖z‖ = 1 → φ z = equatorPoint (γ (x z)) := fun z hz h1 => by
      rw [hφ z hz]
      refine hemisphere_eq_equatorPoint ε ?_
      rw [rayPoint, ClosedBall.val_mk, (hone z hz).2 h1, one_smul]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := fold_mem_halfDisc (mem_closedBall_zero_iff.1 z.2)
      refine ⟨_, hγA' _ hz', ?_⟩
      rw [hFp, hrim _ hz' ((norm_fold _).trans hz)]
    · rintro ⟨v, hv, hvy⟩
      obtain ⟨t, ht, rfl⟩ := hγA.ge hv
      -- the point of the semicircle over it
      set z : ℂ := ⟨2 * t - 1, √(1 - (2 * t - 1) ^ 2)⟩
      have hz1 : ‖z‖ = 1 := by
        have h2 : (0 : ℝ) ≤ 1 - (2 * t - 1) ^ 2 := by nlinarith [ht.1, ht.2]
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        show (2 * t - 1) * (2 * t - 1) + √(1 - (2 * t - 1) ^ 2) * √(1 - (2 * t - 1) ^ 2) = 1
        rw [Real.mul_self_sqrt h2]
        ring
      have hz : z ∈ halfDisc := ⟨hz1.le, Real.sqrt_nonneg _⟩
      have hxz : x z = t := by simp [x, z]
      have hfold : fold z = z := Complex.ext rfl (abs_of_nonneg hz.2)
      by_cases hy : π y ∈ D.carrier
      · exact ⟨⟨z, mem_closedBall_zero_iff.2 hz1.le⟩, hz1,
          (existsUnique_of_mem hπ hy).unique (by rw [hFp, hfold, hrim z hz hz1, hxz, hvy]) rfl⟩
      · set z' : ℂ := (starRingEnd ℂ) z
        have hfold' : fold z' = z := Complex.ext (by simp [z', fold])
          (by simp [z', fold, abs_of_nonneg hz.2])
        have hpz : ∀ v' : ℂ, fold v' = z → (hv' : ‖v'‖ ≤ 1) →
            π (F ⟨v', mem_closedBall_zero_iff.2 hv'⟩) = π y := fun v' e hv' => by
          rw [hFp, e, hrim z hz hz1, hxz, hvy]
        have hz'1 : ‖z'‖ = 1 := (Complex.norm_conj z).trans hz1
        have hne2 : (⟨z, mem_closedBall_zero_iff.2 hz1.le⟩ : closedBall (0 : ℂ) 1) ≠
            ⟨z', mem_closedBall_zero_iff.2 hz'1.le⟩ := fun e => by
          have h3 : z.im = -z.im := congrArg (fun q : closedBall (0 : ℂ) 1 => (q : ℂ).im) e
          have h4 : φ z ∈ D.carrier := (hB z hz).2 (by linarith)
          rw [hrim z hz hz1, hxz, hvy] at h4
          exact hy h4
        have h2 : Nat.card (π ⁻¹' {π y}) = 2 := by simpa using (hπ.1 _ hy).natCard_fiber
        obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 h2
        have hall := fun q : π ⁻¹' {π y} => (hab.ge (mem_univ q) : q = a ∨ q = b)
        have e0 : (⟨F _, hpz z hfold hz1.le⟩ : π ⁻¹' {π y}) ≠ ⟨F _, hpz z' hfold' hz'1.le⟩ :=
          fun e => hne2 (hFe.injective (congrArg Subtype.val e))
        rcases hall ⟨y, rfl⟩ with ey | ey <;> rcases hall ⟨F _, hpz z hfold hz1.le⟩ with e1 | e1 <;>
          rcases hall ⟨F _, hpz z' hfold' hz'1.le⟩ with e2 | e2
        all_goals first
          | exact ⟨_, hz1, congrArg Subtype.val (e1.trans ey.symm)⟩
          | exact ⟨_, hz'1, congrArg Subtype.val (e2.trans ey.symm)⟩
          | exact absurd (e1.trans e2.symm) e0

/-- **The discs over a loop.**  On the side `ε` the two lifts of the boundary loop of a disc of
the plane whose interior holds some of the arcs, the others missing it, bound discs. -/
theorem exists_discs_of_loop (hπ : IsDoubleBranchedCover π D.carrier) {ε ε' : ℤˣ} (hne : ε ≠ ε')
    {A : Fin k → Set ℂ} (hA : ∀ i, IsCompact (A i))
    (hcar : ∀ x, ClosedBall.hemisphere ε x ∈ D.carrier ↔ x.val ∈ D.bridges A)
    {Δ : closedBall (0 : ℂ) 1 → ℂ} (hΔ : IsEmbedding Δ)
    (hin : ∀ i, Disjoint (A i) (range Δ) ∨ A i ⊆ Δ '' {z | ‖(z : ℂ)‖ < 1}) :
    ∃ F : Fin 2 → closedBall (0 : ℂ) 1 → Y, (∀ j, IsEmbedding (F j)) ∧
      (∀ j, range (F j) ⊆ π ⁻¹' range (ClosedBall.hemisphere ε)) ∧
      (∀ j z, F j z ∈ π ⁻¹' range (ClosedBall.hemisphere ε') ↔ ‖(z : ℂ)‖ = 1) ∧
      Disjoint (range (F 0)) (range (F 1)) ∧
      (∀ j, ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → π (F j z) = equatorPoint (Δ z)) ∧
      π ⁻¹' (equatorPoint '' (Δ '' {z | ‖(z : ℂ)‖ = 1})) ⊆ ⋃ j, F j '' {z | ‖(z : ℂ)‖ = 1} := by
  -- a radius below one for all arcs inside
  obtain ⟨s, hs, hs'⟩ : ∃ s < (1 : ℝ), ∀ z : closedBall (0 : ℂ) 1, (∃ i, Δ z ∈ A i) → ‖(z : ℂ)‖ ≤ s := by
    let K : Set (closedBall (0 : ℂ) 1) := {z | ∃ i, Δ z ∈ A i}
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have hK : IsCompact K := by
      have : K = ⋃ i, Δ ⁻¹' A i := by ext; simp [K]
      rw [this]
      exact (isClosed_iUnion_of_finite fun i => (hA i).isClosed.preimage hΔ.continuous).isCompact
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · exact ⟨0, one_pos, fun z hz => absurd (show z ∈ K from hz) (hK0 ▸ notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hK0
        (continuous_subtype_val.norm : Continuous fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖).continuousOn
      refine ⟨_, ?_, fun z hz => hmax hz⟩
      obtain ⟨i, hi⟩ := hz₀
      rcases hin i with h | h
      · exact absurd (mem_range_self z₀) (disjoint_left.1 h hi)
      · obtain ⟨z, hz, e⟩ := h hi
        exact hΔ.injective e ▸ hz
  set ρ : closedBall (0 : ℂ) 1 → ℝ := fun z => 1 - 3 / 4 * min 1 ((1 - ‖(z : ℂ)‖) / (1 - s))
  have hm : ∀ z : closedBall (0 : ℂ) 1, 0 ≤ min 1 ((1 - ‖(z : ℂ)‖) / (1 - s)) := fun z =>
    le_min zero_le_one (div_nonneg (sub_nonneg.2 (mem_closedBall_zero_iff.1 z.2))
      (sub_nonneg.2 hs.le))
  have hρ : ∀ z, 0 < ρ z ∧ ρ z ≤ 1 := fun z => by
    constructor <;> simp only [ρ] <;>
      nlinarith [hm z, min_le_left (1 : ℝ) ((1 - ‖(z : ℂ)‖) / (1 - s))]
  have hρ1 : ∀ z, ρ z = 1 ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    constructor
    · intro e
      have e' : min 1 ((1 - ‖(z : ℂ)‖) / (1 - s)) = 0 := by simp only [ρ] at e; linarith
      rcases min_choice (1 : ℝ) ((1 - ‖(z : ℂ)‖) / (1 - s)) with e2 | e2 <;> rw [e2] at e'
      · exact absurd e' one_ne_zero
      · rcases div_eq_zero_iff.1 e' with e3 | e3 <;> linarith
    · intro e
      simp [ρ, e]
  let f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    ClosedBall.hemisphere ε
      (rayPoint (ρ z) ((abs_of_pos (hρ z).1).le.trans (hρ z).2) (Δ z))
  have hf : Continuous f := by
    refine (ClosedBall.continuous_hemisphere ε).comp (continuous_induced_rng.2 ?_)
    exact (by fun_prop : Continuous ρ).smul (continuous_dir.comp hΔ.continuous)
  have hfi : Function.Injective f := fun z z' e => by
    have e1 : ρ z • dir (Δ z) = ρ z' • dir (Δ z') :=
      congrArg ClosedBall.val (ClosedBall.hemisphere_injective ε e)
    have hn := congrArg norm e1
    rw [norm_smul, norm_smul, norm_dir, norm_dir, mul_one, mul_one,
      Real.norm_of_nonneg (hρ z).1.le, Real.norm_of_nonneg (hρ z').1.le] at hn
    rw [hn, smul_right_inj (hρ z').1.ne'] at e1
    exact hΔ.injective (dir_injective e1)
  have hfB : ∀ z, f z ∉ D.carrier := fun z hz => by
    have h1 : ρ z • dir (Δ z) ∈ D.bridges A := (hcar _).1 hz
    obtain ⟨⟨i, hi⟩, e⟩ := (D.mem_bridges_iff A (hρ z).1 _).1 h1
    have hzs := hs' z ⟨i, hi⟩
    have hb : bridgeHeight D.points (dir (Δ z)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have e2 : min 1 ((1 - ‖(z : ℂ)‖) / (1 - s)) = 1 :=
      min_eq_left ((one_le_div (sub_pos.2 hs)).2 (by linarith))
    simp only [ρ, e2] at e
    linarith
  obtain ⟨F, hFe, hFp, hF01, hFall⟩ := exists_discs_of_disc hπ hf hfi hfB
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z = equatorPoint (Δ z) := fun z hz => by
    refine hemisphere_eq_equatorPoint ε ?_
    rw [rayPoint, ClosedBall.val_mk, (hρ1 z).2 hz, one_smul]
  refine ⟨F, hFe, fun j => range_subset_iff.2 fun z => ?_, fun j z => ?_, ?_,
    fun j z hz => by rw [hFp, hrim z hz], ?_⟩
  · rw [mem_preimage, hFp]
    exact mem_range_self _
  · rw [mem_preimage, hFp, hemisphere_mem_range_iff hne, rayPoint, ClosedBall.val_mk, norm_smul,
      norm_dir, mul_one, Real.norm_of_nonneg (hρ z).1.le, hρ1]
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', e⟩
    have := congrArg π e
    rw [hFp, hFp] at this
    exact hF01 z (hfi this ▸ e).symm
  · rintro y ⟨_, ⟨z, hz, rfl⟩, e⟩
    obtain ⟨j, hj⟩ := hFall y z (e.symm.trans (hrim z hz).symm)
    exact mem_iUnion.2 ⟨j, z, hz, hj⟩

end BridgeData

end BranchedCover.BridgeModel
