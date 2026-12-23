/-
The motions of circles near a flat crossing along the edge of a strand of a disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionSum
import Canon.Lemmas.FloerAnalysis.GenericCurves.StrandCoordinate

/-!
# Motions of circles along a strand

When the circles of the first family move near a flat crossing, the edge of a disc has to move with
its point near this crossing.  This motion is smooth with compact support along the edge, and it is
the velocity of the variations of the strand.

## Main definition and results

* `FloerAnalysis.GenericCurves.edgeMotion`: the motion of the point on the edge.
* `FloerAnalysis.GenericCurves.edgeMotion_props`: it is smooth with compact support.
* `FloerAnalysis.GenericCurves.eq_strandField_of_hasDerivAt`: the velocity of the motion.
* `FloerAnalysis.GenericCurves.exists_extension_of_edge`: extension from the edge to the strip.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- A smooth function with compact support on the edge `s = 1` extends to one in a given open set
that vanishes on the edge `s = 0`. -/
theorem exists_extension_of_edge {O : Set ℂ} (hO : IsOpen O) {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmO : ∀ t ∈ tsupport m, 1 + t * I ∈ O) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ t : ℝ, χ (t * I) = 0) ∧ ∀ t : ℝ, χ (1 + t * I) = m t := by
  have hev : ∀ᶠ s : ℝ in 𝓝 1, ∀ t ∈ tsupport m, (s : ℂ) + t * I ∈ O := by
    refine IsCompact.eventually_forall_of_forall_eventually hmc fun t ht => ?_
    have hc : Continuous fun a : ℝ × ℝ => (a.1 : ℂ) + a.2 * I := by fun_prop
    exact hc.continuousAt.eventually (hO.mem_nhds (by simpa using hmO t ht))
  obtain ⟨ε, hε, hεO⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  have hδ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  let κ : ContDiffBump (1 : ℝ) := ⟨min ε (1 / 2) / 2, min ε (1 / 2), half_pos hδ, half_lt_self hδ⟩
  have hts : tsupport (fun ζ : ℂ => (κ ζ.re : ℂ) * m ζ.im) ⊆
      closedBall (1 : ℝ) (min ε (1 / 2)) ×ℂ tsupport m := by
    refine closure_minimal (fun ζ hζ => ?_)
      (isClosed_closedBall.reProdIm (isClosed_tsupport m))
    have h1 := mul_ne_zero_iff.1 (Function.mem_support.1 hζ)
    refine ⟨ball_subset_closedBall ?_, subset_tsupport m h1.2⟩
    have h2 : ζ.re ∈ Function.support κ := fun h => h1.1 (by rw [h, ofReal_zero])
    rwa [κ.support_eq] at h2
  refine ⟨fun ζ => (κ ζ.re : ℂ) * m ζ.im, ?_, ?_, fun ζ hζ => ?_, fun t => ?_, fun t => ?_⟩
  · exact (ofRealCLM.contDiff.comp (κ.contDiff.comp reCLM.contDiff)).mul (hm.comp imCLM.contDiff)
  · exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall _ _).reProdIm hmc) ((subset_tsupport _).trans hts)
  · have h1 := hts hζ
    have h2 := hεO (closedBall_subset_closedBall (min_le_left _ _) h1.1) _ h1.2
    rwa [re_add_im] at h2
  · have h1 : κ (0 : ℝ) = 0 := κ.zero_of_le_dist (by
      change min ε (1 / 2) ≤ dist (0 : ℝ) 1
      rw [dist_zero_left, norm_one]
      exact (min_le_right _ _).trans (by norm_num))
    simp [h1]
  · have h1 : κ (1 : ℝ) = 1 := κ.one_of_mem_closedBall (mem_closedBall_self κ.rIn_pos.le)
    simp [h1]

/-- A motion is smooth. -/
theorem contDiff_motion (c : ℂ) (ε : ℤˣ) (n : ℕ) : ContDiff ℝ ∞ (motion c ε n) := by
  unfold motion
  exact (ofRealCLM.contDiff.comp (bump.contDiff.comp (by fun_prop))).mul contDiff_const

/-- The motion about a point in the coordinate with this centre. -/
theorem motion_eq (c : ℂ) (ε : ℤˣ) (n : ℕ) (z : ℂ) : motion c ε n z = motion 0 ε n (z - c) := by
  simp only [motion, sub_zero]

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {q₀ : ℝ × ℝ}

/-- The points of a tuple away from the centre do not move. -/
theorem shift_motion_eq {p : S} (hp : p ∈ φ.source → 5 / 8 ≤ ‖φ p - c‖) (ε : ℤˣ) (n : ℕ) (r : ℂ) :
    shift φ (fun z => r * motion c ε n z) p = p := by
  rw [shift]
  split_ifs with h
  · rw [motion_eq_zero_of_le_norm (hp h), mul_zero, add_zero, φ.left_inv h]
  · rfl

/-- A motion moves the only point of a tuple in the disc. -/
theorem map_shift_motion {s : SymmetricProductSpace S d} (hs : s ∈ lonePoint φ c d) (ε : ℤˣ) (n : ℕ)
    (r : ℂ) : SymmetricProductSpace.map (shift φ fun z => r * motion c ε n z) s =
      moveIn φ c (7 / 8) (r * motion 0 ε n (coordinate φ c (7 / 8) s)) s := by
  obtain ⟨p, t, h, hp, hpc, ht⟩ := hs
  refine SymmetricProductSpace.ext ?_
  rw [points_moveIn h hp (by linarith) (fun q hq hqs => by linarith [ht q hq hqs]), points_map, h,
    Multiset.map_cons, coordinate_eq_of_lonePoint h hp hpc ht, shift, if_pos hp, motion_eq]
  congr 1
  conv_rhs => rw [← Multiset.map_id t]
  exact Multiset.map_congr rfl fun q hq =>
    shift_motion_eq (fun hqs => by linarith [ht q hq hqs]) _ _ _

open Classical in
/-- The motion of the strand of a disc on the edge `s = 1`. -/
def edgeMotion (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (q₀ : ℝ × ℝ) (ε : ℤˣ) (n : ℕ) (t : ℝ) : ℂ :=
  if 1 + t * I ∈ strandSet u φ c q₀ then motion 0 ε n (strandCoordinate u φ c (1 + t * I)) else 0

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- The velocity of the motions of the circles is that of the strand. -/
theorem eq_strandField_of_hasDerivAt {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
    {γ : Fin d → Circle → S} {w : ℂ} (hγ : CurveFamily.IsCurveFamily γ)
    (hc : closedBall c 1 ⊆ φ.target)
    (hw : ∀ z ∈ closedBall c 1, φ.symm z ∈ Manifold3.circleSet γ ↔ ((z - c) * w).im = 0) {t : ℝ}
    (htγ : stripForm u (1, t) ∈ torus (range ∘ γ)) (hq₀ : 1 + t * I ≠ planePoint q₀)
    (hd : 1 + t * I ∈ strandSet u φ c q₀ →
      DifferentiableAt ℝ (fun z => Ψ ((1, t), moveIn φ c (7 / 8) z (stripForm u (1, t)))) 0)
    {ε : ℤˣ} {n : ℕ} {v : Fin d → ℂ}
    (hv : HasDerivAt (fun s : ℝ => Ψ ((1, t), SymmetricProductSpace.map
      (shift φ fun z => s * motion c ε n z) (stripForm u (1, t)))) v 0) :
    v = strandField Ψ (fun q z => moveIn φ c (7 / 8) z (stripForm u q)) (1, t)
      (edgeMotion u φ c q₀ ε n t) := by
  have hst : toStrip (1 + t * I) = (1, t) := by simp [toStrip]
  rw [edgeMotion]
  split_ifs with h
  · have h1 := h.1
    rw [mem_ofPred_eq, hst] at h1
    simp only [map_shift_motion h1] at hv
    refine hv.unique ?_
    rw [strandCoordinate, hst]
    set m := motion 0 ε n (coordinate φ c (7 / 8) (stripForm u (1, t)))
    have hline : HasDerivAt (fun r : ℝ => (r : ℂ) * m) m 0 := by
      simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const m
    exact (hd h).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  · have h1 : ∀ r : ℂ, SymmetricProductSpace.map (shift φ fun z => r * motion c ε n z)
        (stripForm u (1, t)) = stripForm u (1, t) := fun r => by
      conv_rhs => rw [← SymmetricProductSpace.map_id' (stripForm u (1, t))]
      refine SymmetricProductSpace.map_congr (s := stripForm u (1, t)) fun p hp =>
        shift_motion_eq (fun hps => not_lt.1 fun hlt => h ⟨?_, hq₀⟩) _ _ _
      rw [mem_ofPred_eq, hst]
      exact (mem_lonePoint_of_mem_torus hγ hc hw htγ hp hps (by linarith)).1
    simp only [h1] at hv
    rw [map_zero]
    exact hv.unique (hasDerivAt_const _ _)

variable [Nonempty S]

/-- The coordinate of the strand is smooth along the edge `s = 1`. -/
theorem contDiffAt_strandCoordinate (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c 1 ⊆ φ.target) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) {t : ℝ}
    (ht : 1 + t * I ∈ strandSet u φ c q₀) :
    ContDiffAt ℝ ∞ (fun t : ℝ => strandCoordinate u φ c (1 + t * I)) t := by
  have h8 := onePoint_props (d := d) hφ (r := 7 / 8)
    ((closedBall_subset_closedBall (by norm_num)).trans hc)
  have hst : ∀ t : ℝ, toStrip (1 + t * I) = (1, t) := fun t => by simp [toStrip]
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t : ℝ => stripForm u (1, t) := by
    rw [← contMDiffOn_univ]
    exact ContMDiffOn.comp (g := stripForm u) (contMDiffOn_stripForm_of_smooth hsm)
      (contDiff_prodMk_right (1 : ℝ)).contMDiff.contMDiffOn
      fun t _ => ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
  have h2 := lonePoint_subset_onePoint ht.1
  rw [hst] at h2
  have h3 := h8.2.1.contMDiffAt (h8.1.mem_nhds h2)
  have h4 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (coordinate φ c (7 / 8)) (stripForm u (1, t)) :=
    ⟨h3.1, (h3.2.restrict_scalars ℝ).of_le le_top⟩
  have h5 := (h4.comp t (h1 t)).contDiffAt
  refine h5.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [strandCoordinate, hst, Function.comp_apply]

/-- The motion of a strand on the edge is smooth with compact support. -/
theorem edgeMotion_props (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c 1 ⊆ φ.target) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hclosed : ∀ r < 3 / 4, IsClosed {t : ℝ | 1 + t * I ∈ strandSet u φ c q₀ ∧
      ‖strandCoordinate u φ c (1 + t * I)‖ ≤ r})
    (hsmall : ∀ δ > 0, ∃ T : ℝ, ∀ t : ℝ, T < |t| → 1 + t * I ∈ strandSet u φ c q₀ →
      ‖strandCoordinate u φ c (1 + t * I)‖ < δ) (ε : ℤˣ) (n : ℕ) :
    ContDiff ℝ ∞ (edgeMotion u φ c q₀ ε n) ∧ HasCompactSupport (edgeMotion u φ c q₀ ε n) ∧
      ∀ t ∈ tsupport (edgeMotion u φ c q₀ ε n), 1 + t * I ∈ strandSet u φ c q₀ := by
  have hF := hclosed (5 / 8) (by norm_num)
  set F : Set ℝ := {t : ℝ | 1 + t * I ∈ strandSet u φ c q₀ ∧
    ‖strandCoordinate u φ c (1 + t * I)‖ ≤ 5 / 8}
  have h0 : ∀ t ∉ F, edgeMotion u φ c q₀ ε n t = 0 := fun t ht => by
    rw [edgeMotion]
    split_ifs with h
    · exact motion_eq_zero_of_le_norm (by
        rw [sub_zero]
        exact (not_le.1 fun hle => ht ⟨h, hle⟩).le)
    · rfl
  have h0' : ∀ t ∉ F, edgeMotion u φ c q₀ ε n =ᶠ[𝓝 t] fun _ => 0 := fun t ht =>
    Filter.eventually_of_mem (hF.isOpen_compl.mem_nhds ht) h0
  obtain ⟨T, hT⟩ := hsmall (3 / 4 / 2 ^ (n + 1)) (by positivity)
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ F
    · refine ((contDiff_motion 0 ε n).contDiffAt.comp t
        (contDiffAt_strandCoordinate hφ hc hsm ht.1)).congr_of_eventuallyEq ?_
      have hcont : Continuous fun t : ℝ => 1 + t * I := by fun_prop
      filter_upwards [hcont.continuousAt.eventually ((isOpen_strandSet hc).mem_nhds ht.1)]
        with t' ht'
      exact if_pos ht'
    · exact contDiffAt_const.congr_of_eventuallyEq (h0' t ht)
  · refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => ?_
    rw [edgeMotion]
    split_ifs with h
    · refine motion_eq_zero_of_norm_le ?_
      rw [sub_zero]
      exact ((lt_div_iff₀' (by positivity)).1
        (hT t (not_le.1 fun hle => ht (abs_le.1 hle)) h)).le
    · rfl
  · exact (closure_minimal (fun t ht => by_contra fun h => Function.mem_support.1 ht (h0 t h)) hF
      ht).1

end FloerAnalysis.GenericCurves
