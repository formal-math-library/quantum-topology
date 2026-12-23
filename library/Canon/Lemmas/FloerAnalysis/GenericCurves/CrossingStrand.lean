/-
The variations of a disc that move its point near a flat crossing.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.FloerAnalysis.GenericCurves.StrandBound
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples

/-!
# The strand of a disc at a flat crossing

Over the part of the strip where a disc of a symmetric product has exactly one point near a flat
crossing, this point can be moved.  These are variations with one complex parameter: on the edges
the disc stays in the tori when the point moves along the diameters.

## Main definitions and results

* `FloerAnalysis.GenericCurves.strandSet`: the part of the plane over which there is one point.
* `FloerAnalysis.GenericCurves.isStrand_moveIn`: the variations.
* `FloerAnalysis.GenericCurves.exists_bound_moveIn`: their velocity is bounded.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The nearest point of the strip. -/
def toStrip (ζ : ℂ) : ℝ × ℝ := (max 0 (min 1 ζ.re), ζ.im)

/-- The nearest point is in the strip. -/
theorem toStrip_mem (ζ : ℂ) : toStrip ζ ∈ strip :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩

/-- The points of the strip are their nearest points. -/
theorem toStrip_planePoint {q : ℝ × ℝ} (hq : q ∈ strip) : toStrip (planePoint q) = q := by
  have h1 : (planePoint q).re = q.1 := by simp
  have h2 : (planePoint q).im = q.2 := by simp
  rw [toStrip, h1, h2, min_eq_right hq.1.2, max_eq_right hq.1.1]

/-- The nearest point depends continuously on the point. -/
theorem continuous_toStrip : Continuous toStrip := by
  unfold toStrip
  fun_prop

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {q₀ : ℝ × ℝ}

/-- The points of the plane over which a disc has exactly one point in the closed disc of radius one
about `c`, near the centre, without a given point. -/
def strandSet (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (q₀ : ℝ × ℝ) : Set ℂ :=
  {ζ | stripForm u (toStrip ζ) ∈ lonePoint φ c d} \ {planePoint q₀}

/-- The points over the strip. -/
theorem stripForm_mem_of_mem_strandSet {q : ℝ × ℝ} (hq : q ∈ strip)
    (h : planePoint q ∈ strandSet u φ c q₀) : stripForm u q ∈ lonePoint φ c d := by
  have h1 := h.1
  rwa [mem_ofPred_eq, toStrip_planePoint hq] at h1

/-- A tuple with one point in the disc. -/
theorem lonePoint_subset_onePoint : lonePoint φ c d ⊆ onePoint φ c (7 / 8) d :=
  fun _ ⟨p, t, h, hp, hpc, ht⟩ => ⟨p, t, h, hp, by linarith, fun q hq hqs => by
    linarith [ht q hq hqs]⟩

/-- The tuples with one point in the disc are open. -/
theorem isOpen_lonePoint [T2Space S] (hc : closedBall c 1 ⊆ φ.target) :
    IsOpen (lonePoint φ c d) := by
  rw [lonePoint_eq]
  exact (isOpen_onePoint hc).inter
    (isOpen_onePoint ((closedBall_subset_closedBall (by norm_num)).trans hc))

/-- The set of the strand is open. -/
theorem isOpen_strandSet [T2Space S] (hc : closedBall c 1 ⊆ φ.target) :
    IsOpen (strandSet u φ c q₀) := by
  refine IsOpen.sdiff ?_ isClosed_singleton
  exact (isOpen_lonePoint hc).preimage ((StripDisc.continuousOn_stripForm u).comp_continuous
    continuous_toStrip toStrip_mem)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- Moving the only point of a tuple in a disc is smooth over the reals. -/
theorem contMDiffAt_moveIn (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {r : ℝ}
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d} (hs : s ∈ onePoint φ c r d) :
    ContMDiffAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : SymmetricProductSpace S d × ℂ => moveIn φ c r a.2 a.1) (s, 0) := by
  have h0 : ‖coordinate φ c r s‖ < r := by
    obtain ⟨p, t, h, hp, hpc, ht⟩ := hs
    rwa [coordinate_eq h hp hpc ht]
  have h := ((onePoint_props (d := d) hφ hc).2.2 s hs 0 (by rwa [add_zero])).2.2
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- The velocity of the variations that move the only point in a disc is bounded. -/
theorem exists_bound_moveIn (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c 1 ⊆ φ.target) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Tα Tβ : Set (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ C, ∀ q ∈ strip, stripForm u q ∈ lonePoint φ c d →
      ‖strandField Ψ (fun q z => moveIn φ c (7 / 8) z (stripForm u q)) q‖ ≤ C := by
  have hc1 : closedBall c (3 / 4) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hc
  have hc2 : closedBall c (7 / 8) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hc
  have hK := isClosed_setOf_cons (d := d)
    ((isCompact_closedBall c (3 / 4)).image_of_continuousOn (φ.continuousOn_symm.mono hc1)).isClosed
    (φ.symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hc)).isClosed_compl
  have hsub : {s : SymmetricProductSpace S d | ∃ p t, points s = p ::ₘ t ∧
      p ∈ φ.symm '' closedBall c (3 / 4) ∧ ∀ q ∈ t, q ∈ (φ.symm '' ball c 1)ᶜ} ⊆
      onePoint φ c (7 / 8) d := by
    rintro s ⟨_, t, hpt, ⟨z, hz, rfl⟩, ht⟩
    refine ⟨_, t, hpt, φ.map_target (hc1 hz), ?_, fun q hq hqs => not_le.1 fun hle => ?_⟩
    · rw [φ.right_inv (hc1 hz)]
      linarith [mem_closedBall_iff_norm.1 hz]
    · exact ht q hq ⟨φ q, mem_ball_iff_norm.2 (by linarith), φ.left_inv hqs⟩
  obtain ⟨C, hC⟩ := exists_bound_strandField h hξ (m := fun z s => moveIn φ c (7 / 8) z s) hK
    (fun s _ => moveIn_zero s) fun s hs => contMDiffAt_moveIn hφ hc2 (hsub hs)
  refine ⟨C, fun q hq ⟨p, t, hpt, hp, hpc, ht⟩ => hC q hq ⟨p, t, hpt,
    ⟨φ p, mem_closedBall_iff_norm.2 hpc.le, φ.left_inv hp⟩, ?_⟩⟩
  rintro _ hq ⟨z, hz, rfl⟩
  have hzt := hc (ball_subset_closedBall hz)
  have h1 := ht _ hq (φ.map_target hzt)
  rw [φ.right_inv hzt] at h1
  exact h1.not_gt (mem_ball_iff_norm.1 hz)

variable {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- The disc with its point near a flat crossing moved. -/
theorem isStrand_moveIn (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hφ : IsFlat a b φ) {c : S} (hc : c ∈ crossings a b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (q₀ : ℝ × ℝ) :
    IsStrand (d := d) (torus (range ∘ a)) (torus (range ∘ b)) u (strandSet u φ (φ c) q₀)
      (fun q z => moveIn φ (φ c) (7 / 8) z (stripForm u q)) := by
  have hball := hφ.closedBall_subset c hc
  have hball' : closedBall (φ c) (7 / 8) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hedge : ∀ {γ : Fin d → Circle → S} {w : ℂ} {q : ℝ × ℝ} (_ : CurveFamily.IsCurveFamily γ)
      (_ : ∀ z ∈ closedBall (φ c) 1, φ.symm z ∈ Manifold3.circleSet γ ↔ ((z - φ c) * w).im = 0)
      (_ : q ∈ strip) (_ : planePoint q ∈ strandSet u φ (φ c) q₀)
      (_ : stripForm u q ∈ torus (range ∘ γ)) {v : ℂ} (_ : v * w = 1), ∀ᶠ r : ℝ in 𝓝 0,
        moveIn φ (φ c) (7 / 8) (r * v) (stripForm u q) ∈ torus (range ∘ γ) := by
    intro γ w q hγ hw hq hqO hqγ v hv
    obtain ⟨p, t, h, hp, hpc, ht⟩ := stripForm_mem_of_mem_strandSet hq hqO
    have hlim : Tendsto (fun r : ℝ => ‖φ p - φ c + r * v‖) (𝓝 0) (𝓝 ‖φ p - φ c + (0 : ℝ) * v‖) :=
      (Continuous.tendsto (by fun_prop) 0)
    filter_upwards [hlim.eventually_lt_const (u := 1) (by
      rw [ofReal_zero, zero_mul, add_zero]; linarith)] with r hr
    refine moveIn_mem_torus hball hw hγ hqγ h hp (by norm_num) (by linarith) ?_ hr.le
    rw [mul_assoc, hv, mul_one, ofReal_im]
  refine ⟨fun q hq hqO => ?_, fun q _ _ => moveIn_zero _, fun q hq hqO => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 := contMDiffAt_moveIn (d := d) hφ.mem_maximalAtlas hball'
      (lonePoint_subset_onePoint (stripForm_mem_of_mem_strandSet hq hqO))
    have h2 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun a : (ℝ × ℝ) × ℂ => stripForm u a.1) (strip ×ˢ univ) (q, 0) :=
      ContMDiffWithinAt.comp (g := stripForm u) (q, (0 : ℂ))
        (contMDiffOn_stripForm_of_smooth hsm q hq)
        contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt fun a ha => ha.1
    exact h1.comp_contMDiffWithinAt (q, (0 : ℂ))
      (h2.prodMk contDiff_snd.contDiffAt.contMDiffAt.contMDiffWithinAt)
  · have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    have hs := lonePoint_subset_onePoint (stripForm_mem_of_mem_strandSet hqs hqO)
    have h0 : ‖coordinate φ (φ c) (7 / 8) (stripForm u q)‖ < 7 / 8 := by
      obtain ⟨p, t, h, hp, hpc, ht⟩ := hs
      rwa [coordinate_eq h hp hpc ht]
    have h1 := ((onePoint_props (d := d) hφ.mem_maximalAtlas hball').2.2 _ hs 0
      (by rwa [add_zero])).2.2
    have hq' : planePoint q ∈ verticalStrip 0 1 := by
      simpa [verticalStrip] using hq.1
    have h2 := contMDiffAt_stripForm hhol hq'
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (fun a : ℂ × ℂ => stripForm u (a.1.re, a.1.im)) (planePoint q, 0) :=
      ContMDiffAt.comp (g := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) (planePoint q, (0 : ℂ)) h2
        contDiff_fst.contDiffAt.contMDiffAt
    refine ContMDiffAt.comp_of_eq (y := (stripForm u q, (0 : ℂ))) h1
      (h3.prodMk contDiff_snd.contDiffAt.contMDiffAt) ?_
    simp
  · have h := hedge (v := 1) (w := 1) ha (by simpa only [mul_one] using hφ.fst c hc)
      ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ ht (StripDisc.stripForm_mem_of_one hu t) (mul_one 1)
    simpa only [mul_one] using h
  · exact hedge (v := exp I) (w := exp (-I)) hb (hφ.snd c hc)
      ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ ht (StripDisc.stripForm_mem_of_zero hu t)
      (by rw [← exp_add, add_neg_cancel, exp_zero])

end FloerAnalysis.GenericCurves
