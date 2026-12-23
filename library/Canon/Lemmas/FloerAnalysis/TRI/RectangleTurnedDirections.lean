/-
Turned spaces of families over rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbedConvergence
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily

/-!
# Spaces of families over rectangles, turned

The turn carries a space of families with directions in a region to one with directions in the
region of the points whose turns lie in it, the paths and translations turned, and where the
region reaches the circle so does the turned one.  Families that are one near the vertices stay
so, and `C¹` closeness is kept, as the turn is smooth up to the edges and carries the inside to
the inside.

## Main definitions

* `FloerAnalysis.turnedRegion`: the points inside whose turns lie in a region.

## Main results

* `FloerAnalysis.IsSmoothRectangleFamilies.turned`: smooth families of families turn to such.
* `FloerAnalysis.RectangleDirections.nonempty_turned`: directions turn to directions.
* `FloerAnalysis.AreCloseAlong.turned`: closeness turns to closeness.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {O : Set (ℝ × ℂ)}

/-! ### The region -/

/-- The points inside the rectangles whose turns lie in `O`. -/
def turnedRegion (O : Set (ℝ × ℂ)) : Set (ℝ × ℂ) :=
  Ioi 0 ×ˢ ball 0 1 ∩ (fun p : ℝ × ℂ => (dualHeight p.1, rectangleTurn p.1 p.2)) ⁻¹' O

/-- The turn is smooth on the closed discs of positive heights. -/
theorem contDiffOn_turn_closedBall :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (dualHeight p.1, rectangleTurn p.1 p.2))
      (Ioi 0 ×ˢ closedBall 0 1) :=
  (ContDiffOn.comp (g := dualHeight) (f := Prod.fst) contDiffOn_dualHeight contDiff_fst.contDiffOn
    fun _ hp => hp.1).prodMk
    (contDiffOn_rectangleTurn.mono (prod_mono (subset_univ _) subset_rfl))

/-- The turned region is open. -/
theorem isOpen_turnedRegion (hO : IsOpen O) : IsOpen (turnedRegion O) :=
  (contDiffOn_turn_closedBall.continuousOn.mono
    (prod_mono subset_rfl ball_subset_closedBall)).isOpen_inter_preimage
      (isOpen_Ioi.prod isOpen_ball) hO

/-- The inverse of the turn keeps the closed disc. -/
theorem norm_stripShift_vertexShiftFun_le (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖stripShift k (vertexShiftFun z)‖ ≤ 1 :=
  norm_stripShift_le _ (norm_vertexShiftFun_le hz)

/-- The inverse of the turn is smooth on the closed disc. -/
theorem contDiffOn_stripShift_vertexShiftFun (k : ℝ) :
    ContDiffOn ℝ ∞ (fun z => stripShift k (vertexShiftFun z)) (closedBall 0 1) :=
  ContDiffOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
    (f := fun z : ℂ => (k, vertexShiftFun z)) contDiffOn_stripShift_prod
    (contDiffOn_const.prodMk contDiffOn_vertexShiftFun) fun _ hz =>
      ⟨mem_univ _,
        mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le (mem_closedBall_zero_iff.1 hz))⟩

/-- **Where a region reaches the circle the turned one does.** -/
theorem turnedRegion_reach {k : ℝ} (hk : 0 < k)
    (h : ∃ q : ℂ, ‖q‖ = 1 ∧ q ∈ closure {q | q ∈ ball (0 : ℂ) 1 ∧ (dualHeight k, q) ∈ O}) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ q ∈ closure {q | q ∈ ball (0 : ℂ) 1 ∧ (k, q) ∈ turnedRegion O} := by
  obtain ⟨q, hq, hcl⟩ := h
  set A := {q | q ∈ ball (0 : ℂ) 1 ∧ (dualHeight k, q) ∈ O}
  have hc : ContinuousWithinAt (fun z => stripShift k (vertexShiftFun z)) A q :=
    ((contDiffOn_stripShift_vertexShiftFun k).continuousOn q
      (mem_closedBall_zero_iff.2 hq.le)).mono fun w hw => ball_subset_closedBall hw.1
  refine ⟨stripShift k (vertexShiftFun q), norm_stripShift_eq _ (norm_vertexShiftFun.1 hq),
    closure_mono ?_ (hc.mem_closure_image hcl)⟩
  rintro _ ⟨w, ⟨hw, hwO⟩, rfl⟩
  have hw' := mem_ball_zero_iff.1 hw
  have hin : stripShift k (vertexShiftFun w) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (norm_stripShift_lt _ (norm_vertexShiftFun.2 hw'))
  refine ⟨hin, ⟨hk, hin⟩, ?_⟩
  show (dualHeight k, rectangleTurn k (stripShift k (vertexShiftFun w))) ∈ O
  rwa [rectangleTurn_stripShift_vertexShiftFun k hw'.le]

/-- A cut off on a disc of the turned region is one on the disc of the region, turned. -/
theorem exists_turned_cutoff (k : ℝ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψI : ∀ w, ψ w ∈ Icc (0 : ℝ) 1) (hψc : HasCompactSupport ψ)
    (hψO : tsupport ψ ⊆ {w | w ∈ ball (0 : ℂ) 1 ∧ (k, w) ∈ turnedRegion O}) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ w, φ w ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ {w | w ∈ ball (0 : ℂ) 1 ∧ (dualHeight k, w) ∈ O} ∧
      ∀ w ∈ ball (0 : ℂ) 1, φ (rectangleTurn k w) = ψ w := by
  classical
  set φ : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (fun z => ψ (stripShift k (vertexShiftFun z))) 0
  have hφ : ∀ z, ‖z‖ < 1 → φ z = ψ (stripShift k (vertexShiftFun z)) := fun z hz =>
    piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hz)
  set K := rectangleTurn k '' tsupport ψ
  have hK : IsCompact K := hψc.image_of_continuousOn
    ((contDiffOn_rectangleTurn.continuousOn.comp (f := fun z : ℂ => (k, z))
      (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨mem_univ _, hz⟩).mono
        fun w hw => ball_subset_closedBall (hψO hw).1)
  have hsupp : Function.support φ ⊆ K := fun z hz => by
    by_cases hb : ‖z‖ < 1
    · exact ⟨_, subset_tsupport ψ (show ψ _ ≠ 0 by rw [← hφ z hb]; exact hz),
        rectangleTurn_stripShift_vertexShiftFun k hb.le⟩
    · exact absurd (piecewise_eq_of_notMem _ _ _ (mt mem_ball_zero_iff.1 hb)) hz
  have hKO : K ⊆ {w | w ∈ ball (0 : ℂ) 1 ∧ (dualHeight k, w) ∈ O} := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_ball_zero_iff.2 (norm_rectangleTurn_lt k (mem_ball_zero_iff.1 (hψO hw).1)),
      (hψO hw).2.2⟩
  have hts : tsupport φ ⊆ K := closure_minimal hsupp hK.isClosed
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_,
    HasCompactSupport.of_support_subset_isCompact hK hsupp, hts.trans hKO, fun w hw => ?_⟩
  · by_cases hz : z ∈ K
    · have hn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (hKO hz).1
      exact (hψ.contDiffAt.comp z (((contDiffOn_stripShift_vertexShiftFun k).mono
        ball_subset_closedBall).contDiffAt hn)).congr_of_eventuallyEq
          (eventually_of_mem hn fun w hw => hφ w (mem_ball_zero_iff.1 hw))
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq).1 fun h => hz (hts h))
  · by_cases hz : ‖z‖ < 1
    · rw [hφ z hz]; exact hψI _
    · rw [show φ z = 0 from piecewise_eq_of_notMem _ _ _ (mt mem_ball_zero_iff.1 hz)]
      exact ⟨le_rfl, zero_le_one⟩
  · have hw' := mem_ball_zero_iff.1 hw
    rw [hφ _ (norm_rectangleTurn_lt k hw'), stripShift_vertexShiftFun_rectangleTurn k hw'.le]

/-! ### Families -/

universe uS uJ uD

variable {S : Type uS} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}

/-- **A smooth family of families turns to one.** -/
theorem IsSmoothRectangleFamilies.turned {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}
    (hJ : IsSmoothRectangleFamilies V g P σ U J) :
    IsSmoothRectangleFamilies V g (turnedPaths P) (turnedShifts σ) U
      fun r => turnedFamily (J r) := by
  refine ⟨fun r hr => (hJ.1 r hr).turned, fun x₀ => (hJ.2.1 x₀).comp
    (f := fun q : EuclideanSpace ℝ (Fin m) × ((ℝ × ℂ) × (Fin d → ℂ)) =>
      (q.1, ((dualHeight q.2.1.1, rectangleTurn q.2.1.1 q.2.1.2), q.2.2)))
    (contDiff_fst.contDiffOn.prodMk ((contDiffOn_turn.comp
      (contDiff_fst.comp contDiff_snd).contDiffOn fun q hq => hq.2.1).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn))
    fun q hq => ⟨hq.1, rectangleTurn_mem_domain hq.2.1, hq.2.2⟩, fun l u hl => ?_⟩
  obtain ⟨A, B, hA, hη⟩ := exists_radius_turn (u := u) hl
  obtain ⟨ε, hε, hc⟩ := hJ.2.2 A B hA
  obtain ⟨η, hη0, hnear⟩ := hη ε hε
  refine ⟨η, hη0, fun r hr k hk j z hz hd => ?_⟩
  rw [turnedPaths_movedAbscissa σ P hz]
  obtain ⟨h1, h2⟩ := hnear k hk j z hz hd
  exact hc r hr _ h1 _ _ (rectangleTurn_mem_domain hz) h2

/-- **Directions turn to directions.** -/
theorem RectangleDirections.nonempty_turned {𝒥 : Type uJ} [TopologicalSpace 𝒥]
    {fam : 𝒥 → RectangleFields S d} (D : RectangleDirections.{uS, uJ, uD} V g P σ fam O) :
    Nonempty (RectangleDirections.{uS, uJ, uD} V g (turnedPaths P) (turnedShifts σ)
      (fun J => turnedFamily (fam J)) (turnedRegion O)) :=
  ⟨{ Direction := D.Direction
     cutoff := fun y p => D.cutoff y (dualHeight p.1, rectangleTurn p.1 p.2)
     field := D.field
     family := fun J {_} y => D.family J y
     family_zero := fun J {_} y => D.family_zero J y
     continuousAt_family := fun J {_} y => D.continuousAt_family J y
     smooth := fun J {_} y =>
      let ⟨U, hU, h0, hsm⟩ := D.smooth J y
      ⟨U, hU, h0, hsm.turned⟩
     hasDerivAt := fun J {_} y x₀ q hq r =>
      D.hasDerivAt J y x₀ ((dualHeight q.1.1, rectangleTurn q.1.1 q.1.2), q.2)
        ⟨rectangleTurn_mem_domain hq.1, hq.2⟩ r
     exists_direction := fun k ψ Y hψ hψI hψc hψO hY hYV => by
      obtain ⟨φ, hφ, hφI, hφc, hφO, he⟩ := exists_turned_cutoff k hψ hψI hψc hψO
      obtain ⟨y, hy, hyY⟩ := D.exists_direction (dualHeight k) φ Y hφ hφI hφc hφO hY hYV
      exact ⟨y, fun w hw => (hy _ (mem_ball_zero_iff.2
        (norm_rectangleTurn_lt k (mem_ball_zero_iff.1 hw)))).trans (he w hw), hyY⟩ }⟩

/-- **Closeness turns to closeness.** -/
theorem AreCloseAlong.turned {ι : Type*} {F : Filter ι} {J : ι → RectangleFields S d}
    {K : RectangleFields S d} {x₀ : SymmetricProductSpace S d} (h : AreCloseAlong F J K x₀) :
    AreCloseAlong F (fun i => turnedFamily (J i)) (turnedFamily K) x₀ := by
  intro L hL hLs ε hε
  set T : ℝ × ℂ → ℝ × ℂ := fun p => (dualHeight p.1, rectangleTurn p.1 p.2)
  set M : Set (ℝ × ℂ) := Ioi 0 ×ˢ closedBall 0 1
  have hLM : MapsTo Prod.fst L M := fun e he => ⟨(hLs he).1.1, (hLs he).1.2.1⟩
  have hM : UniqueDiffOn ℝ M := isOpen_Ioi.uniqueDiffOn.prod
    (uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, mem_interior.2 ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, by simp⟩⟩)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
    ((contDiffOn_turn_closedBall.continuousOn_fderivWithin hM (by simp)).comp
      continuous_fst.continuousOn hLM)
  have hC' : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hcont : ContinuousOn (Prod.map T (id : (Fin d → ℂ) → Fin d → ℂ)) L :=
    (contDiffOn_turn_closedBall.continuousOn.comp continuous_fst.continuousOn hLM).prodMk
      continuous_snd.continuousOn
  have him := h _ (hL.image_of_continuousOn hcont)
    (image_subset_iff.2 fun e he => ⟨rectangleTurn_mem_domain (hLs he).1, (hLs he).2⟩)
  filter_upwards [him ε hε, him _ (div_pos hε hC')] with i hi hi' e he
  refine ⟨(hi _ ⟨e, he, rfl⟩).1, fun hh hw => ?_⟩
  obtain ⟨hd, hle⟩ := (hi' _ ⟨e, he, rfl⟩).2 (dualHeight_pos hh) (norm_rectangleTurn_lt _ hw)
  have hn : M ∈ 𝓝 e.1 := mem_of_superset
    ((isOpen_Ioi.prod isOpen_ball).mem_nhds ⟨hh, mem_ball_zero_iff.2 hw⟩)
    (prod_mono subset_rfl ball_subset_closedBall)
  have hT : HasFDerivAt (Prod.map T (id : (Fin d → ℂ) → Fin d → ℂ))
      ((fderiv ℝ T e.1).prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))) e :=
    (((contDiffOn_turn_closedBall.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt).prodMap e
      (hasFDerivAt_id _)
  have hcomp := hd.hasFDerivAt.comp e hT
  refine ⟨hcomp.differentiableAt, le_trans (le_of_eq (congrArg norm hcomp.fderiv)) ?_⟩
  have hnorm : ‖(fderiv ℝ T e.1).prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))‖ ≤ max C 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC'.le fun v => ?_
    have hb : ‖fderiv ℝ T e.1‖ ≤ C := by
      rw [← fderivWithin_of_mem_nhds hn]
      exact hC e he
    rw [Prod.norm_def]
    refine max_le (show ‖fderiv ℝ T e.1 v.1‖ ≤ max C 1 * ‖v‖ from
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hb.trans (le_max_left _ _)) (norm_fst_le v) (norm_nonneg _) hC'.le)) ?_
    exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) (le_max_right C 1))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hle hnorm (norm_nonneg _) (div_pos hε hC').le).trans_eq
      (div_mul_cancel₀ ε hC'.ne'))

end FloerAnalysis
