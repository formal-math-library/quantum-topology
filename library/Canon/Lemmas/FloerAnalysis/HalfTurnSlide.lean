/-
A half turn of the half-turn manifold that can be undone only by moving the chosen point.
-/
import Canon.Lemmas.FloerAnalysis.HalfTurnQuarter
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# The slide of the half-turn manifold

The translations along the first axis commute with the deck transformations of the half-turn
manifold, so they descend to a smooth family of orientation-preserving diffeomorphisms.  It joins
the identity to the half turn about the image of the origin.  The half turn fixes that point and
carries the loop along the second axis to its inverse, so no family of maps which all fix the point
joins it to the identity: isotopy and isotopy relative to a point are different relations.

## Main definitions

* `FloerAnalysis.HalfTurnModel.slide`: the family of diffeomorphisms.

## Main results

* `FloerAnalysis.HalfTurnModel.contMDiff_slide`, `FloerAnalysis.HalfTurnModel.preserves_slide`,
  `FloerAnalysis.HalfTurnModel.slide_zero`, `FloerAnalysis.HalfTurnModel.slide_one`: it is smooth
  in time and point, preserves the standard orientation, and joins the identity to the half turn.
* `FloerAnalysis.HalfTurnModel.not_homotopic_rel_origin_halfTurn`: the half turn is not homotopic
  to the identity through maps fixing the image of the origin.
-/

open scoped Manifold ContDiff Topology unitInterval
open Manifold

noncomputable section

namespace FloerAnalysis.HalfTurnModel

/-- The translation of space by `s / 2` along the first axis. -/
def shift (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  z + EuclideanSpace.single 0 (s / 2)

/-- The coordinates of a translated point. -/
theorem shift_apply (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    shift s z 0 = z 0 + s / 2 ∧ shift s z 1 = z 1 ∧ shift s z 2 = z 2 := by
  simp [shift]

/-- The translations carry fibres of the covering projection into fibres. -/
theorem proj_shift (s : ℝ) {x y : EuclideanSpace ℝ (Fin 3)}
    (h : HalfTurn.proj x = HalfTurn.proj y) :
    HalfTurn.proj (shift s x) = HalfTurn.proj (shift s y) := by
  obtain ⟨x0, x1, x2⟩ := shift_apply s x
  obtain ⟨y0, y1, y2⟩ := shift_apply s y
  rw [HalfTurn.proj_eq_proj_iff_exists] at h ⊢
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true, x0, x1, x2, y0, y1, y2, add_sub_add_right_eq_sub] at h ⊢
  exact h

/-- The map of the half-turn manifold that the translation by `s / 2` covers. -/
def slideMap (s : ℝ) (Q : HalfTurn) : HalfTurn :=
  HalfTurn.proj (shift s (HalfTurn.lift Q))

/-- It is covered by the translation. -/
theorem slideMap_proj (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    slideMap s (HalfTurn.proj z) = HalfTurn.proj (shift s z) :=
  proj_shift s (HalfTurn.proj_lift _)

/-- It is smooth in time and point. -/
theorem contMDiff_slideMap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × HalfTurn => slideMap p.1 p.2 := by
  rintro ⟨s, Q⟩
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
  have h := HalfTurn.isLocalDiffeomorph_proj ∞ z
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × HalfTurn => shift p.1 (h.localInverse p.2)) (s, HalfTurn.proj z) := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun p : ℝ × HalfTurn => h.localInverse p.2) (s, HalfTurn.proj z) :=
      h.localInverse_contMDiffAt.comp (s, HalfTurn.proj z) contMDiffAt_snd
    have h2 : ContDiff ℝ ∞ fun t : ℝ =>
        (EuclideanSpace.single 0 (t / 2) : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact h1.add (h2.contMDiff.comp contMDiff_fst _)
  refine ((HalfTurn.contMDiff_proj ∞ _).comp _ hc).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually h.localInverse_eventuallyEq_right]
    with p hp
  exact (congrArg (slideMap p.1) hp).symm.trans (slideMap_proj _ _)

/-- At each time it is smooth. -/
theorem contMDiff_slideMap_right (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (slideMap s) :=
  contMDiff_slideMap.comp (f := fun Q : HalfTurn => (s, Q)) (contMDiff_const.prodMk contMDiff_id)

/-- Two translations along the axis make the translation by the sum. -/
theorem slideMap_slideMap (s t : ℝ) (Q : HalfTurn) :
    slideMap s (slideMap t Q) = slideMap (s + t) Q := by
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
  simp only [slideMap_proj]
  congr 1
  ext i
  fin_cases i
  · simp only [shift, Fin.zero_eta, PiLp.add_apply, PiLp.single_apply, if_true]
    ring
  · simp [shift]
  · simp [shift]

/-- At time zero nothing moves. -/
theorem slideMap_zero (Q : HalfTurn) : slideMap 0 Q = Q := by
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
  rw [slideMap_proj]
  congr 1
  ext i
  fin_cases i <;> simp [shift]

/-- **The slide** of the half-turn manifold along the first axis, by `s / 2`. -/
def slide (s : ℝ) : HalfTurn ≃ₘ⟮𝓡 3, 𝓡 3⟯ HalfTurn where
  toFun := slideMap s
  invFun := slideMap (-s)
  left_inv Q := by rw [slideMap_slideMap, neg_add_cancel, slideMap_zero]
  right_inv Q := by rw [slideMap_slideMap, add_neg_cancel, slideMap_zero]
  contMDiff_toFun := contMDiff_slideMap_right s
  contMDiff_invFun := contMDiff_slideMap_right (-s)

/-- The slides depend smoothly on time and point. -/
theorem contMDiff_slide : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × HalfTurn => slide p.1 p.2 :=
  contMDiff_slideMap

/-- At time zero the slide is the identity. -/
theorem slide_zero (Q : HalfTurn) : slide 0 Q = Q :=
  slideMap_zero Q

/-- At time one the slide is the half turn about the image of the origin. -/
theorem slide_one (Q : HalfTurn) : slide 1 Q = quarterTurn (quarterTurn Q) := by
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
  refine (slideMap_proj _ z).trans (Eq.trans ?_
    ((congrArg turn (turn_proj z)).trans (turn_proj _)).symm)
  refine Eq.trans ?_ (HalfTurn.proj_screw_eq (quarter (quarter z)))
  congr 1
  ext i
  fin_cases i <;> simp [shift, HalfTurn.screw_apply, quarter_apply]

/-- The slides preserve the standard orientation. -/
theorem preserves_slide (s : ℝ) :
    HalfTurn.orientation.Preserves HalfTurn.orientation (slide s) :=
  Orientation.preserves_of_diffeomorph_family _ slide contMDiff_slide (Diffeomorph.ext slide_zero) s

/-- No continuous family of maps fixing the image of the origin joins the identity to the half
turn, although the slides join them. -/
theorem not_homotopic_rel_origin_halfTurn :
    ¬ ∃ F : C(I × HalfTurn, HalfTurn), (∀ Q, F (0, Q) = Q) ∧
      (∀ Q, F (1, Q) = quarterTurn (quarterTurn Q)) ∧ ∀ t, F (t, origin) = origin := by
  rintro ⟨F, hF0, hF1, hFfix⟩
  let π : C(EuclideanSpace ℝ (Fin 3), HalfTurn) := ⟨HalfTurn.proj, HalfTurn.continuous_proj⟩
  let q : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => quarter (quarter z), quarter.continuous.comp quarter.continuous⟩
  have hzero : segment 0 = 0 := by ext i; simp [segment_apply]
  have hend : ∀ t : I, t = 0 ∨ t = 1 → π (segment t) = origin := by
    rintro t (rfl | rfl)
    · exact congrArg HalfTurn.proj hzero
    · refine congrArg HalfTurn.mk
        (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if i = 1 then -1 else 0, ?_⟩)
      by_cases h : i = 1 <;> simp [segment_apply, h]
  have hrel : (π.comp segment).HomotopicRel (π.comp (q.comp segment)) {0, 1} := ⟨{
    toFun := fun p => F (p.1, π (segment p.2))
    continuous_toFun := F.continuous.comp
      (continuous_fst.prodMk (π.continuous.comp (segment.continuous.comp continuous_snd)))
    map_zero_left := fun t => hF0 _
    map_one_left := fun t => (hF1 _).trans ((congrArg turn (turn_proj _)).trans (turn_proj _))
    prop' := fun s t ht => by
      show F (s, π (segment t)) = π (segment t)
      rw [hend t ht, hFfix] }⟩
  have e := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
    (eq_of_homotopicRel_proj segment (q.comp segment)
      (by show segment 0 = quarter (quarter (segment 0)); rw [hzero, map_zero, map_zero]) hrel)
  have e' : (segment 1) 1 = (quarter (quarter (segment 1))) 1 := e
  rw [(quarter_apply _).2.1, (quarter_apply _).2.2, segment_apply, if_pos rfl] at e'
  norm_num at e'

end FloerAnalysis.HalfTurnModel
