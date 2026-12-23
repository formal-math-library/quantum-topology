import Canon.CobordismLow.Framed.TwoBordism
import Canon.CobordismLow.Framed.VerticalComposite
import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.AmbientDiffeo
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.SurfaceImage
import Canon.Lemmas.CobordismLow.TimeTransport
import Canon.Lemmas.CobordismLow.FlatSurface
import Canon.Lemmas.CobordismLow.ShiftedElbow
import Canon.Models.CobordismLow.FramedCap
import Canon.Models.CobordismLow.FramedTorus

/-!
# Tests for framed 2-bordisms and their equivalence

The examples are 2-bordisms between strands over the positive point whose framing turns by an
angle: a 2-bordism which raises the angle of a band from `0` to `a`, one which turns the framing in
a square only, and one whose surface is pushed off the plane over a square.
-/

namespace CobordismLow.TwoBordismSanity

open Set Filter Topology FramedSurface Fixtures
open scoped ContDiff

noncomputable section

/-- The points of the sheet of the positive point. -/
theorem mem_positiveSheet {q : SurfaceSpace} :
    q ∈ FramedPoints.positive.sheet.carrier ↔ q.2.2 = 0 := by
  simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]

/-- A turned plane is the sheet of the positive point where the angle vanishes. -/
theorem agreeOn_positiveSheet {θ : ℝ × ℝ → ℝ} {hθ : ContDiff ℝ ∞ θ} {U : Set SurfaceSpace}
    (h : ∀ q ∈ U, θ (q.1, q.2.1) = 0) :
    AgreeOn U (turnedPlane θ hθ) FramedPoints.positive.sheet := fun q hq ↦ by
  refine ⟨mem_turnedPlane.trans mem_positiveSheet.symm, ?_⟩
  by_cases h0 : q.2.2 = 0
  · funext i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [frame_turnedPlane_zero h0, h q hq]
      simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton, h0]
    · simp only [Fin.mk_one]
      rw [frame_turnedPlane_one h0, h q hq]
      simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton, h0]
  · rw [(turnedPlane θ hθ).frame_eq_zero _ fun h' ↦ h0 (mem_turnedPlane.1 h'),
      FramedPoints.positive.sheet.frame_eq_zero _ fun h' ↦ h0 (mem_positiveSheet.1 h')]

/-- Turned planes agree where their angles agree. -/
theorem agreeOn_turnedPlane {θ θ' : ℝ × ℝ → ℝ} {hθ : ContDiff ℝ ∞ θ} {hθ' : ContDiff ℝ ∞ θ'}
    {U : Set SurfaceSpace} (h : ∀ q ∈ U, θ (q.1, q.2.1) = θ' (q.1, q.2.1)) :
    AgreeOn U (turnedPlane θ hθ) (turnedPlane θ' hθ') := fun q hq ↦
  ⟨by simp, frame_turnedPlane_congr (h q hq)⟩

/-- The strand of length `4` whose framing turns up to the angle `a` and back. -/
def bandBordism (a : ℝ) : FramedBordism FramedPoints.positive FramedPoints.positive where
  length := 4
  toSurface := turnedPlane _ (contDiff_bandAngle a)
  length_nonneg := by norm_num
  isHeightInvariant c := by
    refine FramedSurface.ext (Set.ext fun q ↦ by simp [mem_translate]) (funext fun q ↦ ?_)
    rw [frame_translate]
    obtain ⟨s, t, u⟩ := q
    simp only [sub_zero]
    by_cases hu : u = 0
    · funext i
      fin_cases i
      · simp [frame_turnedPlane_zero (q := (s - c, (t, u))) hu,
          frame_turnedPlane_zero (q := (s, (t, u))) hu]
      · simp [frame_turnedPlane_one (q := (s - c, (t, u))) hu,
          frame_turnedPlane_one (q := (s, (t, u))) hu]
    · rw [(turnedPlane _ _).frame_eq_zero _ (fun h ↦ hu (mem_turnedPlane.1 h)),
        (turnedPlane _ _).frame_eq_zero _ (fun h ↦ hu (mem_turnedPlane.1 h))]
  isCompact_slab := isCompact_turnedPlane_inter (isCompact_singleton.prod isCompact_Icc)
  exists_collar :=
    ⟨1, one_pos, agreeOn_positiveSheet fun q (hq : q.2.1 < 1) ↦ by
        simp [bump_eq_zero (Or.inl hq.le)],
      agreeOn_positiveSheet fun q (hq : 4 - 1 < q.2.1) ↦ by
        simp [bump_eq_zero (t := q.2.1) (Or.inr (by linarith))]⟩

/-- The surface of the band. -/
theorem bandBordism_toSurface (a : ℝ) :
    (bandBordism a).toSurface = turnedPlane _ (contDiff_bandAngle a) := by
  rw [bandBordism]

/-- The 2-bordism that raises the angle of the band from `0` to `a` as the height grows. -/
def riseCell (a : ℝ) : FramedTwoBordism (bandBordism 0) (bandBordism a) where
  toSurface := turnedPlane _ (contDiff_riseAngle a)
  isCompact_inter _ hK := isCompact_turnedPlane_inter hK
  exists_bottom := ⟨0, by
    rw [bandBordism_toSurface]
    exact agreeOn_turnedPlane fun q (hq : q.1 < 0) ↦ by
      simp [riseAngle, step, Real.smoothTransition.zero_of_nonpos hq.le]⟩
  exists_top := ⟨1, by
    rw [bandBordism_toSurface]
    exact agreeOn_turnedPlane fun q (hq : 1 < q.1) ↦ by
      simp [riseAngle, step, Real.smoothTransition.one_of_one_le hq.le]⟩
  exists_left := ⟨1, one_pos, agreeOn_positiveSheet fun q (hq : q.2.1 < 1) ↦ by
    simp [riseAngle, bump_eq_zero (Or.inl hq.le)]⟩
  exists_right := ⟨3, agreeOn_positiveSheet fun q (hq : 3 < q.2.1) ↦ by
    simp [riseAngle, bump_eq_zero (Or.inr hq.le)]⟩

/-- The 2-bordism of the straight band with the framing turned inside a square. -/
def loopCell (a : ℝ) : FramedTwoBordism (bandBordism 0) (bandBordism 0) where
  toSurface := turnedPlane _ (contDiff_loopAngle a)
  isCompact_inter _ hK := isCompact_turnedPlane_inter hK
  exists_bottom := ⟨1, by
    rw [bandBordism_toSurface]
    exact agreeOn_turnedPlane fun q (hq : q.1 < 1) ↦ by
      simp [loopAngle, bump_eq_zero (Or.inl hq.le)]⟩
  exists_top := ⟨3, by
    rw [bandBordism_toSurface]
    exact agreeOn_turnedPlane fun q (hq : 3 < q.1) ↦ by
      simp [loopAngle, bump_eq_zero (Or.inr hq.le)]⟩
  exists_left := ⟨1, one_pos, agreeOn_positiveSheet fun q (hq : q.2.1 < 1) ↦ by
    simp [loopAngle, bump_eq_zero (Or.inl hq.le)]⟩
  exists_right := ⟨3, agreeOn_positiveSheet fun q (hq : 3 < q.2.1) ↦ by
    simp [loopAngle, bump_eq_zero (Or.inr hq.le)]⟩

/-- The surface of the square 2-bordism. -/
theorem loopCell_toSurface (a : ℝ) :
    (loopCell a).toSurface = turnedPlane _ (contDiff_loopAngle a) := by
  rw [loopCell]

/-- The surface of the cylinder on a band. -/
theorem id_toSurface (a : ℝ) :
    (FramedTwoBordism.id (bandBordism a)).toSurface = (bandBordism a).toSurface := rfl

/-! ### Framed 2-bordisms -/

/-- The middle of the rising 2-bordism at height two is turned by a half turn. -/
theorem riseCell_frame :
    (riseCell Real.pi).toSurface.frame (2, (2, 0)) 0 = (-1, (0, 0)) := by
  show (turnedPlane _ (contDiff_riseAngle Real.pi)).frame (2, (2, 0)) 0 = _
  rw [frame_turnedPlane_zero rfl]
  simp [riseAngle, step, bump_two, Real.smoothTransition.one_of_one_le]

/-- A 2-bordism may join bordisms of different lengths, in both directions: the identity, of
length zero, and a band of length four, by raising or lowering the turn of the framing. -/
theorem nonempty_lengths (a : ℝ) :
    Nonempty (FramedTwoBordism (FramedBordism.id FramedPoints.positive) (bandBordism a)) ∧
      Nonempty (FramedTwoBordism (bandBordism a) (FramedBordism.id FramedPoints.positive)) := by
  refine ⟨⟨⟨turnedPlane _ (contDiff_riseAngle a), fun _ hK ↦ isCompact_turnedPlane_inter hK,
      ⟨0, agreeOn_positiveSheet fun q (hq : q.1 < 0) ↦ by
        simp [riseAngle, step, Real.smoothTransition.zero_of_nonpos hq.le]⟩,
      (riseCell a).exists_top, (riseCell a).exists_left, (riseCell a).exists_right⟩⟩,
    ⟨⟨turnedPlane (fun x ↦ a * bump x.2 - riseAngle a x)
        ((contDiff_bandAngle a).sub (contDiff_riseAngle a)),
      fun _ hK ↦ isCompact_turnedPlane_inter hK,
      ⟨0, by
        rw [bandBordism_toSurface]
        exact agreeOn_turnedPlane fun q (hq : q.1 < 0) ↦ by
          simp [riseAngle, step, Real.smoothTransition.zero_of_nonpos hq.le]⟩,
      ⟨1, agreeOn_positiveSheet fun q (hq : 1 < q.1) ↦ by
        simp [riseAngle, step, Real.smoothTransition.one_of_one_le hq.le]⟩,
      ⟨1, one_pos, agreeOn_positiveSheet fun q (hq : q.2.1 < 1) ↦ by
        simp [riseAngle, bump_eq_zero (Or.inl hq.le)]⟩,
      ⟨3, agreeOn_positiveSheet fun q (hq : 3 < q.2.1) ↦ by
        simp [riseAngle, bump_eq_zero (Or.inr hq.le)]⟩⟩⟩⟩

/-- Far below, a 2-bordism out of the band has the angle of the band. -/
theorem frame_below (a b : ℝ) (S : FramedTwoBordism (bandBordism a) (bandBordism b)) :
    ∃ c, ∀ s < c, S.toSurface.frame (s, (2, 0)) 0 = (Real.cos a, (Real.sin a, 0)) := by
  obtain ⟨c, hc⟩ := S.exists_bottom
  refine ⟨c, fun s hs ↦ ?_⟩
  rw [(hc (s, (2, 0)) hs).2, bandBordism_toSurface, frame_turnedPlane_zero rfl]
  simp [bump_two]

/-- Far above, a 2-bordism into the band has the angle of the band. -/
theorem frame_above (a b : ℝ) (S : FramedTwoBordism (bandBordism a) (bandBordism b)) :
    ∃ c, ∀ s, c < s → S.toSurface.frame (s, (2, 0)) 0 = (Real.cos b, (Real.sin b, 0)) := by
  obtain ⟨c, hc⟩ := S.exists_top
  refine ⟨c, fun s hs ↦ ?_⟩
  rw [(hc (s, (2, 0)) hs).2, bandBordism_toSurface, frame_turnedPlane_zero rfl]
  simp [bump_two]

/-- Only a cylinder is invariant in height: then bottom and top have the same surface. -/
theorem eq_of_isHeightInvariant {X Y : FramedPoints} {M N : FramedBordism X Y}
    (S : FramedTwoBordism M N) (h : S.toSurface.IsHeightInvariant) :
    M.toSurface = N.toSurface := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  refine eq_of_agreeOn_univ fun q _ ↦ ?_
  have low := ha (a - 1, q.2) (show a - 1 < a by linarith)
  have high := hb (b + 1, q.2) (show b < b + 1 by linarith)
  have e : ∀ (s : ℝ) (T : FramedSurface), T.IsHeightInvariant →
      ((((s, q.2) : SurfaceSpace) ∈ T.carrier ↔ q ∈ T.carrier) ∧ T.frame (s, q.2) = T.frame q) :=
    fun s T hT ↦ ⟨(hT.mem_iff s q).symm, (hT.frame_eq s q).symm⟩
  refine ⟨?_, ?_⟩
  · rw [← (e (a - 1) _ M.isHeightInvariant).1, ← low.1, (e _ _ h).1, ← (e (b + 1) _ h).1, high.1,
      (e _ _ N.isHeightInvariant).1]
  · rw [← (e (a - 1) _ M.isHeightInvariant).2, ← low.2, (e _ _ h).2, ← (e (b + 1) _ h).2, high.2,
      (e _ _ N.isHeightInvariant).2]

/-- The plane with the constant framing is no 2-bordism from the straight band to a half turned
one. -/
theorem toSurface_ne_cylinder
    (S : FramedTwoBordism (bandBordism 0) (bandBordism Real.pi)) :
    S.toSurface ≠ (bandBordism 0).toSurface := fun h ↦ by
  have h' := eq_of_isHeightInvariant S (h ▸ (bandBordism 0).isHeightInvariant)
  have := congrFun (congrFun (congrArg FramedSurface.frame h') (0, (2, 0))) 0
  rw [bandBordism_toSurface, bandBordism_toSurface, frame_turnedPlane_zero rfl,
    frame_turnedPlane_zero rfl] at this
  simp [bump_two] at this
  norm_num at this

/-- Before time zero and at time zero a 2-bordism out of the positive point is the standard
plane. -/
theorem frame_left {M N : FramedBordism FramedPoints.positive FramedPoints.positive}
    (S : FramedTwoBordism M N) (s t : ℝ) (ht : t ≤ 0) :
    ((s, (t, 0)) : SurfaceSpace) ∈ S.toSurface.carrier ∧
      S.toSurface.frame (s, (t, 0)) 0 = (1, (0, 0)) := by
  obtain ⟨δ, hδ, h⟩ := S.exists_left
  have h' := h (s, (t, 0)) (show t < δ by linarith)
  refine ⟨h'.1.2 (mem_positiveSheet.2 rfl), ?_⟩
  rw [h'.2]
  simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]

/-- Late in time a 2-bordism into the positive point is the standard plane at every height. -/
theorem frame_right {M N : FramedBordism FramedPoints.positive FramedPoints.positive}
    (S : FramedTwoBordism M N) :
    ∃ R, ∀ s t : ℝ, R < t → ((s, (t, 0)) : SurfaceSpace) ∈ S.toSurface.carrier ∧
      S.toSurface.frame (s, (t, 0)) 0 = (1, (0, 0)) := by
  obtain ⟨R, h⟩ := S.exists_right
  refine ⟨R, fun s t ht ↦ ?_⟩
  have h' := h (s, (t, 0)) ht
  refine ⟨h'.1.2 (mem_positiveSheet.2 rfl), ?_⟩
  rw [h'.2]
  simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]

/-- A 2-bordism stays in a bounded set of positions over each box. -/
theorem exists_bound {X Y : FramedPoints} {M N : FramedBordism X Y} (S : FramedTwoBordism M N)
    (a b : ℝ) : ∃ R, ∀ q ∈ S.toSurface.carrier, |q.1| ≤ a → |q.2.1| ≤ b → ‖q.2.2‖ ≤ R := by
  obtain ⟨R, hR⟩ := (S.isCompact_inter (Icc (-a) a ×ˢ Icc (-b) b)
    (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (f := fun q : SurfaceSpace ↦ q.2.2) (continuous_snd.comp continuous_snd).continuousOn
  exact ⟨R, fun q hq hs ht ↦ hR q ⟨hq, abs_le.1 hs, abs_le.1 ht⟩⟩

/-- The surface of a 2-bordism is closed. -/
theorem isClosed_carrier {X Y : FramedPoints} {M N : FramedBordism X Y}
    (S : FramedTwoBordism M N) : IsClosed S.toSurface.carrier :=
  isClosed_of_isCompact_inter S.isCompact_inter

/-- An unbounded strip at one time is the surface of no 2-bordism. -/
theorem toSurface_ne_lineSurface {X Y : FramedPoints} {M N : FramedBordism X Y}
    (S : FramedTwoBordism M N) : S.toSurface ≠ lineSurface 5 := fun h ↦ by
  obtain ⟨R, hR⟩ := exists_bound S 0 5
  have hmem : ((0, (5, (|R| + 1) • axis 0)) : SurfaceSpace) ∈ S.toSurface.carrier := by
    rw [h]
    simp [mem_lineSurface, axisCoord_axis]
  have := hR _ hmem (by simp) (by norm_num)
  simp [norm_smul, axis, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)] at this
  linarith [le_abs_self R]

/-! ### Equivalence -/

/-- Turning the framing inside a square can be undone by an isotopy fixed outside the square. -/
theorem loopCell_isEquivalent (a : ℝ) :
    (loopCell a).IsEquivalent (FramedTwoBordism.id (bandBordism 0)) := by
  unfold FramedTwoBordism.IsEquivalent
  rw [loopCell_toSurface, id_toSurface, bandBordism_toSurface]
  refine isEquivalent_of_framingsIsotopic (K := Icc 1 3 ×ˢ Icc 1 3)
    (isCompact_Icc.prod isCompact_Icc) (Set.ext fun q ↦ by simp) ?_
  refine ⟨fun τ ↦ (turnedPlane _ (contDiff_loopAngle (a * (1 - τ)))).frame,
    ⟨?_, fun τ ↦ ?_, fun τ p hp ↦ ?_, fun τ p hp hK ↦ ?_⟩, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · refine ContinuousOn.congr (f := fun x : ℝ × SurfaceSpace ↦ fun i : Fin 2 ↦
      planeMap (rotation2 (loopAngle (a * (1 - x.1)) (heightTime x.2)) i))
          (Continuous.continuousOn ?_)
      fun x hx ↦ funext fun i ↦ frame_flatSurface
        (show x.2 ∈ (turnedPlane _ (contDiff_loopAngle (a * (1 - x.1)))).carrier from
          mem_turnedPlane.2 (mem_turnedPlane.1 hx.2)) i
    refine continuous_pi fun i ↦ planeMap.continuous.comp ((continuous_apply i).comp
      (contDiff_rotation2.continuous.comp ?_))
    unfold loopAngle
    exact (continuous_const.mul (continuous_const.sub continuous_fst)).mul
      ((contDiff_bump.continuous.comp (continuous_fst.comp (continuous_heightTime.comp
        continuous_snd))).mul (contDiff_bump.continuous.comp (continuous_snd.comp
          (continuous_heightTime.comp continuous_snd))))
  · exact (turnedPlane _ _).contDiffOn_frame.mono fun q hq ↦
      mem_turnedPlane.2 (mem_turnedPlane.1 hq)
  · have hc : (turnedPlane _ (contDiff_bandAngle 0)).carrier =
        (turnedPlane _ (contDiff_loopAngle (a * (1 - τ)))).carrier :=
      Set.ext fun q ↦ by simp
    rw [hc] at hp ⊢
    exact (turnedPlane _ _).isTangentFrame p hp
  · have h0 : loopAngle (a * (1 - τ)) (p.1, p.2.1) = 0 := by
      by_cases hs : p.1 ∈ Icc (1 : ℝ) 3
      · have ht : p.2.1 ∉ Icc (1 : ℝ) 3 := fun ht ↦ hK ⟨hs, ht⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        simp [loopAngle, bump_eq_zero (ht.imp le_of_lt le_of_lt)]
      · rw [mem_Icc, not_and_or, not_le, not_le] at hs
        simp [loopAngle, bump_eq_zero (hs.imp le_of_lt le_of_lt)]
    exact frame_turnedPlane_congr (h0.trans (by simp))
  · exact frame_turnedPlane_congr (by simp)
  · exact frame_turnedPlane_congr (by simp [loopAngle])

/-- Equivalent 2-bordisms need not be equal. -/
theorem loopCell_ne_id : loopCell Real.pi ≠ FramedTwoBordism.id (bandBordism 0) := fun h ↦ by
  have := congrFun (congrFun (congrArg (fun S ↦ S.toSurface.frame) h) (2, (2, 0))) 0
  simp only [loopCell_toSurface, id_toSurface, bandBordism_toSurface] at this
  rw [frame_turnedPlane_zero rfl, frame_turnedPlane_zero rfl] at this
  simp [loopAngle, bump_two] at this
  norm_num at this

/-- The height of the pushed band. -/
def pushHeight (q : SurfaceSpace) : Ambient := (bump q.1 * bump q.2.1) • axis 0

/-- The height of the pushed band is smooth. -/
theorem contDiff_pushHeight : ContDiff ℝ ∞ pushHeight :=
  ((contDiff_bump.comp contDiff_fst).mul
    (contDiff_bump.comp (contDiff_fst.comp contDiff_snd))).smul contDiff_const

/-- The diffeomorphism of the ambient space that moves the positions over a square. -/
def pushOff : SurfaceSpace ≃ₜ SurfaceSpace where
  toFun q := (q.1, (q.2.1, q.2.2 + pushHeight q))
  invFun q := (q.1, (q.2.1, q.2.2 - pushHeight q))
  left_inv q := by simp [pushHeight]
  right_inv q := by simp [pushHeight]
  continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).add contDiff_pushHeight.continuous))
  continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).sub contDiff_pushHeight.continuous))

/-- The push is smooth. -/
theorem contDiff_pushOff : ContDiff ℝ ∞ pushOff :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add contDiff_pushHeight))

/-- The inverse of the push is smooth. -/
theorem contDiff_pushOff_symm : ContDiff ℝ ∞ pushOff.symm :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).sub contDiff_pushHeight))

/-- The push fixes the points over the outside of the square. -/
theorem pushOff_eq_self {q : SurfaceSpace}
    (h : q.1 ≤ 1 ∨ 3 ≤ q.1 ∨ q.2.1 ≤ 1 ∨ 3 ≤ q.2.1) :
    pushOff q = q ∧ pushOff.symm q = q := by
  have h0 : pushHeight q = 0 := by
    rcases h with h | h | h | h
    · simp [pushHeight, bump_eq_zero (Or.inl h)]
    · simp [pushHeight, bump_eq_zero (Or.inr h)]
    · simp [pushHeight, bump_eq_zero (Or.inl h)]
    · simp [pushHeight, bump_eq_zero (Or.inr h)]
  constructor
  · show (q.1, (q.2.1, q.2.2 + pushHeight q)) = q
    simp [h0]
  · show (q.1, (q.2.1, q.2.2 - pushHeight q)) = q
    simp [h0]

/-- The cylinder on the straight band pushed off the plane over a square. -/
def pushedSurface : FramedSurface :=
  (bandBordism 0).toSurface.map (Retractable.ofHomeomorph pushOff contDiff_pushOff
    contDiff_pushOff_symm) (subset_univ _)

/-- The pushed band agrees with the band on open sets away from the square. -/
theorem agreeOn_pushedSurface {U : Set SurfaceSpace} (hU : IsOpen U)
    (h : ∀ q ∈ U, q.1 ≤ 1 ∨ 3 ≤ q.1 ∨ q.2.1 ≤ 1 ∨ 3 ≤ q.2.1) :
    AgreeOn U pushedSurface (bandBordism 0).toSurface :=
  agreeOn_map_self _ _ hU (fun q hq ↦ (pushOff_eq_self (h q hq)).1)
    fun q hq ↦ (pushOff_eq_self (h q hq)).2

/-- The pushed band as a 2-bordism. -/
def pushedCell : FramedTwoBordism (bandBordism 0) (bandBordism 0) where
  toSurface := pushedSurface
  isCompact_inter K hK := by
    convert ((isCompact_turnedPlane_inter (hθ := contDiff_bandAngle 0) hK).image
      pushOff.continuous) using 1
    show (pushOff '' _) ∩ _ = _
    rw [← image_inter_preimage]
    rfl
  exists_bottom := ⟨1, agreeOn_pushedSurface (isOpen_belowHeight 1)
    fun q (hq : q.1 < 1) ↦ Or.inl hq.le⟩
  exists_top := ⟨3, agreeOn_pushedSurface (isOpen_aboveHeight 3)
    fun q (hq : 3 < q.1) ↦ Or.inr (Or.inl hq.le)⟩
  exists_left := ⟨1, one_pos, (agreeOn_pushedSurface (isOpen_beforeTime 1)
    fun q (hq : q.2.1 < 1) ↦ Or.inr (Or.inr (Or.inl hq.le))).trans
      (bandBordism_toSurface 0 ▸ agreeOn_positiveSheet fun q _ ↦ by simp)⟩
  exists_right := ⟨3, (agreeOn_pushedSurface (isOpen_afterTime 3)
    fun q (hq : 3 < q.2.1) ↦ Or.inr (Or.inr (Or.inr hq.le))).trans
      (bandBordism_toSurface 0 ▸ agreeOn_positiveSheet fun q _ ↦ by simp)⟩

/-- Surfaces with different points are equivalent when a diffeomorphism fixed outside a square
carries one framing to the other. -/
theorem pushedCell_isEquivalent :
    (FramedTwoBordism.id (bandBordism 0)).IsEquivalent pushedCell := by
  refine ⟨Icc 1 3 ×ˢ Icc 1 3, isCompact_Icc.prod isCompact_Icc, pushOff, pushOff.symm,
    isFramedDiffeo_of_homeomorph pushOff contDiff_pushOff contDiff_pushOff_symm
      (fun q hq ↦ (pushOff_eq_self ?_).1) (fun q ↦ ?_)
      ((framingsIsotopic_frame _ _).congr (fun q hq ↦ ?_) fun _ _ ↦ rfl)⟩
  · rw [mem_prod, not_and_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le,
      not_le, not_le] at hq
    rcases hq with (h | h) | (h | h)
    exacts [Or.inl h.le, Or.inr (Or.inl h.le), Or.inr (Or.inr (Or.inl h.le)),
      Or.inr (Or.inr (Or.inr h.le))]
  · exact pushOff.injective.mem_set_image
  · exact frame_map_of_mem (Retractable.ofHomeomorph pushOff contDiff_pushOff
      contDiff_pushOff_symm) (subset_univ _) hq

/-- The pushed band contains a point off the plane. -/
theorem pushedCell_carrier_ne :
    pushedCell.toSurface.carrier ≠ (bandBordism 0).toSurface.carrier := fun h ↦ by
  have hmem : pushOff (2, (2, 0)) ∈ pushedCell.toSurface.carrier :=
    mem_image_of_mem _ (by rw [bandBordism_toSurface]; exact mem_turnedPlane.2 rfl)
  rw [h, bandBordism_toSurface] at hmem
  have := congrArg (axisCoord 0) (mem_turnedPlane.1 hmem)
  simp [pushOff, pushHeight, bump_two, axisCoord_axis] at this

/-- Isomorphism-isotopy is an equivalence relation. -/
theorem isEquivalent_equivalence {X Y : FramedPoints} (M N : FramedBordism X Y) :
    Equivalence (FramedTwoBordism.IsEquivalent : FramedTwoBordism M N → _ → Prop) :=
  ⟨fun _ ↦ FramedSurface.IsEquivalent.refl _, fun h ↦ FramedSurface.IsEquivalent.symm h,
    fun h h' ↦ FramedSurface.IsEquivalent.trans h h'⟩

/-- Isomorphic-isotopic 2-bordisms coincide outside a compact part of the plane. -/
theorem agreeOn_of_isEquivalent {X Y : FramedPoints} {M N : FramedBordism X Y}
    {S T : FramedTwoBordism M N} (h : S.IsEquivalent T) :
    ∃ K, IsCompact K ∧ AgreeOn (heightTime ⁻¹' Kᶜ) S.toSurface T.toSurface :=
  let ⟨K, hK, _, _, hfg⟩ := h
  ⟨K, hK, hfg.agreeOn hK.isClosed⟩

/-- An isomorphism of 2-bordisms preserves which boundary points are connected: points far out that
a path in one surface joins are joined by a path in every isomorphic-isotopic one. -/
theorem joinedIn_of_isEquivalent {X Y : FramedPoints} {M N : FramedBordism X Y}
    {S T : FramedTwoBordism M N} (h : S.IsEquivalent T) :
    ∃ K, IsCompact K ∧ ∀ p q, heightTime p ∉ K → heightTime q ∉ K →
      JoinedIn S.toSurface.carrier p q → JoinedIn T.toSurface.carrier p q := by
  obtain ⟨K, hK, f, g, ⟨hf, -, -⟩, ⟨hs, -⟩, ⟨hfix, -⟩, -⟩ := h
  refine ⟨K, hK, fun p q hp hq hj ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hj
  rw [← hfix p (γ.source ▸ hγ 0) hp, ← hfix q (γ.target ▸ hγ 1) hq]
  refine ⟨γ.map' (hs.continuousOn.mono ?_), fun t ↦ hf (hγ t)⟩
  rintro _ ⟨t, rfl⟩
  exact hγ t

/-- Isomorphism-isotopy is relative to the boundary: the diffeomorphism and the isotopy can be
chosen to move nothing at times up to some positive one, though the compact part in the definition
may reach the collar of the source. -/
theorem exists_isFramedDiffeo_afterTime {X Y : FramedPoints} {M N : FramedBordism X Y}
    {S T : FramedTwoBordism M N} (h : S.IsEquivalent T) :
    ∃ η > 0, ∃ K, IsCompact K ∧ (∀ x ∈ K, η < x.2) ∧
      ∃ f g, S.toSurface.IsFramedDiffeo K T.toSurface f g :=
  h.exists_isFramedDiffeo_afterTime

/-- Isomorphic-isotopic 2-bordisms have homeomorphic surfaces, by a homeomorphism which fixes
the points at small times and the points outside a compact part of the plane. -/
theorem exists_homeomorph_of_isEquivalent {X Y : FramedPoints} {M N : FramedBordism X Y}
    {S T : FramedTwoBordism M N} (h : S.IsEquivalent T) :
    ∃ e : S.toSurface.carrier ≃ₜ T.toSurface.carrier, ∃ η > 0, ∃ K, IsCompact K ∧
      ∀ p, p.1.2.1 ≤ η ∨ heightTime p.1 ∉ K → (e p).1 = p.1 := by
  obtain ⟨η, hη, K, hK, hKη, f, g, ⟨hf, hg, hinv⟩, ⟨hfs, hgs⟩, ⟨hfix, -⟩, -⟩ :=
    h.exists_isFramedDiffeo_afterTime
  refine ⟨⟨⟨hf.restrict f _ _, hg.restrict g _ _, fun p ↦ Subtype.ext (hinv.1 p.2),
      fun p ↦ Subtype.ext (hinv.2 p.2)⟩, hfs.continuousOn.mapsToRestrict hf,
      hgs.continuousOn.mapsToRestrict hg⟩, η, hη, K, hK, fun p hp ↦ hfix p.1 p.2 ?_⟩
  exact hp.elim (fun ht hpK ↦ (hKη _ hpK).not_ge ht) id

/-- On the cylinder over a framed circle, a framing whose angle is zero far below and a nonzero
number of whole turns far above is not isotopic, after any diffeomorphism fixed outside a compact
part of the plane, to the constant one. -/
theorem not_isEquivalent_turned {φ : ℝ → ℝ} {n : ℤ} (hn : n ≠ 0) (hφ : ContDiff ℝ ∞ φ)
    (hlow : ∀ s < 0, φ s = 0) (hhigh : ∀ s, 1 < s → φ s = n * (2 * Real.pi))
    {S T : FramedTwoBordism TwistedCylinder.circle TwistedCylinder.circle}
    (hS : S.toSurface = TwistedCylinder.turned φ hφ)
    (hT : T.toSurface = TwistedCylinder.straight) : ¬ S.IsEquivalent T := fun h ↦ by
  unfold FramedTwoBordism.IsEquivalent at h
  rw [hS, hT] at h
  exact hn (TwistedCylinder.eq_zero_of_twist hφ hlow hhigh h)

/-- On the cylinder over a framed circle a framing that makes whole turns along the height is not
equivalent to the constant one, although the points are the same. -/
theorem not_isEquivalent_fullTwist {n : ℤ} (hn : n ≠ 0) :
    (TwistedCylinder.fullTwist n).toSurface.carrier =
        (FramedTwoBordism.id TwistedCylinder.circle).toSurface.carrier ∧
      ¬ (TwistedCylinder.fullTwist n).IsEquivalent (FramedTwoBordism.id TwistedCylinder.circle) :=
  ⟨rfl, TwistedCylinder.not_isEquivalent_fullTwist hn⟩

/-- Only the number of turns between the ends matters. -/
theorem isEquivalent_of_turns {φ : ℝ → ℝ} {n : ℤ} {a b : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hlow : ∀ s < a, φ s = 0) (hhigh : ∀ s, b < s → φ s = n * (2 * Real.pi)) :
    (TwistedCylinder.twist φ hφ hlow hhigh).IsEquivalent (TwistedCylinder.fullTwist n) :=
  TwistedCylinder.isEquivalent_twist _ _ _ _ _ _

/-- The diffeomorphism of an isomorphism-isotopy may move points in height and time: equivalent
2-bordisms need not lie over the same part of the plane. -/
theorem exists_isEquivalent_image_ne :
    ∃ (X Y : FramedPoints) (M : FramedBordism X Y) (S T : FramedTwoBordism M M),
      S.IsEquivalent T ∧
        heightTime '' T.toSurface.carrier ≠ heightTime '' S.toSurface.carrier :=
  ⟨_, _, _, _, ShiftedElbow.shiftedCell, ShiftedElbow.isEquivalent_image_ne⟩

/-- Between bordisms of length zero there are 2-bordisms other than the cylinder: a 2-bordism may
change after both lengths. -/
theorem exists_cell_length_zero :
    ∃ S : FramedTwoBordism (FramedBordism.id FramedPoints.positive)
        (FramedBordism.id FramedPoints.positive),
      S.toSurface ≠ (FramedBordism.id FramedPoints.positive).toSurface := by
  have hsheet : (FramedBordism.id FramedPoints.positive).toSurface =
      FramedPoints.positive.sheet := rfl
  refine ⟨⟨(loopCell Real.pi).toSurface, (loopCell Real.pi).isCompact_inter, ?_, ?_,
    (loopCell Real.pi).exists_left, (loopCell Real.pi).exists_right⟩, fun h ↦ ?_⟩
  · exact ⟨1, hsheet ▸ agreeOn_positiveSheet (hθ := contDiff_loopAngle _) fun q (hq : q.1 < 1) ↦ by
      simp [loopAngle, bump_eq_zero (Or.inl hq.le)]⟩
  · exact ⟨3, hsheet ▸ agreeOn_positiveSheet (hθ := contDiff_loopAngle _) fun q (hq : 3 < q.1) ↦ by
      simp [loopAngle, bump_eq_zero (Or.inr hq.le)]⟩
  · simp only [hsheet] at h
    have := congrFun (congrFun (congrArg FramedSurface.frame h) (2, (2, 0))) 0
    rw [loopCell_toSurface, frame_turnedPlane_zero rfl] at this
    simp [loopAngle, bump_two, FramedPoints.sheet, FramedPoints.positive,
      FramedPoints.singleton] at this
    norm_num at this

/-- The pushed forward framing of a 2-bordism does not depend on the choice of differential within
its surface: any differential of the map within the surface computes it. -/
theorem pushFrame_apply {X Y : FramedPoints} {M N : FramedBordism X Y}
    (S : FramedTwoBordism M N) {f g : SurfaceSpace → SurfaceSpace} {p : SurfaceSpace}
    {f' : SurfaceSpace →L[ℝ] SurfaceSpace} (hp : g p ∈ S.toSurface.carrier)
    (hf : HasFDerivWithinAt f f' S.toSurface.carrier (g p)) (i : Fin 2) :
    S.toSurface.pushFrame f g p i = f' (S.toSurface.frame (g p) i) :=
  fderivWithin_apply_of_mem_span hf ((S.toSurface.isTangentFrame _ hp).2.2 i)

/-- A 2-bordism may have closed components: the framed torus runs between empty bordisms and is
not equivalent to the cylinder. -/
theorem exists_closed_component :
    ∃ S : FramedTwoBordism (FramedBordism.id FramedPoints.empty)
        (FramedBordism.id FramedPoints.empty),
      IsCompact S.toSurface.carrier ∧ S.toSurface.carrier.Nonempty ∧
        ¬ S.IsEquivalent (FramedTwoBordism.id _) := by
  have hp := FramedTorus.mem_torusSet (x := 1) (y := 0) (z := 1) (w := 0) (by norm_num)
    (by norm_num)
  refine ⟨FramedTorus.cell, FramedTorus.isCompact_torusSet, ⟨_, hp⟩, fun h ↦ ?_⟩
  obtain ⟨K, -, f, g, ⟨hf, -, -⟩, -⟩ := h
  exact Finset.notMem_empty _ (hf hp)

/-- A 2-bordism may change the topology: the birth of a circle, a disk from the empty bordism to
the circle framed with one turn, connected, with a single lowest point. -/
theorem exists_birth :
    ∃ S : FramedTwoBordism (FramedBordism.id FramedPoints.empty) FramedCap.rim,
      IsConnected S.toSurface.carrier ∧ (∀ q ∈ S.toSurface.carrier, 0 ≤ q.1) ∧
        ∃! q, q ∈ S.toSurface.carrier ∧ q.1 = 0 := by
  refine ⟨FramedCap.cell, isConnected_range FramedCap.contDiff_param.continuous,
    fun q hq ↦ FramedCap.height_nonneg hq, FramedCap.param 0, ⟨mem_range_self _, ?_⟩, ?_⟩
  · simp [FramedCap.param, FramedCap.sq2]
  · rintro _ ⟨⟨x, rfl⟩, h⟩
    have h' : x 0 ^ 2 + x 1 ^ 2 = 0 := h
    refine congrArg _ (funext fun i ↦ ?_)
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

end

end CobordismLow.TwoBordismSanity
