import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.ElbowEnds
import Canon.Lemmas.CobordismLow.TwistedCylinder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests for composition of framed bordisms

The endomorphisms `stretched a` of the positive point are lines of length one whose framing is
stretched by a bump of height `a` in the middle, so composites show where each factor lies and
which framing it has. The composite of two framed circles shows where their points lie. The elbow
run backwards followed by the elbow closes up to a circle, and the elbow followed by itself run
backwards passes through the empty manifold.
-/

noncomputable section

namespace CobordismLow.CompositionSanity

open Set Filter Topology FramedSurface FramedBordism
open scoped ContDiff

/-- A bump about time one half, which is zero outside `[1/4, 3/4]`. -/
def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The bump vanishes away from the middle half of the unit interval. -/
theorem bump_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : bump t = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  rcases h with h | h
  · exact le_trans (by simp [bump]; linarith) (neg_le_abs _)
  · exact le_trans (by simp [bump]; linarith) (le_abs_self _)

/-- The bump is one at the midpoint. -/
theorem bump_half : bump (1 / 2) = 1 :=
  bump.one_of_mem_closedBall (by simp [bump])

/-- The sheet of the positive point, framed by the constant framing times `1 + a * bump t`. -/
def stretchedSurface (a : ℝ) (ha : 0 ≤ a) : FramedSurface where
  carrier := FramedPoints.positive.sheet.carrier
  frame q i := (1 + a * bump q.2.1) • FramedPoints.positive.sheet.frame q i
  isSubmanifold := FramedPoints.positive.sheet.isSubmanifold
  contDiffOn_frame := contDiffOn_pi.2 fun i ↦
    ((contDiff_const.add (contDiff_const.mul
      (bump.contDiff.comp (contDiff_fst.comp contDiff_snd)))).contDiffOn).smul
        (contDiffOn_pi.1 FramedPoints.positive.sheet.contDiffOn_frame i)
  isTangentFrame p hp := by
    obtain ⟨h1, h2, h3⟩ := FramedPoints.positive.sheet.isTangentFrame p hp
    have hc : (1 + a * bump p.2.1) ≠ 0 := by nlinarith [bump.nonneg (x := p.2.1)]
    exact ⟨h1, h2.units_smul (fun _ ↦ Units.mk0 _ hc), fun i ↦ Submodule.smul_mem _ _ (h3 i)⟩
  frame_eq_zero q hq := by
    funext i
    simp [FramedPoints.positive.sheet.frame_eq_zero q hq]

/-- An endomorphism of the positive point of length one, constant at both ends. -/
def stretched (a : ℝ) (ha : 0 ≤ a) :
    FramedBordism FramedPoints.positive FramedPoints.positive where
  length := 1
  toSurface := stretchedSurface a ha
  length_nonneg := zero_le_one
  isHeightInvariant b := by
    refine FramedSurface.ext ?_ ?_ <;>
      simp [FramedSurface.translate, stretchedSurface, FramedPoints.sheet]
  isCompact_slab := by
    refine (isCompact_singleton.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (FramedPoints.positive.carrier.finite_toSet.isCompact))).of_isClosed_subset ?_
      fun q hq ↦ ⟨hq.2.1, hq.2.2, hq.1⟩
    exact (FramedPoints.positive.carrier.finite_toSet.isClosed.preimage
      (continuous_snd.comp continuous_snd)).inter
        ((isClosed_singleton.prod isClosed_Icc).preimage continuous_heightTime)
  exists_collar := by
    refine ⟨1 / 4, by norm_num, fun q hq ↦ ⟨Iff.rfl, funext fun i ↦ ?_⟩,
      fun q hq ↦ ⟨Iff.rfl, funext fun i ↦ ?_⟩⟩
    · have hq' : q.2.1 < 1 / 4 := hq
      simp [stretchedSurface, bump_eq_zero (.inl hq'.le)]
    · have hq' : (1 : ℝ) - 1 / 4 < q.2.1 := hq
      simp [stretchedSurface, bump_eq_zero (.inr (by linarith : (3 / 4 : ℝ) ≤ q.2.1))]

/-- At the middle of its time interval the stretched segment has the first frame vector
lengthened by `a`. -/
theorem stretched_middle (a : ℝ) (ha : 0 ≤ a) :
    (stretched a ha).toSurface.frame (0, (1 / 2, 0)) 0 = (1 + a, (0, 0)) := by
  show (1 + a * bump (1 / 2)) • FramedPoints.positive.sheet.frame _ 0 = _
  rw [bump_half]
  simp [FramedPoints.positive, FramedPoints.singleton, FramedPoints.sheet]

/-- Lengths add under composition. -/
theorem length_stretched_comp :
    ((stretched 1 zero_le_one).comp (stretched 2 zero_le_two)).length = 2 := by
  show (1 : ℝ) + 1 = 2
  norm_num

/-- The first half of a composite carries the framing of the first factor. -/
theorem comp_first_half (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((stretched a ha).comp (stretched b hb)).toSurface.frame (0, (1 / 2, 0)) 0 =
      (1 + a, (0, 0)) := by
  rw [(agreeOn_comp_of_le (stretched a ha) (stretched b hb) _
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)).2]
  exact stretched_middle a ha

/-- The second half of a composite carries the framing of the second factor, moved in time by the
length of the first. -/
theorem comp_second_half (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((stretched a ha).comp (stretched b hb)).toSurface.frame (0, (3 / 2, 0)) 0 =
      (1 + b, (0, 0)) := by
  rw [(agreeOn_comp_of_gt (stretched a ha) (stretched b hb) _
    (show (1 : ℝ) < 3 / 2 by norm_num)).2]
  have h : ((0 : ℝ), ((3 / 2 : ℝ), (0 : Ambient))) - (0, (1, 0)) = (0, (1 / 2, 0)) := by
    norm_num
  show (stretched b hb).toSurface.frame
    (((0 : ℝ), ((3 / 2 : ℝ), (0 : Ambient))) - (0, (1, 0))) 0 = _
  rw [h]
  exact stretched_middle b hb

/-- A composite contains the points of both factors, and no others in between. -/
theorem mem_comp_iff_origin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) (u : Ambient) :
    ((0 : ℝ), (t, u)) ∈ ((stretched a ha).comp (stretched b hb)).toSurface.carrier ↔ u = 0 := by
  rcases le_or_gt t 1 with ht | ht
  · rw [(agreeOn_comp_of_le (stretched a ha) (stretched b hb) ((0 : ℝ), (t, u)) ht).1]
    simp [stretched, stretchedSurface, FramedPoints.positive, FramedPoints.singleton,
      FramedPoints.sheet]
  · rw [(agreeOn_comp_of_gt (stretched a ha) (stretched b hb) ((0 : ℝ), (t, u)) ht).1]
    simp [stretched, stretchedSurface, FramedPoints.positive, FramedPoints.singleton,
      FramedPoints.sheet, FramedSurface.translate]

/-- Composition is not commutative. -/
theorem comp_ne_comp_swap :
    (stretched 1 zero_le_one).comp (stretched 2 zero_le_two) ≠
      (stretched 2 zero_le_two).comp (stretched 1 zero_le_one) := by
  intro h
  have h1 := comp_first_half 1 2 zero_le_one zero_le_two
  rw [h, comp_first_half] at h1
  norm_num [Prod.ext_iff] at h1

/-- A line with stretched framing is not the identity. -/
theorem stretched_ne_id : stretched 1 zero_le_one ≠ FramedBordism.id _ := fun h ↦ by
  simpa [stretched] using congrArg FramedBordism.length h

/-- The composite of two framed circles has the first circle in place, the second moved by the
length of the first, and nothing where they are glued. -/
theorem comp_circles :
    ((TwistedCylinder.circle.comp TwistedCylinder.circle).length = 8) ∧
      ((0, (3, 0)) : SurfaceSpace) ∈
        (TwistedCylinder.circle.comp TwistedCylinder.circle).toSurface.carrier ∧
      ((0, (7, 0)) : SurfaceSpace) ∈
        (TwistedCylinder.circle.comp TwistedCylinder.circle).toSurface.carrier ∧
      ∀ u : Ambient, ((0, (4, u)) : SurfaceSpace) ∉
        (TwistedCylinder.circle.comp TwistedCylinder.circle).toSurface.carrier := by
  have h3 : ((0, (3, 0)) : SurfaceSpace) ∈ TwistedCylinder.circle.toSurface.carrier :=
    TwistedCylinder.line_mem 0
  refine ⟨?_, ?_, ?_, fun u h ↦ ?_⟩
  · show (4 : ℝ) + 4 = 8
    norm_num
  · exact (agreeOn_comp_of_le TwistedCylinder.circle TwistedCylinder.circle _
      (show (3 : ℝ) ≤ 4 by norm_num)).1.2 h3
  · refine (agreeOn_comp_of_gt TwistedCylinder.circle TwistedCylinder.circle _
      (show (4 : ℝ) < 7 by norm_num)).1.2 (mem_translate.2 ?_)
    norm_num [TwistedCylinder.circle] at h3 ⊢
    exact h3
  · have h' := (agreeOn_comp_of_le TwistedCylinder.circle TwistedCylinder.circle _
      (show (4 : ℝ) ≤ 4 from le_rfl)).1.1 h
    have := (TwistedCylinder.time_mem_Icc h').2
    norm_num at this

/-- The surface of the elbow with the framing mirrored in the time: the second vector is
reversed. -/
def mirroredElbowSurface : FramedSurface :=
  Models.curveSurface Models.arc (fun _ ↦ ![(1, 0), (0, -1)]) contDiff_const fun _ ↦
    LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h

/-- The frame of the mirrored elbow is that of the elbow with the components other than the height
reversed. -/
theorem frame_mirroredElbowSurface (q : SurfaceSpace) (i : Fin 2) :
    mirroredElbowSurface.frame q i =
      ((Models.elbowSurface.frame q i).1, -(Models.elbowSurface.frame q i).2) := by
  by_cases hq : q ∈ Models.arc.product
  · rw [mirroredElbowSurface, Models.elbowSurface, Models.curveSurface_frame hq,
      Models.curveSurface_frame hq]
    fin_cases i <;> simp [Models.RetractedCurve.velocityMap_apply]
  · rw [mirroredElbowSurface.frame_eq_zero q hq, Models.elbowSurface.frame_eq_zero q hq]
    simp [Prod.ext_iff]

/-- The elbow with the mirrored framing: it joins a negative point at the origin and a positive
one beside it to the empty manifold. -/
def mirroredElbow : FramedBordism (Models.reflectPoints Models.elbowSource) FramedPoints.empty where
  length := 3
  toSurface := mirroredElbowSurface
  length_nonneg := by norm_num
  isHeightInvariant := Models.isHeightInvariant_curveSurface Models.arc _ contDiff_const fun _ ↦
    LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h
  isCompact_slab := Models.elbow.isCompact_slab
  exists_collar := by
    refine ⟨1 / 2, by norm_num, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Models.elbowSurface_agreeOn_sheet q hq
      refine ⟨h1, funext fun i ↦ ?_⟩
      rw [frame_mirroredElbowSurface, congrFun h2 i]
      simp [FramedPoints.sheet, Models.reflectPoints]
    · have hn : q ∉ Models.elbowSurface.carrier := fun h ↦ by
        have := Models.le_of_mem_elbowSurface h
        simp only [FramedSurface.afterTime, mem_ofPred_eq] at hq
        linarith
      have hn' : q ∉ FramedPoints.empty.sheet.carrier := by
        simp [FramedPoints.sheet, FramedPoints.empty]
      exact ⟨iff_of_false hn hn', (mirroredElbowSurface.frame_eq_zero q hn).trans
        (FramedPoints.empty.sheet.frame_eq_zero q hn').symm⟩

/-- The elbow run backwards followed by the mirrored elbow. -/
def elbowCircle : FramedBordism (Models.reflectPoints FramedPoints.empty) FramedPoints.empty :=
  (Models.reflect Models.elbow).comp mirroredElbow

/-- The two elbows close up to a circle from the empty manifold to itself: it has length six, has
no points near either end, and crosses the time of gluing in exactly the two ends of the elbows,
going back in time at the origin and forward beside it. -/
theorem elbow_comp_elbow :
    Models.reflectPoints FramedPoints.empty = FramedPoints.empty ∧
      elbowCircle.length = 6 ∧
      (∀ t : ℝ, ∀ u : Ambient, t ≤ 1 / 4 ∨ 23 / 4 ≤ t →
        ((0 : ℝ), (t, u)) ∉ elbowCircle.toSurface.carrier) ∧
      (∀ u : Ambient, ((0 : ℝ), ((3 : ℝ), u)) ∈ elbowCircle.toSurface.carrier ↔
        u = 0 ∨ u = axis 0) ∧
      elbowCircle.toSurface.frame (0, (3, 0)) 1 = (0, (-1, 0)) ∧
      elbowCircle.toSurface.frame (0, (3, axis 0)) 1 = (0, (1, 0)) := by
  have hL : (Models.reflect Models.elbow).length = 3 := rfl
  obtain ⟨δ, hδ, -, hY⟩ := (Models.reflect Models.elbow).exists_collar
  have hseam : ∀ u : Ambient,
      (((0 : ℝ), ((3 : ℝ), u)) ∈ elbowCircle.toSurface.carrier ↔
        u ∈ (Models.reflectPoints Models.elbowSource).carrier) ∧
      elbowCircle.toSurface.frame (0, (3, u)) =
        (Models.reflectPoints Models.elbowSource).sheet.frame (0, (3, u)) := fun u ↦ by
    have h1 := agreeOn_comp_of_le (Models.reflect Models.elbow) mirroredElbow
      ((0 : ℝ), ((3 : ℝ), u)) (le_of_eq hL.symm)
    have h2 := hY ((0 : ℝ), ((3 : ℝ), u))
      (show (Models.reflect Models.elbow).length - δ < 3 by linarith)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hax : axis 0 ≠ 0 := fun h ↦ by simpa using congrArg (axisCoord 0) h
  refine ⟨Models.reflectPoints_empty, ?_, fun t u ht h ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · show (3 : ℝ) + 3 = 6
    norm_num
  · rcases ht with ht | ht
    · have h1 := ((agreeOn_comp_of_le (Models.reflect Models.elbow) mirroredElbow)
        ((0 : ℝ), (t, u)) (show t ≤ 3 by linarith)).1.1 h
      rw [Models.reflect, mem_map_iff] at h1
      have := Models.le_of_mem_elbowSurface h1.2
      simp [Models.timeFlip, Models.elbow] at this
      linarith
    · have h1 := ((agreeOn_comp_of_gt (Models.reflect Models.elbow) mirroredElbow)
        ((0 : ℝ), (t, u)) (show (3 : ℝ) < t by linarith)).1.1 h
      have := Models.le_of_mem_elbowSurface (mem_translate.1 h1 : _ ∈ Models.elbowSurface.carrier)
      simp [hL] at this
      linarith
  · rw [(hseam u).1]
    simp [Models.reflectPoints, Models.elbowSource]
  · rw [(hseam 0).2]
    simp [FramedPoints.sheet, Models.reflectPoints, Models.elbowSource]
  · rw [(hseam (axis 0)).2]
    simp [FramedPoints.sheet, Models.reflectPoints, Models.elbowSource, hax]

/-- The elbow followed by itself run backwards goes through the empty manifold: the composite runs
from a positive and a negative point to a negative and a positive one and has no points at the
time of gluing. -/
theorem elbow_through_empty :
    FramedPoints.positive.disjUnion FramedPoints.negative = Models.elbowSource ∧
      FramedPoints.negative.disjUnion FramedPoints.positive =
        Models.reflectPoints Models.elbowSource ∧
      ∃ N : FramedBordism FramedPoints.empty (Models.reflectPoints Models.elbowSource),
        (Models.elbow.comp N).length = 6 ∧
          ∀ u : Ambient, ((0 : ℝ), ((3 : ℝ), u)) ∉ (Models.elbow.comp N).toSurface.carrier := by
  refine ⟨positive_disjUnion_negative_eq, negative_disjUnion_positive_eq, ?_⟩
  have key : ∀ N : FramedBordism FramedPoints.empty (Models.reflectPoints Models.elbowSource),
      ∀ u : Ambient, ((0 : ℝ), ((3 : ℝ), u)) ∉ (Models.elbow.comp N).toSurface.carrier :=
    fun N u h ↦ by
      have h' := ((agreeOn_comp_of_le Models.elbow N) _ (show (3 : ℝ) ≤ 3 from le_rfl)).1.1 h
      have := Models.le_of_mem_elbowSurface h'
      norm_num at this
  have len : ∀ {X : FramedPoints} (e : X = FramedPoints.empty)
      (N : FramedBordism X (Models.reflectPoints Models.elbowSource)),
      (e ▸ N : FramedBordism FramedPoints.empty _).length = N.length := by
    rintro X rfl N
    rfl
  refine ⟨Models.reflectPoints_empty ▸ Models.reflect Models.elbow, ?_, key _⟩
  rw [length_comp, len]
  show (3 : ℝ) + 3 = 6
  norm_num

/-- Identities have length zero and the sheet as surface, and are units on both sides. -/
theorem id_unit {X Y : FramedPoints} (M : FramedBordism X Y) :
    (FramedBordism.id X).comp M = M ∧ M.comp (FramedBordism.id Y) = M :=
  ⟨id_comp M, comp_id M⟩

/-- Composing three bordisms does not depend on the bracketing. -/
theorem comp_bracketing {W X Y Z : FramedPoints} (M : FramedBordism W X) (N : FramedBordism X Y)
    (P : FramedBordism Y Z) : (M.comp N).comp P = M.comp (N.comp P) :=
  comp_assoc M N P

end CobordismLow.CompositionSanity

end
