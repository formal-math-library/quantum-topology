/-
Tests and examples for the meridians and longitudes of bottom-top tangles.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Linking
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology

/-!
# Tests for meridians and longitudes

Where the loops start and pass, the sense of the meridian at both kinds of components, and their
values for the unknotted bottom components: the longitude of framing `n` is `n` meridians and the
meridian has infinite order.  In a homology cube the meridians are a basis of the first homology of
the exterior.
-/

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangleLoopsSanity

open Set Topology
open scoped unitInterval

variable {g f : ℕ}

/-- **Property.**  Both loops are based at the middle of the front edge of the face on which the
component ends. -/
theorem loops_based (T : BottomTopTangle g f) (a : ArcIndex g f) :
    (T.longitude a 0 : T.carrier) = T.param (facePoint a.isTop 0 (-1)) ∧
      (T.meridian a 0 : T.carrier) = T.param (facePoint a.isTop 0 (-1)) :=
  ⟨congrArg Subtype.val (T.longitude a).source, congrArg Subtype.val (T.meridian a).source⟩

/-- **Property.**  The longitude runs from the front of the initial point along the parallel of
disc coordinate `1` to the front of the final point. -/
theorem longitude_along_parallel (T : BottomTopTangle g f) (a : ArcIndex g f) :
    (∀ s : I, (s : ℝ) = 1 / 4 → (T.longitude a s : T.carrier) = T.param (endPoint a false 1)) ∧
    (∀ s : I, (s : ℝ) = 3 / 8 →
      (T.longitude a s : T.carrier) =
        T.tube a (TubeDomain.of ⟨1 / 2, by norm_num, by norm_num⟩ 1)) ∧
    ∀ s : I, (s : ℝ) = 1 / 2 → (T.longitude a s : T.carrier) = T.param (endPoint a true 1) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · simp [BottomTopTangle.longitude, Path.trans_apply, hs, BottomTopTangle.endPoint_one]
    norm_num
    simp [BottomTopTangle.endFront]
  · simp [BottomTopTangle.longitude, Path.trans_apply, hs]
    norm_num
    simp [BottomTopTangle.parallel]
  · simp [BottomTopTangle.longitude, Path.trans_apply, hs, BottomTopTangle.endPoint_one]
    norm_num
    simp [BottomTopTangle.endFront]

theorem meridian_apply_five_sixteenths (T : BottomTopTangle g f) (a : ArcIndex g f) (s : I)
    (hs : (s : ℝ) = 5 / 16) :
    (T.meridian a s : T.carrier) = T.param (endPoint a true Complex.I) := by
  simp [BottomTopTangle.meridian, Path.trans_apply, hs]
  norm_num
  change T.tube a (1, ⟨((Circle.exp (2 * Real.pi * ((1 / 4 : ℝ)))) : ℂ), _⟩) = _
  rw [T.tube_one]
  congr 2
  simp only [Circle.coe_exp]
  rw [show ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I = ↑Real.pi / 2 * Complex.I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- **Property.**  The sense of the meridian: after a quarter turn around the final point it is
to the right of it for a top component, which ends at its right point running upwards, and to the
left for a bottom one, which ends at its left point running downwards. -/
theorem meridian_sense (T : BottomTopTangle g f) (s : I) (hs : (s : ℝ) = 5 / 16) :
    (∀ j : Fin g, (T.meridian (.inl j) s : T.carrier) =
      T.param (facePoint true (pairPoint g j true + 1 / (6 * ((g : ℝ) + 1))) 0)) ∧
    ∀ j : Fin f, (T.meridian (.inr j) s : T.carrier) =
      T.param (facePoint false (pairPoint f j false - 1 / (6 * ((f : ℝ) + 1))) 0) := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · rw [meridian_apply_five_sixteenths T _ s hs]
    simp [endPoint, ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.isTop, ArcIndex.footWidth,
      sub_eq_add_neg]

/-- **Value.**  The meridian of the unknotted bottom component passes at the point `(-1/3, 0, -1)`
of the cube, left of the final end, a quarter turn after the front of that end. -/
theorem twistedBottomTangle_meridian_sense (n : ℤ) (s : I) (hs : (s : ℝ) = 5 / 16) :
    (((twistedBottomTangle n).meridian theArc s).1 : ↥standardCube).1 =
      !₂[-(1 / 3), 0, -1] := by
  have h : (((twistedBottomTangle n).meridian theArc s).1 : ↥standardCube) =
      cubeParam (facePoint false (pairPoint 1 0 false - 1 / (6 * (((1 : ℕ) : ℝ) + 1))) 0) :=
    (meridian_sense (twistedBottomTangle n) s hs).2 0
  rw [h]
  change (facePoint _ _ _ : Space) = _
  rw [coe_facePoint _ (by norm_num [pairPoint]) (by norm_num)]
  norm_num [pairPoint, faceHeight]

/-- **Value.**  The meridian of the unknotted top component passes at the point `(1/3, 0, 1)`,
right of the final end, and its longitude at the front of that end, at `(1/4, -1/12, 1)`. -/
theorem unknottedTopTangle_values (s s' : I) (hs : (s : ℝ) = 5 / 16) (hs' : (s' : ℝ) = 1 / 2) :
    ((unknottedTopTangle.meridian (.inl 0) s).1 : ↥standardCube).1 = !₂[1 / 3, 0, 1] ∧
      ((unknottedTopTangle.longitude (.inl 0) s').1 : ↥standardCube).1 =
        !₂[1 / 4, -(1 / 12), 1] := by
  constructor
  · have h : ((unknottedTopTangle.meridian (.inl 0) s).1 : ↥standardCube) =
        cubeParam (facePoint true (pairPoint 1 0 true + 1 / (6 * (((1 : ℕ) : ℝ) + 1))) 0) :=
      (meridian_sense unknottedTopTangle s hs).1 0
    rw [h]
    change (facePoint _ _ _ : Space) = _
    rw [coe_facePoint _ (by norm_num [pairPoint]) (by norm_num)]
    norm_num [pairPoint, faceHeight]
  · have h : ((unknottedTopTangle.longitude (.inl 0) s').1 : ↥standardCube) =
        cubeParam (endPoint (Sum.inl 0 : ArcIndex 1 0) true 1) :=
      (longitude_along_parallel unknottedTopTangle (.inl 0)).2.2 s' hs'
    rw [h, BottomTopTangle.endPoint_one]
    change (facePoint _ _ _ : Space) = _
    rw [coe_facePoint _ (by norm_num [ArcIndex.endX, ArcIndex.rightEnd, pairPoint]) (by norm_num)]
    norm_num [ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.isTop, pairPoint, faceHeight]

/-- **Value.**  In the exterior of the unknotted component with framing `n` the longitude is `n`
meridians; with framing `0` it is null-homologous, and then the meridian is not. -/
theorem twistedBottomTangle_values (n : ℤ) :
    (twistedBottomTangle n).exteriorClass ((twistedBottomTangle n).longitude theArc) =
        n • (twistedBottomTangle n).exteriorClass ((twistedBottomTangle n).meridian theArc) ∧
      ((twistedBottomTangle 0).exteriorClass ((twistedBottomTangle 0).longitude theArc) = 0) ∧
      (twistedBottomTangle 0).exteriorClass ((twistedBottomTangle 0).meridian theArc) ≠ 0 :=
  ⟨twistedBottomTangle_longitude n, by rw [twistedBottomTangle_longitude, zero_zsmul],
    fun h => one_ne_zero (twistedBottomTangle_smul_meridian 0 (j := 1) (by rw [one_zsmul, h]))⟩

/-- **Property.**  The loops lie on the surface of the exterior under the face of their
component. -/
theorem loops_mem_dugFace (T : BottomTopTangle g f) (a : ArcIndex g f) (s : I) :
    (T.longitude a s : T.carrier) ∈ T.dugFace a.isTop ∧
      (T.meridian a s : T.carrier) ∈ T.dugFace a.isTop := by
  have happ : ∀ e t, (T.approach a e t : T.carrier) ∈ T.dugFace a.isTop := fun e t =>
    Or.inl ⟨mem_image_of_mem _ (facePoint_apply_two _ _ _), (T.approach a e t).2⟩
  have htube : ∀ t w (hw : ‖w‖ = 1),
      T.tube a (TubeDomain.of t w (hw.le.trans one_le_two)) ∈ T.dugFace a.isTop :=
    fun t w hw => Or.inr (mem_iUnion₂.2 ⟨a, rfl, mem_image_of_mem _ hw⟩)
  constructor <;>
  · simp only [BottomTopTangle.longitude, BottomTopTangle.meridian, Path.trans_apply,
      Path.symm_apply]
    split_ifs <;> first
      | exact happ _ _
      | exact htube _ 1 norm_one
      | exact htube 1 _ (Circle.norm_coe _)

/-- **Property.**  In a homology cube the meridians are a basis of the first homology of the
exterior. -/
theorem existsUnique_sum_meridian (T : BottomTopTangle g f) (hT : T.toCobordism.IsHomologyCube)
    (x : firstHomology T.exterior) :
    ∃! n : ArcIndex g f → ℤ, x = ∑ a, n a • T.exteriorClass (T.meridian a) := by
  obtain ⟨n, hn⟩ := T.exists_sum_meridians
    (BottomTopTangle.subsingleton_of_isHomologyCube hT one_ne_zero) x
  refine ⟨n, hn, fun m hm => funext fun a => sub_eq_zero.1 ?_⟩
  refine T.meridians_independent (BottomTopTangle.subsingleton_of_isHomologyCube hT two_ne_zero)
    (fun c => m c - n c) ?_ a
  rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (m c) (n c), Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  exact add_neg_eq_zero.2 (hm.symm.trans hn)

end FiniteTypeFoundations.BottomTopTangleLoopsSanity

end
