/-
Closed braids along a reversed knot.
-/
import Canon.Lemmas.BareCurves.Reverse.Backwards
import Canon.Lemmas.Braid.ConfLoop.Backwards
import Canon.Lemmas.Homfly.Satellite.TubeIsotopy
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# Closed braids along a reversed knot

Put a closed braid into a tube of a knot. Half a turn of the tube about a line across its core
reverses the core and runs the braid backwards, so the result is the closure of the braid with the
letters in the other order, put into a tube of the reversed knot, up to the direction of all
components. The classes in the skein of space do not depend on that direction.

## Main definition

* `BareCurves.halfTurn`: half a turn about the first axis.

## Main results

* `BareCurves.isTubularFamily_halfTurn`: a tube of the reversed knot.
* `BareCurves.pushMap_braidClosure_reverse`: closed braids along the reversed knot.
-/

open Homfly Set SkeinCount
open Braid (BraidGroup IsConfLoop ReadsOn strandPerm)
open Braid.ClosedBraid (cyl isConfLoop_strandPos strandPos)
open Knot (FramedLink)

noncomputable section

namespace BareCurves

/-- Three-space, turned by half a turn about the first axis. -/
def halfTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 => if i = 0 then .refl ℝ ℝ else .neg ℝ

theorem halfTurn_apply (p : EuclideanSpace ℝ (Fin 3)) : halfTurn p = !₂[p 0, -p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [halfTurn]

/-- Half a turn, in polar coordinates. -/
theorem halfTurn_cyl (p : ℝ × ℝ) (θ : ℝ) : halfTurn (cyl p θ) = cyl (p.1, -p.2) (-θ) := by
  rw [halfTurn_apply]
  ext i
  fin_cases i <;> simp [cyl]

theorem halfTurn_vertical : halfTurn vertical = -vertical := by
  rw [halfTurn_apply]
  ext i
  fin_cases i <;> simp [vertical]

/-- Half a turn is its own derivative. -/
theorem fderiv_halfTurn (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ halfTurn p = (halfTurn.toContinuousLinearEquiv : _ →L[ℝ] _) :=
  halfTurn.toContinuousLinearEquiv.fderiv

/-- Half a turn preserves the orientation. -/
theorem preservesAt_halfTurn (p : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) halfTurn
      p := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, fderiv_halfTurn, halfTurn_apply]

/-- Half a turn takes the thickened annulus to itself. -/
theorem halfTurn_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening Annulus.region) :
    halfTurn p ∈ thickening Annulus.region := by
  have h1 : shadow (halfTurn p) = (starRingEnd ℂ) (shadow p) := by
    rw [halfTurn_apply]
    rfl
  rwa [Annulus.mem_thickening_region, h1, RCLike.norm_conj, ← Annulus.mem_thickening_region]

/-- **The turned tube** is a tube of the reversed knot with the opposite field. -/
theorem isTubularFamily_halfTurn {K L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L.toFun 0 t = K.toFun 0 (-t) ∧ L.framing 0 t = -K.framing 0 (-t))
    {T : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsTubularFamily K T) :
    IsTubularFamily L fun i => T i ∘ halfTurn := by
  have hd {p} (hp : p ∈ thickening Annulus.region) (i) : fderiv ℝ (T i ∘ halfTurn) p =
      (fderiv ℝ (T i) (halfTurn p)).comp (halfTurn.toContinuousLinearEquiv : _ →L[ℝ] _) := by
    rw [fderiv_comp p (hT.1.differentiableAt i (halfTurn_mem hp))
      halfTurn.toContinuousLinearEquiv.differentiableAt, fderiv_halfTurn]
  refine ⟨⟨fun i => (hT.1.contDiffOn i).comp halfTurn.contDiff.contDiffOn fun p => halfTurn_mem,
    fun i p hp => ?_, fun i j p hp q hq h => ?_, fun i p _ => by simp [thickening]⟩, fun i t => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hT.1.preservesAt i _ (halfTurn_mem hp))
      (preservesAt_halfTurn p) (hT.1.differentiableAt i (halfTurn_mem hp)).mdifferentiableAt
      halfTurn.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  · obtain ⟨h1, h2⟩ := hT.1.eq_imp i j _ (halfTurn_mem hp) _ (halfTurn_mem hq) h
    exact ⟨h1, halfTurn.injective h2⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨h1, e, b, he, h2⟩ := hT.2 0 (-t)
    have h3 : halfTurn (cyl (3 / 2, 0) t) = cyl (3 / 2, 0) (-t) := by rw [halfTurn_cyl, neg_zero]
    have h4 : deriv (L.toFun 0) t = -deriv (K.toFun 0) (-t) := by
      rw [funext fun t => (hL t).1, deriv_comp_neg]
    refine ⟨(congrArg (T 0) h3).trans (h1.trans (hL t).1.symm), e, b, he, ?_⟩
    rw [hd (mem_thickening_core t), h3, (hL t).2, h4, smul_neg, smul_neg, ← neg_add, ← h2,
      ← map_neg, ← halfTurn_vertical]
    rfl

/-- A loop of configurations, turned by half a turn. -/
theorem image_loopPoints {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop π r z) :
    pushPoints halfTurn '' AnnulusLoop.loopPoints r z = (fun q => (q.1, -q.2.1, -q.2.2)) ''
      AnnulusLoop.loopPoints (fun a θ => r a (2 * Real.pi - θ)) fun a θ =>
        -z a (2 * Real.pi - θ) := by
  rw [AnnulusLoop.loopPoints, AnnulusLoop.loopPoints, image_iUnion, image_iUnion]
  refine iUnion_congr fun a => ?_
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => cyl (AnnulusLoop.squashPos r z a θ) θ
  have h1 : (fun θ => cyl (AnnulusLoop.squashPos (fun a θ => r a (2 * Real.pi - θ))
      (fun a θ => -z a (2 * Real.pi - θ)) a θ) θ) = fun θ => halfTurn (γ (2 * Real.pi - θ)) := by
    funext θ
    rw [halfTurn_cyl, neg_sub]
    ext i
    fin_cases i <;> simp [cyl, AnnulusLoop.squashPos]
  have h2 (θ : ℝ) : deriv (fun θ => halfTurn (γ (2 * Real.pi - θ))) θ =
      -halfTurn (deriv γ (2 * Real.pi - θ)) := by
    have h3 : DifferentiableAt ℝ γ (2 * Real.pi - θ) :=
      (Braid.ClosedBraid.contDiff_cyl (AnnulusLoop.contDiff_squashPos h a)
        contDiff_id).differentiable (by simp) _
    rw [deriv_comp_const_sub (f := fun θ => halfTurn (γ θ))]
    exact congrArg Neg.neg
      (halfTurn.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _ h3.hasDerivAt).deriv
  have h3 (θ α e b : ℝ) : pushPoints halfTurn (γ θ, α • deriv γ θ, e • vertical + b • deriv γ θ) =
      (halfTurn (γ θ), -(α • -halfTurn (deriv γ θ)),
        -(e • vertical + b • -halfTurn (deriv γ θ))) := by
    simp [pushPoints, fderiv_halfTurn, halfTurn_vertical, add_comm]
  rw [h1]
  ext q
  constructor
  · rintro ⟨_, ⟨θ, -, α, e, b, hα, he, rfl⟩, rfl⟩
    obtain ⟨θ, rfl⟩ : ∃ φ, θ = 2 * Real.pi - φ := ⟨2 * Real.pi - θ, by ring⟩
    refine ⟨_, ⟨θ, mem_univ _, α, e, b, hα, he, rfl⟩, ?_⟩
    rw [h2]
    exact (h3 _ α e b).symm
  · rintro ⟨_, ⟨θ, -, α, e, b, hα, he, rfl⟩, rfl⟩
    refine ⟨_, ⟨2 * Real.pi - θ, mem_univ _, α, e, b, hα, he, rfl⟩, ?_⟩
    rw [h2]
    exact h3 _ α e b

variable {K L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
  (hL : ∀ t, L.toFun 0 t = K.toFun 0 (-t) ∧ L.framing 0 t = K.framing 0 (-t))
  {T T' : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

include hL

/-- **Closed loops of configurations along a reversed knot.** -/
theorem mk_push_backwards (hT : IsTubularFamily K T) (hT' : IsTubularFamily L T') {R : Type*}
    [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z) {D D' : ClosedLink Annulus.region}
    (hD : pushPoints halfTurn '' D.1.points = (fun q => (q.1, -q.2.1, -q.2.2)) '' D'.1.points) :
    ClosedSkein.mk x v z (hT'.isEmbeddingFamily.push fun _ => D) =
      ClosedSkein.mk x v z (hT.isEmbeddingFamily.push fun _ => D') := by
  let L' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 := FramedLink.withFraming L.toLink
    (fun i t => -L.framing i t) (fun i => (L.contDiff_framing i).neg)
    (fun i t => congrArg Neg.neg (L.periodic_framing i t)) fun i t c h =>
      L.not_tangent i t (-c) (by rw [neg_smul, ← h, neg_neg])
  have h1 : L.IsotopicB L' := L.isotopic_twist_zero.trans
    (L.isotopic_twist_of_framing_eq L' (fun _ _ => rfl) (φ := fun _ _ => Real.pi)
      (fun _ => contDiff_const) 0 (by simp) fun i t => by
        rw [Real.cos_pi, Real.sin_pi, neg_smul, one_smul, zero_smul, add_zero]
        rfl).symm
  have h2 : IsTubularFamily L' fun i => T i ∘ halfTurn :=
    isTubularFamily_halfTurn (L := L') (fun t => ⟨(hL t).1, congrArg Neg.neg (hL t).2⟩) hT
  rw [← mk_turnRound x v hz (hT.isEmbeddingFamily.push fun _ => D')]
  refine congrArg (fun q => ClosedSkein.proj univ x v z (Finsupp.single q 1))
    ((hT'.mk_push_eq_of_isotopicB h2 h1 _).trans (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_))
  rw [points_turnRound (hT.isEmbeddingFamily.push fun _ => D').2]
  refine (h2.isEmbeddingFamily.points_pushUnion fun _ => D.2).trans
    (Eq.trans ?_ (congrArg _ (hT.isEmbeddingFamily.points_pushUnion fun _ => D'.2)).symm)
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  have h3 : pushPoints (T i ∘ halfTurn) '' D.1.points =
      pushPoints (T i) '' (pushPoints halfTurn '' D.1.points) := by
    rw [image_image]
    exact image_congr fun q hq => pushPoints_comp (hT.1.differentiableAt i (halfTurn_mem
      (IsEmbeddingFamily.fst_mem_thickening D.2 hq)))
        halfTurn.toContinuousLinearEquiv.differentiableAt
  rw [h3, hD, image_image, image_image]
  simp [pushPoints]

/-- **A closed braid along a reversed knot** has the value of the braid with the letters in the
other order along the knot. -/
theorem pushMap_braidClosure_reverse (hT : IsTubularFamily K T) (hT' : IsTubularFamily L T')
    (v : Scalarsˣ) {k : ℕ} (w : List (Fin (k - 1) × Bool)) :
    ClosedSkein.pushMap hT'.isEmbeddingFamily 1 v (↑rootVar - ↑rootVar⁻¹)
        (fun _ => Homfly.Annulus.braidClosure 1 v _ (BraidGroup.mk k (.mk w))) =
      ClosedSkein.pushMap hT.isEmbeddingFamily 1 v _
        (fun _ => Homfly.Annulus.braidClosure 1 v _ (BraidGroup.mk k (.mk w.reverse))) := by
  have hF (w : ℂ) (h1 : 1 < ‖w‖) (h2 : ‖w‖ < 2) : w ∈ interior Annulus.region :=
    Annulus.mem_interior_region.2 ⟨h1, h2⟩
  have h := isConfLoop_strandPos w
  have h' := h.backwards (2 * Real.pi)
  have hw := (Braid.ClosedBraid.readsOn_strandPos w).backwards (2 * Real.pi)
  rw [sub_self, sub_zero] at hw
  let D : ClosedLink Annulus.region := ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)⟩
  let D' : ClosedLink Annulus.region := ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h'
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)⟩
  have e1 : Homfly.Annulus.braidClosure 1 v (↑rootVar - ↑rootVar⁻¹) (BraidGroup.mk k (.mk w)) =
      ClosedSkein.mk 1 v _ D :=
    congrArg (fun q => ClosedSkein.proj _ 1 v _ (Finsupp.single q 1))
      ((Annulus.closureClass_eq_braidClass _).trans (AnnulusLoop.braidClass_mk _ w))
  have e2 : Homfly.Annulus.braidClosure 1 v (↑rootVar - ↑rootVar⁻¹)
      (BraidGroup.mk k (.mk w.reverse)) = ClosedSkein.mk 1 v _ D' :=
    congrArg (fun q => ClosedSkein.proj _ 1 v _ (Finsupp.single q 1))
      ((Annulus.closureClass_eq_braidClass _).trans ((AnnulusLoop.braidClass_mk _ w.reverse).trans
        (AnnulusLoop.loopClass_eq_of_readsOn hF h' (.refl h') hw).symm))
  rw [e1, e2, ClosedSkein.pushMap_mk, ClosedSkein.pushMap_mk]
  refine mk_push_backwards hL hT hT' 1 v isUnit_rootVar_sub_inv ?_
  rw [AnnulusLoop.points_curves h (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _),
    AnnulusLoop.points_curves h' (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _),
    image_loopPoints h]

end BareCurves
