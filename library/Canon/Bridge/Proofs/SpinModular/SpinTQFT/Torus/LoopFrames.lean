/-
The product frames of the three torus as a loop of tori.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BentLoop
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.LoopModel

/-!
# The product frames of the three torus as a loop of tori

The angles cover the three torus compatibly with the line times the plane over the loop of tori.
So the frames with a vector along the line of a fixed length and a frame of the torus with constant
coordinates descend to a field of frames with constant coordinates on the three torus.

## Main definitions

* `Canon.ThreeTorus.loopLift`: the angles over a time and a vector of the plane.

## Main results

* `Canon.ThreeTorus.tangentMap_loopMap`
* `Canon.ThreeTorus.exists_loopField`
-/

noncomputable section

open Set Function Real Module
open scoped Manifold ContDiff

namespace Manifold.FlatTorus

open OrientedFrameBundle

variable {d : ℕ} {o : Orientation (𝓡 d) (FlatTorus d)}

/-- A frame is the value of its field at its foot. -/
theorem frameField_foot (ho : IsConstantOrientation o) (p : OrientedFrameBundle o) :
    frameField ho p p.1.1 = p :=
  Subtype.ext (Prod.ext rfl (funext fun i => totalSpaceMk_vec p i))

end Manifold.FlatTorus

namespace Canon.ThreeTorus

open SectorTrace (Coords cover productModel framedPoint)
open _root_.Manifold.FlatTorus (piCircle)
open _root_.Manifold.OrientedFrameBundle (pushMap prodMap otherHomeomorph)

/-- The angles over a time and a vector of the plane. -/
def loopLift : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] Coords :=
  (((2 * π) • (EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).prod
    ((2 * π) • (EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))).prod
    (π • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))

theorem loopLift_apply (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    loopLift (s, v) = ((2 * π * v 0, 2 * π * v 1), π * s) :=
  rfl

theorem injective_loopLift : Injective loopLift := fun x y h => by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  rw [loopLift_apply, loopLift_apply] at h
  simp only [Prod.ext_iff, mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero, pi_ne_zero,
    or_false] at h
  refine Prod.ext h.2 (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h.1.1
  · exact h.1.2

/-- The angles lie over the loop of tori. -/
theorem circles_cover_loopLift (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    circles (cover (loopLift z)) = loopMap (z.1, _root_.Manifold.FlatTorus.proj z.2) := by
  show circles ((1 * Circle.exp (2 * π * z.2 0), 1 * Circle.exp (2 * π * z.2 1)),
      Circle.exp (π * z.1)) =
    circles ((piCircle (_root_.Manifold.FlatTorus.proj z.2) 0,
      piCircle (_root_.Manifold.FlatTorus.proj z.2) 1), Circle.exp (π * z.1))
  rw [_root_.Manifold.FlatTorus.piCircle_proj, _root_.Manifold.FlatTorus.piCircle_proj, one_mul,
    one_mul]

/-- A vector carried by the loop of tori is the framed point of its angles. -/
theorem tangentMap_loopMap (s : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (a : ℝ × EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) loopMap ⟨(s, _root_.Manifold.FlatTorus.proj v), a⟩ =
      framedPoint (𝓡 3) circles (loopLift (s, v)) (loopLift a) := by
  let P := _root_.Manifold.FlatTorus.proj (d := 2)
  have hP : MDifferentiableAt (𝓡 2) (𝓡 2) P v :=
    (_root_.Manifold.FlatTorus.contMDiff_proj 1).mdifferentiable one_ne_zero v
  have h₁ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (Prod.map (id : ℝ → ℝ) P) (s, v) := mdifferentiableAt_id.prodMap hP
  let A := loopLift.comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let B := loopLift.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  have hL : ∀ z, loopLift z = A z.1 + B z.2 := fun z => by
    simp [A, B, ← map_add]
  have hd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Coords) loopLift (s, v)
      (A.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) +
        B.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ((A.hasFDerivAt.hasMFDerivAt.comp (s, v) (hasMFDerivAt_fst (s, v))).add
      (B.hasFDerivAt.hasMFDerivAt.comp (s, v) (hasMFDerivAt_snd (s, v)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hL)
  have h₂ := hd.mdifferentiableAt
  have e₁ : tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (Prod.map (id : ℝ → ℝ) P)
      ⟨(s, v), a⟩ = ⟨(s, P v), a⟩ := by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (Prod.map id P) (s, v) a = _
    rw [mfderiv_prodMap mdifferentiableAt_id hP, _root_.Manifold.FlatTorus.mfderiv_proj, mfderiv_id]
    rfl
  have e₂ : tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Coords) loopLift ⟨(s, v), a⟩ =
      ⟨loopLift (s, v), loopLift a⟩ := by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Coords) loopLift (s, v) a = _
    rw [hd.mfderiv]
    exact (hL a).symm
  rw [← e₁, framedPoint, ← e₂, ← tangentMap_comp_at _
      (isLocalDiffeomorph_loopMap.mdifferentiable (by simp) _) h₁,
    ← tangentMap_comp_at _ ((circles.contMDiff.comp SectorTrace.contMDiff_cover).mdifferentiableAt
      (by simp)) h₂]
  exact congrArg (fun f => tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) f ⟨(s, v), a⟩)
    (funext fun z => (circles_cover_loopLift z).symm)

/-- The product frames of the three torus: a vector along the line, then the frame. -/
def loopFrame (b : ℝ) (p₀ : _root_.Manifold.OrientedFrameBundle (_root_.Manifold.FlatTorus.orientation 2)) :
    C(ℝ × _root_.Manifold.FlatTorus 2, _root_.Manifold.OrientedFrameBundle loopOrientation) :=
  (pushMap preserves_loopMap (isLocalDiffeomorph_loopMap.contMDiff.of_le (by simp))
      (by simp : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) =
        finrank ℝ (EuclideanSpace ℝ (Fin 3)))).comp
    ((prodMap _root_.Manifold.lineOrientation (_root_.Manifold.FlatTorus.orientation 2)).comp
      ((_root_.Manifold.lineFrame.comp ((ContinuousMap.id ℝ).prodMk (ContinuousMap.const _ b))).prodMap
        (_root_.Manifold.FlatTorus.frameField
          _root_.Manifold.FlatTorus.isConstantOrientation_orientation p₀)))

/-- **The product frames descend to a field with constant coordinates.** -/
theorem exists_loopField (b : ℝ)
    (p₀ : _root_.Manifold.OrientedFrameBundle (_root_.Manifold.FlatTorus.orientation 2)) :
    ∃ (w : Fin 3 → Coords) (F : C(loopManifold.carrier, PositiveFrames loopManifold.orientation 3)),
      LinearIndependent ℝ w ∧ (∀ x i, (F x).1 i = coordinateField (M := loopManifold) circles (w i) x) ∧
      ∀ z, F (loopMap z) =
        otherHomeomorph (o := loopOrientation) finrank_euclideanSpace_fin (loopFrame b p₀ z) := by
  have hf : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let P := prodMap _root_.Manifold.lineOrientation (_root_.Manifold.FlatTorus.orientation 2)
  let a := P (_root_.Manifold.lineFrame (0, b), p₀)
  let k : Fin 3 → Fin (finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    fun i => Fin.cast hf.symm (Fin.cast h3.symm i)
  let w : Fin 3 → Coords := fun i => loopLift (a.1.2 (k i)).2
  have hconst : ∀ (s : ℝ) (x : _root_.Manifold.FlatTorus 2)
      (i : Fin (finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))),
      (P (_root_.Manifold.lineFrame (s, b), _root_.Manifold.FlatTorus.frameField
        _root_.Manifold.FlatTorus.isConstantOrientation_orientation p₀ x)).1.2 i =
      (⟨(s, x), ((a.1.2 i).2 : ℝ × EuclideanSpace ℝ (Fin 2))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × _root_.Manifold.FlatTorus 2)) := by
    intro s x i
    obtain ⟨l, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ ℝ
      (EuclideanSpace ℝ (Fin 2))).surjective i
    show (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 2) (_root_.Manifold.FlatTorus 2)).symm
        (Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2)) l))) =
      ⟨(s, x), ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 2) (_root_.Manifold.FlatTorus 2)).symm
        (Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 2)) l)))).2⟩
    rw [Equiv.symm_apply_apply]
    cases l <;> rfl
  have hval : ∀ s v i, (otherHomeomorph (o := loopOrientation) h3
      (loopFrame b p₀ (s, _root_.Manifold.FlatTorus.proj v))).1 i =
      coordinateField (M := loopManifold) circles (w i) (loopMap (s, _root_.Manifold.FlatTorus.proj v)) := by
    intro s v i
    rw [← circles_cover_loopLift (s, v), coordinateField_apply]
    show tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) loopMap ((P (_root_.Manifold.lineFrame (s, b),
      _root_.Manifold.FlatTorus.frameField _ p₀ (_root_.Manifold.FlatTorus.proj v))).1.2 (k i)) = _
    rw [hconst]
    exact tangentMap_loopMap s v _
  have hmem : ∀ y, IsPositiveTangentFrame loopManifold.orientation
      fun i => coordinateField (M := loopManifold) circles (w i) y := by
    intro y
    obtain ⟨⟨s, x⟩, rfl⟩ := surjective_loopMap y
    obtain ⟨v, rfl⟩ := _root_.Manifold.FlatTorus.proj_surjective x
    rw [← funext (hval s v)]
    exact (otherHomeomorph (o := loopOrientation) h3
      (loopFrame b p₀ (s, _root_.Manifold.FlatTorus.proj v))).2
  refine ⟨w, ⟨fun y => ⟨fun i => coordinateField (M := loopManifold) circles (w i) y, hmem y⟩,
    (continuous_pi fun i => continuous_coordinateField (M := loopManifold) circles (w i)).subtype_mk _⟩, ?_,
    fun _ _ => rfl, fun z => Subtype.ext (funext fun i => ?_)⟩
  · obtain ⟨c, -, hc⟩ := a.2
    have hk : Injective k := (Fin.cast_injective _).comp (Fin.cast_injective _)
    have e : w = loopLift ∘ fun i => (c (k i) : ℝ × EuclideanSpace ℝ (Fin 2)) :=
      funext fun i => by
        show loopLift (a.1.2 (k i)).2 = _
        rw [hc]
        rfl
    rw [e]
    exact ((c.linearIndependent.comp k hk : LinearIndependent ℝ
      fun i => (c (k i) : ℝ × EuclideanSpace ℝ (Fin 2)))).map'
      loopLift.toLinearMap (LinearMap.ker_eq_bot.2 injective_loopLift)
  · obtain ⟨s, x⟩ := z
    obtain ⟨v, rfl⟩ := _root_.Manifold.FlatTorus.proj_surjective x
    exact (hval s v i).symm

end Canon.ThreeTorus

end
