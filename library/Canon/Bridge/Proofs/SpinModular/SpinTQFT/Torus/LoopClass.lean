/-
The classes of a spin structure on the loop of tori along the axes.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordism
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.LoopFrames
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Structure

/-!
# The spin structures of the loop of tori along the axes

The class that a spin bordism gives on a manifold embedded in it is the transport of the frames
carried along.  On the loop of tori the frames of the axes with constant coordinates are loop
frames: the two axes of the torus stay in one slice, where a structure trivial on constant frames
has transport one, and the third runs once through the two halves.

## Main results

* `BordismB.ExtendedSpinBordism.apply_closedCurveClass_of_isStructureClass`
* `Canon.ThreeTorus.toFun_axisFrames`
-/

noncomputable section

open Set Function Real Module
open scoped Manifold ContDiff

namespace BordismB.ExtendedSpinBordism

open Canon.SpinModular (IsStructureClass OffClass exists_carriedFrames)
open Manifold.OrientedFrameBundle (pushMap otherHomeomorph)

variable {S T : ExtendedSpinSurface} (X : ExtendedSpinBordism S T) {M : Canon.ClosedOrientedManifold 3}
  {K : Set M.carrier}

/-- **The class of a spin bordism on an embedded manifold** is the transport of its structure
around the frames carried along. -/
theorem apply_closedCurveClass_of_isStructureClass
    {f : M.carrier → X.toLinked.bordism.carrier}
    {g : M.carrier → X.toExtendedBordismB.toBordismB.carrier}
    (hfg : ∀ x, X.toExtendedBordismB.toBordismB.toOtherDiffeomorph.symm (f x) = g x)
    (hf : (Manifold.Orientation.ofOther M.orientation).Preserves X.toLinked.bordism.orientationB f)
    (hc : ContMDiff (𝓡 3) (Canon.collarModel 2) 1 f)
    (hg : (Manifold.Orientation.ofOther M.orientation).Preserves
      X.toExtendedBordismB.toBordismB.orientation g)
    (hgd : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 g) {s : OffClass M.orientation K}
    (hs : IsStructureClass X.toLinked.spin f s)
    (γ : C(Circle, ↥(Canon.framesOver M.orientation Kᶜ))) :
    s (Canon.closedCurveClass γ) = Canon.signEquiv (Additive.ofMul (X.spin.toFun
      (FundamentalGroup.circleLoop ((pushMap hg hgd rfl).comp
        ((⟨(otherHomeomorph (o := Manifold.Orientation.ofOther M.orientation)
          finrank_euclideanSpace_fin).symm, Homeomorph.continuous _⟩ :
            C(Canon.PositiveFrames M.orientation 3, _)).comp
            ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(Canon.framesOver M.orientation Kᶜ), _)).comp γ)))))) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  obtain ⟨C, hC⟩ := exists_carriedFrames (X := K) (o' := X.toLinked.bordism.orientationB)
    (V := X.toLinked.toLinkedBordism.linkFree) hf hc h3
    fun x _ => X.toExtendedBordismB.linkFree_toLinkedEmpty _
  rw [hs γ (C.comp γ) fun z => hC _]
  refine congrArg (fun u : ℤˣ => Canon.signEquiv (Additive.ofMul u)) ?_
  show (X.spin.transport.comap X.toExtendedBordismB.backFrame).toFun _ = X.spin.transport.toFun _
  refine X.spin.transport.toFun_congr _ _ fun t => ?_
  show X.toExtendedBordismB.backFrame (C (γ (Circle.exp (2 * Real.pi * t)))) = pushMap hg hgd rfl
    ((otherHomeomorph (o := Manifold.Orientation.ofOther M.orientation)
      finrank_euclideanSpace_fin).symm (γ (Circle.exp (2 * Real.pi * t))).1)
  generalize γ (Circle.exp (2 * Real.pi * t)) = e
  have hbase : ∀ {o : Manifold.Orientation (𝓡∂ (2 + 1)) X.toExtendedBordismB.toBordismB.carrier}
      (a : Manifold.OrientedFrameBundle o), a.1.1 =
      (a.1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0)).proj := fun a =>
    a.2.elim fun _ hb => (congrArg Bundle.TotalSpace.proj (hb.2 _)).symm
  suffices hvec : (X.toExtendedBordismB.backFrame (C e)).1.2 =
      (pushMap hg hgd rfl ((otherHomeomorph (o := Manifold.Orientation.ofOther M.orientation)
        finrank_euclideanSpace_fin).symm e.1)).1.2 from
    Subtype.ext (Prod.ext ((hbase _).trans (hvec ▸ (hbase _).symm)) hvec)
  funext i
  let i' := Fin.cast finrank_collarModel.symm i
  let j : Fin 3 := Fin.cast finrank_euclideanSpace_fin i
  refine (tangentMap_comp_at _
      (X.toExtendedBordismB.toBordismB.contMDiff_toOtherDiffeomorph_symm.mdifferentiable
        one_ne_zero _) ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)).trans
    ((congrArg _ (hC e i' j rfl)).trans ((tangentMap_comp_at _
      (X.toExtendedBordismB.toBordismB.contMDiff_toOtherDiffeomorph_symm.mdifferentiable
        one_ne_zero _) (hc.mdifferentiable one_ne_zero _)).symm.trans ?_))
  exact congrArg (fun h => tangentMap (𝓡 3) (𝓡∂ (2 + 1)) h (e.1.1 j)) (funext hfg)

end BordismB.ExtendedSpinBordism

namespace Canon.ThreeTorus

open _root_.Manifold.OrientedFrameBundle (pushMap otherHomeomorph pushMap_pushMap)
open _root_.Manifold.FlatTorus (proj)

/-- **The transports on the axes.** -/
theorem toFun_axisFrames {q : _root_.Manifold.RigidSpinStructure loopBordism.orientation} (b : ℝ)
    {p₀ : _root_.Manifold.OrientedFrameBundle SpinTQFT.torusSurface.orientation}
    (hp : p₀.1.1 = proj 0) {κ : ℤˣ}
    (hloop : ∀ θ : Path ((0 : ℝ), b) ((2 : ℝ), b), q.transport.toFun
      (θ.map ((BordismB.loopFrames (M := SpinTQFT.torusSurface) preserves_overLoop_comp_loopMap
        (isLocalDiffeomorph_overLoop_comp_loopMap.contMDiff.of_le (by simp))).comp
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ p₀))).continuous) = κ)
    (hslice : ∀ γ : Path p₀ p₀, q.transport.toFun
      (γ.map ((BordismB.loopFrames (M := SpinTQFT.torusSurface) preserves_overLoop_comp_loopMap
        (isLocalDiffeomorph_overLoop_comp_loopMap.contMDiff.of_le (by simp))).comp
          ((ContinuousMap.const _ ((0 : ℝ), b)).prodMk (ContinuousMap.id _))).continuous) =
      _root_.Manifold.FlatTorus.lieSpin.transport.toFun γ)
    {F : C(loopManifold.carrier, PositiveFrames loopManifold.orientation 3)}
    (hF : ∀ z, F (loopMap z) =
      otherHomeomorph (o := loopOrientation) finrank_euclideanSpace_fin (loopFrame b p₀ z))
    {W : Set loopManifold.carrier} (hW : ∀ x, x ∈ W) (i : Fin 3) :
    q.toFun (FundamentalGroup.circleLoop ((pushMap preserves_overLoop
        (overLoop.contMDiff.of_le (by simp)) rfl).comp
      (((otherHomeomorph (o := loopOrientation) finrank_euclideanSpace_fin).symm : C(_, _)).comp
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(framesOver loopManifold.orientation W), _)).comp
            (axisFrames (M := loopManifold) circles F hW i))))) = if i = 2 then κ else 1 := by
  let G := BordismB.loopFrames (M := SpinTQFT.torusSurface) preserves_overLoop_comp_loopMap
    (isLocalDiffeomorph_overLoop_comp_loopMap.contMDiff.of_le (by simp))
  let ff := _root_.Manifold.FlatTorus.frameField
    _root_.Manifold.FlatTorus.isConstantOrientation_orientation p₀
  -- the frames over the loop of tori
  have key : ∀ s v x, x = circles (SectorTrace.cover (loopLift (s, v))) →
      pushMap preserves_overLoop (overLoop.contMDiff.of_le (by simp)) rfl
        ((otherHomeomorph (o := loopOrientation) finrank_euclideanSpace_fin).symm (F x)) =
      G ((s, b), ff (proj v)) := by
    intro s v x hx
    rw [hx, circles_cover_loopLift, hF, Homeomorph.symm_apply_apply]
    exact pushMap_pushMap preserves_loopMap preserves_overLoop preserves_overLoop_comp_loopMap
      (isLocalDiffeomorph_loopMap.contMDiff.of_le (by simp)) (overLoop.contMDiff.of_le (by simp))
      (by simp) rfl _
  have hff : ff (proj 0) = p₀ := hp ▸ _root_.Manifold.FlatTorus.frameField_foot _ p₀
  have haxis : ∀ (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      SectorTrace.cover (loopLift (s, v)) =
        ((Circle.exp (2 * π * v 0), Circle.exp (2 * π * v 1)), Circle.exp (π * s)) := fun v s => by
    simp [loopLift_apply, SectorTrace.cover, Skein.Torus.angleMap]
  by_cases hi : i = 2
  · subst hi
    rw [if_pos rfl]
    let θ : Path ((0 : ℝ), b) ((2 : ℝ), b) :=
      ⟨⟨fun t => (2 * (t : ℝ), b), by fun_prop⟩, by simp, by simp⟩
    refine Eq.trans (q.transport.toFun_congr _
      (θ.map (G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ p₀))).continuous)
      fun t => ?_) (hloop θ)
    show pushMap preserves_overLoop (overLoop.contMDiff.of_le (by simp)) rfl
      ((otherHomeomorph (o := loopOrientation) finrank_euclideanSpace_fin).symm
      (F (circles (axis 2 (Circle.exp (2 * π * t)))))) = G ((2 * (t : ℝ), b), p₀)
    rw [key (2 * t) 0 _ (congrArg circles ?_), hff]
    simp [axis, lineLoop, line, haxis, mul_assoc, mul_left_comm]
  · rw [if_neg hi]
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, ∀ t : ℝ, axis i (Circle.exp (2 * π * t)) =
        SectorTrace.cover (loopLift (0, EuclideanSpace.single k t)) := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨0, fun t => by simp [axis, lineLoop, line, haxis]⟩
      · exact ⟨1, fun t => by simp [axis, lineLoop, line, haxis]⟩
    have hcont : Continuous fun t : unitInterval => ff (proj (EuclideanSpace.single k (t : ℝ))) :=
      ff.continuous.comp (_root_.Manifold.FlatTorus.continuous_proj.comp
        (((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ)).comp
          ((continuous_single k).comp continuous_subtype_val)))
    have h1 : proj (EuclideanSpace.single k (1 : ℝ)) = proj (0 : EuclideanSpace ℝ (Fin 2)) :=
      funext fun j => by
        show ((EuclideanSpace.single k (1 : ℝ) j : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
        rcases eq_or_ne j k with rfl | h
        · simp
        · simp [h]
    let γ : Path p₀ p₀ := ⟨⟨_, hcont⟩,
      (congrArg (fun z => ff (proj z)) (by simp : EuclideanSpace.single k (0 : ℝ) = 0)).trans hff,
      (congrArg ff h1).trans hff⟩
    refine Eq.trans ((q.transport.toFun_congr _
      (γ.map (G.comp ((ContinuousMap.const _ ((0 : ℝ), b)).prodMk (ContinuousMap.id _))).continuous)
      fun t => ?_).trans (hslice γ))
      (_root_.Manifold.FlatTorus.isTrivialOnConstantFrames_lieSpin p₀ γ fun _ _ => rfl)
    show pushMap preserves_overLoop (overLoop.contMDiff.of_le (by simp)) rfl
      ((otherHomeomorph (o := loopOrientation) finrank_euclideanSpace_fin).symm
      (F (circles (axis i (Circle.exp (2 * π * t)))))) = G (((0 : ℝ), b), γ t)
    exact key 0 _ _ (congrArg circles (hk t))

end Canon.ThreeTorus

end
