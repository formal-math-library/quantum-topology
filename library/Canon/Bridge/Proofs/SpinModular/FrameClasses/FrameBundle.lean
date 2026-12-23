import Canon.Bridge.Proofs.Spin.Frames
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Matrix

/-!
# Homomorphisms on the fundamental group of the frame bundle and classes of positive frames

On a path connected space the homomorphisms from the fundamental group to an abelian group are
the homomorphisms on the first homology.  So the homomorphisms from the fundamental group of the
oriented frame bundle with a given value `a` on all rotation loops are the classes on the
positive frames with the value `a` on the turns.

## Main definitions

* `SpinModular.homologyHomEquiv x`: the bijection of homomorphisms.
* `SpinModular.frameClassEquiv p₀`: the bijection for frames.
-/

noncomputable section

open Module
open scoped Manifold

namespace SpinModular

open Canon

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {A : Type*} [CommGroup A]

/-- On a path connected space a homomorphism from the fundamental group to an abelian group is a
homomorphism on the first homology. -/
def homologyHomEquiv (x : X) :
    (FundamentalGroup X x →* A) ≃ (singularHomology 1 X →+ Additive A) where
  toFun ξ := (MonoidHom.toAdditive (Abelianization.lift ξ)).comp
    (loopClassEquiv x).symm.toAddMonoidHom
  invFun φ := MonoidHom.toAdditive.symm (φ.comp (loopClassHom x))
  left_inv ξ := MonoidHom.ext fun p => by
    show Additive.toMul (MonoidHom.toAdditive (Abelianization.lift ξ) ((loopClassEquiv x).symm
      (loopClassHom x (Additive.ofMul p)))) = ξ p
    rw [← loopClassEquiv_of, AddEquiv.symm_apply_apply]
    rfl
  right_inv φ := AddMonoidHom.ext fun c => by
    obtain ⟨a, rfl⟩ := (loopClassEquiv x).surjective c
    induction a using Additive.rec with
    | ofMul a =>
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply]
      exact congrArg φ (loopClassEquiv_of x p).symm

/-- The homomorphism on homology has on a closed curve the value on an element representing it. -/
theorem homologyHomEquiv_closedCurveClass (x : X) (ξ : FundamentalGroup X x →* A)
    {γ : C(Circle, X)} {g : FundamentalGroup X x} (hg : FundamentalGroup.RepresentsLoop g γ) :
    homologyHomEquiv x ξ (closedCurveClass γ) = Additive.ofMul (ξ g) := by
  rw [closedCurveClass_eq_loopClassHom hg, ← loopClassEquiv_of]
  simp [homologyHomEquiv]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} [ConnectedSpace M]

/-- A homomorphism from the fundamental group of the oriented frame bundle is a homomorphism on
the first homology of the space of positive frames. -/
def frameClassEquiv {n : ℕ} [NeZero n] (h : finrank ℝ E = n)
    (p₀ : Manifold.OrientedFrameBundle o) :
    (FundamentalGroup (Manifold.OrientedFrameBundle o) p₀ →* A) ≃
      (singularHomology 1 (PositiveFrames o.toOther n) →+ Additive A) :=
  letI := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) h
  (homologyHomEquiv p₀).trans
    { toFun := fun u => u.comp (singularHomologyMap 1 (e.symm : C(_, _)))
      invFun := fun s => s.comp (singularHomologyMap 1 (e : C(_, _)))
      left_inv := fun u => AddMonoidHom.ext fun z => congrArg u (by
        rw [← singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
          singularHomologyMap_id])
      right_inv := fun s => AddMonoidHom.ext fun z => congrArg s (by
        rw [← singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
          singularHomologyMap_id]) }

/-- The class of a homomorphism has on a closed curve of frames its value on an element
representing the curve. -/
theorem frameClassEquiv_closedCurveClass {n : ℕ} [NeZero n] (h : finrank ℝ E = n)
    (p₀ : Manifold.OrientedFrameBundle o)
    (ξ : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀ →* A)
    {γ : C(Circle, Manifold.OrientedFrameBundle o)}
    {g : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    frameClassEquiv h p₀ ξ (closedCurveClass (ContinuousMap.comp
      (Manifold.OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)) γ)) =
      Additive.ofMul (ξ g) := by
  let := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  let e : Manifold.OrientedFrameBundle o ≃ₜ PositiveFrames o.toOther n :=
    Manifold.OrientedFrameBundle.otherHomeomorph h
  show homologyHomEquiv p₀ ξ (singularHomologyMap 1
    (e.symm : C(PositiveFrames o.toOther n, Manifold.OrientedFrameBundle o)) _) = _
  rw [singularHomologyMap_closedCurveClass]
  have hcomp : (e.symm : C(PositiveFrames o.toOther n, Manifold.OrientedFrameBundle o)).comp
      ((e : C(Manifold.OrientedFrameBundle o, PositiveFrames o.toOther n)).comp γ) = γ :=
    ContinuousMap.ext fun z => e.symm_apply_apply (γ z)
  exact (congrArg (fun d => homologyHomEquiv p₀ ξ (closedCurveClass d)) hcomp).trans
    (homologyHomEquiv_closedCurveClass p₀ ξ hg)

/-- The homomorphism takes the value `a` on all rotation loops exactly when its class takes the
value `a` on all turns. -/
theorem rotation_iff_planeTurn {n : ℕ} [NeZero n] (h : finrank ℝ E = n) (hn : 3 ≤ n)
    (p₀ : Manifold.OrientedFrameBundle o)
    (ξ : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀ →* A) (a : A) :
    (∀ (p : Manifold.OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (hij : i ≠ j)
        (g : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀),
        FundamentalGroup.RepresentsLoop g
          (Manifold.OrientedFrameBundle.rotationLoop p i j hij) → ξ g = a) ↔
      ∀ γ : C(Circle, PositiveFrames o.toOther n), IsPlaneTurn γ →
        frameClassEquiv h p₀ ξ (closedCurveClass γ) = Additive.ofMul a := by
  have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  refine ⟨fun hξ γ hγ => ?_, fun hs p i j hij g hg => ?_⟩
  · obtain ⟨q, rfl⟩ := (Manifold.SpinStructureB.isPlaneTurn_iff h hn γ).1 hγ
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀
      (Manifold.OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff]))
    rw [frameClassEquiv_closedCurveClass h p₀ ξ hg, hξ q _ _ _ g hg]
  · obtain ⟨q, hq⟩ := Manifold.OrientedFrameBundle.rotationLoop_homotopic (by omega) p hij
    have hg' := hg.of_homotopic hq
    refine Additive.ofMul.injective ((frameClassEquiv_closedCurveClass h p₀ ξ hg').symm.trans ?_)
    exact hs _ ((Manifold.SpinStructureB.isPlaneTurn_iff h hn _).2 ⟨q, rfl⟩)

end SpinModular

end
