/-
Loops of frames along bands.
-/
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Skein.CoreTube
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# Loops of frames along bands

Along every band of an oriented three-manifold runs a closed curve of positive frames that begin
with the velocity of the core and the derivative across the band: the band extends to a map of
space that preserves orientation on the axis, which carries the standard frame.

## Main definitions

* `Manifold.OrientedFrameBundle.IsBandLoop`: the closed curves of frames along a band.

## Main results

* `Manifold.OrientedFrameBundle.exists_isBandLoop`
-/

open scoped Manifold ContDiff
open Module Function Real

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The frame at `exp (2πit)` begins with the velocity of the band along its core at `(t, 0)` and
its derivative across the band there. -/
def IsBandLoop (hE : finrank ℝ E = 3) {o : Orientation I M} (b : ℝ × ℝ → M)
    (γ : C(Circle, OrientedFrameBundle o)) : Prop :=
  ∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1.2 (Fin.cast hE.symm 0) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) I b ⟨(t, 0), ((1 : ℝ), (0 : ℝ))⟩ ∧
    (γ (Circle.exp (2 * π * t))).1.2 (Fin.cast hE.symm 1) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) I b ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩

/-- The frames of a band loop lie over the core. -/
theorem IsBandLoop.proj_eq {hE : finrank ℝ E = 3} {o : Orientation I M} {b : ℝ × ℝ → M}
    {γ : C(Circle, OrientedFrameBundle o)} (h : IsBandLoop hE b γ) (t : ℝ) :
    proj (γ (Circle.exp (2 * π * t))) = b (t, 0) := by
  have h1 := totalSpaceMk_vec (γ (Circle.exp (2 * π * t))) (Fin.cast hE.symm 0)
  rw [(h t).1] at h1
  exact congrArg Bundle.TotalSpace.proj h1

/-- **Along every band runs a band loop.** -/
theorem exists_isBandLoop [IsManifold I ∞ M] [T2Space M] (hE : finrank ℝ E = 3)
    (o : Orientation I M) {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (b (s, 0))) :
    ∃ γ : C(Circle, OrientedFrameBundle o), IsBandLoop hE b γ := by
  obtain ⟨Ψ, hΨ, hΨp, hΨb, hΨo⟩ := Skein.CoreTube.exists_preservesAt_axis o hE hb hper hinj hint
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  let ax : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[s, 0, 0]
  let v : Fin (finrank ℝ E) → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun i s =>
    ⟨ax s, EuclideanSpace.single (Fin.cast hE i) 1⟩
  let f : ℝ → OrientedFrameBundle o := fun s =>
    ⟨(Ψ (ax s), fun i => tangentMap (𝓡 3) I Ψ (v i s)), by
      obtain ⟨A, hA, hAo⟩ := hΨo s
      let B' : Basis _ ℝ (TangentSpace (𝓡 3) (ax s)) := B
      have hB' : B'.orientation = (Orientation.euclidean 3).toFun (ax s) :=
        orientation_basisFun_reindex 3 (ax s)
      refine ⟨(B'.map A).reindex (finCongr (finrank_euclideanSpace_fin.trans hE.symm)), ?_,
        fun i => ?_⟩
      · rw [Basis.orientation_reindex, Basis.orientation_map, hB']
        exact hAo
      · rw [Basis.reindex_apply, Basis.map_apply]
        refine congrArg (Bundle.TotalSpace.mk (Ψ (ax s))) ((hA _).trans ?_).symm
        refine congrArg (mfderiv (𝓡 3) I Ψ (ax s)) ?_
        show B _ = _
        rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        rfl⟩
  have hv : ∀ i, Continuous (v i) := fun i =>
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (Skein.CoreTube.continuous_axis.prodMk continuous_const)
  have hf : Continuous f := Continuous.subtype_mk
    ((hΨ.continuous.comp Skein.CoreTube.continuous_axis).prodMk (continuous_pi fun i =>
      (hΨ.continuous_tangentMap (by simp)).comp (hv i))) _
  have hfp : Periodic f 1 := fun s => by
    have e : ax (s + 1) = ax s + EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext j
      fin_cases j <;> simp [ax]
    refine Subtype.ext (Prod.ext ((congrArg Ψ e).trans (hΨp _)) (funext fun i => ?_))
    show tangentMap (𝓡 3) I Ψ (v i (s + 1)) = tangentMap (𝓡 3) I Ψ (v i s)
    conv_rhs => rw [show Ψ = Ψ ∘ fun q => q + EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from
      funext fun q => (hΨp q).symm]
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3)
        (fun q => q + EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (ax s) :=
      (differentiableAt_id.add_const _).mdifferentiableAt
    rw [tangentMap_comp_at (v i s) (hΨ.mdifferentiableAt (by simp)) hd]
    refine congrArg _ (Bundle.TotalSpace.ext e (heq_of_eq ?_))
    show _ = mfderiv (𝓡 3) (𝓡 3) _ (ax s) _
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    rfl
  obtain ⟨γ, hγ⟩ := Canon.exists_circleMap_of_periodic hf hfp
  have hcomp : Ψ ∘ Skein.CoreTube.planeMap = b := funext fun p => by
    rw [Function.comp_apply, Skein.CoreTube.planeMap_apply]
    exact hΨb _ rfl
  refine ⟨γ, fun t => ?_⟩
  rw [hγ]
  have key : ∀ (w : ℝ × ℝ) (k : Fin 3), Skein.CoreTube.planeMap w = EuclideanSpace.single k 1 →
      tangentMap (𝓡 3) I Ψ (v (Fin.cast hE.symm k) t) =
        tangentMap 𝓘(ℝ, ℝ × ℝ) I b ⟨(t, 0), w⟩ := fun w k hw => by
    rw [← hcomp, tangentMap_comp_at _ (hΨ.mdifferentiableAt (by simp))
      Skein.CoreTube.planeMap.differentiableAt.mdifferentiableAt]
    refine congrArg _ (Bundle.TotalSpace.ext
      (Skein.CoreTube.planeMap_apply (t, 0)).symm (heq_of_eq ?_))
    show EuclideanSpace.single _ _ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) _ (t, 0) w
    rw [mfderiv_eq_fderiv, Skein.CoreTube.planeMap.fderiv, Fin.cast_cast, Fin.cast_eq_self]
    exact hw.symm
  constructor <;> refine key _ _ ?_ <;> rw [Skein.CoreTube.planeMap_apply] <;> ext j <;>
    fin_cases j <;> simp

end Manifold.OrientedFrameBundle

end
