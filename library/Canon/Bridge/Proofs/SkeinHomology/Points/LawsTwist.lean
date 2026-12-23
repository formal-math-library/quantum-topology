/-
The full turn of a disc on points at families of planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.FirstPlane

/-!
# The full turn acts as the twist

Along the full turn of the first disc of a family, the point in the first plane turns once about
itself and the other points stand still. Hence the transport of points along this motion is the
twist of the first colour placed inside the first plane.

## Main statements

* `RibbonGraphB.transportMotion_fullTurn`: the law of the twist for the values of points.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace RibbonGraphB

universe w zM uS

variable {τ : ℝ → ℝ} (hτ : IsMotionTime τ)

include hτ in
/-- The centre of a fully turning disc traces framed points. -/
theorem isFramePath_fullTurn (r : ℕ) :
    IsFramePath (discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock) where
  contDiff _ := contDiff_configFrame (a := fun _ => (0 : ℂ))
    (w := fun t => Complex.exp (((2 * Real.pi * τ t : ℝ) : ℂ) * Complex.I)) contDiff_const
    ((contDiff_exp_ofReal_mul_I _).comp hτ.contDiff) fun _ => by simp
  snd_ne_zero t _ i h0 := by
    have h := congrArg Prod.snd (fullTurn_frames hτ r t)
    rw [Subsingleton.elim i 0] at h0
    rw [h0, eq_comm, Prod.mk_eq_zero] at h
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * τ t), h.1, h.2]
  injective _ _ := Function.injective_of_subsingleton _
  bottom i := hτ.bottom.mono fun t h => by
    have e : hτ.clock t = hτ.clock 0 := Subtype.ext (h.trans hτ.bottom.self_of_nhds.symm)
    simp only [discFrames, e]
  top i := hτ.top.mono fun t h => by
    have e : hτ.clock t = hτ.clock 1 := Subtype.ext (h.trans hτ.top.self_of_nhds.symm)
    simp only [discFrames, e]

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C]

omit [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
include hτ in
/-- A point at the centre is where the full turn starts and ends. -/
theorem pts_fullTurn (r : ℕ) (a : C) {t : ℝ} (ht : τ t = 0 ∨ τ t = 1) :
    (SkeinCat.rowBoundary (SkeinCat.pointRow a)).pts = framedPoints
      (discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock · t) fun _ => a := by
  rw [SkeinCat.pts_rowBoundary_configFrame]
  refine congrArg (framedPoints · _) (funext fun i => ?_)
  rcases ht with ht | ht <;>
    simp [discFrames, Canon.DiscMotion.fullTurn, ht, Complex.exp_two_pi_mul_I]

variable (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U) {r : ℕ}

/-- **The full turn acts as the twist.** -/
theorem transportMotion_fullTurn (e : TamePlanes S (r + 1)) (a : C) (T : Fin r → C) :
    DiscSystem.Value.transportMotion (pointsValue k θ hθ hι) (Canon.DiscMotion.fullTurn r) e
        ((DiscSystem.smooth S).fullTurn_zero e) ((DiscSystem.smooth S).fullTurn_one e)
        (Fin.cons a T) =
      DiscSystem.Value.mapIso (pointsValue k θ hθ hι) e
        (Canon.DiscTuple.consIso (θ.app a) T) := by
  have hτ := isMotionTime_smoothStep (p := 1 / 3) (q := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  have hA := pts_fullTurn hτ r a (.inl hτ.bottom.self_of_nhds)
  have hB := pts_fullTurn hτ r a (.inr hτ.top.self_of_nhds)
  refine Iso.ext (Arrow.mk_injective _ _ (((arrow_mk_transportMotion k θ hθ hι
    (isSmoothMotion_fullTurn r) e _ _ hτ (Fin.cons a T) (f := fun _ : Fin 1 => 0)
    (Function.injective_of_subsingleton _) (fun i => ?_) (o := Fin.succ) (fun _ _ => Iff.rfl)
    (fun q t => ⟨rfl, ?_⟩) (isFramePath_fullTurn hτ r) hA hB).trans
      (congrArg (fun φ => Arrow.mk ((firstPlane k θ hθ hι e T).map φ))
        (SkeinCat.pointCoupon_map_twist_fullTurn hτ k θ hθ r a _ hA hB)).symm).trans
      (arrow_mk_mapIso_consIso k θ hθ hι e (θ.app a) T).symm))
  · simp [Canon.DiscMotion.fullTurn]
  · simp [Canon.DiscMotion.fullTurn]

end RibbonGraphB

end
