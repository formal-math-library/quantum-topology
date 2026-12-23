/-
Joining along a collar, lifted to the tame planes of a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedJoining
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.CollarAssociator
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.RoundDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ChartFamilies
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.PostMap

/-!
# Joining along a collar in the tame planes

Attaching a plane along a collar beside planes pushed along it is continuous in the tame topology,
as postcomposition by a smooth map is. Under a map from the planes to discs which is injective and
turns attaching into a joining it lifts that joining, so renumbering, splitting and forgetting
commute with it. Taking discs is one such map, with the joint of the collar.

## Main definitions

* `FactorizationHomology.Bridge.TamePlanes.attach`: attaching along a collar, continuous.
* `FactorizationHomology.Bridge.DiscSystem.JoinLift.ofCollar`: the lift of a joining.
* `FactorizationHomology.Bridge.DiscSystem.patternCollarLift`: the lift of joining by the joint of
  the collar of a gluing pattern.

## Main results

* `FactorizationHomology.Bridge.injective_embeddedDiscs`: planes are determined by their discs.
-/

open Set CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M N : Surface.{u} false} {r : ℕ}

namespace TamePlanes

variable {T : Type*} [TopologicalSpace T]

/-- A tame family of single planes, carried by a morphism, has continuous tangent maps. -/
theorem continuous_planeTangent_comp {F : T → TamePlanes M r} (hF : Continuous F) (h : M ⟶ N)
    (i : Fin r) : Continuous fun t => planeTangent ((F t).planes.1 i ≫ h) := by
  refine ((ContinuousMap.continuous_postcomp ⟨_,
    (Surface.Hom.isEmbedding h).2.contMDiff.continuous_tangentMap (by simp)⟩).comp
      ((continuous_planeTangent i).comp hF)).congr fun t => ?_
  exact ContinuousMap.ext fun q => (planeTangent_comp _ h q).symm

variable (c : Surface.plane.{u} false ⟶ M) (hc : Surface.IsProperAtEnd c)

/-- A plane attached along a collar beside pushed planes, continuously in the tame topology. -/
def attach (r : ℕ) : C(TamePlanes M r, TamePlanes M (r + 1)) where
  toFun g := ⟨joinPlanes c hc g.planes⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 ((continuous_planesInto fun i => ?_).prodMk
      (continuous_pi fun i => ?_))
    · induction i using Fin.cases with
      | zero =>
        exact (contMDiff_embeddedPlane _).continuous.comp continuous_snd
      | succ i =>
        simp only [joinPlanes_succ, embeddedPlane_comp]
        exact (Surface.Hom.toContinuousMap _).continuous.comp
          (continuous_embeddedPlane (T := TamePlanes M r) continuous_planes i)
    · induction i using Fin.cases with
      | zero =>
        exact continuous_const
          (y := planeTangent (Surface.planeProd IncreasingMap.beyond IncreasingMap.id ≫ c))
      | succ i => exact continuous_planeTangent_comp continuous_id _ i

end TamePlanes

variable [BoundarylessManifold M.corners M]

/-- Embedded planes are determined by their discs. -/
theorem injective_embeddedDiscs : Function.Injective (embeddedDiscs M r) := fun g g' h =>
  planesInto_ext fun i z => by
    obtain ⟨w, rfl⟩ := spreadDisc.surjective z
    exact congrArg (fun d : Canon.DiscEmbeddings (surfaceOrientation M) r => d.1 (i, w)) h

namespace DiscSystem

open Canon.DiscConfiguration in
/-- Attaching along a collar lifts a joining to which an injective map of systems from the planes
turns it. -/
def JoinLift.ofCollar {X : Type*} [TopologicalSpace X] {o : Canon.SurfaceOrientation X}
    {φ : Map (smooth M) (disc o)} {J : Canon.DiscJoining o o}
    (c : Surface.plane.{u} false ⟶ M) (hc : Surface.IsProperAtEnd c)
    (hφ : ∀ r, Function.Injective (φ.toMap r))
    (h : ∀ {r : ℕ} (g : TamePlanes M r),
      φ.toMap (r + 1) (TamePlanes.attach c hc r g) = J.join r (φ.toMap r g)) : JoinLift φ J where
  join := TamePlanes.attach c hc
  toMap_join := h
  join_relabel τ y := hφ _ (by simp only [h, φ.toMap_pre]; exact J.join_relabel τ _)
  join_pair y := hφ _ (by simp only [h, φ.toMap_pre]; exact J.join_pair _)
  join_drop y := hφ _ (by simp only [h, φ.toMap_pre]; exact J.join_drop _)

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- Taking discs in the glued pieces, from the tame planes of the surface of a gluing pattern. -/
def smoothPatternMap :
    Map (smooth (GluingPattern.markedInterval.surface.{u} P))
      (disc (ofPattern P).orientation) where
  toMap r := (planesDiscs P r).comp ⟨_, TamePlanes.continuous_planes⟩
  toMap_pre c g := (precomp_planesDiscs P c g.planes).symm

/-- Attaching along the collar of a gluing pattern, as the lift of joining by its joint. -/
def patternCollarLift [LocallyCompactSpace (ofPattern P).Surface] :
    JoinLift (smoothPatternMap.{u} P) (collarJoint P).toDiscJoining :=
  .ofCollar (GluingPattern.collarHom.{u} P) (GluingPattern.isProperAtEnd_collarHom P)
    (fun _ _ _ e => TamePlanes.ext (injective_planesDiscs P e))
    fun g => planesDiscs_joinPlanes P g.planes

end DiscSystem

end FactorizationHomology.Bridge

end
