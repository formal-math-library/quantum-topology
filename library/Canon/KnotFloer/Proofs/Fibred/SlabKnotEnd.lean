/-
The knot end that a flow of a thin cut of the exterior gives over the slab of the surface.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.KnotEnd
import Canon.KnotFloer.Proofs.Fibred.SlabFlow

/-!
# The knot end of a flow of a cut exterior

A flow with an isolated state on a thin cut of the exterior with two meridians as sutures passes
over the slab of the surface and back along the fingers to a knot end, by a transfer whose states
avoid the middle fibres.  When the flow has no zeros, the carried empty state is the only state of
the knot end that avoids them.

## Main results

* `FarFloer.FibredDetection.exists_slabKnotEnd`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

open SideFlow (mid)

variable {k : Canon.Knot} {F : SeifertSurface k.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E E₁ : Piece SphereThree} {φ : SphereThree → ℂ}

/-- **The knot end over the slab.**  A flow with an isolated state on a cut of the meridian
exterior has a transfer to the flow of a knot end with images off the middle fibres; if it has no
zeros, the image of the isolated state is the only state there off them. -/
theorem exists_slabKnotEnd (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re)
    (hsheet : E₁.IsSheet φ) {ε : ℝ} (hadm : E₁.IsAdmissibleWidth φ ε)
    (F₁ : SideFlow sphereFlowOrientation (E₁.cutHeight φ ε) (E₁.cutSign φ))
    {x : Set SphereThree} (hx : F₁.IsIsolated x) :
    ∃ (C : KnotEnd k E φ τ) (f : Set SphereThree → Set SphereThree),
      IsTransfer F₁ C.exteriorFlow f ∧
      (∀ w, F₁.IsState w → ∀ z,
        Disjoint (f w) (C.exteriorFlow.connection (C.lo (mid z)) (C.hi (mid z)))) ∧
      (F₁.size = 0 → ∀ y, C.exteriorFlow.IsState y →
        (∀ z, Disjoint y (C.exteriorFlow.connection (C.lo (mid z)) (C.hi (mid z)))) → y = f x) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨S, m, G₀, F₂, l₁, l₂, c, g, U, hend, ht, hg', hav, hone, hmid, hr, hU, hU0, hU1⟩ :=
    exists_slabFlow_avoiding hX hh hsign hsheet hadm F₁
  -- back along the fingers to a knot end
  obtain ⟨L, Tb, hL, hTpos, hTeq, hside⟩ := hX.exists_isExteriorSide_rev
  obtain ⟨e, hec, -, he0, -, he1, heside, hesign⟩ :=
    hU.exists_back sphereFlowOrientation (s := fun x => E₁.sign x / 2)
      (fun x _ => by rw [hU0]; constructor <;> constructor <;> intro h <;> linarith)
      isClosed_empty (fun x hx => hx.elim)
  rw [hU1] at hesign
  simp only [hh] at heside hesign
  let C : KnotEnd k E φ τ :=
    { link := L
      tube := Tb
      carrier_eq := hL
      preservesOrientation := by
        rw [sphereFlowOrientation, ofOther_sphere]
        exact hTpos
      tube_eq := hTeq
      sign := fun y => E₁.sign y / 2
      isExteriorSide := hh ▸ hside E₁ hh hsign
      transverse_sign := surjective_mfderiv_half_sign hh
      endSign := S
      contMDiff_endSign := hend
      transverse_endSign := ht
      cutSize := m
      sheetFlow := G₀
      flow := F₂
      lo := l₁
      hi := l₂
      state := g x
      isolated := hg'.isIsolated hx
      avoids := hav x hx.1
      middle_connected := hmid
      angle := c
      reading := hr
      motion := e
      continuous_motion := hec
      motion_zero := he0
      preserves_motion := he1
      motion_side := heside
      sign_motion := hesign }
  have hinj : Injective (C.motion 1 : SphereThree → SphereThree) := (C.motion 1).injective
  have hcarry : IsTransfer C.flow C.exteriorFlow (C.motion 1 '' ·) := by
    unfold KnotEnd.exteriorFlow SideFlow.carry
    exact (isTransfer_ofEdge _ _ _ _ _ _).comp
      (isTransfer_map C.flow (C.motion 1) C.preserves_motion _ _)
  refine ⟨C, (C.motion 1 '' ·) ∘ g, hcarry.comp hg', fun w hw z => ?_, fun h0 y hy hav' => ?_⟩
  · rw [C.connection_exteriorFlow]
    exact (disjoint_image_iff hinj).2 (hav w hw z)
  obtain ⟨y, rfl⟩ := (C.motion 1).surjective.image_surjective y
  unfold KnotEnd.exteriorFlow SideFlow.carry at hy
  refine congrArg (C.motion 1 '' ·) (hone h0 x hx.1 y
    ((SideFlow.isState_map_iff _ _ _ _ _).1 ((SideFlow.isState_ofEdge_iff _ _ _ _ _ _).1 hy))
    fun z => ?_)
  have h := hav' z
  rw [C.connection_exteriorFlow] at h
  exact (disjoint_image_iff hinj).1 h

end FarFloer.FibredDetection

end
