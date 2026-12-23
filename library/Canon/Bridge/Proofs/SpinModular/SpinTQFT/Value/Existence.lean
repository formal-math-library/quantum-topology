/-
Existence of the spin value of a manifold with a link.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Parities
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.SurgeryGluing
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationUnique

/-!
# Existence of the spin value

A connected closed manifold is a surgery on a link in space, which can be moved so that the new
solid tori avoid a given link; the link is then read in space, and a class twisted on it has
admissible parities about the surgery link.

## Main results

* `Canon.SpinModular.exists_isSpinPairValue`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue)

/-- A connected manifold with a link and a twisted class has a spin value. -/
theorem exists_isSpinPairValue (r : ℕ) (a : ℂˣ) {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (L : FramedLink (𝓡 3) M.carrier)
    (P : Fin L.numComponents → ℂ[X]) {s : OffClass M.orientation L.image}
    (hs : HasTurnValue (1 : ZMod 2) s) (htw : IsTwistedClass s) :
    ∃ z, IsSpinPairValue r a M.orientation L P (fun _ => 1) s z := by
  obtain ⟨F, τ, ψ, σ, hτ, g⟩ := exists_isSurgeryGluing M
  obtain ⟨D, -, g', -, hoff⟩ := g.exists_general_position (n := 0) (σ := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ L
  obtain ⟨R₀, ι₀, hd, hR₀⟩ := g'.exists_reading L hoff
  let R : SpatialFramedLink := Skein.WritheForm.toSpatial R₀
  let ι : Fin L.numComponents ≃ Fin R.numComponents := ι₀
  have hRF : R.IsApart F := fun i j x y e => disjoint_left.1 hd
    (FramedLink.mem_image.2 ⟨i, x, rfl⟩) (mem_iUnion.2 ⟨j, y, e.symm⟩)
  have hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) ((D ∘ ψ) ∘ toSphereThree) (R.toFramedLink.band (ι j) t) :=
    fun j t => hR₀ j t
  obtain ⟨v, hv, hv'⟩ := exists_parities_of_isTwistedClass hτ g' hRF hR hs htw
  exact ⟨_, F, R, hRF, τ, D ∘ ψ, fun i => D ∘ σ i, ι, v, hτ, g', hR, hv, hv', rfl⟩

end Canon.SpinModular

end
