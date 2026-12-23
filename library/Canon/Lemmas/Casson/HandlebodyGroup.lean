/-
The fundamental group of a handlebody.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.HandlebodyCrossing

/-!
# The fundamental group of a handlebody

A space homeomorphic to the standard handlebody of genus `g` has a free fundamental group of rank `g`.
-/

namespace Manifold3

open Set

/-- The fundamental group of a space homeomorphic to the standard handlebody of genus `g` is free
of rank `g`. -/
theorem nonempty_freeGroupBasis_of_homeomorph_handlebody {g : ℕ} {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ ↥(handlebody g)) (x : X) :
    Nonempty (FreeGroupBasis (Fin g) (FundamentalGroup X x)) := by
  obtain ⟨φ, -, -⟩ := exists_isHandleCrossing g
  have : PathConnectedSpace ↥(handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  exact ⟨FreeGroupBasis.ofRepr ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (e x) _)).trans φ))⟩

end Manifold3
