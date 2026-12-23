import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Mathlib.RingTheory.Bialgebra.Equiv

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- A Chevalley involution of the split reductive group `G` with maximal torus `T`: a
group-scheme automorphism `θ` of `G` (a bialgebra automorphism of `H = k[G]`) which is an
involution and inverts `T` (`T ↪ G ∘ inv = θ ∘ (T ↪ G)`, i.e. `χ ↦ -χ` on `X = X*(T)`).
It then carries every root subgroup `U_α` onto `U_{-α}` (a consequence, not a law).

See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §0.1.1, p. 5.
Catalogue: rt-def-chevalley-involution-5, rt-def-chevalley-involution-2. -/
structure IsChevalleyInvolution (θ : H ≃ₐc[k] H) : Prop where
  /-- `θ` is an involution. -/
  involutive : ∀ h, θ (θ h) = h
  /-- `θ` inverts the maximal torus: `χ ↦ -χ` on `k[X]`. -/
  torus_comp : (G.torus : H →ₐ[k] AddMonoidAlgebra k X).comp (θ : H →ₐ[k] H) =
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) :
      AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X).comp (G.torus : H →ₐ[k] _)

end HopfAlgebra.SplitReductiveGroup
