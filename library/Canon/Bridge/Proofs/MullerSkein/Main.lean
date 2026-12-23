import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Hom
import Canon.Bridge.Proofs.MullerSkein.Monogon
import Canon.Bridge.Proofs.MullerSkein.SeedBounds.BalancedTrace
import Canon.Bridge.Proofs.MullerSkein.Surjective
import Canon.Bridge.Proofs.MullerSkein.Triple
import Canon.Bridge.Proofs.MullerSkein.Unknot
import Canon.Lemmas.Links5.Proofs.EndShift.Factor

/-!
# The comparison isomorphism of a triangulated marked surface

For every triangulated marked surface with its marked points on the boundary, every commutative
ring and every unit, the class of a link by its lifts gives an isomorphism of the algebra of links
with the skein algebra of marked tangles.  It is injective because the slide of the ends of links
off the marked points factors through it and has a quantum trace.

## Main results

* `Canon.IdealTriangulation.exists_bijective_algHom_liftValue`.
-/

noncomputable section

open scoped Manifold

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface

/-- **The comparison isomorphism**: the class of a link by its lifts is an isomorphism of the
algebra of links of a triangulated marked surface with its skein algebra of marked tangles. -/
theorem exists_bijective_algHom_liftValue {M : MarkedSurface} (TT : IdealTriangulation M)
    (hM : M.BoundaryMarked) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ ψ : MullerAlgebra M R v →ₐ[R] _root_.Skein.MullerSkein
        (_root_.Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2),
      Function.Bijective ψ ∧ ∀ L, ψ (MullerAlgebra.mk R v L) =
        liftValue hM (_root_.Manifold.Orientation.ofOther M.orientation) v L := by
  have hex : HasLiftExchange hM (_root_.Manifold.Orientation.ofOther M.orientation) v :=
    hasLiftExchange hM v
  let ψ := hex.liftHom (fun _ _ _ h => HasLiftExchange.liftValue_kauffman hex h)
    (fun _ _ h => HasLiftExchange.liftValue_unknotRemoval hex h)
    (fun _ h => HasLiftExchange.liftValue_eq_zero_of_hasMonogon hex h)
  have hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hM (_root_.Manifold.Orientation.ofOther M.orientation) v L := hex.liftHom_mk _ _ _
  obtain ⟨⟨B, hB⟩, -⟩ := hM.exists_balancedTrace v TT
  obtain ⟨g, hg⟩ := _root_.Links5.exists_algHom_apply_eq_shiftHom B hM v hψ
  refine ⟨ψ, ⟨.of_comp (f := g) ?_, hex.liftHom_surjective _ _ _
    (exists_mk_eq_smul_liftClass hM _ v)⟩, hψ⟩
  rwa [show g ∘ ψ = B.shiftHom v from funext hg]

end Canon.IdealTriangulation

end
