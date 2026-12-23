import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.StatementNotions.Supercohomology

/-!
# Statement: topological orders with emergent fermions are twisted fermionic gauge theories
-/

open CategoryTheory Bicategory StatementNotions

namespace HigherFusion

/-- **(3+1)-dimensional topological orders with emergent fermions are twisted fermionic gauge
theories.** The point particles of every topological order are `Rep(G, ε)` for a finite
supergroup `(G, ε)`, unique up to isomorphism, and there are emergent fermions exactly when
`ε ≠ 1`. There is a map from triples `(G, ε, ω)`, with `ε ≠ 1` and `ω` a reduced class in the
twisted equivariant supercohomology `SH⁴_{Bℤ/2}(BG)`, to orders with point particles `Rep(G, ε)`
that are centres of fusion 2-categories. It meets every braided equivalence class of such centres
with emergent fermions, and takes two triples to equivalent orders exactly when an isomorphism of
supergroups carries one class to the other.

The reduced classes of the source have coefficients in the spectrum `sW`, which adds to `SH` the
fermionic Witt group as its lowest homotopy group.  A reduced class is an anomaly with a
trivialisation; if the anomaly is zero, as here, this is a class of `BG`, and it counts modulo those
of the point.  Modulo the point `sW` and `SH` have the same classes, and the code has those of `SH`:
see `StatementNotions.exists_productDelooping_modPoint`, where the 4-groupoid `Witt(sVec)` is the space
of `sW` in degree four and classes are added by the tensor product.

Catalogue: qt-thm-w-3-1-d-topological-orders-with-emergent-fermions
First proved or stated (we believe): Lan, Wen (2019), Classification of 3+1D bosonic topological orders (II) (physical argument); Johnson-Freyd (2022), On the classification of topological orders (mathematical proof).
See more: johnson-freyd-classification-topological-orders p.29
Convention: "classified by" is read as the existence of such a map; the source gives no formula for the order of a class, so none is fixed; reduced classes are taken modulo the point, as the orders classified are centres of fusion 2-categories, which have no anomaly. -/
theorem topologicalOrder_emergentFermions_classification :
    (∀ A : TopologicalOrder, ∃ S : FiniteSupergroup.{0}, HasPointParticles ℂ A.monoidal S) ∧
    (∀ (A : TopologicalOrder) (S T : FiniteSupergroup.{0}), HasPointParticles ℂ A.monoidal S →
      HasPointParticles ℂ A.monoidal T → Nonempty (FiniteSupergroup.Iso S T)) ∧
    (∀ (A : TopologicalOrder) (S : FiniteSupergroup.{0}), HasPointParticles ℂ A.monoidal S →
      (HasEmergentFermions ℂ A.monoidal ↔ S.IsFermionic)) ∧
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → SupercohomologyModPoint S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω T hT ω',
        AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ T hT ω').braiding ↔
          ∃ e : FiniteSupergroup.Iso S T,
            SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ ω' = ω :=
  sorry

end HigherFusion
