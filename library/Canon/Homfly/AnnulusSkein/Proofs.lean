/-
The skein of the annulus is a commutative algebra: proof.
-/
import Canon.Homfly.AnnulusSkein.Statements
import Canon.Lemmas.FurtherTheory.AnnulusSkein.LocalRelations
import Canon.Lemmas.Homfly.CrossingCurlPush

/-!
# The skein algebra of the annulus: proof

* `Homfly.Annulus.exists_mul_comm_proved`.
-/

noncomputable section

namespace Homfly.Annulus

/-- The skein algebra of the annulus is associative, unital and commutative.

Route: the source takes the product for granted and calls the algebra evidently commutative, since
diagrams in concentric annuli can be moved past one another; here this is spelt out.  The product
is well defined on isotopy classes and carries each crossing or curl relation in either factor to
one of the same kind (`Homfly.CrossingCurlSkein.stackMap`).  Associativity and the unit are radial
isotopies (`Homfly.Annulus.mk_stack_assoc`, `Homfly.Annulus.mk_stack_empty`); commutativity is
the exchange of the halves after separating the heights (`Homfly.Annulus.mk_stack_comm`).
The two relations hold in the skein as they generate its relations
(`FurtherTheory.mk_crossingTriple`, `FurtherTheory.mk_curlInsertion`).
Departures: diagrams are framed links in the thickened annulus, so the moves are isotopies
there. -/
theorem exists_mul_comm_proved (R : Type*) [CommRing R] (x v : Rˣ) (z : R) :
    (∀ Dp Dm D₀ : ClosedLink region, FurtherTheory.IsCrossingTriple Dp Dm D₀ →
      (↑x⁻¹ : R) • CrossingCurlSkein.mk x v z Dp - (x : R) • CrossingCurlSkein.mk x v z Dm =
        z • CrossingCurlSkein.mk x v z D₀) ∧
    (∀ D D' : ClosedLink region, FurtherTheory.IsCurlInsertion D D' →
      CrossingCurlSkein.mk x v z D' = ((x : R) * ↑v⁻¹) • CrossingCurlSkein.mk x v z D) ∧
    ∃ μ : CrossingCurlSkein region x v z →ₗ[R]
        CrossingCurlSkein region x v z →ₗ[R] CrossingCurlSkein region x v z,
      (∀ D₁ D₂ : ClosedLink region,
        μ (CrossingCurlSkein.mk x v z D₁) (CrossingCurlSkein.mk x v z D₂) =
          CrossingCurlSkein.mk x v z (stack D₁ D₂)) ∧
      (∀ a b c, μ (μ a b) c = μ a (μ b c)) ∧
      (∀ a, μ (CrossingCurlSkein.mk x v z (ClosedLink.empty region)) a = a ∧
        μ a (CrossingCurlSkein.mk x v z (ClosedLink.empty region)) = a) ∧
      ∀ a b, μ a b = μ b a :=
  ⟨fun _ _ _ h => FurtherTheory.mk_crossingTriple h, fun _ _ h => FurtherTheory.mk_curlInsertion h,
    CrossingCurlSkein.stackMap x v z, CrossingCurlSkein.stackMap_mk x v z,
    CrossingCurlSkein.stackMap_assoc,
    fun a => ⟨CrossingCurlSkein.stackMap_empty a,
      (CrossingCurlSkein.stackMap_comm a _).trans (CrossingCurlSkein.stackMap_empty a)⟩,
    CrossingCurlSkein.stackMap_comm⟩

end Homfly.Annulus
