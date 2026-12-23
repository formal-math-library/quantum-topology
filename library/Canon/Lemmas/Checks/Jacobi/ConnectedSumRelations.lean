import Canon.Lemmas.Jacobi.VogelLadderLambda
import Canon.Lemmas.Jacobi.VogelModule

/-!
# The connected sum product and its first relation

The product of `A(∅)conn` is the only bilinear map that sends the classes of two connected graphs to
the class of their connected sum.  With Vogel's element `x₃` the theta graph `p₁` gives the elements
`p₄ = x₃ p₁` and `p₇ = x₃ p₄`, and they satisfy the relation `p₁ p₇ = p₄ ^ 2`.

## Main results

* `Checks.ConnectedSumRelations.existsUnique_connMul`: the characterisation of the product.
* `Checks.ConnectedSumRelations.pOne_mul_pSeven`: the relation.
-/

noncomputable section

namespace Checks.ConnectedSumRelations

open Jacobi Diagram

/-- Linear maps on the connected part agree when they do on the classes of connected graphs. -/
theorem hom_ext {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f g : connSubmodule R Empty →ₗ[R] M}
    (h : ∀ (n : ℕ) (D : Diagram (Fin n) Empty) (hD : D.Connected),
      f ⟨D.cls R, cls_mem_connSubmodule hD⟩ = g ⟨D.cls R, cls_mem_connSubmodule hD⟩) : f = g := by
  refine LinearMap.ext fun ⟨x, hx⟩ => Submodule.span_induction
    (p := fun x hx => f ⟨x, hx⟩ = g ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, D, hD, rfl⟩
    exact (congrArg f (Subtype.ext (cls_fin n D).symm)).trans
      ((h n D hD).trans (congrArg g (Subtype.ext (cls_fin n D))))
  · exact (map_zero f).trans (map_zero g).symm
  · exact fun x y hx hy h h' => (map_add f ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ _ h h').trans (map_add g ⟨x, hx⟩ ⟨y, hy⟩).symm)
  · exact fun r x hx h => (map_smul f r ⟨x, hx⟩).trans
      ((congrArg _ h).trans (map_smul g r ⟨x, hx⟩).symm)

/-- The product of `A(∅; R)conn` is the only bilinear map whose value on the classes of two
connected graphs is the class of their connected sum, whatever the half-edges at which they are
cut. -/
theorem existsUnique_connMul (R : Type*) [CommRing R] [Invertible (2 : R)] :
    ∃! B : connSubmodule R Empty →ₗ[R] connSubmodule R Empty →ₗ[R] connSubmodule R Empty,
      ∀ (n m : ℕ) (D : Diagram (Fin n) Empty) (E : Diagram (Fin m) Empty) (hD : D.Connected)
        (hE : E.Connected) (x : HalfEdge (Fin n) Empty) (y : HalfEdge (Fin m) Empty),
        (B ⟨D.cls R, cls_mem_connSubmodule hD⟩ ⟨E.cls R, cls_mem_connSubmodule hE⟩ :
            Space R Empty) =
          Space.relabelLegs R (Equiv.sumEmpty Empty Empty) ((D.connSum E x y).cls R) := by
  refine ⟨connMul R, fun n m D E hD hE x y => connMul_cls R hD hE x y, fun B hB => ?_⟩
  refine hom_ext fun n D hD => hom_ext fun m E hE => Subtype.ext ?_
  obtain ⟨x⟩ := hD.nonempty_halfEdge
  obtain ⟨y⟩ := hE.nonempty_halfEdge
  exact (hB n m D E hD hE x y).trans (connMul_cls R hD hE x y).symm

/-- An element of Vogel's algebra on the connected part. -/
def actConn (u : Lambda) (a : connSubmodule ℚ Empty) : connSubmodule ℚ Empty :=
  ⟨Lambda.act Empty u a, Lambda.act_mem_conn (L := Empty) u (a : Space ℚ Empty)⟩

/-- Vogel's element `x₃`. -/
def xThree : Lambda := ⟨vogelX 3, vogelX_mem_lambda 3⟩

/-- The theta graph `p₁`. -/
def pOne : connSubmodule ℚ Empty := ⟨theta.cls ℚ, cls_mem_connSubmodule theta_connected⟩

/-- The element `p₄ = x₃ p₁`. -/
def pFour : connSubmodule ℚ Empty := actConn xThree pOne

/-- The element `p₇ = x₃ p₄`. -/
def pSeven : connSubmodule ℚ Empty := actConn xThree pFour

/-- An element of Vogel's algebra passes from one factor to the other. -/
theorem connMul_actConn (u : Lambda) (a b : connSubmodule ℚ Empty) :
    connMul ℚ a (actConn u b) = connMul ℚ (actConn u a) b :=
  Subtype.ext ((Lambda.act_connSumMap_right u a b).symm.trans (Lambda.act_connSumMap u a b))

/-- **The relation `p₁ p₇ = p₄ ^ 2`.** -/
theorem pOne_mul_pSeven : pOne * pSeven = pFour * pFour :=
  connMul_actConn xThree pOne pFour

end Checks.ConnectedSumRelations
