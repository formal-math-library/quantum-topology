import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedLocal
import Canon.Lemmas.InfinityCat.LocalTrivialFibration

/-!
# Affine prestacks and their self-intersections are Postnikov local

When dg algebras model animated algebras, affine prestacks are Postnikov local, and so is a left
fibration linked by trivial fibrations over animated algebras to the fibre product by paths with
itself of a point of one.

## Main results

* `DerivedGeometry.isPostnikovLocal_spec`: affine prestacks.
* `DerivedGeometry.IsPostnikovLocal.of_trivialSpan`: transport along spans of trivial fibrations.
* `DerivedGeometry.isPostnikovLocal_of_trivialSpan_spec`: self-intersections of points of affine
  prestacks.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Affine prestacks are Postnikov local.** -/
theorem isPostnikovLocal_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : IsPostnikovLocal (Prestack.Spec A).1 where
  tower _ hB _ :=
    ⟨Prestack.isLocalAlong_postnikovCone_spec hT A hB, fun n =>
      Prestack.isLocalAlong_squareCone_spec hT A (postnikov_connective hB (n + 1)) _⟩
  split T _ _ N _ _ _ _ _ _ m :=
    Prestack.isLocalAlong_squareCone_spec hT A
      (fun i hi => squareZeroShift_connective k T N (Int.natCast_nonneg m) i hi) _

/-- Postnikov locality passes along a span of trivial fibrations over animated algebras. -/
theorem IsPostnikovLocal.of_trivialSpan {P X Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (p : P ⟶ X) (q : P ⟶ Y) (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.left)
    (hq : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q.left) (h : IsPostnikovLocal Y) :
    IsPostnikovLocal X where
  tower A hA hs :=
    ⟨(isLocalAlong_iff_of_rlp p hX hp _).1
      ((isLocalAlong_iff_of_rlp q hY hq _).2 (h.tower A hA hs).1), fun n =>
      (isLocalAlong_iff_of_rlp p hX hp _).1
        ((isLocalAlong_iff_of_rlp q hY hq _).2 ((h.tower A hA hs).2 n))⟩
  split T _ _ N _ _ _ _ _ _ m :=
    (isLocalAlong_iff_of_rlp p hX hp _).1
      ((isLocalAlong_iff_of_rlp q hY hq _).2 (h.split T N m))

/-- A left fibration linked by trivial fibrations to the fibre product by paths with itself of a
point of an affine prestack is Postnikov local. -/
theorem isPostnikovLocal_of_trivialSpan_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X T : Over (animatedAlgebras k : SSet.{u + 1})} (hX : leftFibrations X.hom)
    (hT' : leftFibrations T.hom) (hlT : IsPostnikovLocal T)
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (o : T ⟶ (Prestack.Spec A).1)
    (h : ∃ (P : Over (animatedAlgebras k : SSet.{u + 1})) (p : P ⟶ X)
      (q : P ⟶ InfinityCat.pathFibreProduct o o),
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q.left) :
    IsPostnikovLocal X := by
  obtain ⟨P, p, q, hp, hq⟩ := h
  exact IsPostnikovLocal.of_trivialSpan p q hX
    (pathFibreProduct.leftFibrations_hom o o hT' hT' (Prestack.Spec A).2) hp hq
    (IsPostnikovLocal.pathFibreProduct hT' hT' (Prestack.Spec A).2 hlT hlT
      (isPostnikovLocal_spec hT A) o o)

end DerivedGeometry

end
