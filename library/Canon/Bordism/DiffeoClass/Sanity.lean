/-
Tests for the classes of closed oriented manifolds.
-/
import Canon.Bordism.Circle
import Canon.Bordism.DiffeoClass
import Canon.Bordism.PositivePoint
import Canon.Bordism.SigmaManifold.Sanity
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Tests for `BordismB.DiffeoClass`

The class remembers the orientation: the positive and the negative point differ, whereas the
circle, which has an orientation-reversing diffeomorphism, equals its reverse.  It remembers the
manifold: a point is not the empty manifold, nor two points.  Disjoint union is commutative,
associative, has the empty manifold as unit and commutes with reversal, which is an involution.
For empty boundary it is the set of classes of manifolds with marked boundary.
-/

namespace BordismB.DiffeoClassSanity

open scoped Manifold ContDiff
open ClosedOrientedManifold (empty)

variable {n : ℕ}

/-- The classes of two manifolds agree exactly when an orientation-preserving diffeomorphism
carries one onto the other. -/
theorem mk_eq_mk_iff_exists (M N : ClosedOrientedManifold n) :
    DiffeoClass.mk M = DiffeoClass.mk N ↔
      ∃ f : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N.carrier, M.orientation.Preserves N.orientation f :=
  DiffeoClass.mk_eq_mk

/-- Every class is the class of a manifold. -/
theorem exists_mk_eq (c : DiffeoClass n) : ∃ M, DiffeoClass.mk M = c :=
  Quotient.exists_rep c

/-- The positive and the negative point have different classes. -/
theorem mk_point_ne_mk_negPoint : DiffeoClass.mk point ≠ DiffeoClass.mk negPoint := by
  intro h
  obtain ⟨f, hf⟩ := DiffeoClass.mk_eq_mk.1 h
  have h1 := Manifold.Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero
    finrank_euclideanSpace_fin (hf (0 : EuclideanSpace ℝ (Fin 0)))
  exact Module.Ray.ne_neg_self _ h1

/-- The class of the reversed positive point is that of the negative point, a different class. -/
theorem reverse_point_ne_point :
    (DiffeoClass.mk point).reverse ≠ DiffeoClass.mk point :=
  fun h => mk_point_ne_mk_negPoint h.symm

/-- The circle and its reverse have the same class. -/
theorem reverse_mk_circle : (DiffeoClass.mk circle).reverse = DiffeoClass.mk circle := by
  let f : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := fun z => z⁻¹
      invFun := fun z => z⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
      contMDiff_invFun := contMDiff_inv (𝓡 1) ∞ }
  have h : circle.orientation.Diffeomorphic circle.reverse.orientation :=
    ⟨f, Surface.reverses_circleOrientation_inv⟩
  exact (DiffeoClass.mk_eq_mk.2 h).symm

/-- A manifold with a point does not have the class of the empty manifold. -/
theorem mk_ne_mk_empty (M : ClosedOrientedManifold n) [Nonempty M.carrier] :
    DiffeoClass.mk M ≠ DiffeoClass.mk (empty n) := by
  intro h
  obtain ⟨f, -⟩ := DiffeoClass.mk_eq_mk.1 h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  exact isEmptyElim (f x)

/-- Two points are not one point. -/
theorem disjointUnion_point_ne_point :
    (DiffeoClass.mk point).disjointUnion (DiffeoClass.mk point) ≠ DiffeoClass.mk point := by
  intro h
  obtain ⟨f, -⟩ := DiffeoClass.mk_eq_mk.1 h
  let z : point.carrier := (0 : EuclideanSpace ℝ (Fin 0))
  have h1 : f (Sum.inl z) = f (Sum.inr z) :=
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  exact Sum.inl_ne_inr (f.injective h1)

/-- Disjoint union is commutative. -/
theorem disjointUnion_comm (a b : DiffeoClass n) : a.disjointUnion b = b.disjointUnion a := by
  induction a using Quotient.ind with
  | _ M =>
    induction b using Quotient.ind with
    | _ N =>
      exact DiffeoClass.mk_eq_mk.2
        ⟨M.sumComm N, ClosedOrientedManifold.preserves_sumComm M N⟩

/-- Disjoint union is associative. -/
theorem disjointUnion_assoc (a b c : DiffeoClass n) :
    (a.disjointUnion b).disjointUnion c = a.disjointUnion (b.disjointUnion c) := by
  induction a using Quotient.ind with
  | _ M =>
    induction b using Quotient.ind with
    | _ N =>
      induction c using Quotient.ind with
      | _ P =>
        exact DiffeoClass.mk_eq_mk.2
          ⟨M.sumAssoc N P, ClosedOrientedManifold.preserves_sumAssoc M N P⟩

/-- The empty manifold is a unit for the disjoint union. -/
theorem disjointUnion_empty (a : DiffeoClass n) :
    a.disjointUnion (DiffeoClass.mk (empty n)) = a := by
  induction a using Quotient.ind with
  | _ M =>
    exact DiffeoClass.mk_eq_mk.2
      ⟨M.sumEmpty, ClosedOrientedManifold.preserves_sumEmpty M⟩

/-- Reversal is an involution. -/
theorem reverse_reverse (a : DiffeoClass n) : a.reverse.reverse = a := by
  induction a using Quotient.ind with
  | _ M => exact congrArg DiffeoClass.mk (ClosedOrientedManifold.reverse_reverse M)

/-- Reversal commutes with the disjoint union. -/
theorem reverse_disjointUnion (a b : DiffeoClass n) :
    (a.disjointUnion b).reverse = a.reverse.disjointUnion b.reverse := by
  induction a using Quotient.ind with
  | _ M =>
    induction b using Quotient.ind with
    | _ N => exact congrArg DiffeoClass.mk (ClosedOrientedManifold.reverse_sum M N)

/-- The classes of the manifolds bounded by the empty manifold are these classes: the case
`S = ∅` of the classes with marked boundary. -/
theorem exists_equiv_class_empty (m : ℕ) :
    ∃ e : DiffeoClass (m + 1) ≃ SigmaManifold.Class (empty m),
      ∀ M : ClosedOrientedManifold (m + 1),
        e (DiffeoClass.mk M) = SigmaManifold.Class.mk (SigmaManifoldSanity.ofClosedManifold M) := by
  refine ⟨Equiv.ofBijective
    (Quotient.lift (fun M => SigmaManifold.Class.mk (SigmaManifoldSanity.ofClosedManifold M))
      fun M N h => (SigmaManifoldSanity.class_ofClosed_eq_iff M N).2 h) ⟨?_, fun c => ?_⟩,
    fun M => rfl⟩
  · rintro ⟨M⟩ ⟨N⟩ h
    exact Quotient.sound ((SigmaManifoldSanity.class_ofClosed_eq_iff M N).1 h)
  · obtain ⟨A, rfl⟩ := SigmaManifoldSanity.exists_class_mk_eq c
    obtain ⟨M, hM⟩ := SigmaManifoldSanity.exists_class_ofClosed_eq A
    exact ⟨DiffeoClass.mk M, hM⟩

end BordismB.DiffeoClassSanity
