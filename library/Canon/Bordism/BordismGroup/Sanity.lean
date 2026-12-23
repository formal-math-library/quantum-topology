/-
Tests for the oriented bordism group.
-/
import Canon.Bordism.BordismGroup
import Canon.Bordism.Category
import Canon.Bordism.TwoDim
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SignedCount
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.IntervalBordism

/-!
# Tests for `Canon.Bordism.BordismGroup`

The classes: two manifolds have the same class exactly when they are cobordant, equivalently
when the bordism category has a morphism between them; being cobordant is an equivalence
relation; every element of the group is the class of a manifold; the group is isomorphic to the
set of classes of manifolds under the relation of being cobordant, with the sum induced by the
disjoint union.

The group law: the class of a disjoint union is the sum of the classes, the class of the empty
manifold is zero, and the class of a manifold with the opposite orientation is the opposite.

The group `Ω_0`: the signed count of points is an isomorphism onto the integers; the positive
point has a class that is not zero, is not the class of the negative point and is not of order
two, while the positive and the negative point together have class zero.

The group `Ω_1`: the circle bounds a disc, so its class is zero.
-/

namespace BordismB.BordismGroupSanity

open CategoryTheory ClosedOrientedManifold

variable {d : ℕ}

/-! ### The classes -/

/-- Two closed oriented manifolds have the same class exactly when they are cobordant. -/
theorem mk_eq_mk_iff {M N : ClosedOrientedManifold d} :
    BordismGroup.mk M = BordismGroup.mk N ↔ Nonempty (BordismB M N) :=
  BordismGroup.mk_eq_mk_iff

/-- Two closed oriented manifolds have the same class exactly when the bordism category has a
morphism from one to the other. -/
theorem mk_eq_mk_iff_nonempty_hom {M N : ClosedOrientedManifold d} :
    BordismGroup.mk M = BordismGroup.mk N ↔ Nonempty (M ⟶ N) :=
  BordismGroup.mk_eq_mk_iff.trans
    ⟨fun h => h.map Hom.mk, fun h => h.elim fun f => (Hom.exists_rep f).elim fun W _ => ⟨W⟩⟩

/-- Being cobordant is an equivalence relation on closed oriented manifolds. -/
theorem equivalence_nonempty_bordism :
    Equivalence fun M N : ClosedOrientedManifold d => Nonempty (BordismB M N) :=
  ⟨nonempty_bordism_refl, nonempty_bordism_symm, nonempty_bordism_trans⟩

/-- Every element of the oriented bordism group is the class of a closed oriented manifold. -/
theorem exists_eq_mk (x : BordismGroup d) :
    ∃ M : ClosedOrientedManifold d, x = BordismGroup.mk M :=
  BordismGroup.exists_eq_mk x

/-- The oriented bordism group is the set of classes of closed oriented manifolds under the
relation of being cobordant, with the sum induced by the disjoint union: an isomorphism carries
the class of each manifold to its class. -/
theorem exists_addEquiv_cobordismClass (d : ℕ) :
    ∃ e : BordismGroup d ≃+ CobordismClass d,
      ∀ M : ClosedOrientedManifold d, e (BordismGroup.mk M) = CobordismClass.mk M :=
  ⟨BordismGroup.toCobordismClass d, BordismGroup.toCobordismClass_mk⟩

/-! ### The group law -/

/-- The class of a disjoint union is the sum of the classes. -/
theorem mk_sum (M N : ClosedOrientedManifold d) :
    BordismGroup.mk (M.sum N) = BordismGroup.mk M + BordismGroup.mk N :=
  BordismGroup.mk_sum M N

/-- The class of the empty manifold is zero. -/
theorem mk_empty (d : ℕ) : BordismGroup.mk (ClosedOrientedManifold.empty d) = 0 :=
  BordismGroup.mk_empty d

/-- The class of a manifold with the opposite orientation is the opposite of its class. -/
theorem mk_reverse (M : ClosedOrientedManifold d) :
    BordismGroup.mk M.reverse = -BordismGroup.mk M :=
  BordismGroup.mk_reverse M

/-- A manifold that bounds has class zero. -/
theorem mk_eq_zero_of_bordism {M : ClosedOrientedManifold d}
    (W : BordismB (ClosedOrientedManifold.empty d) M) : BordismGroup.mk M = 0 := by
  rw [← BordismGroup.mk_empty d]
  exact (BordismGroup.mk_eq_mk ⟨W⟩).symm

/-! ### Dimension zero: the signed count of points -/

/-- The signed count of points is an isomorphism from `Ω_0` onto the integers. -/
theorem exists_addEquiv_int :
    ∃ e : BordismGroup 0 ≃+ ℤ,
      ∀ M : ClosedOrientedManifold 0, e (BordismGroup.mk M) = signedCount M := by
  let f : BordismGroup 0 →+ ℤ :=
    BordismGroup.lift signedCount (fun M N h => h.elim fun W => signedCount_eq_of_bordism W)
      signedCount_sum
  have hf : ∀ M : ClosedOrientedManifold 0, f (BordismGroup.mk M) = signedCount M :=
    BordismGroup.lift_mk _ _ _
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun n => ?_⟩
    · obtain ⟨M, rfl⟩ := BordismGroup.exists_eq_mk x
      obtain ⟨N, rfl⟩ := BordismGroup.exists_eq_mk y
      rw [hf, hf] at h
      exact BordismGroup.mk_eq_mk (nonempty_bordism_of_signedCount_eq h)
    · obtain ⟨M, hM⟩ := exists_signedCount_eq n
      exact ⟨BordismGroup.mk M, (hf M).trans hM⟩
  exact ⟨AddEquiv.ofBijective f hbij, hf⟩

/-- The class of the positive point is not zero: a single point does not bound. -/
theorem mk_point_ne_zero : BordismGroup.mk point ≠ 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_int
  intro h
  have h1 := congrArg e h
  rw [he, map_zero, signedCount_point] at h1
  exact absurd h1 (by decide)

/-- The positive and the negative point have different classes. -/
theorem mk_point_ne_mk_negPoint : BordismGroup.mk point ≠ BordismGroup.mk negPoint := by
  obtain ⟨e, he⟩ := exists_addEquiv_int
  intro h
  have h1 := congrArg e h
  rw [he, he, signedCount_point, signedCount_negPoint] at h1
  exact absurd h1 (by decide)

/-- The class of the positive point is not of order two. -/
theorem mk_point_add_mk_point_ne_zero :
    BordismGroup.mk point + BordismGroup.mk point ≠ 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_int
  intro h
  have h1 := congrArg e h
  rw [map_add, he, map_zero, signedCount_point] at h1
  exact absurd h1 (by decide)

/-- The positive and the negative point together bound an interval: their classes add up to
zero. -/
theorem mk_point_add_mk_negPoint : BordismGroup.mk point + BordismGroup.mk negPoint = 0 := by
  have h : BordismGroup.mk negPoint = -BordismGroup.mk point := BordismGroup.mk_reverse point
  rw [h, add_neg_cancel]

/-- The class of the positive point generates `Ω_0`. -/
theorem exists_zsmul_mk_point (x : BordismGroup 0) : ∃ n : ℤ, x = n • BordismGroup.mk point := by
  obtain ⟨e, he⟩ := exists_addEquiv_int
  refine ⟨e x, e.injective ?_⟩
  rw [map_zsmul, he, signedCount_point, smul_eq_mul, mul_one]

/-! ### Dimension one -/

/-- The circle bounds a disc, so its class in `Ω_1` is zero. -/
theorem mk_circle : BordismGroup.mk circle = 0 :=
  mk_eq_zero_of_bordism disc

end BordismB.BordismGroupSanity
