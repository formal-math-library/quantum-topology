/-
The associated graded ring of the integral group ring of a group, for the filtration by the
powers of the augmentation ideal.
-/
import Canon.Algebra.AugmentationIdeal
import Canon.Lemmas.GroupAlgebra.Augmentation
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.NoncommRing

/-!
# The associated graded ring of the augmentation filtration

Let `G` be a group, `ℤG` its integral group ring and `JG` the augmentation ideal of `ℤG`
(`MonoidAlgebra.augmentationIdealB ℤ G`).  The powers of `JG` form a descending filtration
`ℤG = J⁰G ⊇ J¹G ⊇ J²G ⊇ ⋯` of the group ring, and the product of `ℤG` carries `JᵃG × JᵇG` into
`Jᵃ⁺ᵇG`.

## Main definitions

* `Group.augmentationPow G k`: the power `JᵏG`, an ideal of `ℤG`.
* `Group.augmentationGraded.piece G k`: the abelian group `A_k(G) = JᵏG / Jᵏ⁺¹G`.
* `Group.augmentationGraded G`: the graded ring structure on the family `A_k(G)`, in which
  the product of the classes of `x ∈ JᵃG` and `y ∈ JᵇG` is the class of `xy` in `A_(a+b)(G)`.
  It is an instance, so that the direct sum `⨁ k, A_k(G)` is a ring, the associated graded
  ring `A(G)`.
-/

open MonoidAlgebra

namespace Group

variable (G : Type*) [Group G]

/-- The `k`-th power `JᵏG` of the augmentation ideal `JG` of the integral group ring `ℤG`;
`J⁰G` is the whole ring. -/
noncomputable abbrev augmentationPow (k : ℕ) : Ideal (MonoidAlgebra ℤ G) :=
  augmentationIdealB ℤ G ^ k

/-- The abelian group `A_k(G) = JᵏG / Jᵏ⁺¹G`: the quotient of the `k`-th power of the
augmentation ideal of `ℤG` by the next power. -/
abbrev augmentationGraded.piece (k : ℕ) : Type _ :=
  ↥(augmentationPow G k) ⧸
    Submodule.comap (Submodule.subtype (augmentationPow G k)) (augmentationPow G (k + 1))

/-- The addition of classes on `A_k(G)`, the one of a quotient of abelian groups. -/
noncomputable instance augmentationGraded.piece.instAddCommGroup (k : ℕ) :
    AddCommGroup (augmentationGraded.piece G k) :=
  Submodule.Quotient.addCommGroup _

variable {G}

/-- The product of an element of `JᵃG` and an element of `JᵇG` lies in `JᶜG` for every
`c ≤ a + b`. -/
theorem mul_mem_augmentationPow {a b c : ℕ} {x y : MonoidAlgebra ℤ G}
    (hx : x ∈ augmentationPow G a) (hy : y ∈ augmentationPow G b) (h : c ≤ a + b) :
    x * y ∈ augmentationPow G c :=
  Ideal.pow_le_pow_right h <| by
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hx hy

/-- The product of the group ring, from `JᵃG × JᵇG` to `Jᵃ⁺ᵇG`. -/
noncomputable def augmentationPowMul {a b : ℕ} (x : ↥(augmentationPow G a))
    (y : ↥(augmentationPow G b)) : ↥(augmentationPow G (a + b)) :=
  ⟨x.1 * y.1, mul_mem_augmentationPow x.2 y.2 le_rfl⟩

/-- The product `A_a(G) × A_b(G) → A_(a+b)(G)` induced by the product of the group ring: the
classes of `x ∈ JᵃG` and `y ∈ JᵇG` are sent to the class of `xy`. -/
noncomputable def augmentationGraded.mul {a b : ℕ} :
    augmentationGraded.piece G a → augmentationGraded.piece G b →
      augmentationGraded.piece G (a + b) :=
  Quotient.map₂ augmentationPowMul fun x x' hx y y' hy => by
    have hx' := (Submodule.quotientRel_def _).1 hx
    have hy' := (Submodule.quotientRel_def _).1 hy
    rw [Submodule.mem_comap] at hx' hy'
    refine (Submodule.quotientRel_def _).2 ?_
    have h : ((augmentationPowMul x y - augmentationPowMul x' y' : ↥(augmentationPow G (a + b))) :
        MonoidAlgebra ℤ G) = (x.1 - x'.1) * y.1 + x'.1 * (y.1 - y'.1) := by
      change x.1 * y.1 - x'.1 * y'.1 = _
      noncomm_ring
    rw [Submodule.mem_comap, Submodule.subtype_apply, h]
    exact add_mem (mul_mem_augmentationPow hx' y.2 (by omega))
      (mul_mem_augmentationPow x'.2 hy' (by omega))

/-- The class of `1` in `A_0(G) = ℤG / JG`. -/
noncomputable def augmentationGraded.one : augmentationGraded.piece G 0 :=
  Submodule.Quotient.mk
    ⟨1, by rw [augmentationPow, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩

/-- The products of classes, as the homogeneous multiplication of the family `A_k(G)`. -/
noncomputable instance augmentationGraded.instGMul :
    GradedMonoid.GMul (augmentationGraded.piece G) :=
  ⟨augmentationGraded.mul⟩

/-- The class of `1`, as the homogeneous unit of the family `A_k(G)`. -/
noncomputable instance augmentationGraded.instGOne :
    GradedMonoid.GOne (augmentationGraded.piece G) :=
  ⟨augmentationGraded.one⟩

/-- Two classes of the same element of the group ring, in degrees that are equal, are equal as
homogeneous elements. -/
theorem augmentationGraded.mk_eq_mk {m n : ℕ} (h : m = n) {x : ↥(augmentationPow G m)}
    {y : ↥(augmentationPow G n)} (hxy : x.1 = y.1) :
    (⟨m, Submodule.Quotient.mk x⟩ : GradedMonoid (augmentationGraded.piece G)) =
      ⟨n, Submodule.Quotient.mk y⟩ := by
  subst h
  rw [Subtype.ext hxy]

variable (G)

/-- The **associated graded ring** `A(G)` of the integral group ring `ℤG` of a group `G`, for
the filtration by the powers of the augmentation ideal `JG`, given as the structure of a graded
ring on the family of abelian groups `A_k(G) = JᵏG / Jᵏ⁺¹G`, `k ≥ 0`: the product of the class
of `x ∈ JᵃG` and the class of `y ∈ JᵇG` is the class of `xy` in `A_(a+b)(G)`, and the unit is
the class of `1` in `A_0(G) = ℤG / JG`.  The ring `A(G)` is the direct sum `⨁ k, A_k(G)` with
the multiplication that Mathlib's `DirectSum.ring` derives from this structure, the bilinear
extension of the products of classes; as every ring it is an algebra over the integers.

See more: cdm-vassiliev-book p.351
See more: cdm-vassiliev-book p.350
Convention: the augmentation ideal is `MonoidAlgebra.augmentationIdealB ℤ G`, the kernel of the ring homomorphism from `ℤG` to `ℤ` sending every element of `G` to `1`; the graded algebra is given in Mathlib's form of a `DirectSum.GRing` structure on the family of the quotients, of which the direct sum is the graded ring. -/
noncomputable instance augmentationGraded : DirectSum.GRing (augmentationGraded.piece G) where
  mul_zero a := by
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_zero x.1))
  zero_mul b := by
    induction b using Submodule.Quotient.induction_on with | H y => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (zero_mul y.1))
  mul_add a b c := by
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    induction b using Submodule.Quotient.induction_on with | H y => ?_
    induction c using Submodule.Quotient.induction_on with | H z => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_add x.1 y.1 z.1))
  add_mul a b c := by
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    induction b using Submodule.Quotient.induction_on with | H y => ?_
    induction c using Submodule.Quotient.induction_on with | H z => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (add_mul x.1 y.1 z.1))
  one_mul := by
    rintro ⟨i, a⟩
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    exact augmentationGraded.mk_eq_mk (zero_add i) (one_mul x.1)
  mul_one := by
    rintro ⟨i, a⟩
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    exact augmentationGraded.mk_eq_mk (add_zero i) (mul_one x.1)
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    induction b using Submodule.Quotient.induction_on with | H y => ?_
    induction c using Submodule.Quotient.induction_on with | H z => ?_
    exact augmentationGraded.mk_eq_mk (add_assoc i j l) (mul_assoc x.1 y.1 z.1)
  natCast n := n • (augmentationGraded.one : augmentationGraded.piece G 0)
  natCast_zero := zero_nsmul (augmentationGraded.one : augmentationGraded.piece G 0)
  natCast_succ n := succ_nsmul (augmentationGraded.one : augmentationGraded.piece G 0) n
  intCast z := z • (augmentationGraded.one : augmentationGraded.piece G 0)
  intCast_ofNat n := natCast_zsmul (augmentationGraded.one : augmentationGraded.piece G 0) n
  intCast_negSucc_ofNat n := negSucc_zsmul (augmentationGraded.one : augmentationGraded.piece G 0) n

end Group
