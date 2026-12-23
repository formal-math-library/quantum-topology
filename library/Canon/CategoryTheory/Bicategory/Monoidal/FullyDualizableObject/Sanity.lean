import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.CategoryTheory.Bicategory.Adjunctible.Sanity
import Canon.Lemmas.Bicategory.FullyDualCompletion
import Canon.Lemmas.Bicategory.OrderedMonoidAdjoints
import Canon.Lemmas.Bicategory.RankOneTwoVect
import Canon.Lemmas.Bicategory.SubsingletonRel
import Canon.Lemmas.Bicategory.SubsingletonRelCo
import Canon.Lemmas.CategoryTheory.Bicategory.OrderedLineModel
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.Morita.FrobeniusDual
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.NNRat.Defs

/-!
# Tests for `CategoryTheory.Bicategory.MonoidalBicategory.IsFullyDualizableObject`

* In every monoidal bicategory `M`: a fully dualizable object is the left object of a dual pair
  whose evaluation and coevaluation are 1-cells of `M^adj`, and conversely; the evaluation and
  the coevaluation have left and right adjoints which again have all adjoints; a dual pair whose
  evaluation and coevaluation are equivalences has a fully dualizable left object; the notion
  agrees with the form that asks for chains of adjoints indexed by the integers. The unit of
  `M`, at which the evaluation ends and the coevaluation begins, satisfies all four equations of
  a monoidal unit.
* In every symmetric monoidal bicategory: the fully dualizable objects are those that complete to
  a fully dual pair.
* In the monoidal bicategory of an ordered monoid an object is fully dualizable exactly when it
  is invertible.  For the nonnegative rationals under multiplication, a symmetric monoidal
  bicategory, `2` is fully dualizable and `0` is not; for the natural numbers under
  multiplication `2` is not.
* For the monotone maps of the natural numbers under composition, `n ↦ 2 * n` and `n ↦ n / 2`
  are left objects of dual pairs and neither is fully dualizable: for the first the coevaluation
  is invertible and the evaluation has no adjoint, for the second the evaluation is invertible
  and the coevaluation has no adjoint.
* In the ordered-line model, which has 2-cells that are not invertible, every integer is fully
  dualizable and the only fully dualizable natural number is `0`.
* In the symmetric monoidal bicategory of 2-vector spaces of rank at most one every object is
  fully dualizable, and the zero object is not invertible: no dual pair on it has an equivalence
  as evaluation.  So full dualizability is weaker than having a dual pair whose evaluation and
  coevaluation are equivalences.
* Adjoints on one side are not enough: among the relations between sets with at most one element,
  a symmetric monoidal bicategory, the empty set has a dual pair whose evaluation has a right
  adjoint and whose coevaluation has a left adjoint, and it is not fully dualizable; with reversed
  inclusions the same holds for left and right exchanged.
* In the symmetric monoidal bicategory of algebras, bimodules and maps of bimodules over a
  commutative ring `k`, the separable algebra `k × ⋯ × k` on any number of factors is fully
  dualizable: evaluation and coevaluation are `k × ⋯ × k` as bimodules through the
  multiplication, adjoint to each other on both sides. On two or more factors, `k` without zero
  divisors, it is not invertible; on at least one it is not equivalent to the zero algebra.
-/

namespace CategoryTheory.Bicategory.MonoidalBicategory.FullyDualizableObjectSanity

open CategoryTheory Bicategory OrderedMonoidGray OrderedMonoidDualPair

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- A fully dualizable object is dualizable: it is the left object of a dual pair. -/
theorem exists_dualPair_of_isFullyDualizableObject {L : B} (h : M.IsFullyDualizableObject L) :
    ∃ P : M.DualPair, P.left = L := by
  obtain ⟨P, hP, -, -⟩ := h
  exact ⟨P, hP⟩

/-- An object `L` is fully dualizable exactly when there is a dual pair with left object `L`
whose evaluation and coevaluation are 1-cells of the bicategory `M^adj`, the adjunctible part
of `M`. -/
theorem isFullyDualizableObject_iff_exists_adjunctiblePart_hom (L : B) :
    M.IsFullyDualizableObject L ↔ ∃ P : M.DualPair, P.left = L ∧
      (∃ e : AdjunctiblePart.of (M.tensorObj P.left P.right) ⟶
        AdjunctiblePart.of M.tensorUnit.unit, e.1 = P.ev) ∧
      ∃ c : AdjunctiblePart.of M.tensorUnit.unit ⟶
        AdjunctiblePart.of (M.tensorObj P.right P.left), c.1 = P.coev := by
  constructor
  · rintro ⟨P, hP, he, hc⟩
    exact ⟨P, hP, ⟨⟨P.ev, he⟩, rfl⟩, ⟨⟨P.coev, hc⟩, rfl⟩⟩
  · rintro ⟨P, hP, ⟨e, he⟩, ⟨c, hc⟩⟩
    exact ⟨P, hP, he ▸ e.2, hc ▸ c.2⟩

/-- A fully dualizable object is the left object of a dual pair whose evaluation and
coevaluation each have a left adjoint and a right adjoint, and these adjoints have all
adjoints. -/
theorem exists_dualPair_exists_adjoints {L : B} (h : M.IsFullyDualizableObject L) :
    ∃ P : M.DualPair, P.left = L ∧
      (∃ l, HasAllAdjoints l ∧ Nonempty (l ⊣ P.ev)) ∧
      (∃ r, HasAllAdjoints r ∧ Nonempty (P.ev ⊣ r)) ∧
      (∃ l, HasAllAdjoints l ∧ Nonempty (l ⊣ P.coev)) ∧
      ∃ r, HasAllAdjoints r ∧ Nonempty (P.coev ⊣ r) := by
  obtain ⟨P, hP, he, hc⟩ := h
  exact ⟨P, hP, AdjunctibleSanity.exists_hasAllAdjoints_leftAdjoint he,
    AdjunctibleSanity.exists_hasAllAdjoints_rightAdjoint he,
    AdjunctibleSanity.exists_hasAllAdjoints_leftAdjoint hc,
    AdjunctibleSanity.exists_hasAllAdjoints_rightAdjoint hc⟩

/-- A dual pair whose evaluation and coevaluation are equivalences has a fully dualizable left
object. -/
theorem isFullyDualizableObject_of_equivalence (P : M.DualPair)
    (e : M.tensorObj P.left P.right ≌ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ≌ M.tensorObj P.right P.left) (he : e.hom = P.ev)
    (hc : c.hom = P.coev) : M.IsFullyDualizableObject P.left := by
  obtain ⟨f, -, hf, -⟩ := AdjunctibleSanity.exists_hom_of_equivalence e
  obtain ⟨g, -, hg, -⟩ := AdjunctibleSanity.exists_hom_of_equivalence c
  exact (isFullyDualizableObject_iff_exists_adjunctiblePart_hom M P.left).2
    ⟨P, rfl, ⟨f, hf.trans he⟩, ⟨g, hg.trans hc⟩⟩

/-- The two forms of full dualizability agree: an object is the left object of a dual pair whose
evaluation and coevaluation have all adjoints exactly when it is the left object of a dual pair
whose evaluation and coevaluation sit in chains of adjoints indexed by the integers. -/
theorem isFullyDualizableObject_iff_adjointChain (L : B) :
    M.IsFullyDualizableObject L ↔ ∃ P : M.DualPair, P.left = L ∧
      (adjointChainClass B).mem P.ev ∧ (adjointChainClass B).mem P.coev := by
  rw [isFullyDualizableObject_iff_exists_adjunctiblePart_hom]
  constructor
  · rintro ⟨P, hP, he, hc⟩
    exact ⟨P, hP, AdjunctibleSanity.exists_hom_iff_mem_adjointChainClass.1 he,
      AdjunctibleSanity.exists_hom_iff_mem_adjointChainClass.1 hc⟩
  · rintro ⟨P, hP, he, hc⟩
    exact ⟨P, hP, AdjunctibleSanity.exists_hom_iff_mem_adjointChainClass.2 he,
      AdjunctibleSanity.exists_hom_iff_mem_adjointChainClass.2 hc⟩

/-- In a monoidal bicategory with duals every object is fully dualizable. -/
theorem isFullyDualizableObject_of_hasDuals (h : M.HasDuals) (L : B) :
    M.IsFullyDualizableObject L := by
  obtain ⟨P, hP⟩ := h.1 L
  exact (isFullyDualizableObject_iff_adjointChain M L).2 ⟨P, hP, h.2.2 P.ev, h.2.2 P.coev⟩

/-- In a symmetric monoidal bicategory an object is fully dualizable exactly when it can be
completed to a fully dual pair. -/
theorem isFullyDualizableObject_iff_fullyDualPair (C : SymMonBicat.{w, v, u}) (L : C.carrier) :
    C.monoidal.IsFullyDualizableObject L ↔
      ∃ P : C.monoidal.FullyDualPair C.symmetric, P.left = L :=
  SymMonBicat.isFullyDualizableObject_iff_exists_fullyDualPair L

end General

section OrderedMonoid

attribute [local instance] monoidalCategory

/-- In the monoidal bicategory of an ordered monoid, an object `a` is fully dualizable exactly
when it is invertible: `a * b = 1` and `b * a = 1` for some `b`. -/
theorem isFullyDualizableObject_bicat_iff {M : Type u} [Monoid M] [PartialOrder M]
    [MulLeftMono M] [MulRightMono M] (a : M) :
    (bicat M).IsFullyDualizableObject ⟨a⟩ ↔ ∃ b, a * b = 1 ∧ b * a = 1 := by
  constructor
  · rintro ⟨P, hP, he, hc⟩
    have h := le_of_dualPair P
    have he' := (hasAllAdjoints_iff P.ev).1 he
    have hc' := (hasAllAdjoints_iff P.coev).1 hc
    rw [hP] at h he' hc'
    exact ⟨P.right.as, le_antisymm h.1 he', le_antisymm hc' h.2⟩
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨dualPair h₁.le h₂.ge, rfl, (hasAllAdjoints_iff _).2 h₁.ge,
      (hasAllAdjoints_iff _).2 h₂.le⟩

/-- The monoidal bicategory of the nonnegative rationals under multiplication is symmetric. -/
noncomputable def symmetricNNRat : SymmetricMonoidalBicategory (bicat ℚ≥0).toTensorAssociator
    (bicat ℚ≥0).pentagonator (bicat ℚ≥0).associahedron (bicat ℚ≥0).tensorUnit
    (bicat ℚ≥0).twoUnitors :=
  symmetric ℚ≥0

/-- In the symmetric monoidal bicategory of the nonnegative rationals under multiplication, the
object `2` is fully dualizable, with dual `1 / 2`. -/
theorem isFullyDualizableObject_nnrat_two : (bicat ℚ≥0).IsFullyDualizableObject ⟨2⟩ :=
  (isFullyDualizableObject_bicat_iff 2).2 ⟨2⁻¹, mul_inv_cancel₀ two_ne_zero,
    inv_mul_cancel₀ two_ne_zero⟩

/-- In the symmetric monoidal bicategory of the nonnegative rationals under multiplication, the
object `0` is not fully dualizable. -/
theorem not_isFullyDualizableObject_nnrat_zero : ¬ (bicat ℚ≥0).IsFullyDualizableObject ⟨0⟩ := by
  rw [isFullyDualizableObject_bicat_iff]
  rintro ⟨b, h, -⟩
  rw [zero_mul] at h
  exact zero_ne_one h

/-- In the monoidal bicategory of the natural numbers under multiplication, the object `2` is
not fully dualizable. -/
theorem not_isFullyDualizableObject_nat_two : ¬ (bicat ℕ).IsFullyDualizableObject ⟨2⟩ := by
  rw [isFullyDualizableObject_bicat_iff]
  rintro ⟨b, h, -⟩
  omega

/-- The unit object of the monoidal bicategory of the monotone maps of the natural numbers under
composition is fully dualizable. -/
theorem isFullyDualizableObject_one : (bicat (ℕ →o ℕ)).IsFullyDualizableObject ⟨1⟩ :=
  (isFullyDualizableObject_bicat_iff 1).2 ⟨1, one_mul 1, one_mul 1⟩

/-- A dualizable object which is not fully dualizable: `n ↦ 2 * n` is the left object of a dual
pair with right object `n ↦ n / 2`, whose coevaluation is invertible, and it is not fully
dualizable, since the evaluation has no adjoint. -/
theorem exists_dualPair_and_not_isFullyDualizableObject_double :
    (∃ P : (bicat (ℕ →o ℕ)).DualPair, P.left = ⟨double⟩ ∧ P.right = ⟨half⟩) ∧
      ¬ (bicat (ℕ →o ℕ)).IsFullyDualizableObject ⟨double⟩ := by
  refine ⟨(exists_dualPair_iff double half).2 ⟨double_mul_half_le, half_mul_double.ge⟩, ?_⟩
  rw [isFullyDualizableObject_bicat_iff]
  rintro ⟨b, h, -⟩
  exact double_mul_ne_one b h

/-- A dualizable object which is not fully dualizable: `n ↦ n / 2` is the left object of a dual
pair with right object `n ↦ 2 * n + 1`, whose evaluation is invertible, and it is not fully
dualizable, since the coevaluation has no adjoint. -/
theorem exists_dualPair_and_not_isFullyDualizableObject_half :
    (∃ P : (bicat (ℕ →o ℕ)).DualPair, P.left = ⟨half⟩ ∧ P.right = ⟨doubleSucc⟩) ∧
      ¬ (bicat (ℕ →o ℕ)).IsFullyDualizableObject ⟨half⟩ := by
  refine ⟨(exists_dualPair_iff half doubleSucc).2
    ⟨half_mul_doubleSucc.le, le_doubleSucc_mul_half⟩, ?_⟩
  rw [isFullyDualizableObject_bicat_iff]
  rintro ⟨b, -, h⟩
  exact mul_half_ne_one b h

end OrderedMonoid

section OrderedLine

open Canon.OrderedLineModel

/-- In the ordered-line model of the integers every object is fully dualizable: the dual of `a`
is `-a`. -/
theorem isFullyDualizableObject_int (a : ℤ) :
    (monoidal ℤ).IsFullyDualizableObject (⟨a⟩ : Pt ℤ) :=
  isFullyDualizable_of_add_eq_zero (add_neg_cancel a)

/-- In the ordered-line model of the natural numbers the only fully dualizable object is the
unit object `0`. -/
theorem isFullyDualizableObject_nat_iff (a : ℕ) :
    (monoidal ℕ).IsFullyDualizableObject (⟨a⟩ : Pt ℕ) ↔ a = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_add_eq_zero_of_isFullyDualizable h
    exact (Nat.add_eq_zero_iff.1 hb).1
  · rintro rfl
    exact isFullyDualizable_zero

end OrderedLine

section RankOneTwoVect

/-- The monoidal bicategory of 2-vector spaces of rank at most one is symmetric. -/
def symmetricRankOneTwoVect :
    SymmetricMonoidalBicategory RankOneTwoVect.monoidal.toTensorAssociator
      RankOneTwoVect.monoidal.pentagonator RankOneTwoVect.monoidal.associahedron
      RankOneTwoVect.monoidal.tensorUnit RankOneTwoVect.monoidal.twoUnitors :=
  RankOneTwoVect.symmetric

/-- In the symmetric monoidal bicategory of 2-vector spaces of rank at most one every object is
fully dualizable: each of the two objects is its own dual, and every 1-cell is left and right
adjoint to its transpose. -/
theorem isFullyDualizableObject_rankOneTwoVect (a : RankOneTwoVect.Obj) :
    RankOneTwoVect.monoidal.IsFullyDualizableObject a := by
  obtain ⟨_ | _⟩ := a
  · exact ⟨RankOneTwoVect.zeroPair, rfl, RankOneTwoVect.hasAllAdjoints _,
      RankOneTwoVect.hasAllAdjoints _⟩
  · exact ⟨RankOneTwoVect.unitPair, rfl, RankOneTwoVect.hasAllAdjoints _,
      RankOneTwoVect.hasAllAdjoints _⟩

/-- A fully dualizable object that is not invertible: among the 2-vector spaces of rank at most
one the zero object is fully dualizable, its tensor product with no object is equivalent to the
unit, and the evaluation of no dual pair on it is an equivalence.  Evaluation and coevaluation
are zero vector spaces, adjoint to each other on both sides with unit and counit the scalar
`0`. -/
theorem isFullyDualizableObject_zero_and_not_mem_equivalenceClass_ev :
    RankOneTwoVect.monoidal.IsFullyDualizableObject ⟨false⟩ ∧
      (∀ R : RankOneTwoVect.Obj, IsEmpty (RankOneTwoVect.monoidal.tensorObj ⟨false⟩ R ≌
        RankOneTwoVect.monoidal.tensorUnit.unit)) ∧
      ∀ P : RankOneTwoVect.monoidal.DualPair, P.left = ⟨false⟩ →
        ¬ (equivalenceClass RankOneTwoVect.Obj).mem P.ev := by
  refine ⟨isFullyDualizableObject_rankOneTwoVect _, fun R => ⟨fun e => ?_⟩, fun P hP h => ?_⟩
  · exact Bool.false_ne_true
      (RankOneTwoVect.rank_eq_of_mem_equivalenceClass ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
  · have hr := RankOneTwoVect.rank_eq_of_mem_equivalenceClass h
    change (P.left.rank && P.right.rank) = true at hr
    rw [hP] at hr
    exact Bool.false_ne_true hr

end RankOneTwoVect

section Relations

open SubsingletonRel

attribute [local instance] rel

/-- An evaluation with a right adjoint and a coevaluation with a left adjoint are not enough: the
empty set has them among the relations between sets with at most one element, and it is not fully
dualizable. -/
theorem exists_adjoints_and_not_isFullyDualizableObject_empty :
    (∃ P : relM.DualPair, P.left = 0 ∧ (∃ r, Nonempty (P.ev ⊣ r)) ∧ ∃ l, Nonempty (l ⊣ P.coev)) ∧
      ¬ relM.IsFullyDualizableObject (0 : ZMod 2) :=
  have h : (1 : ZMod 2) ⊣ emptyPair.coev :=
    { unit := ⟨by decide⟩, counit := ⟨by decide⟩, left_triangle := rfl, right_triangle := rfl }
  ⟨⟨emptyPair, rfl, ⟨_, ⟨emptyAdj⟩⟩, _, ⟨h⟩⟩, not_isFullyDualizableObject_empty⟩

end Relations

section ReversedRelations

open SubsingletonRelCo

attribute [local instance] relCo

/-- Neither are an evaluation with a left adjoint and a coevaluation with a right adjoint, as the
empty set has when the inclusions of relations are reversed. -/
theorem exists_adjoints_and_not_isFullyDualizableObject_empty_reversed :
    (∃ P : relCoM.DualPair, P.left = 0 ∧ (∃ l, Nonempty (l ⊣ P.ev)) ∧ ∃ r, Nonempty (P.coev ⊣ r)) ∧
      ¬ relCoM.IsFullyDualizableObject (0 : ZMod 2) := by
  have h₁ : (1 : ZMod 2) ⊣ emptyPair.ev :=
    { unit := ⟨by decide⟩, counit := ⟨by decide⟩, left_triangle := rfl, right_triangle := rfl }
  have h₂ : emptyPair.coev ⊣ (1 : ZMod 2) :=
    { unit := ⟨by decide⟩, counit := ⟨by decide⟩, left_triangle := rfl, right_triangle := rfl }
  refine ⟨⟨emptyPair, rfl, ⟨_, ⟨h₁⟩⟩, _, ⟨h₂⟩⟩, fun h => ?_⟩
  obtain ⟨P, hP, -, ⟨r, -, ⟨adj⟩⟩, -⟩ := exists_dualPair_exists_adjoints relCoM h
  exact (isEmpty_rightAdjoint_ev_of_left P hP r).false adj

end ReversedRelations

section Morita

open Morita Morita.Alg2.SplitAlgebraDual

variable (k : Type u) [CommRing k]

/-- The monoidal bicategory of algebras, bimodules and maps of bimodules over `k` is symmetric. -/
theorem nonempty_symmetric_alg2 :
    Nonempty (SymmetricMonoidalBicategory (Alg2.monoidalBicategory k).toTensorAssociator
      (Alg2.monoidalBicategory k).pentagonator (Alg2.monoidalBicategory k).associahedron
      (Alg2.monoidalBicategory k).tensorUnit (Alg2.monoidalBicategory k).twoUnitors) :=
  ⟨(Alg2.symMonBicat k).symmetric⟩

/-- The separable algebra `k × ⋯ × k` is fully dualizable in the monoidal bicategory of algebras,
bimodules and maps of bimodules over `k`. -/
theorem isFullyDualizableObject_splitAlgebra (n : ℕ) :
    (Alg2.monoidalBicategory k).IsFullyDualizableObject (Alg2.of k (Fin n → k)) :=
  (Alg2.piForm k n).isFullyDualizableObject

/-- The fully dualizable algebra `k × k` is neither invertible nor zero: over a commutative ring
without zero divisors its tensor product with no algebra is equivalent to `k`, and it is not
equivalent to the zero algebra. -/
theorem isFullyDualizableObject_prod_and_not_invertible [IsDomain k] :
    (Alg2.monoidalBicategory k).IsFullyDualizableObject (Alg2.of k (Fin 2 → k)) ∧
      (∀ C, IsEmpty ((Alg2.monoidalBicategory k).tensorObj (Alg2.of k (Fin 2 → k)) C ≌
        (Alg2.monoidalBicategory k).tensorUnit.unit)) ∧
      IsEmpty (Alg2.of k (Fin 2 → k) ≌ Alg2.of k PUnit.{u + 1}) :=
  ⟨isFullyDualizableObject_splitAlgebra k 2,
    fun C => isEmpty_split_tensor_equivalence le_rfl C,
    isEmpty_split_equivalence_zero (n := 2) (by omega)⟩

end Morita

end CategoryTheory.Bicategory.MonoidalBicategory.FullyDualizableObjectSanity

namespace Supplements.FullyDualizableObjectSanity

open CategoryTheory Bicategory MonoidalBicategory Checks.MonoidalBicategory

universe w v u

/-- An object `L` is fully dualizable exactly when there are an object `R`, an evaluation
`L ⊗ R → I` and a coevaluation `I → R ⊗ L`, both with all adjoints, whose two zigzags are
isomorphic to the identities, where `I` is a full monoidal unit: it satisfies the four unit
equations, one for each place of `I` among four objects. Two of them are fields of
`MonoidalBicategory`, and the other two follow. -/
theorem isFullyDualizableObject_iff_monoidalUnit {B : Type u} [Bicategory.{w, v} B]
    (M : MonoidalBicategory B) (L : B) :
    M.IsFullyDualizableObject L ↔
      ∃ (R : B) (e : M.tensorObj L R ⟶ (monoidalUnit M).unit)
        (c : (monoidalUnit M).unit ⟶ M.tensorObj R L),
        HasAllAdjoints e ∧ HasAllAdjoints c ∧
          Nonempty (M.leftCuspPath e c ≅ 𝟙 L) ∧ Nonempty (M.rightCuspPath e c ≅ 𝟙 R) :=
  ⟨by rintro ⟨P, rfl, he, hc⟩; exact ⟨P.right, P.ev, P.coev, he, hc, ⟨P.cuspLeft⟩, ⟨P.cuspRight⟩⟩,
    fun ⟨R, e, c, he, hc, ⟨α⟩, ⟨β⟩⟩ => ⟨⟨L, R, e, c, α, β⟩, rfl, he, hc⟩⟩

end Supplements.FullyDualizableObjectSanity
