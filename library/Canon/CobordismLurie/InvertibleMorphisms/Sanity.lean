import Canon.CobordismLurie.InvertibleMorphisms
import Canon.HigherCat.GroupoidAbove.Sanity
import Canon.Lemmas.CobordismLurie.FunctorCategory.EssentiallyConstant
import Canon.Lemmas.CobordismLurie.InvertibleMorphisms.EssentiallyConstant
import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.ToInvSpace
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Tests for the invertibility of all morphisms of positive dimension

* It holds exactly when the library's groupoid above the objects is everything.
* It holds for `∞`-groupoids, constant n-uple simplicial spaces, whatever the paths in them.
* For complete n-fold Segal spaces it says that in each dimension there are only identities, up
  to weak equivalence, and so that the space is essentially constant, an `∞`-groupoid.
* The top dimension is part of the condition: in the 2-category with one object, one 1-morphism
  and a commutative monoid of 2-morphisms it holds exactly when the monoid is a group, so it
  holds for the integers, whose identity has non-trivial automorphisms, and fails for the natural
  numbers although all their 1-morphisms are invertible.
* Dimension one is part of the condition: it fails for the natural numbers with their order, with
  or without a direction of identity 2-morphisms, and for the latter the 2-morphisms are all
  invertible.
-/

namespace CobordismLurie

namespace InvertibleMorphismsSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherCat.GroupoidAboveSanity

universe u

variable {n : ℕ}

/-- All morphisms of positive dimension are invertible exactly when nothing is discarded in the
library's groupoid above the objects. -/
theorem hasInvertibleMorphisms_iff_isIso_inclusion (X : NUpleSimplicialSpace.{u} n) :
    HasInvertibleMorphisms X ↔ IsIso (groupoidAbove.inclusion 0 X) :=
  (isIso_inclusion_iff 0 X).symm

/-- The universal property of the maximal groupoid inside: every map from an n-uple simplicial
space with only invertible morphisms factors in exactly one way through the groupoid above the
objects. -/
theorem existsUnique_comp_inclusion_of_hasInvertibleMorphisms {D X : NUpleSimplicialSpace.{u} n}
    (hD : HasInvertibleMorphisms D) (F : D ⟶ X) :
    ∃! G : D ⟶ groupoidAbove 0 X, G ≫ groupoidAbove.inclusion 0 X = F :=
  (existsUnique_comp_inclusion_eq_iff 0 X F).2 fun j hj hjn f => (hD j hj hjn f).map _

/-- A constant n-uple simplicial space, an `∞`-groupoid, has only invertible morphisms. -/
theorem hasInvertibleMorphisms_const (n : ℕ) (K : SSet.{u}) :
    HasInvertibleMorphisms (NUpleSimplicialSpace.const n K) :=
  fun _ _ _ e => isInvertible_const K e

/-- An essentially constant n-uple simplicial space with Kan levels, an `∞`-groupoid, has only
invertible morphisms. -/
theorem hasInvertibleMorphisms_of_isEssentiallyConstant {X : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant X) (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    HasInvertibleMorphisms X :=
  fun j _ _ e => isInvertible_cellLine_of_isEssentiallyConstant h hX j e

/-- A constant n-uple simplicial space on a Kan complex is a complete n-fold Segal space with
only invertible morphisms. -/
theorem isCompleteNFoldSegal_and_hasInvertibleMorphisms_const (n : ℕ) (K : SSet.{u})
    [SSet.KanComplex K] :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const n K) ∧
      HasInvertibleMorphisms (NUpleSimplicialSpace.const n K) :=
  ⟨isCompleteNFoldSegal_const_of_kanComplex n K, hasInvertibleMorphisms_const n K⟩

/-- In a complete n-fold Segal space the simplicial space of `j`-morphisms is a complete
Segal space. -/
theorem isCompleteSegalSpace_cellLine_of_complete {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    IsCompleteSegalSpace (X.cellLine j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show j + 1 = ((⟨j, hjn⟩ : Fin n) : ℕ) + 1 from rfl, cellLine_succ_eq_slice]
  exact hX.2.2 _ _

/-- A complete n-fold Segal space has only invertible morphisms exactly when in each dimension
the morphisms are nothing but the identities: the degeneracy from the space of `(j - 1)`-morphisms
to that of `j`-morphisms is a weak equivalence. For `n = 1` this says that it is an `∞`-groupoid,
a space regarded as a constant simplicial space. -/
theorem hasInvertibleMorphisms_iff_isWeakEquivalence_σ {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) :
    HasInvertibleMorphisms X ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ n → IsWeakEquivalence ((X.cellLine j).σ (n := 0) 0) := by
  refine ⟨fun h j hj hjn => ?_, fun h j hj hjn e => ?_⟩
  · have hinv : ∀ e, IsInvertible (X.cellLine j) e := h j hj hjn
    have htop : invSpace (X.cellLine j) = ⊤ := by
      ext m s
      exact ⟨fun _ => trivial, fun _ i => hinv _⟩
    have : IsIso (invSpace (X.cellLine j)).ι := by
      rw [htop]
      infer_instance
    rw [← toInvSpace_ι]
    exact (isCompleteSegalSpace_cellLine_of_complete hX hj hjn).2.comp
      (isWeakEquivalence_of_isIso _)
  · obtain ⟨p, hp⟩ := (h j hj hjn).bijective_mapπ₀.2 (SSet.π₀.mk e)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective p
    exact (isInvertible_congr_of_π₀_mk_eq (fun _ => hX.2.1 _) hp).1 (isInvertible_degenerate _ x)

/-- A complete n-fold Segal space has only invertible morphisms exactly when it is essentially
constant, an `∞`-groupoid: the `(∞, 0)`-categories are the spaces. -/
theorem hasInvertibleMorphisms_iff_isEssentiallyConstant {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) : HasInvertibleMorphisms X ↔ IsEssentiallyConstant X :=
  ⟨fun h => isEssentiallyConstant_of_isWeakEquivalence_σ hX.1
      ((hasInvertibleMorphisms_iff_isWeakEquivalence_σ hX).1 h),
    fun h => hasInvertibleMorphisms_of_isEssentiallyConstant h fun k => hX.2.1 k.unop⟩

/-- The condition depends on every dimension from `1` to `n`. -/
theorem hasInvertibleMorphisms_two_iff (X : NUpleSimplicialSpace.{u} 2) :
    HasInvertibleMorphisms X ↔
      (∀ e : ((X.cellLine 1) _⦋1⦌) _⦋0⦌, IsInvertible (X.cellLine 1) e) ∧
        ∀ e : ((X.cellLine 2) _⦋1⦌) _⦋0⦌, IsInvertible (X.cellLine 2) e := by
  refine ⟨fun h => ⟨h 1 le_rfl one_le_two, h 2 one_le_two le_rfl⟩, fun h j hj hj2 => ?_⟩
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  exacts [h.1, h.2]

/-- In the 2-category with one object, one 1-morphism and the elements of a commutative monoid
`A` as 2-morphisms, all morphisms are invertible exactly when `A` is a group. -/
theorem hasInvertibleMorphisms_barGamma_iff (A : Type u) [AddCommMonoid A] :
    HasInvertibleMorphisms (((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)) ↔
      ∀ a : A, IsAddUnit a :=
  (hasInvertibleMorphisms_two_iff _).trans
    ((and_iff_right (barGamma.isInvertible_cells_one (A := A))).trans
      barGamma.forall_isInvertible_cells_two_iff)

/-- The 2-category with one object, one 1-morphism and the integers as 2-morphisms, in which the
1-morphism has non-trivial automorphisms, has only invertible morphisms. -/
theorem hasInvertibleMorphisms_barGamma_int :
    HasInvertibleMorphisms (((barGamma 2).obj (AddCommMonCat.of ℤ)).obj (1 : ℕ)) :=
  (hasInvertibleMorphisms_barGamma_iff ℤ).2 AddGroup.isAddUnit

/-- With the natural numbers as 2-morphisms the top dimension fails. -/
theorem not_hasInvertibleMorphisms_barGamma_nat :
    ¬ HasInvertibleMorphisms (((barGamma 2).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)) :=
  fun h => by
  obtain ⟨b, hb⟩ := ((hasInvertibleMorphisms_barGamma_iff ℕ).1 h 1).exists_neg
  omega

/-- The natural numbers with their order have a morphism that is not invertible. -/
theorem not_hasInvertibleMorphisms_orderSpace_nat :
    ¬ HasInvertibleMorphisms (ofSimplicial.obj (orderSpace ℕ)) := fun h =>
  not_isIso_inclusion_orderSpace_nat ((hasInvertibleMorphisms_iff_isIso_inclusion _).1 h)

/-- So a complete 2-fold Segal space, the natural numbers with identity 2-morphisms, can fail
the condition. -/
theorem exists_isCompleteNFoldSegal_not_hasInvertibleMorphisms :
    ∃ X : NUpleSimplicialSpace.{0} 2, IsCompleteNFoldSegal X ∧ ¬ HasInvertibleMorphisms X :=
  ⟨(ofSimplicial.obj (orderSpace ℕ)).extension, isCompleteNFoldSegal_extension_orderSpace ℕ,
    fun h => absurd ((isInvertible_edge_iff (0 : ℕ) 1 zero_le_one).1
      (h 1 le_rfl one_le_two (orderNerve.edge (0 : ℕ) 1 zero_le_one))) (by decide)⟩

/-- With identity 2-morphisms added, the 2-morphisms of the natural numbers are invertible and a
1-morphism is not: the first dimension fails alone. -/
theorem not_hasInvertibleMorphisms_extension_orderSpace_nat :
    ¬ HasInvertibleMorphisms (ofSimplicial.obj (orderSpace ℕ)).extension ∧
      ∀ e : (((ofSimplicial.obj (orderSpace ℕ)).extension.cellLine 2) _⦋1⦌) _⦋0⦌,
        IsInvertible ((ofSimplicial.obj (orderSpace ℕ)).extension.cellLine 2) e := by
  refine ⟨fun h => ?_, isInvertible_cellLine_extension _⟩
  exact absurd ((isInvertible_edge_iff (0 : ℕ) 1 zero_le_one).1
    (h 1 le_rfl one_le_two (orderNerve.edge (0 : ℕ) 1 zero_le_one))) (by decide)

end InvertibleMorphismsSanity

end CobordismLurie
