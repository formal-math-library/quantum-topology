/-
The dimension of the category of 1-morphisms of the one-object bicategory of the representations
of a finite group.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNormRep
import Canon.Lemmas.TensorCat.RepDihedralClasses

/-!
# The dimension of the representations of a finite group

Let `G` be a finite group whose order is invertible in an algebraically closed field `K`.  In
the one-object bicategory of the category of finite-dimensional representations of `G`, a simple
1-morphism is a simple representation, and its squared norm is the square of its dimension.  So
the category of 1-morphisms has dimension the order of `G`: the sum of the squares of the
dimensions of the simple representations.  For the dihedral group of order six over the complex
numbers there are three classes of simple representations, of squared norms `1`, `1` and `4`,
and the dimension is `6`.

## Main results

* `TensorCat.nonempty_simple_equiv_simpleClass`: the two types of classes of simple objects
  correspond.
* `CategoryTheory.MonoidalSingleObj.homDim_fdRep`: the dimension is the order of the group.
* `CategoryTheory.MonoidalSingleObj.homDim_fdRep_dihedralThree`: the dimension `6` for the
  dihedral group of order six.
* `CategoryTheory.MonoidalSingleObj.natCard_simple_fdRep_dihedralThree`: the three classes of
  simple 1-morphisms for that group.
-/

namespace TensorCat

open CategoryTheory

/-- The isomorphism classes of objects with a simple representative correspond to the classes
of simple objects. -/
theorem nonempty_simple_equiv_simpleClass (C : Type*) [Category C]
    [Limits.HasZeroMorphisms C] :
    Nonempty ({x : Quotient (isIsomorphicSetoid C) // Simple x.out} ≃ SimpleClass C) := by
  have hout : ∀ X : C, Nonempty ((Quotient.mk (isIsomorphicSetoid C) X).out ≅ X) := fun X =>
    Quotient.mk_out (s := isIsomorphicSetoid C) X
  refine ⟨⟨fun x => @SimpleClass.mk C _ _ x.1.out x.2,
    fun a => ⟨Quotient.mk (isIsomorphicSetoid C) a.out, Simple.of_iso (hout a.out).some⟩,
    fun x => ?_, fun a => ?_⟩⟩
  · have := x.2
    exact Subtype.ext ((Quotient.sound (SimpleClass.nonempty_out_mk_iso x.1.out)).trans
      (Quotient.out_eq _))
  · have : Simple (Quotient.mk (isIsomorphicSetoid C) a.out).out :=
      Simple.of_iso (hout a.out).some
    exact ((SimpleClass.mk_eq_mk_iff _ _).mpr (hout a.out)).trans (SimpleClass.mk_out a)

end TensorCat

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory TensorCat

attribute [local instance] preadditiveHom linearHom

universe u

section Finite

variable (K : Type u) [Field K] [IsAlgClosed K] (G : Type u) [Group G] [Finite G]
  [NeZero (Nat.card G : K)]

/-- The dimension of the category of 1-morphisms of the one-object bicategory of the
representations of a finite group, over an algebraically closed field in which the order of the
group is invertible, is the order of the group. -/
theorem homDim_fdRep (X Y : MonoidalSingleObj (FDRep K G)) :
    Bicategory.homDim K X Y = (Nat.card G : K) := by
  have hF : IsFusion K (FDRep K G) := fdRep_isFusion K G
  have hfin : Finite (SimpleClass (FDRep K G)) := SimpleClass.finite_of_isFiniteAbelian K _
  have := Fintype.ofFinite (SimpleClass (FDRep K G))
  have hsc : ∀ (S : FDRep K G) [Simple S] (φ : S ⟶ S), ∃ c : K, φ = c • 𝟙 S := fun S _ φ =>
    (endomorphism_simple_eq_smul_id K φ).imp fun _ h => h.symm
  rw [Bicategory.homDim_eq_sum (C := MonoidalSingleObj (FDRep K G)) K
    (whiskerLeft_smul (FDRep K G) K) (smul_whiskerRight (FDRep K G) K)
    (A := X) (B := Y) (ι := SimpleClass (FDRep K G)) (fun a => a.out)
    (fun a => SimpleClass.simple_out a) (fun _ _ h => SimpleClass.eq_of_nonempty_out_iso h)
    (fun g hg => ⟨@SimpleClass.mk _ _ _ g hg,
      ⟨(@SimpleClass.nonempty_out_mk_iso _ _ _ g hg).some.symm⟩⟩)
    (fun a φ => hsc a.out φ)]
  rw [← fdRep_sum_sq_finrank K G, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (squaredNorm_fdRep a.out (hsc a.out)).trans (by rw [Nat.cast_pow, sq])

end Finite

/-- The one-object bicategory of the complex representations of the dihedral group of order six
has three isomorphism classes of simple 1-morphisms. -/
theorem natCard_simple_fdRep_dihedralThree :
    Nat.card {x : _root_.Quotient (isIsomorphicSetoid (FDRep ℂ (DihedralGroup 3))) //
      Simple x.out} = 3 :=
  (Nat.card_congr (nonempty_simple_equiv_simpleClass _).some).trans
    fdRep_dihedralThree_card_simpleClass

/-- The category of 1-morphisms of the one-object bicategory of the complex representations of
the dihedral group of order six has dimension `6`. -/
theorem homDim_fdRep_dihedralThree (X Y : MonoidalSingleObj (FDRep ℂ (DihedralGroup 3))) :
    Bicategory.homDim ℂ X Y = 6 := by
  rw [homDim_fdRep, Nat.card_eq_fintype_card, DihedralGroup.card]
  norm_num

end CategoryTheory.MonoidalSingleObj
