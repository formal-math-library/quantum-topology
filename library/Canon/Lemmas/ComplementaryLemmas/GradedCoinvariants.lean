/-
Families of vector spaces indexed by a group, as a relative tensor product of the category of
vector spaces with itself.
-/
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants.Descent
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants.Transformations
import Canon.Lemmas.PrTensor.Family

/-!
# Coinvariants of a diagonalisable group acting on vector spaces

Let `A` be a commutative group and `D` the diagonalisable group scheme over the field `k` with
character group `A`. The representations of `A` are the quasi-coherent sheaves on `D`, with the
convolution product, and the representations of `D` are the vector spaces graded by `A`. The weak
coinvariants of `D` acting trivially on vector spaces are the relative tensor product of the
category of vector spaces with itself over the representations of `A`. This file shows that this
relative tensor product is the category of graded vector spaces; the group `A` need not be
commutative for it.

* `ComplementaryLemmas.GradedCoinvariants.isRelativeDeligneKellyProduct_pairing`,
  `ComplementaryLemmas.GradedCoinvariants.relativeProduct`: the category of families of vector spaces
  indexed by `A`, with the functor `(V, W) ↦ V ⊗ W` to the constant families, is a relative
  Deligne–Kelly tensor product.
* `ComplementaryLemmas.GradedCoinvariants.isEmpty_iso_line`: if `A` has more than one element, a line in
  one degree is not of the form `V ⊗ W`. So an object of a relative tensor product need not be the
  tensor product of two objects.
-/

universe u

namespace ComplementaryLemmas.GradedCoinvariants

open CategoryTheory Limits MonoidalCategory

attribute [local instance] rightAction leftAction

noncomputable section

variable (k : Type u) [Field k] (A : Type)

/-- The category of families of vector spaces is locally presentable. -/
theorem isLocallyPresentable_graded :
    IsLocallyPresentable.{u} (Discrete A ⥤ ModuleCat.{u} k) := by
  have := PrTensorLemmas.isLocallyPresentable_moduleCat k
  have := PrTensorLemmas.isLocallyPresentable_discrete_functor (ULift.{u} A) (ModuleCat.{u} k)
  exact ((Discrete.equivalence Equiv.ulift.{u}).congrLeft (E := ModuleCat.{u} k)).isLocallyPresentable

variable [Group A]

/-- The constant family at `V ⊗ W`, as a balanced functor of `V` and `W`, exhibits the category of
families of vector spaces indexed by a group as the relative Deligne–Kelly tensor product of the
category of vector spaces with itself over the representations of the group. -/
theorem isRelativeDeligneKellyProduct_pairing :
    PrTensor.IsRelativeDeligneKellyProduct k (pairing k A) where
  isLocallyPresentable := isLocallyPresentable_graded k A
  isCocontinuousBilinear := isCocontinuousBilinear_pairingFunctor k A
  isEquivalence L _ _ _ _ :=
    { faithful := ⟨fun {F F'} θ θ' h => by
        ext1
        refine natTrans_ext_tensor fun V W => ?_
        exact congrArg (fun t => (t.hom.natTrans.app V).app W) h⟩
      full := ⟨fun {F F'} η => by
        obtain ⟨θ, hθ⟩ := exists_natTrans (η := η.hom.natTrans) η.hom.comm
        refine ⟨ObjectProperty.homMk θ, ?_⟩
        ext1
        refine TensorCat.BalancedFunctor.Hom.ext ?_
        ext V W
        exact hθ V W⟩
      essSurj := ⟨fun G => by
        have := isIdempotentComplete_of_isLocallyPresentable L
        obtain ⟨F, hF, ⟨e⟩⟩ := exists_functor G.property
        exact ⟨⟨F, hF⟩, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩⟩⟩ }

/-- The category of families of vector spaces indexed by a group as a relative Deligne–Kelly tensor
product of vector spaces with vector spaces over the representations of the group. -/
def relativeProduct : PrTensor.RelativeDeligneKellyProduct k (Action (ModuleCat.{u} k) A)
    (ModuleCat.{u} k) (ModuleCat.{u} k) where
  carrier := Discrete A ⥤ ModuleCat.{u} k
  functor := pairing k A
  isUniversal := isRelativeDeligneKellyProduct_pairing k A

variable {k A} in
/-- A family with a zero member and a member that is not zero is not in the image of the universal
balanced functor. -/
theorem isEmpty_iso_pairing {X : Discrete A ⥤ ModuleCat.{u} k} {a b : A}
    (ha : ¬ IsZero (X.obj ⟨a⟩)) (hb : IsZero (X.obj ⟨b⟩)) (V W : ModuleCat.{u} k) :
    IsEmpty (((pairing k A).functor.obj V).obj W ≅ X) :=
  ⟨fun e => ha ((hb.of_iso (e.app ⟨b⟩)).of_iso (e.app ⟨a⟩).symm)⟩

/-- If the group is not trivial, the line in degree `1`, which is the trivial representation of the
diagonalisable group, is not in the image of the universal balanced functor. -/
theorem isEmpty_iso_line [Nontrivial A] (V W : ModuleCat.{u} k) :
    IsEmpty (((pairing k A).functor.obj V).obj W ≅
      (PrTensorLemmas.familySingle (1 : A)).obj (𝟙_ (ModuleCat.{u} k))) := by
  obtain ⟨b, hb⟩ := exists_ne (1 : A)
  refine isEmpty_iso_pairing (a := 1) (b := b) (fun h => ?_)
    (PrTensorLemmas.isZero_familySingle_obj_obj hb.symm _) V W
  have h₁ := h.of_iso (asIso (PrTensorLemmas.familySingleη (1 : A) (𝟙_ (ModuleCat.{u} k))))
  have h₂ := congrArg (fun f => f.hom (1 : k)) (h₁.eq_of_src (𝟙 _) 0)
  exact one_ne_zero h₂

end

end ComplementaryLemmas.GradedCoinvariants
