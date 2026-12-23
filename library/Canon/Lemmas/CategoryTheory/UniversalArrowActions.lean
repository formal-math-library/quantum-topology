import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.Algebra.Algebra.Hom

/-!
# Universal arrows and actions of algebras

The target of a universal arrow is unique up to isomorphism, and universal arrows to values of an
equivalence are isomorphisms.  An algebra that acts on the source of a universal arrow to a linear
functor acts on its target.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_iso`
* `CategoryTheory.Functor.IsUniversalArrowTo.isIso`
* `CategoryTheory.Functor.IsUniversalArrowTo.exists_action`
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C} {M : C} {N N' : D}
  {η : M ⟶ G.obj N}

/-- The targets of universal arrows out of one object are isomorphic. -/
theorem exists_iso (hη : G.IsUniversalArrowTo η) {η' : M ⟶ G.obj N'}
    (hη' : G.IsUniversalArrowTo η') : ∃ e : N ≅ N', η ≫ G.map e.hom = η' := by
  obtain ⟨i, hi : η ≫ G.map i = η'⟩ := (hη N').2 η'
  obtain ⟨j, hj : η' ≫ G.map j = η⟩ := (hη' N).2 η
  exact ⟨⟨i, j, (hη N).1 (by simp [reassoc_of% hi, hj]),
    (hη' N').1 (by simp [reassoc_of% hj, hi])⟩, hi⟩

/-- Universal arrows to values of an equivalence are isomorphisms. -/
theorem isIso [G.IsEquivalence] (hη : G.IsUniversalArrowTo η) : IsIso η := by
  let i := G.objObjPreimageIso M
  have h : G.IsUniversalArrowTo i.inv := fun W =>
    i.homFromEquiv.bijective.comp ((FullyFaithful.ofFullyFaithful G).map_bijective _ _)
  obtain ⟨e, rfl⟩ := h.exists_iso hη
  infer_instance

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [Preadditive C] [Preadditive D]
  [CategoryTheory.Linear k C] [CategoryTheory.Linear k D] [G.Additive] [G.Linear k]

/-- An algebra that acts on the source of a universal arrow acts on its target. -/
theorem exists_action (hη : G.IsUniversalArrowTo η) (α : A →ₐ[k] End M) :
    ∃ β : A →ₐ[k] End N, ∀ a, α a ≫ η = η ≫ G.map (β a) := by
  choose φ hφ using fun a => (hη N).2 (α a ≫ η)
  have hφ' (a : A) : η ≫ G.map (φ a) = α a ≫ η := hφ a
  have h {a : A} {f : N ⟶ N} (hf : η ≫ G.map f = α a ≫ η) : φ a = f :=
    (hη N).1 ((hφ a).trans hf.symm)
  refine ⟨{
    toFun := φ
    map_one' := h ?_
    map_mul' a b := h ?_
    map_zero' := h ?_
    map_add' a b := h ?_
    commutes' r := h ?_ }, fun a => (hφ a).symm⟩
  · rw [map_one, End.one_def, End.one_def, G.map_id, Category.comp_id, Category.id_comp]
  · rw [map_mul, End.mul_def, End.mul_def, G.map_comp, Category.assoc, reassoc_of% hφ' b, hφ' a]
  · rw [map_zero, G.map_zero]
    exact Limits.comp_zero.trans Limits.zero_comp.symm
  · rw [G.map_add, Preadditive.comp_add, hφ' a, hφ' b, _root_.map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).symm
  · rw [α.commutes]
    change η ≫ G.map (r • 𝟙 N) = (r • 𝟙 M) ≫ η
    simp

end CategoryTheory.Functor.IsUniversalArrowTo
