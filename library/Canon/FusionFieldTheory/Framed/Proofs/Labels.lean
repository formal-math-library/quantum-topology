/-
The invertible cells of a presentation of the 3-category of finite tensor categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.FusionFieldTheory.Framed.Proofs.Converse.TwoClasses

/-!
# Labels and invertible cells

For a presentation `P` of `A`, the classes of labelled cells in the homotopy categories of the
spaces of objects, of 1-morphisms and of 2-morphisms, and the labels of the invertible ones.

* `FusionFieldTheory.oneClass`, with `FusionFieldTheory.oneClass_eq_iff`,
  `FusionFieldTheory.oneClass_regular`, `FusionFieldTheory.oneClass_comp`: bimodule categories up
  to equivalence, composed by the relative Deligne tensor product.
* `FusionFieldTheory.threeFunctor`: the bimodule functors between two bimodule categories are
  the homotopy category of their space of 2-morphisms, by an equivalence.
* `FusionFieldTheory.isIso_oneClass_iff`, `FusionFieldTheory.isIso_twoClass_iff`: the invertible
  cells are those of invertible bimodule categories and of equivalences of bimodule categories.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k}

/-! ### 1-morphisms -/

/-- The class of the 1-morphism of a bimodule category, in the homotopy category of `A⟨1⟩`. -/
noncomputable def oneClass (M : FinBimodCat k C D) :
    (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj D) :=
  hoCat.homMk (P.one M)

/-- Every morphism between labelled objects is the class of a bimodule category. -/
theorem exists_oneClass_eq (φ : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶
    hoCat.mk (P.obj D)) : ∃ M : FinBimodCat k C D, oneClass P M = φ := by
  obtain ⟨a, rfl⟩ := exists_homMk_eq P.complete φ
  obtain ⟨M, hM⟩ := P.one_essSurj a
  exact ⟨M, hoCat.homMk_eq_of_isEquivalentObj hM⟩

/-- Two bimodule categories have one class exactly when they are equivalent. -/
theorem oneClass_eq_iff {M N : FinBimodCat k C D} :
    oneClass P M = oneClass P N ↔ Nonempty (Bicategory.Equivalence M N) :=
  (homMk_eq_iff P.complete).trans P.one_equiv_iff

/-- The class of a tensor category as a bimodule category over itself is the identity. -/
theorem oneClass_regular (C : FinTensorCat.{w, w, w + 1} k) :
    oneClass P (FinBimodCat.regular C) = 𝟙 (hoCat.mk (P.obj C)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.one_regular C)).trans (hoCat.homMk_idHom _)

/-- The class of a relative Deligne tensor product is the composite of the classes. -/
theorem oneClass_comp {M : FinBimodCat k B C} {N : FinBimodCat k C D} {Q : FinBimodCat k B D}
    (c : FinBimodCat.Composite M N Q) : oneClass P Q = oneClass P M ≫ oneClass P N := by
  have equiv : ∀ {n : ℕ} {V : NUpleSimplicialSpace.{w} (n + 1)} {g g' : V.Obj}
      {u : (V.homSpace g g').Obj},
      TCPresentation.IsInvertibleArrow V u → IsEquivalentObj V g g' := by
    intro n V g g' u hu
    obtain ⟨v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := hu
    exact ⟨Quot.mk _ u, Quot.mk _ v, ⟨t, Quot.sound h1, Quot.sound h2, Quot.sound h3⟩,
      ⟨t', Quot.sound h1', Quot.sound h2', Quot.sound h3'⟩⟩
  obtain ⟨t, ⟨a, b, e, hinv, -⟩, -⟩ := P.composition B C D
  obtain ⟨h₁, h₂, h₃⟩ := hinv ⟨M, N, Q, c⟩
  exact (hoCat_homMk_comp_of_isCompositeArrow
    ⟨t ⟨M, N, Q, c⟩, equiv h₁, equiv h₂, equiv h₃⟩).symm

/-- The class of a bimodule category is invertible exactly when some bimodule category composes
with it, in both orders, to the identity bimodule categories up to equivalence. -/
theorem isIso_oneClass_iff (M : FinBimodCat k C D) :
    IsIso (oneClass P M) ↔ ∃ N : FinBimodCat k D C,
      (∀ (Q : FinBimodCat k C C), FinBimodCat.Composite M N Q →
        Nonempty (Bicategory.Equivalence Q (FinBimodCat.regular C))) ∧
      ∀ (Q : FinBimodCat k D D), FinBimodCat.Composite N M Q →
        Nonempty (Bicategory.Equivalence Q (FinBimodCat.regular D)) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := exists_oneClass_eq P (inv (oneClass P M))
    refine ⟨N, fun Q c => (oneClass_eq_iff P).1 ?_, fun Q c => (oneClass_eq_iff P).1 ?_⟩
    · rw [oneClass_comp P c, oneClass_regular, hN, IsIso.hom_inv_id]
    · rw [oneClass_comp P c, oneClass_regular, hN, IsIso.inv_hom_id]
  · rintro ⟨N, h₁, h₂⟩
    obtain ⟨Q₁, ⟨c₁⟩⟩ := FinBimodCat.exists_composite M N
    obtain ⟨Q₂, ⟨c₂⟩⟩ := FinBimodCat.exists_composite N M
    refine ⟨oneClass P N, ?_, ?_⟩
    · rw [← oneClass_comp P c₁, (oneClass_eq_iff P).2 (h₁ Q₁ c₁), oneClass_regular]
    · rw [← oneClass_comp P c₂, (oneClass_eq_iff P).2 (h₂ Q₂ c₂), oneClass_regular]

/-! ### 2-morphisms -/

/-- The class of a bimodule functor is invertible exactly when the functor has an inverse up to
isomorphism. -/
theorem isIso_twoClass_iff {M N : FinBimodCat k C D} (f : M ⟶ N) :
    IsIso (twoClass P f) ↔ ∃ g : N ⟶ M, Nonempty (f ≫ g ≅ 𝟙 M) ∧ Nonempty (g ≫ f ≅ 𝟙 N) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_twoClass_eq P (inv (twoClass P f))
    refine ⟨g, (twoClass_eq_iff P).1 ?_, (twoClass_eq_iff P).1 ?_⟩
    · rw [twoClass_comp, twoClass_id, hg, IsIso.hom_inv_id]
    · rw [twoClass_comp, twoClass_id, hg, IsIso.inv_hom_id]
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨twoClass P g, ?_, ?_⟩
    · rw [← twoClass_comp, (twoClass_eq_iff P).2 h₁, twoClass_id]
    · rw [← twoClass_comp, (twoClass_eq_iff P).2 h₂, twoClass_id]

/-! ### 3-morphisms -/

/-- The bimodule functors between two bimodule categories, as a functor to the homotopy category
of the space of 2-morphisms between their labels. -/
noncomputable def threeFunctor (M N : FinBimodCat k C D) :
    (M ⟶ N) ⥤ hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) where
  obj f := hoCat.mk (P.two f)
  map η := hoCat.homMk (P.three η)
  map_id f := (hoCat.homMk_eq_of_isEquivalentObj (P.three_id f)).trans (hoCat.homMk_idHom _)
  map_comp η θ := (hoCat_homMk_comp_of_isCompositeArrow (P.three_comp η θ)).symm

/-- Distinct bimodule transformations have distinct classes. -/
instance faithful_threeFunctor (M N : FinBimodCat k C D) : (threeFunctor P M N).Faithful where
  map_injective {_ _ η θ} h :=
    P.three_injective η θ ((homMk_eq_iff
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C D) _ _)).1 h)

/-- Every class of 3-morphisms is that of a bimodule transformation. -/
instance full_threeFunctor (M N : FinBimodCat k C D) : (threeFunctor P M N).Full where
  map_surjective {_ _} φ := by
    obtain ⟨a, rfl⟩ :=
      exists_homMk_eq (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C D) _ _) φ
    obtain ⟨η, hη⟩ := P.three_surjective a
    exact ⟨η, hoCat.homMk_eq_of_isEquivalentObj hη⟩

/-- Every object of the homotopy category of 2-morphisms is isomorphic to a labelled one. -/
instance essSurj_threeFunctor (M N : FinBimodCat k C D) : (threeFunctor P M N).EssSurj where
  mem_essImage x := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    obtain ⟨f, hf⟩ := P.two_essSurj x
    exact ⟨f, HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hf⟩

/-- The bimodule functors between two bimodule categories and their transformations are
equivalent to the homotopy category of the space of 2-morphisms. -/
theorem isEquivalence_threeFunctor (M N : FinBimodCat k C D) :
    (threeFunctor P M N).IsEquivalence where

end FusionFieldTheory
