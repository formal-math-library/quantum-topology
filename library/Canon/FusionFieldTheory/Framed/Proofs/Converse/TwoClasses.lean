/-
The classes of the 2-morphisms of a presentation of the 3-category of finite tensor categories.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent

/-!
# The homotopy category of 1-morphisms of a presentation

For a presentation `P` of `A`, the homotopy category of the space of 1-morphisms between two
labelled objects has the bimodule functors up to isomorphism as morphisms.

* `FusionFieldTheory.twoClass`: the class of the label of a bimodule functor.
* `FusionFieldTheory.exists_twoClass_eq`, `FusionFieldTheory.twoClass_eq_iff`: all morphisms are
  such classes, and two are equal exactly for isomorphic functors.
* `FusionFieldTheory.twoClass_id`, `FusionFieldTheory.twoClass_comp`: functoriality.
* `FusionFieldTheory.exists_iso_one`: every object is isomorphic to a labelled one.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- The space of 1-morphisms between two labelled objects is complete. -/
theorem isCompleteNFoldSegal_oneHom (C D : FinTensorCat.{w, w, w + 1} k) :
    IsCompleteNFoldSegal (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) :=
  isCompleteNFoldSegal_homSpace P.complete _ _

/-- The class of the 2-morphism of a bimodule functor, in the homotopy category of the space of
1-morphisms. -/
noncomputable def twoClass {M N : FinBimodCat k C D} (f : M ⟶ N) :
    (hoCat.mk (P.one M) : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))) ⟶
      hoCat.mk (P.one N) :=
  hoCat.homMk (P.two f)

/-- Every morphism between labelled 1-morphisms is the class of a bimodule functor. -/
theorem exists_twoClass_eq {M N : FinBimodCat k C D}
    (φ : (hoCat.mk (P.one M) : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))) ⟶
      hoCat.mk (P.one N)) :
    ∃ f : M ⟶ N, twoClass P f = φ := by
  obtain ⟨a, rfl⟩ := exists_homMk_eq (isCompleteNFoldSegal_oneHom P C D) φ
  obtain ⟨f, hf⟩ := P.two_essSurj a
  exact ⟨f, hoCat.homMk_eq_of_isEquivalentObj hf⟩

/-- Two bimodule functors have one class exactly when they are isomorphic. -/
theorem twoClass_eq_iff {M N : FinBimodCat k C D} {f g : M ⟶ N} :
    twoClass P f = twoClass P g ↔ Nonempty (f ≅ g) :=
  (homMk_eq_iff (isCompleteNFoldSegal_oneHom P C D)).trans P.two_equiv_iff

/-- The class of the identity functor is the identity. -/
theorem twoClass_id (M : FinBimodCat k C D) : twoClass P (𝟙 M) = 𝟙 (hoCat.mk (P.one M)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.two_id M)).trans (hoCat.homMk_idHom _)

/-- The class of a composite of bimodule functors is the composite of the classes. -/
theorem twoClass_comp {M N Q : FinBimodCat k C D} (f : M ⟶ N) (g : N ⟶ Q) :
    twoClass P (f ≫ g) = twoClass P f ≫ twoClass P g := by
  obtain ⟨t, a, b, c, hinv, -⟩ := P.three_hcomp M N Q
  have hX := isCompleteNFoldSegal_oneHom P C D
  have sides : ∀ {x y : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
      {e e' : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).homSpace x y).Obj}
      (u : (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).homSpace x y).homSpace e e').Obj),
      TCPresentation.IsInvertibleArrow _ u → hoCat.homMk e = hoCat.homMk e' := by
    intro x y e e' u hu
    have := isIso_hoCat_homMk_of_isInvertibleArrow hu
    exact hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX x y)
        (asIso (hoCat.homMk u)))
  unfold twoClass
  rw [← sides _ (hinv (f, g)).1, ← sides _ (hinv (f, g)).2.1, ← sides _ (hinv (f, g)).2.2,
    hoCat.homMk_comp]

/-- Every object of the homotopy category is isomorphic to a labelled one. -/
theorem exists_iso_one (x : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))) :
    ∃ M : FinBimodCat k C D, Nonempty (hoCat.mk (P.one M) ≅ x) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
  obtain ⟨M, hM⟩ := P.one_essSurj x
  exact ⟨M, HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hM⟩

/-- The identity 1-morphism is isomorphic to the label of the regular bimodule category. -/
theorem nonempty_iso_regular (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty ((hoCat.mk (P.one (FinBimodCat.regular C)) :
        hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj C))) ≅
      hoCat.mk ((A.obj (1 : ℕ)).idHom (P.obj C))) :=
  HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (P.one_regular C)

end FusionFieldTheory
