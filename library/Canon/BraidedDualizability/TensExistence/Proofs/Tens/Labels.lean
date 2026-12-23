import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Comparisons
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.LabelData
import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.PrTensor.Presentation

/-!
# The labels of a presented Tens space in its monoidal homotopy category

For a presentation of a symmetric monoidal complete 3-fold Segal space as `Tens`, tensor
categories label objects and bimodule categories morphisms of the monoidal category on points.
Two bimodule categories label one morphism exactly when they are equivalent, composites label
composites, regular bimodules identities, Deligne–Kelly products tensor products.

## Main definitions and results

* `BraidedDualizability.TensBridge.label`, `labelHom`
* `labelHom_eq_iff`, `labelHom_surjective`, `labelHom_regular`, `labelHom_composite`
* `exists_prodIso`, `nonempty_unitIso`, `nonempty_iso_label`, `exists_labelData`
-/

universe u v

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.TensBridge

section General

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}

/-- In a complete fold Segal space an invertible arrow joins equivalent objects. -/
theorem isEquivalentObj_of_isInvertibleArrow (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {f : (X.homSpace x y).Obj} (h : TensorCat.TCPresentation.IsInvertibleArrow X f) :
    IsEquivalentObj X x y :=
  isEquivalentObj_of_hoCat_iso hX
    (@asIso _ _ _ _ (hoCat.homMk f) (isIso_hoCat_homMk_of_isInvertibleArrow h))

end General

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (P : TensPresentation k A)

/-- The object of the category on points that a tensor category labels. -/
noncomputable abbrev label (C : TensCat k) :
    gammaLevel (hoPointsDiagram P.monoidal.1) 1 :=
  (hoPointsFunctor P.monoidal 1).obj (hoCat.mk (P.obj C))

/-- The morphism that a bimodule category labels. -/
noncomputable abbrev labelHom {C D : TensCat k} (M : BimodCatB C D) : label P C ⟶ label P D :=
  (hoPointsFunctor P.monoidal 1).map (hoCat.homMk (P.one M))

/-- The regular bimodule category labels the identity. -/
theorem labelHom_regular (C : TensCat k) :
    labelHom P (BimodCatB.regular C) = 𝟙 (label P C) := by
  rw [labelHom, hoCat.homMk_eq_of_isEquivalentObj (P.one_regular C), hoCat.homMk_idHom,
    CategoryTheory.Functor.map_id]

/-- A relative Deligne–Kelly product labels the composite. -/
theorem labelHom_composite {B C D : TensCat k} {M : BimodCatB B C} {N : BimodCatB C D}
    {R : BimodCatB B D} (c : BimodCatB.Composite M N R) :
    labelHom P M ≫ labelHom P N = labelHom P R := by
  obtain ⟨t, a, b, c', hinv, -⟩ := P.one_hcomp B C D
  obtain ⟨ha, hb, hc⟩ := hinv ⟨(M, N, R), c⟩
  rw [labelHom, labelHom, labelHom, ← Functor.map_comp]
  dsimp only at ha hb hc
  have h₁ := isEquivalentObj_of_isInvertibleArrow
    (isCompleteNFoldSegal_homSpace P.complete _ _) ha
  have h₂ := isEquivalentObj_of_isInvertibleArrow
    (isCompleteNFoldSegal_homSpace P.complete _ _) hb
  have h₃ := isEquivalentObj_of_isInvertibleArrow
    (isCompleteNFoldSegal_homSpace P.complete _ _) hc
  exact congrArg _ (hoCat_homMk_comp_of_isCompositeArrow ⟨t _, h₁, h₂, h₃⟩)

section Equivalences

variable {C D : TensCat k} {M N Q : BimodCatB C D}

/-- The class of a labelled bimodule functor. -/
noncomputable abbrev functorClass (f : M ⟶ N) :
    (hoCat.mk (P.one M) : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D))) ⟶
      hoCat.mk (P.one N) :=
  hoCat.homMk (P.two f)

/-- Composites of functors label composites of classes. -/
theorem functorClass_comp (f : M ⟶ N) (g : N ⟶ Q) :
    functorClass P f ≫ functorClass P g = functorClass P (f ≫ g) := by
  obtain ⟨t, a, b, c, hinv, -⟩ := P.two_hcomp M N Q
  obtain ⟨ha, hb, hc⟩ := hinv (f, g)
  have hH := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  dsimp only at ha hb hc
  have h₁ := isEquivalentObj_of_isInvertibleArrow (isCompleteNFoldSegal_homSpace hH _ _) ha
  have h₂ := isEquivalentObj_of_isInvertibleArrow (isCompleteNFoldSegal_homSpace hH _ _) hb
  have h₃ := isEquivalentObj_of_isInvertibleArrow (isCompleteNFoldSegal_homSpace hH _ _) hc
  exact hoCat_homMk_comp_of_isCompositeArrow ⟨t (f, g), h₁, h₂, h₃⟩

/-- The identity functor labels the identity class. -/
theorem functorClass_id : functorClass P (𝟙 M) = 𝟙 _ := by
  rw [functorClass, hoCat.homMk_eq_of_isEquivalentObj (P.two_id M), hoCat.homMk_idHom]

/-- Isomorphic functors label one class. -/
theorem functorClass_congr {f g : M ⟶ N} (e : f ≅ g) : functorClass P f = functorClass P g := by
  have hH := isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)) (P.one M) (P.one N)
  have key : ∀ {p q : M ⟶ N} (η : p ⟶ q) (θ : q ⟶ p), η ≫ θ = 𝟙 p →
      (hoCat.homMk (P.three η) : hoCat.mk (P.two p) ⟶ hoCat.mk (P.two q)) ≫
        hoCat.homMk (P.three θ) = 𝟙 _ := by
    intro p q η θ h
    rw [hoCat_homMk_comp_of_isCompositeArrow (P.three_comp η θ), h,
      hoCat.homMk_eq_of_isEquivalentObj (P.three_id p), hoCat.homMk_idHom]
  exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso hH
    ⟨_, _, key e.hom e.inv e.hom_inv_id, key e.inv e.hom e.inv_hom_id⟩)

/-- Functors of one class are isomorphic. -/
theorem nonempty_iso_of_functorClass_eq {f g : M ⟶ N} (h : functorClass P f = functorClass P g) :
    Nonempty (f ≅ g) := by
  have hH := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  have hH₂ := isCompleteNFoldSegal_homSpace hH (P.one M) (P.one N)
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_of_homMk_eq hH h)
  have lift : ∀ {p q : M ⟶ N} (x : hoCat.mk (P.two p) ⟶ hoCat.mk (P.two q)),
      ∃ η : p ⟶ q, hoCat.homMk (P.three η) = x := fun {p q} x => by
    obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hH₂).1 x
    obtain ⟨η, hη⟩ := P.three_surjective y
    exact ⟨η, hoCat.homMk_eq_of_isEquivalentObj hη⟩
  obtain ⟨η, hη⟩ := lift i.hom
  obtain ⟨θ, hθ⟩ := lift i.inv
  have key : ∀ {p q : M ⟶ N} (η : p ⟶ q) (θ : q ⟶ p),
      (hoCat.homMk (P.three η) : hoCat.mk (P.two p) ⟶ hoCat.mk (P.two q)) ≫
        hoCat.homMk (P.three θ) = 𝟙 _ → η ≫ θ = 𝟙 p := by
    intro p q η θ h
    refine P.three_injective _ _ (isEquivalentObj_of_homMk_eq hH₂ ?_)
    rw [← hoCat_homMk_comp_of_isCompositeArrow (P.three_comp η θ), h,
      hoCat.homMk_eq_of_isEquivalentObj (P.three_id p), hoCat.homMk_idHom]
  exact ⟨⟨η, θ, key η θ (by rw [hη, hθ, i.hom_inv_id]), key θ η (by rw [hη, hθ, i.inv_hom_id])⟩⟩

/-- Two bimodule categories label one morphism exactly when they are equivalent. -/
theorem labelHom_eq_iff : labelHom P M = labelHom P N ↔ Nonempty (Bicategory.Equivalence M N) := by
  have hH := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  refine ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩
  · have := isEquivalence_hoPointsFunctor P.monoidal 1
    obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_of_homMk_eq P.complete
      ((hoPointsFunctor P.monoidal 1).map_injective h))
    have lift : ∀ {M N : BimodCatB C D} (x : hoCat.mk (P.one M) ⟶ hoCat.mk (P.one N)),
        ∃ f : M ⟶ N, functorClass P f = x := fun {M N} x => by
      obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hH).1 x
      obtain ⟨f, hf⟩ := P.two_essSurj y
      exact ⟨f, hoCat.homMk_eq_of_isEquivalentObj hf⟩
    obtain ⟨f, hf⟩ := lift i.hom
    obtain ⟨g, hg⟩ := lift i.inv
    obtain ⟨η⟩ : Nonempty (𝟙 M ≅ f ≫ g) := nonempty_iso_of_functorClass_eq P (by
      rw [functorClass_id, ← functorClass_comp, hf, hg, i.hom_inv_id])
    obtain ⟨ε⟩ : Nonempty (g ≫ f ≅ 𝟙 N) := nonempty_iso_of_functorClass_eq P (by
      rw [functorClass_id, ← functorClass_comp, hf, hg, i.inv_hom_id])
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩
  · refine congrArg (hoPointsFunctor P.monoidal 1).map
      (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso hH
        ⟨functorClass P e.hom, functorClass P e.inv, ?_, ?_⟩))
    · rw [functorClass_comp, ← functorClass_congr P e.unit, functorClass_id]
    · rw [functorClass_comp, functorClass_congr P e.counit, functorClass_id]

end Equivalences

/-- Every morphism between labelled objects is labelled. -/
theorem labelHom_surjective {C D : TensCat k} (x : label P C ⟶ label P D) :
    ∃ M : BimodCatB C D, labelHom P M = x := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain ⟨g, rfl⟩ := (hoPointsFunctor P.monoidal 1).map_surjective x
  obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice P.complete).1 g
  obtain ⟨M, hM⟩ := P.one_essSurj y
  exact ⟨M, congrArg _ (hoCat.homMk_eq_of_isEquivalentObj hM)⟩

/-- Every object is isomorphic to a labelled one. -/
theorem nonempty_iso_label (x : gammaLevel (hoPointsDiagram P.monoidal.1) 1) :
    ∃ C, Nonempty (label P C ≅ x) := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  let Q := hoPointsFunctor P.monoidal 1
  obtain ⟨p, hp⟩ := hoCat.mk_bijective.2 (Q.objPreimage x)
  obtain ⟨C, hC⟩ := P.obj_essSurj p
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hC
  exact ⟨C, ⟨Q.mapIso (i ≪≫ eqToIso hp) ≪≫ Q.objObjPreimageIso x⟩⟩

/-- The category of vector spaces labels the unit. -/
theorem nonempty_unitIso :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    Nonempty (𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ≅
      label P (BrTensCat.vect k).toTensCat) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  have hf : SegalGamma.unitHom (1 : ℕ) = gammaFromZero := SegalGamma.hom_ext (by decide)
  exact ⟨(gammaPr (hoPointsDiagram P.monoidal.1) gammaFromZero).mapIso
      ((segalDiagram_hoPointsDiagram P.monoidal.1).zeroIso _
        ((hoPointsFunctor P.monoidal 0).obj (hoCat.mk e))) ≪≫
    eqToIso (((congrArg (fun g => (hoCat.map (A.map g) ⋙ hoPointsFunctor P.monoidal 1).obj
      (hoCat.mk e)) hf).trans
        (Functor.congr_obj (hoPointsFunctor_naturality P.monoidal _) (hoCat.mk e))).symm) ≪≫
    (hoPointsFunctor P.monoidal 1).mapIso i⟩

/-- Deligne–Kelly products label tensor products, naturally in external products of bimodule
categories. -/
theorem exists_prodIso :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∃ θ : ∀ {C D E : TensCat k}, TensCat.Product C D E → (label P C ⊗ label P D ≅ label P E),
      ∀ {C₁ C₂ C D₁ D₂ D : TensCat k} {TC : TensCat.Product C₁ C₂ C}
        {TD : TensCat.Product D₁ D₂ D} {M : BimodCatB C₁ D₁} {N : BimodCatB C₂ D₂}
        {R : BimodCatB C D}, BimodCatB.ExternalProduct M N TC TD R →
          (labelHom P M ⊗ₘ labelHom P N) ≫ (θ TD).hom = (θ TC).hom ≫ labelHom P R := by
  obtain ⟨θ, hnat, -⟩ := exists_tensorComparisons P.monoidal P.matchesProduct.1
  exact ⟨fun {C D E} T => θ ⟨(C, D, E), T⟩,
    fun {C₁ C₂ C D₁ D₂ D TC TD M N R} X => hnat (τ := ⟨(C₁, C₂, C), TC⟩)
      (τ' := ⟨(D₁, D₂, D), TD⟩) ⟨(M, N, R), X⟩⟩

include P in
/-- A presentation of a Tens space gives labels in its monoidal category on points. -/
theorem exists_labelData :
    Nonempty (@LabelData k _ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) _
      (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨θ, hθ⟩ := exists_prodIso P
  obtain ⟨ν⟩ := nonempty_unitIso P
  exact ⟨{ obj := label P, hom := fun M => labelHom P M, prodIso := fun T => θ T, unitIso := ν,
           obj_essSurj := nonempty_iso_label P, hom_surjective := fun f => labelHom_surjective P f,
           hom_eq_iff := fun _ _ => labelHom_eq_iff P, hom_regular := labelHom_regular P,
           hom_composite := fun c => (labelHom_composite P c).symm,
           prodIso_natural := fun e => hθ e }⟩

end BraidedDualizability.TensBridge
