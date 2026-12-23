import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# Products in a full subcomplex of a nerve

A full subcomplex of the nerve of a category is the nerve of the full subcategory on its objects. So
its products are the limits in its homotopy category, and a product of the nerve whose members and
whose apex lie in the full subcomplex is a product there.

## Main definitions and results

* `ComplementaryLemmas.NerveFullSubcategory.nerveIso`: the nerve of a full subcategory.
* `ComplementaryLemmas.NerveFullSubcategory.isProductCone_iff`: products are limits.
* `ComplementaryLemmas.NerveFullSubcategory.isProductCone_of_map_ι`: products of the nerve.
* `ComplementaryLemmas.NerveFullSubcategory.isSegalCommGroup_of_comp_ι`: commutative group objects.
-/

universe v u

open CategoryTheory Limits SSet Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas.NerveFullSubcategory

variable {C : Type u} [Category.{v} C] (S : (nerve C) _⦋0⦌ → Prop)

/-- The full subcategory on the objects of a full subcomplex. -/
abbrev Objects : Type u :=
  ObjectProperty.FullSubcategory fun X : C ↦ S (nerveEquiv.symm X)

/-- **The nerve of a full subcategory** is the full subcomplex of the nerve on its objects. -/
def nerveIso : nerve (Objects S) ≅ (SSet.fullSubcomplex (nerve C) S : SSet) where
  hom := Subcomplex.lift (nerveMap (ObjectProperty.ι _)) <| by
    rintro n _ ⟨σ, rfl⟩ f
    exact (congrArg S (nerveEquiv.symm_apply_apply _)).mp
      ((σ : ComposableArrows (Objects S) _).obj (f.toOrderHom 0)).property
  inv := {
    app n := ↾fun σ ↦ (ObjectProperty.lift _ (σ.1 : ComposableArrows C _) fun i ↦
      (congrArg S (nerveEquiv.symm_apply_apply _)).mpr
        (σ.2 (SimplexCategory.const _ _ i)) : ComposableArrows (Objects S) _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The homotopy category of a full subcomplex is the full subcategory on its objects. -/
abbrev toHo : Objects S ⥤ hoFunctor.obj (SSet.fullSubcomplex (nerve C) S : SSet) :=
  nerveToHomotopyCategory _ ⋙ (hoFunctor.map (nerveIso S).hom).toFunctor

instance : (toHo S).IsEquivalence := by
  have : (nerveToHomotopyCategory (Objects S)).IsEquivalence :=
    inferInstanceAs (InfinityCat.nerveToHo (C := Objects S)).IsEquivalence
  have : (hoFunctor.map (nerveIso S).hom).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso (nerveIso S))).isEquivalence_functor
  infer_instance

/-- The inclusion of a full subcomplex is the inclusion of the full subcategory. -/
theorem toHo_comp_map_ι :
    toHo S ⋙ (hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor =
      ObjectProperty.ι _ ⋙ nerveToHomotopyCategory C :=
  Arrow.functor_ext fun _ _ f ↦ Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((nerve.edgeMk f).map (nerveMap (ObjectProperty.ι _))).toTruncated
    (nerve.edgeMk f.hom).toTruncated
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The inclusion of a full subcomplex, on homotopy categories. -/
def mapιIso : (hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor ≅
    (toHo S).inv ⋙ ObjectProperty.ι _ ⋙ nerveToHomotopyCategory C :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (toHo S).asEquivalence.counitIso.symm _ ≪≫
      Functor.isoWhiskerLeft (toHo S).inv (eqToIso (toHo_comp_map_ι S))

/-- A full subcomplex of a nerve is full on homotopy categories. -/
theorem full_faithful_map_ι :
    (hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor.Full ∧
      (hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor.Faithful := by
  have : (nerveToHomotopyCategory C).IsEquivalence :=
    inferInstanceAs (InfinityCat.nerveToHo (C := C)).IsEquivalence
  exact ⟨.of_iso (mapιIso S).symm, .of_iso (mapιIso S).symm⟩

variable {S} {ι : Type}
  {F : Discrete ι ⥤ hoFunctor.obj (SSet.fullSubcomplex (nerve C) S : SSet)} {c : Cone F}

/-- **Products in a full subcomplex of a nerve** are the limits in its homotopy category. -/
theorem isProductCone_iff : IsProductCone c ↔ Nonempty (IsLimit c) :=
  have : (hoFunctor.map (nerveIso S).inv).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso (nerveIso S).symm)).isEquivalence_functor
  ⟨NerveProducts.nonempty_isLimit_of_isProductCone, fun ⟨hc⟩ ↦
    NerveProducts.isProductCone_of_isIso (nerveIso S).inv
      (NerveProducts.isProductCone_nerve_iff.2 ⟨isLimitOfPreserves _ hc⟩)⟩

/-- A product of a nerve that lies in a full subcomplex is a product there. -/
theorem isProductCone_of_map_ι
    (h : IsProductCone ((hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor.mapCone c)) :
    IsProductCone c := by
  obtain ⟨_, _⟩ := full_faithful_map_ι S
  obtain ⟨l⟩ := NerveProducts.nonempty_isLimit_of_isProductCone h
  exact isProductCone_iff.2 ⟨isLimitOfReflects _ l⟩

/-- **A commutative group object of a nerve that lies in a full subcomplex** is one there. -/
theorem isSegalCommGroup_of_comp_ι {M : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶
    (SSet.fullSubcomplex (nerve C) S : SSet)}
    (h : IsSegalCommGroup (M ≫ (SSet.fullSubcomplex (nerve C) S).ι)) : IsSegalCommGroup M := by
  obtain ⟨_, _⟩ := full_faithful_map_ι S
  let G := (hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor
  have hS : segalDiagram (M ≫ (SSet.fullSubcomplex (nerve C) S).ι) = segalDiagram M ⋙ G := by
    simp only [segalDiagram, Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.assoc, G]
  rw [IsSegalCommGroup, IsSegalCommMonoid, IsGrouplike, hS] at h
  refine ⟨fun n ↦ isProductCone_of_map_ι (h.1 n), ?_⟩
  exact h.2.map fun l ↦ isLimitOfReflects G ((isLimitMapConeBinaryFanEquiv G _ _).symm l)

end ComplementaryLemmas.NerveFullSubcategory
