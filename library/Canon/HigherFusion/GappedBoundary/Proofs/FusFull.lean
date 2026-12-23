import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.ValueArrows
import Canon.Lemmas.HigherFusion.GappedBoundary.Proofs.FdPart
import Canon.Lemmas.HigherFusion.GappedBoundary.Proofs.FullParts

/-!
# `Fus` as a full sub-3-category

A symmetric monoidal 3-category has an embedding of `Fus` exactly when a full part of its fully
dualizable part is equivalent to `Fus`.  The embedding is full: every 1-morphism of the fully
dualizable part between images of fusion categories is the image of a semisimple bimodule category.

## Main results

* `HigherFusion.FusEmbedding.nonempty_iff_exists_subGamma`: embeddings and full parts.
* `HigherFusion.FusEmbedding.exists_isArrowValue_of_isObjValue`: embeddings are full.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

open CobordismLow FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The fully dualizable part contains `Fus` as a full subcategory.**  A symmetric monoidal
3-category with the fully dualizable part `P` has an embedding of `Fus` exactly when a class of
objects of `P`, closed under equivalence and with the unit and the products of its members, spans a
full part of `P` that is equivalent to the 3-category `Fus` of fusion categories. -/
theorem nonempty_iff_exists_subGamma (P : FdPart C) :
    Nonempty (FusEmbedding C) ↔
      ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (T : TCPresentation ℂ A)
        (p : Set (P.part.obj (1 : ℕ)).Obj),
      (∀ a b, IsEquivalentObj (P.part.obj (1 : ℕ)) a b → a ∈ p → b ∈ p) ∧
      (∀ e : (P.part.obj (0 : ℕ)).Obj, objMap (P.part.map (SegalGamma.unitHom (1 : ℕ))) e ∈ p) ∧
      (∀ t : (P.part.obj (2 : ℕ)).Obj, objMap (P.part.map (SegalGamma.segalMorphism 2 0)) t ∈ p →
        objMap (P.part.map (SegalGamma.segalMorphism 2 1)) t ∈ p →
          objMap (P.part.map gammaFold) t ∈ p) ∧
      ∃ (M : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (b : M ⟶ fusGamma T)
        (e : M ⟶ subGamma P.part p Set.univ),
        IsSymmetricMonoidalComplete M ∧ (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((e.app m).app K) := by
  have hD : IsSymmetricMonoidalComplete P.part := P.isPart.2.1.2.1
  constructor
  · rintro ⟨E⟩
    obtain ⟨i, -, -⟩ := E.toFdPart.existsUnique_iso P
    have hE : IsSymmetricMonoidalComplete E.part := E.isPart.2.1.2.1
    refine ⟨E.tc, E.pres, (FullEmbedding.nonempty_iff_exists_subGamma hD).1 ⟨{
      E.embedding with
      incl := E.incl ≫ i.hom
      fullyFaithful := fun x y => (isDwyerKanEquivalence_homSpaceMapOfEq_iff_of
        isDwyerKanEquivalence_iff_of_levelwise (f := E.incl.app (1 : ℕ)) (b := i.hom.app (1 : ℕ))
        (a := 𝟙 _) (Category.id_comp _).symm (E.model_complete.2 _).1 (hE.2 _).1
        (E.model_complete.2 _).1 (hD.2 _).1 (fun _ => isWeakEquivalence_of_isIso _)
        (fun _ => isWeakEquivalence_of_isIso _) rfl rfl rfl rfl rfl rfl rfl rfl).1
          (E.fullyFaithful x y) }⟩⟩
  · rintro ⟨A, T, h⟩
    obtain ⟨F⟩ := (FullEmbedding.nonempty_iff_exists_subGamma hD).2 h
    exact ⟨{ P with tc := A, pres := T, embedding := F }⟩

variable (E : FusEmbedding C) {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}

/-- **An embedding of `Fus` is full.**  Every 1-morphism of the fully dualizable part between
images of two fusion categories is the image of a semisimple bimodule category between them. -/
theorem exists_isArrowValue_of_isObjValue {a b : (E.part.obj (1 : ℕ)).Obj}
    (ha : E.IsObjValue Φ (objMap (E.partι.app (1 : ℕ)) a))
    (hb : E.IsObjValue Ψ (objMap (E.partι.app (1 : ℕ)) b))
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) :
    ∃ M : FinBimodCat ℂ Φ Ψ, IsSemisimple M.carrier ∧
      E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f)) := by
  have hT := E.pres.complete
  have hC := E.isPart.1.2 (1 : ℕ)
  have hΦ := (E.exists_isObjValue_iff Φ).1 ⟨_, ha⟩
  have hΨ := (E.exists_isObjValue_iff Ψ).1 ⟨_, hb⟩
  have hD : IsCompleteNFoldSegal (E.part.obj (1 : ℕ)) := E.isPart.2.1.2.1.2 (1 : ℕ)
  have hι : Function.Injective (SSet.mapπ₀ ((E.partι.app (1 : ℕ)).app (op (zeroIndex 3)))) :=
    have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (zeroIndex 3))) := hC.1.kanComplex_level _
    FusCells.injective_mapπ₀ (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ) _)
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq
    (hι ((isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).1 hxa))
  obtain ⟨j⟩ := nonempty_hoCat_iso_of_π₀_mk_eq
    (hι ((isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).1 hyb))
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hD).1
    (i.hom ≫ hoCat.homMk f ≫ j.inv)
  obtain ⟨k, hk⟩ := (E.fullyFaithful x y).1 g
  obtain ⟨i'⟩ := nonempty_hoCat_iso_of_π₀_mk_eq
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 hx)
  obtain ⟨j'⟩ := nonempty_hoCat_iso_of_π₀_mk_eq
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 hy)
  obtain ⟨g', hg'⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hT).1
    (i'.inv ≫ hoCat.homMk (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k) ≫
      j'.hom)
  obtain ⟨M, hM⟩ := E.pres.one_essSurj g'
  have hm {X Y : NUpleSimplicialSpace.{0} 3} (F : X ⟶ Y) {u v : X.Obj} (l : (X.homSpace u v).Obj) :
      objMap ((curryMap F).app (op ⦋1⦌)) (objMap (homSpaceArrow _ u v) l) =
        objMap (homSpaceArrow Y _ _) (objMap (homSpaceMap F u v) l) :=
    (congrArg (fun t => t.app (op ⦋0⦌) l) (homSpaceMap_app_comp_fst F u v (op (zeroIndex 2)))).symm
  have h : E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f)) := by
    refine ⟨objMap (homSpaceArrow _ x y) k, ?_, ?_⟩
    · rw [hm]
      refine (isEquivalentObj_homSpaceArrow_iff hT _ _).2 ⟨Arrow.isoMk i' j' ?_⟩
      show i'.hom ≫ hoCat.homMk _ = hoCat.homMk _ ≫ j'.hom
      rw [hoCat.homMk_eq_of_isEquivalentObj hM, hg', Iso.hom_inv_id_assoc]
    · have e : objMap ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌))
          (objMap (homSpaceArrow _ x y) k) = objMap (homSpaceArrow _ _ _)
            (objMap (homSpaceMap (E.partι.app (1 : ℕ)) _ _)
              (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) k)) :=
        (congrArg (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)))
          (hm (E.incl.app (1 : ℕ)) k)).trans (hm _ _)
      rw [e]
      let F := hoCat.map (E.partι.app (1 : ℕ))
      refine (isEquivalentObj_homSpaceArrow_iff hC _ _).2
        ⟨Arrow.isoMk (F.mapIso i) (F.mapIso j) ?_⟩
      have hq : i.hom ≫ hoCat.homMk f =
          hoCat.homMk (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) k) ≫ j.hom := by
        rw [hoCat.homMk_eq_of_isEquivalentObj hk, hg, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      exact (congrArg (_ ≫ ·) (hoCat.map_map_homMk _ f).symm).trans
        (((F.map_comp _ _).symm.trans ((congrArg F.map hq).trans (F.map_comp _ _))).trans
          (congrArg (· ≫ _) (hoCat.map_map_homMk _ _)))
  exact ⟨M, (E.exists_isArrowValue_iff hΦ hΨ M).1 ⟨_, h⟩, h⟩

end HigherFusion.FusEmbedding
