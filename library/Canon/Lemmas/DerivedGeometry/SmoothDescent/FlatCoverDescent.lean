import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CopowerDescent
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.MarkedDescent.InitialObject
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Descent along a faithfully flat cover, under an algebra

Suppose that the modules satisfy descent along the Čech conerves of faithfully flat maps.  For
such a map `R ⟶ S` the coCartesian sections of the family of modules over the slice of dg
algebras under `R` then descend to the algebras that receive a map from `S` under `R`.

## Main results

* `DerivedGeometry.descends_of_isEquivalence_restrict`: an equivalence of restriction, in the
  form of `Descends`.
* `DerivedGeometry.descends_receiving_of_faithfullyFlat`: the cover.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt sectionFamily)
open SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

section Image

variable {L : SSet.{u}} [Quasicategory L]

omit [Quasicategory L] in
/-- The vertex of an edge lies over the end of the edge. -/
theorem forget_app_edgeVertex {x y : L _⦋0⦌} (e : Edge x y) :
    (altSlice.forget (SSet.const x : Δ[0] ⟶ L)).app (op ⦋0⦌) (altSlice.edgeVertex x e) = y :=
  yonedaEquiv_const y

/-- The objects receiving a map from `c` receive one from `s` when `c` does. -/
theorem imageVertices_forget_mono {s c : L _⦋0⦌} (e : Edge s c) :
    imageVertices (altSlice.forget (SSet.const c : Δ[0] ⟶ L)) ⊆
      imageVertices (altSlice.forget (SSet.const s : Δ[0] ⟶ L)) := by
  rintro z ⟨w, rfl⟩
  let p := altSlice.forget (SSet.const s : Δ[0] ⟶ L)
  have hp : leftFibrations p := altSlice.leftFibrations_forget _
  obtain ⟨σ, hσ⟩ := exists_lift_of_isStronglyInitial hp
    (altSlice.forget (SSet.const c : Δ[0] ⟶ L)) (HomInitial.isStronglyInitial_identity c)
    (altSlice.edgeVertex s e)
    ((forget_app_edgeVertex e).trans (yonedaEquiv_const c).symm)
  exact ⟨σ.app _ w, ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) w⟩

end Image

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The algebra of an object under `R`, at the one point set. -/
abbrev sliceBase (R : (semifreeAlgebras k).Obj) :
    altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k) ⟶
      DGAlgebra k ⊗ NFin.{u + 1} :=
  altSlice.forget _ ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))

/-- The augmentation and the levels, in the augmented simplex category. -/
abbrev levelInclusion :
    AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} AugmentedSimplexCategory :=
  AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up

/-- An equivalence of restriction for all finite sets is descent of single modules. -/
theorem descends_of_isEquivalence_restrict {B C : SSet.{u + 1}} (X : B ⟶ DGAlgebra k) (ι : C ⟶ B)
    (h : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (X ▷ NFin.{u + 1}) ι)) :
    Descends (moduleFamilyProj k) (X ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have hp := hq.isCoCartesianFibration_familiesProj (g := X ▷ NFin.{u + 1})
  have hp' := hq.isCoCartesianFibration_familiesProj (g := ι ▷ NFin.{u + 1} ≫ X ▷ NFin.{u + 1})
  have := hp.1
  have := hp'.1
  have hover := h.isEquivalenceOver hp hp' (coCartesianSectionsRestrict_proj _ _ _)
  refine (MarkedPair.Descends.iff_isEquivalence (q := moduleFamilyProj k)
    (g := X ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := ι ▷ NFin.{u + 1} ≫ X ▷ NFin.{u + 1}) (t' := NFin.pt.{u + 1} 1)
    hq.1 ?_ ?_ ?_).1 hover.isEquivalence_underlyingMap
  · rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_const, Category.comp_id]
  · rw [baseAt, ← comp_whiskerRight, lift_whiskerRight, Category.id_comp, comp_lift,
      comp_lift, comp_const, comp_const, Category.comp_id]
  · apply MonoidalClosed.curry_injective
    rfl

open CoherentNerve in
/-- The first copower of a cell extension and a quasi-isomorphic algebra under `R` receive maps
from one another in the slice under `R`. -/
theorem nonempty_edges_copower {R S : (semifreeAlgebras k).Obj} (E : CellExtension R.1)
    (φ : R.1 ⟶ S.1) (p : E.copower 1 ⟶ S.1) (hp : IsHomologyBijective p)
    (hφ : E.copowerBase 1 ≫ p = φ) :
    Nonempty (Edge (copowerPointValue (toUnderSlice (conerveFamily E)))
      (altSlice.edgeVertex (algebraVertex R) (algebraEdge φ))) ∧
    Nonempty (Edge (altSlice.edgeVertex (algebraVertex R) (algebraEdge φ))
      (copowerPointValue (toUnderSlice (conerveFamily E)))) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  let one : (semifreeAlgebras k).Obj := (conerveFunctor E).obj (FintypeCat.Skeleton.mk 1)
  let P : AsSmall.{u + 1} (Fin 2) ⥤ (semifreeAlgebras k).Obj :=
    AsSmall.down ⋙ ComposableArrows.mk₁ (homOfMap (X := one) p)
  have hηS : homOfMap (E.copowerBase 1) ≫ homOfMap (X := one) p = homOfMap φ :=
    (homOfMap_comp _ _).symm.trans (congrArg homOfMap hφ)
  let ηP : (Functor.const _).obj R ⟶ P :=
    { app := fun a => match a with
        | ⟨0⟩ => homOfMap (Y := one) (E.copowerBase 1)
        | ⟨1⟩ => homOfMap φ
      naturality := fun a b g => by
        match a, b with
        | ⟨0⟩, ⟨0⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨0⟩, ⟨1⟩ => exact (Category.id_comp _).trans hηS.symm
        | ⟨1⟩, ⟨1⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨1⟩, ⟨0⟩ =>
          exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.down) (by decide) }
  let ν : SSet.Edge (X := nerve (AsSmall.{u + 1} (Fin 2))) (nerveEquiv.symm ⟨0⟩)
      (nerveEquiv.symm ⟨1⟩) := nerve.edgeMk (AsSmall.up.map (homOfLE (Fin.zero_le 1)))
  let f := ν.map (toUnderSlice ηP)
  have hq := altSlice.leftFibrations_forget
    (SSet.const (vertexOf R) : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)
  have := hq.innerFibration
  have : SSet.Quasicategory (underSlice R) := SSet.quasicategory_of_innerFibration
    (altSlice.forget
      (SSet.const (vertexOf R) : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj))
  have hf : IsInvertibleEdge f := by
    refine (isInvertibleEdge_iff_isIso_class _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (hq.isInvertibleEdge_of_map ?_))
    refine ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ((isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f' := f.map (altSlice.forget _)) ?_
        (IsHomologyBijective.isInvertibleEdge (X := one) hp))) :)
    refine Eq.trans ?_ (congrArg (fun η : nerve (AsSmall.{u + 1} (Fin 2)) ⟶
      SimplicialNerve (semifreeAlgebras k).Obj => η.app (op ⦋1⦌) ν.edge)
        (altSlice.lift_forget' _ _ _ _ : toUnderSlice ηP ≫ _ = _)).symm
    exact congrArg (fun c => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) c)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₁ : (toUnderSlice ηP).app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) =
      altSlice.edgeVertex (algebraVertex R) (algebraEdge φ) := toUnderSlice_app_vertex _ _
  have h₀ : (toUnderSlice ηP).app (op ⦋0⦌) (nerveEquiv.symm ⟨0⟩) =
      copowerPointValue (toUnderSlice (conerveFamily E)) :=
    (toUnderSlice_app_vertex ηP ⟨0⟩).trans
      (toUnderSlice_app_vertex (conerveFamily E) (FintypeCat.Skeleton.mk 1)).symm
  obtain ⟨g, -, -, -⟩ := id hf
  exact ⟨⟨f.ofEq h₀ h₁⟩, ⟨g.ofEq h₁ h₀⟩⟩

/-- A functor on finite sets, on the augmented simplex category. -/
abbrev dAug' {L : SSet.{u + 1}} (F : nerve FintypeCat.Skeleton.{u + 1} ⟶ L) :
    nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ L :=
  nerveMap (AsSmall.down ⋙ augmentedSimplexToFin :
    AsSmall.{u + 1} AugmentedSimplexCategory ⥤ FintypeCat.Skeleton.{u + 1}) ≫ F

/-- The levels, after the extension to the augmented simplex category. -/
theorem levelInclusion_dAug' {L : SSet.{u + 1}} (F : nerve FintypeCat.Skeleton.{u + 1} ⟶ L) :
    nerveMap levelInclusion.{u} ≫ dAug' F = nerveMap smallSimplexToFin ≫ F := by
  rw [dAug', ← Category.assoc]
  refine congrArg (· ≫ F) ?_
  rfl

/-- The augmentation is initial in the augmented simplex category. -/
def augmentationInitial :
    Limits.IsInitial (AsSmall.up.obj WithInitial.star : AsSmall.{u + 1} AugmentedSimplexCategory) :=
  Limits.IsInitial.ofUniqueHom (fun _ => AsSmall.up.map (WithInitial.starInitial.to _))
    fun _ _ => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

/-- Copowers that start at an initial object descend along their levels when restriction from the
augmented simplex category does. -/
theorem descends_levels [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (R : (semifreeAlgebras k).Obj)
    (F : nerve FintypeCat.Skeleton.{u + 1} ⟶
      altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
    (h₀ : IsColimitCocone (nerveCocone (pointsCofan 0) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk 0))))
    (h : Descends (moduleFamilyProj k)
      ((dAug' F ≫ altSlice.forget _) ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (nerveMap levelInclusion)) :
    Descends (moduleFamilyProj k) (sliceBase R) (nerveMap smallSimplexToFin ≫ F) := by
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  rw [Category.assoc] at h
  have : IsEmpty ((nerve (Discrete (ULift.{u + 1} (Fin 0))) : SSet.{u + 1}) _⦋0⦌) :=
    ⟨fun x => (x.obj 0).as.down.elim0⟩
  let star : AsSmall.{u + 1} AugmentedSimplexCategory := AsSmall.up.obj WithInitial.star
  have hstar : IsStronglyInitial ((dAug' F).app (op ⦋0⦌) (nerveEquiv.symm star)) :=
    (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 h₀
  have h₁ : Descends (moduleFamilyProj k) (sliceBase R) (dAug' F) := by
    refine MarkedPair.Descends.of_comp_right
      (MarkedPair.descends_initialObject hq _ augmentationInitial) ?_
    refine (congrArg (Descends _ _) (const_comp (X := (Δ[0] : SSet.{u + 1})) _ _)).mpr ?_
    have := mono_of_point (SSet.const ((dAug' F).app (op ⦋0⦌) (nerveEquiv.symm star)) :
      Δ[0] ⟶ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
    refine MarkedPair.descends_of_leftAnodyne hq ?_ _
    exact (SSet.yonedaEquiv_symm_zero ((dAug' F).app (op ⦋0⦌) (nerveEquiv.symm star))) ▸
      hstar.leftAnodyne
  rw [← levelInclusion_dAug' F]
  exact h₁.comp h

variable (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
  CommDGAlgCat.IsFaithfullyFlatMap φ →
  ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
    IsAugmentedCechConerve (algebraEdge φ) X →
    X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
      InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
        (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))

include hflat in
/-- **Sections over the slice under `R` descend to the algebras receiving a map from a faithfully
flat cover.** -/
theorem descends_receiving_of_faithfullyFlat {R S : (semifreeAlgebras k).Obj} (φ : R.1 ⟶ S.1)
    (hφ : CommDGAlgCat.IsFaithfullyFlatMap φ) :
    Descends (moduleFamilyProj k) (sliceBase R)
      (InfinityCat.fullSubcomplex (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
        (imageVertices (altSlice.forget (SSet.const (altSlice.edgeVertex (algebraVertex R)
          (algebraEdge φ)) : Δ[0] ⟶
            altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))))).ι := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let L := altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)
  have hL : leftFibrations (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) :=
    altSlice.leftFibrations_forget _
  have := hL.innerFibration
  have : Quasicategory L :=
    quasicategory_of_innerFibration (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ _))
  obtain ⟨E, p, hp, hφE⟩ := exists_copower_factorization R.2 S.2 φ
  let F : nerve FintypeCat.Skeleton.{u + 1} ⟶ L := CoherentNerve.toUnderSlice (conerveFamily E)
  have hF : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n))) := fun n => by
    have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (SimplicialCategory.sHom X Y) :=
      fun X Y => kanComplex_mapsUnderForms Y.1 X.2
    have : ∀ Z, HomotopicalAlgebra.Fibration (CoherentNerve.sPrecomp
        ((conerveFamily E).app (FintypeCat.Skeleton.mk 1)) Z) :=
      fibration_sPrecomp_conerveFamily E
    exact CoherentNerve.isColimitCocone_toUnderSlice (conerveFamily E) n
      (existsUnique_sHom_conerveFunctor E n)
  -- the cover and the first copower receive maps from one another
  obtain ⟨e₁, e₂⟩ : Nonempty (Edge (copowerPointValue F) (altSlice.edgeVertex _ (algebraEdge φ))) ∧
      Nonempty (Edge (altSlice.edgeVertex _ (algebraEdge φ)) (copowerPointValue F)) := by
    exact nonempty_edges_copower E φ p hp hφE
  have himage : imageVertices (altSlice.forget (SSet.const (copowerPointValue F) : Δ[0] ⟶ L)) =
      imageVertices (altSlice.forget (SSet.const (altSlice.edgeVertex (algebraVertex R)
        (algebraEdge φ)) : Δ[0] ⟶ L)) :=
    Set.Subset.antisymm (imageVertices_forget_mono e₂.some) (imageVertices_forget_mono e₁.some)
  rw [← himage, descends_iff_of_copowers F hq _ hF]
  have hd : dAug' (CoherentNerve.toUnderSlice (conerveFamily E)) ≫ altSlice.forget _ = conerveModel E :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (altSlice.lift_forget' _ _ _ _))
  exact descends_levels R F (hF 0) (hd.symm ▸ descends_of_isEquivalence_restrict (conerveModel E) _ (hflat R S φ hφ _
    (isAugmentedCechConerve_conerveModel E φ p hp hφE) (conerveModel_star E)))

end DerivedGeometry
