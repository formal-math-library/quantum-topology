/-
Cocones on the configurations in one disc and their value at the whole disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ConfigurationModel
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ExtendEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Generation
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.FrontLoopExtension

/-!
# Cocones on the configurations in one disc

A morphism of cocones on the configurations inside some discs is determined at the whole discs. On
the configurations in one disc every isomorphism at the whole disc is one of a morphism: these
cocones are pulled back from the surface without handles, where the front disc has no loops round
handles to respect.

* `DiscSystem.Cocone.Hom.ext_of_generates`, `DiscSystem.Cocone.Hom.ext_of_whole`
* `DiscSystem.wholeFunctor`, `DiscSystem.faithful_wholeFunctor`
* `DiscSystem.exists_iso_of_wholeDisc`, `DiscSystem.existsUnique_iso_postcomp`
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe w uY u v uE vE

variable {S : DiscSystem.{uY}} {k : Type w} [CommRing k] {A : Type u} [Category.{v} A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]

section Determined

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]

/-- A morphism of cocones compares the operations. -/
def Cocone.Hom.comparison {σ σ' : Cocone S A E k} (f : σ.Hom σ') :
    Comparison σ.ops σ'.ops (Map.id S) (𝟭 E) where
  app r := f.iso r ≪≫ Value.idMapIso σ'.value r
  relabel_comm τ e X :=
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((congr_app (congr_app (f.relabel_comm τ) ⟨e⟩) X).trans
        (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _).symm))
  fuse_comm e X :=
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((congr_app (congr_app (f.fuse_comm _) ⟨e⟩) X).trans
        (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _).symm))
  unit_comm e X :=
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((congr_app (congr_app (f.unit_comm _) ⟨e⟩) X).trans
        (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _).symm))

/-- Morphisms of cocones which agree at a generating family are equal. -/
theorem Cocone.Hom.ext_of_generates {σ σ' : Cocone S A E k} {f g : σ ⟶ σ'} {n : ℕ} {y : S.Y n}
    (hgen : ∀ r (e : S.Y r), ∃ c : DiscConfiguration r n, Joined (S.pre c y) e)
    (h : (f.iso n).hom.app ⟨y⟩ = (g.iso n).hom.app ⟨y⟩) : f = g := by
  have e := Comparison.app_eq_of_generates (κ := f.comparison) (κ' := g.comparison) hgen
    (congrArg (· ≫ (Value.idMapIso σ'.value n).hom.app ⟨y⟩) h)
  refine Cocone.Hom.ext (funext fun r ↦ Iso.ext (NatTrans.ext (funext fun x ↦ ?_)))
  refine NatTrans.ext (funext fun X ↦ ?_)
  exact ((Category.comp_id _).symm.trans
    (congrArg (fun a ↦ (a.hom.app x).app X) (congrFun e r))).trans (Category.comp_id _)

/-- Morphisms of cocones on configurations are determined at the whole discs. -/
theorem Cocone.Hom.ext_of_whole {n : ℕ} {σ σ' : Cocone (conf n) A E k} {f g : σ ⟶ σ'}
    (h : (f.iso n).hom.app ⟨DiscConfiguration.relabel 1⟩ =
      (g.iso n).hom.app ⟨DiscConfiguration.relabel 1⟩) : f = g :=
  Cocone.Hom.ext_of_generates (fun _ e ↦ ⟨e, by
    rw [show (conf n).pre e (DiscConfiguration.relabel 1) = e from compConfig_relabel_one e]
    exact Joined.refl e⟩) h

variable (k A E) in
/-- The value at the whole disc, as a functor of the object in it. -/
def wholeFunctor : Cocone (conf 1) A E k ⥤ A ⥤ E where
  obj σ := DiscTuple.update (fun _ ↦ 𝟙_ A) 0 ⋙
    (σ.value 1).obj ⟨DiscConfiguration.relabel 1⟩
  map f := Functor.whiskerLeft _ ((f.iso 1).hom.app _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism of cocones on configurations in one disc is determined at the whole disc. -/
instance faithful_wholeFunctor : (wholeFunctor k A E).Faithful where
  map_injective {σ σ'} f g h := Cocone.Hom.ext_of_whole <| NatTrans.ext <| funext fun X ↦ by
    obtain ⟨a, rfl⟩ : ∃ a, (DiscTuple.update (fun _ ↦ 𝟙_ A) (0 : Fin 1)).obj a = X :=
      ⟨X 0, funext fun i ↦ by
        rw [Subsingleton.elim i 0]
        exact Function.update_self (β := fun _ : Fin 1 ↦ A) 0 (X 0) fun _ ↦ 𝟙_ A⟩
    exact NatTrans.congr_app h a

end Determined

section Plane

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]

/-- On the surface without handles an isomorphism at the front disc is that of a morphism. -/
theorem exists_hom_at_frontDisc (P : GluingPattern 0) (σ σ' : DiscCocone k A E P.orientation)
    (e : DiscEmbeddings P.orientation 1) (he : e = P.frontDisc)
    (ζ : σ.oneDisc e ≅ σ'.oneDisc e) :
    ∃ f : σ.Hom σ', Functor.whiskerLeft _ ((f.iso 1).hom.app ⟨e⟩) = ζ.hom := by
  subst he
  exact GluingPattern.exists_hom_of_frontLoop ζ fun a ↦ a.elim0

/-- The configurations in the front disc of the surface without handles, as a map of systems. -/
def frontMap : Map (conf 1) (disc HalfPlane.pattern.orientation) :=
  orbitMap _ HalfPlane.pattern.frontDisc

/-- The front disc induces equivalences on paths of configurations and of discs. -/
instance isEquivalence_frontMap (r : ℕ) :
    (FundamentalGroupoid.map (frontMap.toMap r)).IsEquivalence :=
  isEquivalence_map_frontOrbit r

/-- An isomorphism at the whole disc of cocones on the configurations in it extends to the
cocones. -/
theorem exists_map_wholeFunctor_eq
    {σ σ' : Cocone (conf 1) A E k}
    (ζ : (wholeFunctor k A E).obj σ ≅ (wholeFunctor k A E).obj σ') :
    ∃ f : σ ⟶ σ', (wholeFunctor k A E).map f = ζ.hom := by
  let F := comapFunctor (k := k) (A := A) (E := E) frontMap
  let a := F.objObjPreimageIso σ
  let a' := F.objObjPreimageIso σ'
  let D := discEquivalence (A := A) (E := E) (k := k) HalfPlane.pattern.orientation
  obtain ⟨f, hf⟩ := exists_hom_at_frontDisc HalfPlane.pattern (D.functor.obj (F.objPreimage σ))
    (D.functor.obj (F.objPreimage σ'))
    ((frontMap.toMap 1) (DiscConfiguration.relabel 1)) (orbitMap_one _ _)
    ((wholeFunctor k A E).mapIso a ≪≫ ζ ≪≫ ((wholeFunctor k A E).mapIso a').symm)
  let g : F.objPreimage σ ⟶ F.objPreimage σ' :=
    ⟨f.iso, f.relabel_comm, f.fuse_comm, f.unit_comm⟩
  have hg : (wholeFunctor k A E).map (F.map g) =
      (wholeFunctor k A E).map a.hom ≫ ζ.hom ≫ (wholeFunctor k A E).map a'.inv := hf
  exact ⟨a.inv ≫ F.map g ≫ a'.hom, by
    simp only [Functor.map_comp, hg, Category.assoc]
    simp [← Functor.map_comp]⟩

/-- Cocones on the configurations in one disc with isomorphic values at the whole disc are
isomorphic, compatibly with those values. -/
theorem exists_iso_of_wholeDisc
    {σ σ' : Cocone (conf 1) A E k}
    (ζ : (wholeFunctor k A E).obj σ ≅ (wholeFunctor k A E).obj σ') :
    ∃! f : σ ≅ σ', (wholeFunctor k A E).mapIso f = ζ := by
  obtain ⟨f, hf⟩ := exists_map_wholeFunctor_eq ζ
  obtain ⟨g, hg⟩ := exists_map_wholeFunctor_eq ζ.symm
  refine ⟨⟨f, g, (wholeFunctor k A E).map_injective ?_, (wholeFunctor k A E).map_injective ?_⟩,
    Iso.ext hf, fun f' hf' ↦
      Iso.ext ((wholeFunctor k A E).map_injective ((congrArg Iso.hom hf').trans hf.symm))⟩ <;>
    simp [hf, hg]

/-- The value at the whole disc is additive. -/
theorem additive_wholeFunctor (σ : Cocone (conf 1) A E k) :
    ((wholeFunctor k A E).obj σ).Additive :=
  σ.additive _ _ 0

/-- The value at the whole disc is linear. -/
theorem linear_wholeFunctor (σ : Cocone (conf 1) A E k) :
    haveI := additive_wholeFunctor σ
    ((wholeFunctor k A E).obj σ).Linear k :=
  σ.linear _ _ 0

/-- The value at the whole disc preserves colimits. -/
theorem preservesColimits_wholeFunctor (σ : Cocone (conf 1) A E k) :
    PreservesColimitsOfSize.{v, v} ((wholeFunctor k A E).obj σ) :=
  σ.preservesColimits _ _ 0

/-- A cocone with the identity at the whole disc, followed by a functor, is the only cocone with
that functor at the whole disc. -/
theorem existsUnique_iso_postcomp
    (α : Cocone (conf 1) A A k)
    (hα : (wholeFunctor k A A).obj α ≅ 𝟭 A) (F : A ⥤ E) [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{v, v} F] {σ : Cocone (conf 1) A E k}
    (ζ : (wholeFunctor k A E).obj σ ≅ F) :
    ∃! f : σ ≅ α.postcomp F, (wholeFunctor k A E).mapIso f =
      ζ ≪≫ F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight hα.symm F :=
  exists_iso_of_wholeDisc (σ' := α.postcomp F)
    (ζ ≪≫ F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight hα.symm F)

end Plane

end FactorizationHomology.Bridge.DiscSystem

end
