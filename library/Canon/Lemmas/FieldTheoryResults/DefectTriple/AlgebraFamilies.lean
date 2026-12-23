/-
Families of colours of left modules without module colours.
-/
import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges
import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# The part of algebra colours of the envelope of left modules

The families without module colours form the envelope of the operad of associative algebras inside
that of left modules.  A morphism between them is coCartesian in the one exactly when it is in the
other, so functors of two variables restrict to it (Lurie, *Higher algebra*, 4.2.1.4).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.algebraEnvelope`, with
  `FieldTheoryResults.DefectTriple.isCoCartesianEdge_algebraEnvelope_iff`.
* `FieldTheoryResults.DefectTriple.restrictToAlgebraFamilies`, `FieldTheoryResults.DefectTriple.restrictToModuleColour`:
  the two restrictions of a functor of two variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The families without module colours. -/
def hasNoModulePoint : ObjectProperty ModuleFamily.{u} :=
  fun X => X.points.2 = ∅

/-- The inclusion of the families without module colours. -/
abbrev algebraInclusion : hasNoModulePoint.{u}.FullSubcategory ⥤ ModuleFamily.{u} :=
  hasNoModulePoint.ι

/-- The envelope of the algebra colours, as a map to pointed finite sets. -/
def algebraEnvelope : nerve hasNoModulePoint.{u}.FullSubcategory ⟶ NFin.{u} :=
  nerveMap (algebraInclusion ⋙ ModuleFamily.indexFunctor)

/-- The envelope of the algebra colours is a part of that of left modules. -/
theorem nerveMap_algebraInclusion_comp :
    nerveMap algebraInclusion.{u} ≫ moduleEnvelope = algebraEnvelope :=
  rfl

/-- A morphism of families without module colours is coCartesian exactly when it is so in the
envelope of left modules. -/
theorem isCoCartesianEdge_algebraEnvelope_iff {X Y : hasNoModulePoint.{u}.FullSubcategory}
    (f : X ⟶ Y) :
    IsCoCartesianEdge algebraEnvelope (ComposableArrows.mk₁ f) ↔
      IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f.hom) := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · let P : hasNoModulePoint.{u}.FullSubcategory :=
      ⟨ModuleFamily.pushforward X.obj f.hom.1.2, Set.eq_empty_iff_forall_notMem.2 fun _ ht =>
        Set.eq_empty_iff_forall_notMem.1 X.property _ ht⟩
    let t : X.obj ⟶ P.obj := ModuleFamily.toPushforward X.obj f.hom.1.2
    have hP := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor t).1
      (ModuleFamily.isCoCartesianEdge_toPushforward X.obj f.hom.1.2)
    have hF := (isCoCartesianEdge_nerveMap_mk₁_iff
      (algebraInclusion ⋙ ModuleFamily.indexFunctor) f).1 hf
    let I : ∀ Z : ModuleFamily.{u}, FinPtd.of.{u} Z.card ⟶ FinPtd.of Z.card := fun _ => 𝟙 _
    obtain ⟨h, ⟨hh₁, hh₂⟩, -⟩ := hP f.hom (I _) (Category.comp_id _)
    obtain ⟨h', ⟨hh'₁, hh'₂⟩, -⟩ := hF (z := P) (ObjectProperty.homMk t) (I _) (Category.comp_id _)
    have hh'₂' : f.hom ≫ h'.hom = t := congrArg (fun k : X ⟶ P => k.hom) hh'₂
    have e₁ : h ≫ h'.hom = 𝟙 _ := (hP t (I _) (Category.comp_id _)).unique
      ⟨(ModuleFamily.indexFunctor.map_comp h h'.hom).trans
        ((congrArg₂ (· ≫ ·) hh₁ hh'₁).trans (Category.comp_id _)),
        by rw [← Category.assoc, hh₂, hh'₂']⟩
      ⟨ModuleFamily.indexFunctor.map_id _, Category.comp_id _⟩
    have e₂ : h'.hom ≫ h = 𝟙 _ := congrArg (fun k : Y ⟶ Y => k.hom)
      ((hF f (I _) (Category.comp_id _)).unique (y₁ := h' ≫ ObjectProperty.homMk h) (y₂ := 𝟙 Y)
      ⟨(ModuleFamily.indexFunctor.map_comp h'.hom h).trans
        ((congrArg₂ (· ≫ ·) hh'₁ hh₁).trans (Category.comp_id _)),
        ObjectProperty.hom_ext _ ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ h) hh'₂').trans hh₂))⟩
      ⟨(algebraInclusion ⋙ ModuleFamily.indexFunctor).map_id _, Category.comp_id _⟩)
    refine (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor f.hom).2 fun Z g w hw => ?_
    obtain ⟨k, ⟨hk₁, hk₂⟩, hk⟩ := hP g w hw
    refine ⟨h'.hom ≫ k, ⟨?_, ?_⟩, fun m hm => ?_⟩
    · exact (ModuleFamily.indexFunctor.map_comp h'.hom k).trans
        ((congrArg₂ (· ≫ ·) hh'₁ hk₁).trans (Category.id_comp w))
    · rw [← Category.assoc, hh'₂', hk₂]
    · have := hk (h ≫ m) ⟨(ModuleFamily.indexFunctor.map_comp h m).trans
        ((congrArg₂ (· ≫ ·) hh₁ hm.1).trans (Category.id_comp w)),
        by rw [← Category.assoc, hh₂, hm.2]⟩
      rw [← this, ← Category.assoc, e₂, Category.id_comp]
  · have hF := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor f.hom).1 hf
    refine (isCoCartesianEdge_nerveMap_mk₁_iff
      (algebraInclusion ⋙ ModuleFamily.indexFunctor) f).2 fun Z g w hw => ?_
    obtain ⟨k, ⟨hk₁, hk₂⟩, hk⟩ := hF g.hom w hw
    exact ⟨ObjectProperty.homMk k, ⟨hk₁, ObjectProperty.hom_ext _ hk₂⟩, fun m hm =>
      ObjectProperty.hom_ext _ (hk m.hom ⟨hm.1, congrArg (fun k : X ⟶ Z => k.hom) hm.2⟩)⟩

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- Functors of two variables restrict to the algebra colours. -/
def restrictToAlgebraFamilies :
    (FunBitensor moduleEnvelope p q : SSet.{u}) ⟶ FunBitensor algebraEnvelope p q :=
  SectionKan.restrict (q := q) (nerveMap algebraInclusion.{u} ▷ E)
    (by rw [smashProj, smashProj, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      nerveMap_algebraInclusion_comp, Category.id_comp])
    fun s hs _ e e' he he' => by
      obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      rw [homVertexEquiv_symm_pre_app]
      refine (congrArg (fun z => IsCoCartesianEdge q
        (((homVertexEquiv (nerve ModuleFamily.{u} ⊗ E) V).symm s).app (op ⦋1⦌) z))
        (Prod.ext (nerveMap_app_mk₁ algebraInclusion f) rfl :
          (nerveMap algebraInclusion.{u} ▷ E).app (op ⦋1⦌) (ComposableArrows.mk₁ f, e') =
            (ComposableArrows.mk₁ f.hom, e'))).mpr
        (hs _ _ ((isCoCartesianEdge_algebraEnvelope_iff f).1 he) he')

/-- The restriction at a vertex of the module colour is symmetric monoidal. -/
def restrictToModuleColour :
    (FunBitensor moduleEnvelope p q : SSet.{u}) ⟶ FunTensor p q :=
  SectionKan.restrict (q := q) (moduleInclusion E) (moduleInclusion_comp_smashProj p)
    fun s hs hsv => by
      refine ⟨?_, fun e he => ?_⟩
      · have h : (homVertexEquiv _ V).symm s ≫ q = smashProj moduleEnvelope p :=
          (congrArg (homVertexEquiv (nerve ModuleFamily.{u} ⊗ E) NFin.{u}).symm
            ((vertex_mem_fibre_iff _ _ _).1 hsv)).trans (Equiv.symm_apply_apply _ _)
        rw [homVertexEquiv_symm_pre_app, Category.assoc, h, moduleInclusion_comp_smashProj]
      · rw [homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply]
        refine hs _ _ ?_ he
        refine (congrArg (IsCoCartesianEdge moduleEnvelope)
          (const_app_one (nerveEquiv.symm ModuleFamily.module.{u}) e)).mpr ?_
        have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
        exact isCoCartesianEdge_σ (p := moduleEnvelope) (innerFibration_nerveMap _) _

/-- Restriction to the module colour is restriction of sections. -/
theorem restrictToModuleColour_ι :
    restrictToModuleColour p q ≫ (FunTensor p q).ι =
      (FunBitensor moduleEnvelope p q).ι ≫ (MonoidalClosed.pre (moduleInclusion E)).app V :=
  SectionKan.restrict_ι (q := q) (moduleInclusion E) _ _

end FieldTheoryResults.DefectTriple

end
