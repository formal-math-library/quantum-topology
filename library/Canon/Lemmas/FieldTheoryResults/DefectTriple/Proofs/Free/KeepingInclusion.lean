/-
Sections that keep coCartesian morphisms among all sections on the two parts of a stage.
-/
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.SplitKeeping
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.WideFree

/-!
# Keeping sections as full parts of all sections

Restriction of sections along an isomorphism of the index, with any condition at the source, is
fully faithful.  So the sections on split families that keep coCartesian morphisms, and their
non-absorbing parts, sit fully faithfully among all sections on split families and on the wide
part of their stage (Lurie, *Higher algebra*, Definition 2.1.2.7).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.isFullyFaithful_restrict_of_iso`
* `FieldTheoryResults.DefectTriple.keepingInclusion_wideValue`
* `FieldTheoryResults.DefectTriple.splitKeepingInclusion`, `keepingInclusion`, both fully faithful, with
  `splitKeepingInclusion_restrictWide`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- **Restriction of sections along an isomorphism, forgetting a condition, is fully faithful.** -/
theorem isFullyFaithful_restrict_of_iso {X S K K' : SSet.{u}} {q : X ⟶ S} [InnerFibration q]
    {u₀ : K ⟶ S} {v : K' ⟶ S} {P : Set (((ihom K').obj X) _⦋0⦌)} (i : K ≅ K')
    (h : i.hom ≫ v = u₀) :
    InfinityCat.IsFullyFaithful (SectionKan.restrict (q := q) (P := P) (Q := Set.univ) i.hom h
      fun _ _ _ => trivial) := by
  let A := fullSections q v P
  let B := fullSections q u₀ (Set.univ : Set (((ihom K).obj X) _⦋0⦌))
  let back := (MonoidalClosed.pre i.inv).app X
  have := quasicategory_fullSections q v P
  have := quasicategory_fullSections q u₀ (Set.univ : Set (((ihom K).obj X) _⦋0⦌))
  have hback : (MonoidalClosed.pre i.hom).app X ≫ back = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, i.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  have hforth : back ≫ (MonoidalClosed.pre i.hom).app X = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, i.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  let F := SectionKan.restrict (q := q) (P := P) (Q := Set.univ) i.hom h fun _ _ _ => trivial
  have hF : F ≫ B.ι ≫ back = A.ι := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ back) (restrict_ι _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (A.ι ≫ ·) hback).trans (Category.comp_id _))
  let T : Set ((B : SSet.{u}) _⦋0⦌) := {x | back.app _ x.1 ∈ P}
  have hle : Subcomplex.range ((InfinityCat.fullSubcomplex (B : SSet.{u}) T).ι ≫ B.ι ≫ back) ≤ A := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
    · rw [Category.assoc, Category.assoc, ← (MonoidalClosed.pre i.inv).naturality q,
        ← Category.assoc B.ι, show B.ι ≫ (ihom K).map q = SSet.const (homVertexEquiv K _ u₀) by
          rw [← Subcomplex.homOfLE_ι (inf_le_left : B ≤ sections q u₀), Category.assoc,
            fibre_ι_comp, comp_const], const_comp, comp_const]
      exact congrArg SSet.const ((homVertexEquiv K' S).symm.injective
        ((homVertexEquiv_symm_pre_app i.inv _).trans (by simp [← h])))
    · exact (vertex_mem_fullSubcomplex_iff _).1 y.2
  let g : (A : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex (B : SSet.{u}) T : SSet.{u}) :=
    Subcomplex.lift F (range_le_fullSubcomplex _ fun y => by
      change back.app _ (F.app _ y).1 ∈ P
      have e := congrArg (fun φ : (A : SSet.{u}) ⟶ (ihom K').obj X => φ.app (op ⦋0⦌) y) hF
      exact (congrArg (· ∈ P) e).mpr ((vertex_mem_fullSubcomplex_iff _).1 y.2.2))
  have : IsIso g := by
    refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
    · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
        ← Category.assoc g, Subcomplex.lift_ι, hF]
    · rw [← cancel_mono (InfinityCat.fullSubcomplex (B : SSet.{u}) T).ι, Category.assoc, Subcomplex.lift_ι,
        Category.id_comp, ← cancel_mono B.ι, Category.assoc,
        show F ≫ B.ι = A.ι ≫ (MonoidalClosed.pre i.hom).app X from restrict_ι _ _ _,
        Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, hforth, Category.comp_id]
  exact isFullyFaithful_of_lifting (F := F) g (Subcomplex.lift_ι _ _) fun _ _ => inferInstance

/-- A map of parts along precomposition precomposes the maps of their vertices. -/
theorem homVertexEquiv_symm_of_ι_eq {X K K' : SSet.{u}} {Z : ((ihom K').obj X).Subcomplex}
    {B : ((ihom K).obj X).Subcomplex} {F : (Z : SSet.{u}) ⟶ (B : SSet.{u})} {a : K ⟶ K'}
    (h : F ≫ B.ι = Z.ι ≫ (MonoidalClosed.pre a).app X) (d : (Z : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K X).symm (F.app _ d).1 = a ≫ (homVertexEquiv K' X).symm d.1 := by
  have h' := congrArg (fun φ : (Z : SSet.{u}) ⟶ (ihom K).obj X => φ.app (op ⦋0⦌) d) h
  have hF : (F.app (op ⦋0⦌) d).1 = (F ≫ B.ι).app (op ⦋0⦌) d := by
    rw [NatTrans.comp_app_apply]
    rfl
  have hp : (Z.ι ≫ (MonoidalClosed.pre a).app X).app (op ⦋0⦌) d =
      ((MonoidalClosed.pre a).app X).app (op ⦋0⦌) d.1 := by
    rw [NatTrans.comp_app_apply]
    rfl
  rw [hF, show (F ≫ B.ι).app (op ⦋0⦌) d = _ from h', hp]
  exact homVertexEquiv_symm_pre_app a d.1

/-- The index of the split families. -/
abbrev splitIndex : SplitFamily.{u} ⥤ FinPtd.{u} :=
  splitInclusion ⋙ ModuleFamily.indexFunctor

/-- The wide part of the stage as the non-absorbing category. -/
def widePartFunctor : WidePart nonAbsorbing.{u} ⥤ NonAbsorbing.{u} where
  obj b := ⟨b.obj.obj⟩
  map {_ b} f := ⟨f.hom.1, f.hom.2.2 b.property⟩

/-- The non-absorbing category as the wide part of the stage. -/
def toWidePart : NonAbsorbing.{u} ⥤ WidePart nonAbsorbing.{u} where
  obj b := widePoint nonAbsorbing b.obj
  map f := ObjectProperty.homMk ⟨f.hom, le_rfl, fun _ => f.property⟩

/-- The two are inverse. -/
def widePartIso : nerve (WidePart nonAbsorbing.{u}) ≅ nerve NonAbsorbing.{u} where
  hom := nerveMap widePartFunctor
  inv := nerveMap toWidePart
  hom_inv_id := by
    have e : widePartFunctor.{u} ⋙ toWidePart = 𝟭 _ := by
      refine CategoryTheory.Functor.hext (fun b => ?_) fun a b f => ?_
      · exact ObjectProperty.FullSubcategory.ext (Stage.ext rfl b.property.symm)
      · obtain ⟨⟨o, t, m⟩, (ha : t = 0)⟩ := a
        obtain ⟨⟨o', t', m'⟩, (hb : t' = 0)⟩ := b
        subst ha hb
        exact HEq.rfl
    exact (congrArg nerveMap e).trans rfl
  inv_hom_id := rfl

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The sections that keep coCartesian morphisms, among all sections on split families. -/
def splitKeepingInclusion :
    (splitKeepingSections q : SSet.{u}) ⟶
      (baseSections q splitIndex.{u} : SSet.{u}) :=
  SectionKan.restrict (Iso.refl (nerve SplitFamily.{u})).hom rfl fun _ _ _ => trivial

/-- The keeping sections without absorption, among all sections on the wide part. -/
def keepingInclusion :
    (NonAbsorbing.keepingSections q : SSet.{u}) ⟶
      (widePartSections nonAbsorbing q splitIndex.{u} : SSet.{u}) :=
  SectionKan.restrict widePartIso.hom rfl fun _ _ _ => trivial

/-- The inclusion on split families is fully faithful. -/
theorem isFullyFaithful_splitKeepingInclusion [InnerFibration q] :
    InfinityCat.IsFullyFaithful (splitKeepingInclusion q) :=
  isFullyFaithful_restrict_of_iso (Iso.refl _) rfl

/-- The inclusion without absorption is fully faithful. -/
theorem isFullyFaithful_keepingInclusion [InnerFibration q] :
    InfinityCat.IsFullyFaithful (keepingInclusion q) :=
  isFullyFaithful_restrict_of_iso widePartIso rfl

/-- The inclusion keeps the map of a section on split families. -/
theorem homVertexEquiv_symm_splitKeepingInclusion
    (d : (splitKeepingSections q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv (nerve SplitFamily.{u}) V).symm ((splitKeepingInclusion q).app _ d).1 =
      (homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1 :=
  (homVertexEquiv_symm_of_ι_eq (F := splitKeepingInclusion q) (restrict_ι _ _ _) d).trans
    (Category.id_comp _)

/-- The restriction keeps the map of a section. -/
theorem homVertexEquiv_symm_restrictNonAbsorbing
    (d : (splitKeepingSections q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv (nerve NonAbsorbing.{u}) V).symm ((restrictNonAbsorbing q).app _ d).1 =
      nerveMap nonAbsorbingInclusion.{u} ≫
        (homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1 :=
  homVertexEquiv_symm_of_ι_eq (F := restrictNonAbsorbing q) (restrict_ι _ _ _) d

/-- The inclusion keeps the values without absorption. -/
theorem keepingInclusion_wideValue (b : SplitFamily.{u}) :
    keepingInclusion q ≫ wideValue b = (NonAbsorbing.keepingSections q).ι ≫
      evalVertex V (nerveEquiv.symm (⟨b⟩ : NonAbsorbing.{u})) := by
  have e : keepingInclusion q ≫ (widePartSections nonAbsorbing q splitIndex.{u}).ι =
      (NonAbsorbing.keepingSections q).ι ≫ (MonoidalClosed.pre widePartIso.{u}.hom).app V :=
    restrict_ι _ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex V _) e).trans
    ((Category.assoc _ _ _).trans (congrArg ((NonAbsorbing.keepingSections q).ι ≫ ·) ?_)))
  exact (pre_evalVertex _ _).trans (congrArg (evalVertex V) (ComposableArrows.ext₀ rfl))

/-- The restrictions agree. -/
theorem splitKeepingInclusion_restrictWide :
    splitKeepingInclusion q ≫ restrictWide nonAbsorbing q splitIndex =
      restrictNonAbsorbing q ≫ keepingInclusion q := by
  have hcomp : ∀ {K K' K'' : SSet.{u}} (b : K ⟶ K') (c : K' ⟶ K''),
      (MonoidalClosed.pre c).app V ≫ (MonoidalClosed.pre b).app V =
        (MonoidalClosed.pre (b ≫ c)).app V := fun b c => by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  have both : ∀ {Q K K' : SSet.{u}} {Z : ((ihom Q).obj V).Subcomplex}
      {B : ((ihom K).obj V).Subcomplex} {C : ((ihom K').obj V).Subcomplex}
      (f : (Z : SSet.{u}) ⟶ (B : SSet.{u})) (g : (B : SSet.{u}) ⟶ (C : SSet.{u}))
      (a : K ⟶ Q) (b : K' ⟶ K), f ≫ B.ι = Z.ι ≫ (MonoidalClosed.pre a).app V →
      g ≫ C.ι = B.ι ≫ (MonoidalClosed.pre b).app V →
        (f ≫ g) ≫ C.ι = Z.ι ≫ (MonoidalClosed.pre (b ≫ a)).app V := fun f g a b hf hg => by
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, hcomp]
  refine (cancel_mono (widePartSections nonAbsorbing q splitIndex.{u}).ι).1 ?_
  have h₁ : (splitKeepingInclusion q ≫ restrictWide nonAbsorbing q splitIndex) ≫
      (widePartSections nonAbsorbing q splitIndex.{u}).ι = (splitKeepingSections q).ι ≫
        (MonoidalClosed.pre (nerveMap (widePartInclusion nonAbsorbing.{u}) ≫
          (Iso.refl (nerve SplitFamily.{u})).hom)).app V :=
    both _ _ _ _ (restrict_ι _ _ _) (restrict_ι _ _ _)
  have h₂ : (restrictNonAbsorbing q ≫ keepingInclusion q) ≫
      (widePartSections nonAbsorbing q splitIndex.{u}).ι = (splitKeepingSections q).ι ≫
        (MonoidalClosed.pre (widePartIso.{u}.hom ≫ nerveMap nonAbsorbingInclusion.{u})).app V :=
    both _ _ _ _ (restrict_ι _ _ _) (restrict_ι _ _ _)
  have e : nerveMap (widePartInclusion nonAbsorbing.{u}) ≫
      (Iso.refl (nerve SplitFamily.{u})).hom =
        widePartIso.{u}.hom ≫ nerveMap nonAbsorbingInclusion.{u} := by
    rw [Iso.refl_hom, Category.comp_id]
    rfl
  rw [h₁, h₂, e]

end FieldTheoryResults.DefectTriple

end
