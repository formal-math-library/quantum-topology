import Canon.Lemmas.CategoryTheory.Adjunction.SplitFamily
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Splittings of derived categories and of full subcategories

A splitting of an abelian category by exact functors splits its derived category, the right
adjoints being exact as they are also left adjoints. A splitting restricts to full subcategories
kept by all the functors, and may be transported along isomorphisms of functors.

## Main definitions

* `CategoryTheory.SplitFamily.mapDerived`: the splitting of the derived category.
* `CategoryTheory.SplitFamily.restrict`: the splitting of a full subcategory.
* `CategoryTheory.SplitFamily.ofRightAdjoints`: the extensions may be given as right adjoints.
-/

universe w w' v v₁ u u₁ t

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.SplitFamily

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A] {ι : Type t} [Finite ι] {B : ι → Type u₁}
  [∀ i, Category.{v₁} (B i)] [∀ i, Abelian (B i)] {r : ∀ i, A ⥤ B i} {e : ∀ i, B i ⥤ A}
  [HasFiniteBiproducts A] (S : SplitFamily r e)

include S in
/-- The extensions from the parts preserve finite colimits. -/
theorem preservesFiniteColimits (i : ι) : PreservesFiniteColimits (e i) :=
  have : PreservesColimitsOfSize.{0, 0} (e i) := (S.leftAdjunction i).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

omit [Finite ι] [HasFiniteBiproducts A] in
include S in
/-- The extensions from the parts preserve finite limits. -/
theorem preservesFiniteLimits (i : ι) : PreservesFiniteLimits (e i) :=
  have : PreservesLimitsOfSize.{0, 0} (e i) := (S.adj i).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

variable [HasDerivedCategory.{w} A] [∀ i, HasDerivedCategory.{w'} (B i)]
  [∀ i, (r i).Additive] [∀ i, PreservesFiniteLimits (r i)] [∀ i, PreservesFiniteColimits (r i)]
  [∀ i, (e i).Additive] [∀ i, PreservesFiniteLimits (e i)] [∀ i, PreservesFiniteColimits (e i)]

/-- A splitting by exact functors splits the derived category. -/
def mapDerived :
    SplitFamily (fun i => (r i).mapDerivedCategory) (fun i => (e i).mapDerivedCategory) where
  adj i := (S.adj i).mapDerived
  additive _ := inferInstance
  isIso_counit i N := by
    refine (NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Q.objObjPreimageIso N).symm).2 ?_
    have : IsIso ((S.adj i).mapComplexes.counit.app (DerivedCategory.Q.objPreimage N)) := by
      have (n : ℤ) : IsIso (((S.adj i).mapComplexes.counit.app
          (DerivedCategory.Q.objPreimage N)).f n) := S.isIso_counit i _
      exact HomologicalComplex.Hom.isIso_of_components _
    unfold Adjunction.mapDerived
    rw [Adjunction.localization_counit_app]
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' inferInstance
      (Functor.map_isIso DerivedCategory.Q
        ((S.adj i).mapComplexes.counit.app (DerivedCategory.Q.objPreimage N))))
  isZero i j h N := by
    let Z := (r j).mapDerivedCategory.obj ((e i).mapDerivedCategory.obj N)
    change IsZero Z
    suffices h0 : IsIso (0 : Z ⟶ Z) from (IsZero.iff_id_eq_zero Z).2 (by
      have e := @IsIso.hom_inv_id _ _ _ _ (0 : Z ⟶ Z) h0
      rw [zero_comp] at e
      exact e.symm)
    refine (DerivedCategory.isIso_iff _ _).2 fun n => ?_
    have hn : IsZero ((DerivedCategory.homologyFunctor _ n).obj Z) :=
      (S.isZero i j h _).of_iso (((r j).mapDerivedHomologyIso n).app _ ≪≫
        (r j).mapIso (((e i).mapDerivedHomologyIso n).app N))
    exact ⟨0, hn.eq_of_src _ _, hn.eq_of_src _ _⟩
  isIso {M N} f hf := by
    rw [DerivedCategory.isIso_iff]
    intro n
    refine S.isIso _ fun i => ?_
    have := hf i
    have h : IsIso (((r i).mapDerivedCategory ⋙ DerivedCategory.homologyFunctor (B i) n).map f) :=
      Functor.map_isIso (DerivedCategory.homologyFunctor (B i) n) _
    exact (NatIso.isIso_map_iff ((r i).mapDerivedHomologyIso n) f).1 h

end Derived

section Restrict

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type t} [Finite ι] {D : ι → Type u₁}
  [∀ i, Category.{v₁} (D i)] [∀ i, Preadditive (D i)] {r : ∀ i, C ⥤ D i} {e : ∀ i, D i ⥤ C}
  (S : SplitFamily r e)

/-- A splitting restricts to full subcategories kept by all the functors. -/
def restrict (P : ObjectProperty C) (Q : ∀ i, ObjectProperty (D i))
    (hr : ∀ i M, P M → Q i ((r i).obj M)) (he : ∀ i N, Q i N → P ((e i).obj N)) :
    SplitFamily
      (fun i => (Q i).lift (P.ι ⋙ r i) fun M => hr i _ M.property :
        ∀ i, P.FullSubcategory ⥤ (Q i).FullSubcategory)
      (fun i => P.lift ((Q i).ι ⋙ e i) fun N => he i _ N.property) where
  adj i := (S.adj i).restrictFullyFaithful
    (L := (Q i).lift (P.ι ⋙ r i) fun M => hr i _ M.property)
    (R := P.lift ((Q i).ι ⋙ e i) fun N => he i _ N.property)
    P.fullyFaithfulι (Q i).fullyFaithfulι (Iso.refl _) (Iso.refl _)
  additive i :=
    haveI := S.additive i
    ⟨fun {_ _ f g} => ObjectProperty.hom_ext _ ((r i).map_add (f := f.hom) (g := g.hom))⟩
  isIso_counit i N := by
    suffices IsIso ((Q i).ι.map (((S.adj i).restrictFullyFaithful
        (L := (Q i).lift (P.ι ⋙ r i) fun M => hr i _ M.property)
        (R := P.lift ((Q i).ι ⋙ e i) fun N => he i _ N.property)
        P.fullyFaithfulι (Q i).fullyFaithfulι (Iso.refl _) (Iso.refl _)).counit.app N)) from
      isIso_of_reflects_iso _ (Q i).ι
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    have := S.isIso_counit i N.obj
    simp only [Iso.refl_inv, NatTrans.id_app]
    dsimp
    infer_instance
  isZero i j h N := by
    refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_)
    exact (IsZero.iff_id_eq_zero _).1 (S.isZero i j h N.obj)
  isIso {M N} f hf := by
    suffices IsIso (P.ι.map f) from isIso_of_reflects_iso _ P.ι
    exact S.isIso _ fun i =>
      have := hf i
      inferInstanceAs (IsIso ((Q i).ι.map (((Q i).lift (P.ι ⋙ r i) fun M => hr i _ M.property).map f)))

/-- The restrictions may be changed by natural isomorphisms and the extensions given as any right
adjoints. -/
def ofRightAdjoints {r' : ∀ i, C ⥤ D i} {e' : ∀ i, D i ⥤ C} (φ : ∀ i, r i ≅ r' i)
    (a : ∀ i, r' i ⊣ e' i) : SplitFamily r' e' :=
  let ψ := fun i => ((S.adj i).ofNatIsoLeft (φ i)).rightAdjointUniq (a i)
  { adj := a
    additive := fun i =>
      haveI := S.additive i
      Functor.additive_of_iso (φ i)
    isIso_counit := fun i N => by
      have := S.isIso_counit i
      have : IsIso (S.adj i).counit := NatIso.isIso_of_isIso_app _
      let ff := (S.adj i).fullyFaithfulROfIsIsoCounit.ofIso (ψ i)
      have := ff.full
      have := ff.faithful
      infer_instance
    isZero := fun i j h N =>
      (S.isZero i j h N).of_iso ((φ j).symm.app _ ≪≫ (r j).mapIso ((ψ i).symm.app N))
    isIso := fun f hf => S.isIso f fun i => (NatIso.isIso_map_iff (φ i) f).2 (hf i) }

end Restrict

end CategoryTheory.SplitFamily
