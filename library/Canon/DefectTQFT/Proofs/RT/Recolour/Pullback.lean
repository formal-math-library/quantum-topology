/-
A graph functor read on colours carried along a functor.
-/
import Canon.DGGPR.GraphFunctor
import Canon.DefectTQFT.Proofs.RT.Recolour.LiftColours
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# A graph functor read on carried colours

A symmetric monoidal functor on decorated cobordisms coloured by `C` gives one on those coloured
by `B` along a functor `G : B ⥤ C` that carries products, the unit and duals on objects.

## Main results

* `DefectTQFT.RT.Recolour.isGraphFunctor`: the pulled back data form a graph functor.
* `DefectTQFT.RT.Recolour.span_pullMap_eq_top`, `eq_zero_of_forall_pullMap`: where the colours of
  the marks are those of a section, the pulled back data are those of the universal construction.
* `DefectTQFT.RT.Recolour.exists_lift`: cobordisms without marks lift along a full functor that
  is surjective on objects.
-/

open CategoryTheory MonoidalCategory DGGPR Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u v' u'

namespace DefectTQFT.RT.Recolour

open LatticeConjectures.Skein (IsStrictOnObjects)

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] {G : B ⥤ C}
  (hG : IsStrictOnObjects G) {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))

/-- The map of a carried cobordism. -/
def pullMap {S T : DecoratedSurface B} (M : DecoratedCobordism S T) :
    obj (surface G S) ⟶ obj (surface G T) :=
  map (cobordism hG M rfl rfl)

omit [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C] in
/-- A surface with the carried marks has the space of the carried surface. -/
theorem obj_surfaceWith (S : DecoratedSurface B) {A : Set (MarkedPoint C S.surface)}
    (hA : A = mark G '' S.marks) : obj (surfaceWith G S A hA) = obj (surface G S) :=
  congrArg obj (surfaceWith_eq G S hA)

/-- The map between surfaces with the carried marks. -/
theorem map_cobordism {S T : DecoratedSurface B} (M : DecoratedCobordism S T)
    {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    {A' : Set (MarkedPoint C T.surface)} (hA' : A' = mark G '' T.marks) :
    map (cobordism hG M hA hA') =
      eqToHom (obj_surfaceWith S hA) ≫ pullMap hG map M ≫
        eqToHom (obj_surfaceWith T hA').symm := by
  subst hA hA'
  simp [pullMap]

omit [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C] in
/-- A sum of carried surfaces is the carried sum. -/
theorem surface_sum (S T : DecoratedSurface B) :
    (surface G S).sum (surface G T) = surface G (S.sum T) :=
  surfaceWith_eq G (S.sum T) (marks_sum G S T)

omit [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty surface is carried to itself. -/
theorem surface_empty :
    (DecoratedSurface.empty : DecoratedSurface C) =
      surface G (DecoratedSurface.empty : DecoratedSurface B) :=
  surfaceWith_eq G DecoratedSurface.empty (marks_empty G)

variable (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
  (ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)

/-- The isomorphism of a disjoint union for the carried colours. -/
def pullμ (S T : DecoratedSurface B) :
    obj (surface G S) ⊗ obj (surface G T) ≅ obj (surface G (S.sum T)) :=
  μ (surface G S) (surface G T) ≪≫ eqToIso (congrArg obj (surface_sum S T))

/-- The isomorphism of the empty surface for the carried colours. -/
def pullε : 𝟙_ (ModuleCat.{w} k) ≅ obj (surface G (DecoratedSurface.empty : DecoratedSurface B)) :=
  ε ≪≫ eqToIso (congrArg obj surface_empty)

/-- The number of a closed cobordism in the pulled back data is that of the carried cobordism. -/
theorem pullε_pullMap (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface B)
    DecoratedSurface.empty) :
    (pullε (G := G) ε).hom ≫ pullMap hG map X ≫ (pullε (G := G) ε).inv =
      ε.hom ≫ map (cobordism hG X (marks_empty G) (marks_empty G)) ≫ ε.inv := by
  refine Eq.trans ?_ (congrArg (fun f => ε.hom ≫ f ≫ ε.inv)
    (map_cobordism hG map X (marks_empty G) (marks_empty G))).symm
  simp [pullε]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

variable {map μ ε} (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- **The pulled back data form a graph functor.** -/
theorem isGraphFunctor :
    IsGraphFunctor (fun S : DecoratedSurface B => obj (surface G S)) (pullMap hG map)
      (pullμ μ) (pullε ε) where
  map_comp M₁ M₂ X h := hZ.map_comp _ _ _ (isGluing hG h)
  μ_natural {S T S' T'} M M' X h := by
    have e := hZ.μ_natural _ _ _ (isDisjointUnion hG h)
    replace e : (pullMap hG map M ⊗ₘ pullMap hG map M') ≫ (μ (surface G T) (surface G T')).hom =
        (μ (surface G S) (surface G S')).hom ≫ eqToHom (congrArg obj (surface_sum S S')) ≫
          pullMap hG map X ≫ eqToHom (congrArg obj (surface_sum T T')).symm :=
      e.trans (congrArg (fun f => CategoryStruct.comp (μ (surface G S) (surface G S')).hom f)
        (map_cobordism hG map X (marks_sum G S S') (marks_sum G T T')))
    simp only [pullμ, Iso.trans_hom, eqToIso.hom]
    rw [← Category.assoc, e]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  map_congr M M' h := hZ.map_congr _ _ (isDiffeomorphic hG h)
  map_id S I h := hZ.map_id _ _ (isMappingCylinder hG h)
  associativity S T U A h := by
    have h₁ : (((surface G S).sum (surface G T)).sum (surface G U)).marks =
        mark G '' ((S.sum T).sum U).marks :=
      (congrArg (fun A => MarkedPoint.inl '' A ∪ MarkedPoint.inr '' (surface G U).marks)
        (marks_sum G S T)).trans (marks_sum G (S.sum T) U)
    have h₂ : ((surface G S).sum ((surface G T).sum (surface G U))).marks =
        mark G '' (S.sum (T.sum U)).marks :=
      (congrArg (fun A => MarkedPoint.inl '' (surface G S).marks ∪ MarkedPoint.inr '' A)
        (marks_sum G T U)).trans (marks_sum G S (T.sum U))
    have e := hZ.associativity (surface G S) (surface G T) (surface G U)
      (cobordism hG A h₁ h₂) (isMappingCylinder hG h)
    replace e : ((μ (surface G S) (surface G T)).hom ▷ obj (surface G U)) ≫
        (μ ((surface G S).sum (surface G T)) (surface G U)).hom ≫
          eqToHom (congrArg obj ((congrArg (DecoratedSurface.sum · _) (surface_sum S T)).trans
            (surface_sum (S.sum T) U))) ≫
            pullMap hG map A ≫ eqToHom (congrArg obj ((congrArg (DecoratedSurface.sum _ ·)
              (surface_sum T U)).trans (surface_sum S (T.sum U)))).symm =
        (α_ (obj (surface G S)) (obj (surface G T)) (obj (surface G U))).hom ≫
          (obj (surface G S) ◁ (μ (surface G T) (surface G U)).hom) ≫
            (μ (surface G S) ((surface G T).sum (surface G U))).hom :=
      (congrArg (fun f => CategoryStruct.comp ((μ (surface G S) (surface G T)).hom ▷
        obj (surface G U)) (CategoryStruct.comp
          (μ ((surface G S).sum (surface G T)) (surface G U)).hom f))
        (map_cobordism hG map A h₁ h₂)).symm.trans e
    simp only [pullμ, Iso.trans_hom, eqToIso.hom, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have k₁ : ∀ {X Y : DecoratedSurface C} (p : X = Y) (R : DecoratedSurface C),
        (eqToHom (congrArg obj p) ▷ obj R) ≫ (μ Y R).hom =
          (μ X R).hom ≫ eqToHom (congrArg (fun Z => obj (Z.sum R)) p) := by
      rintro _ _ rfl R
      simp
    have k₂ : ∀ {X Y : DecoratedSurface C} (p : X = Y) (R : DecoratedSurface C),
        (obj R ◁ eqToHom (congrArg obj p)) ≫ (μ R Y).hom =
          (μ R X).hom ≫ eqToHom (congrArg (fun Z => obj (R.sum Z)) p) := by
      rintro _ _ rfl R
      simp
    rw [reassoc_of% (k₁ (surface_sum S T) (surface G U)),
      reassoc_of% (k₂ (surface_sum T U) (surface G S))]
    simp only [eqToHom_trans_assoc, eqToHom_trans]
    rw [← cancel_mono (eqToHom (congrArg obj ((congrArg (DecoratedSurface.sum _ ·)
      (surface_sum T U)).trans (surface_sum S (T.sum U)))).symm)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact e
  left_unitality S L h := by
    have hA : ((DecoratedSurface.empty : DecoratedSurface C).sum (surface G S)).marks =
        mark G '' ((DecoratedSurface.empty : DecoratedSurface B).sum S).marks :=
      (congrArg (fun A => MarkedPoint.inl '' A ∪ MarkedPoint.inr '' (surface G S).marks)
        (marks_empty G)).trans (marks_sum G DecoratedSurface.empty S)
    have e := hZ.left_unitality (surface G S) (cobordism hG L hA rfl) (isMappingCylinder hG h)
    replace e : (λ_ (obj (surface G S))).hom = (ε.hom ▷ obj (surface G S)) ≫
        (μ DecoratedSurface.empty (surface G S)).hom ≫
          eqToHom (congrArg obj ((congrArg (DecoratedSurface.sum · _) surface_empty).trans
            (surface_sum DecoratedSurface.empty S))) ≫ pullMap hG map L ≫ 𝟙 _ :=
      e.trans (congrArg (fun f => CategoryStruct.comp (ε.hom ▷ obj (surface G S))
        (CategoryStruct.comp (μ DecoratedSurface.empty (surface G S)).hom f))
        (map_cobordism hG map L hA rfl))
    have k₁ : ∀ {X Y : DecoratedSurface C} (p : X = Y) (R : DecoratedSurface C),
        (eqToHom (congrArg obj p) ▷ obj R) ≫ (μ Y R).hom =
          (μ X R).hom ≫ eqToHom (congrArg (fun Z => obj (Z.sum R)) p) := by
      rintro _ _ rfl R
      simp
    simp only [pullμ, pullε, Iso.trans_hom, eqToIso.hom, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (k₁ surface_empty (surface G S))]
    simp only [eqToHom_trans_assoc]
    simpa only [Category.comp_id] using e
  right_unitality S R h := by
    have hA : ((surface G S).sum (DecoratedSurface.empty : DecoratedSurface C)).marks =
        mark G '' (S.sum (DecoratedSurface.empty : DecoratedSurface B)).marks :=
      (congrArg (fun A => MarkedPoint.inl '' (surface G S).marks ∪ MarkedPoint.inr '' A)
        (marks_empty G)).trans (marks_sum G S DecoratedSurface.empty)
    have e := hZ.right_unitality (surface G S) (cobordism hG R hA rfl) (isMappingCylinder hG h)
    replace e : (ρ_ (obj (surface G S))).hom = (obj (surface G S) ◁ ε.hom) ≫
        (μ (surface G S) DecoratedSurface.empty).hom ≫
          eqToHom (congrArg obj ((congrArg (DecoratedSurface.sum _ ·) surface_empty).trans
            (surface_sum S DecoratedSurface.empty))) ≫ pullMap hG map R ≫ 𝟙 _ :=
      e.trans (congrArg (fun f => CategoryStruct.comp (obj (surface G S) ◁ ε.hom)
        (CategoryStruct.comp (μ (surface G S) DecoratedSurface.empty).hom f))
        (map_cobordism hG map R hA rfl))
    have k₂ : ∀ {X Y : DecoratedSurface C} (p : X = Y) (R : DecoratedSurface C),
        (obj R ◁ eqToHom (congrArg obj p)) ≫ (μ R Y).hom =
          (μ R X).hom ≫ eqToHom (congrArg (fun Z => obj (R.sum Z)) p) := by
      rintro _ _ rfl R
      simp
    simp only [pullμ, pullε, Iso.trans_hom, eqToIso.hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% (k₂ surface_empty (surface G S))]
    simp only [eqToHom_trans_assoc]
    simpa only [Category.comp_id] using e
  braided S T M h := by
    have e := hZ.braided (surface G S) (surface G T)
      (cobordism hG M (marks_sum G S T) (marks_sum G T S)) (isMappingCylinder hG h)
    replace e : (β_ (obj (surface G S)) (obj (surface G T))).hom ≫
        (μ (surface G T) (surface G S)).hom = (μ (surface G S) (surface G T)).hom ≫
          eqToHom (congrArg obj (surface_sum S T)) ≫ pullMap hG map M ≫
            eqToHom (congrArg obj (surface_sum T S)).symm :=
      e.symm.trans (congrArg (fun f => CategoryStruct.comp (μ (surface G S) (surface G T)).hom f)
        (map_cobordism hG map M (marks_sum G S T) (marks_sum G T S)))
    simp only [pullμ, Iso.trans_hom, eqToIso.hom]
    rw [reassoc_of% e]
    simp

omit hZ

variable [G.Full]

/-- **Cobordisms without marks lift**: along a full functor that is surjective on objects
there is one with the same bordism, weight and carried figure. -/
theorem exists_lift (hσ : Function.Surjective G.obj) {S T : DecoratedSurface B}
    {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    {A' : Set (MarkedPoint C T.surface)} (hA' : A' = mark G '' T.marks)
    (hS : S.marks = ∅) (hT : T.marks = ∅)
    (M : DecoratedCobordism (surfaceWith G S A hA) (surfaceWith G T A' hA')) :
    ∃ N : DecoratedCobordism S T, (cobordism hG N hA hA').IsDiffeomorphic M :=
  exists_lift_of_section hG (Function.surjInv_eq hσ)
    (fun _ hp => absurd (hS.le hp) (notMem_empty _))
    (fun _ hp => absurd (hT.le hp) (notMem_empty _)) hA hA' M

section Section

variable (hZ : IsGraphFunctor obj map μ ε)
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty → k}
  (hU : ReshetikhinTuraev.IsUniversalConstruction k τ obj map ε) {s : C → B}
  (hs : ∀ c, G.obj (s c) = c) {S : DecoratedSurface B}
  (hS : ∀ p ∈ S.marks, p.colour = s (G.obj p.colour))

include hZ hU hs hS

/-- Where the marks have the colours of a section, the fillings span in the pulled back data. -/
theorem span_pullMap_eq_top :
    Submodule.span k (Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
      ((pullε (G := G) ε).hom ≫ pullMap hG map M).hom (1 : k)) = ⊤ := by
  refine top_le_iff.1
    ((SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU (surface G S)).ge.trans
      (Submodule.span_le.2 ?_))
  rintro _ ⟨M, rfl⟩
  obtain ⟨N, hN⟩ := exists_lift_of_section hG hs (S := DecoratedSurface.empty) (T := S)
    (fun _ hp => hp.elim) hS (marks_empty G) rfl M
  refine Submodule.subset_span ⟨N, ?_⟩
  have e := (hZ.map_congr _ _ hN).symm.trans (map_cobordism hG map N (marks_empty G) rfl)
  refine Eq.trans ?_ (congrArg (fun f => (ε.hom ≫ f).hom (1 : k)) e).symm
  simp [pullε]
  rfl

/-- Where the marks have the colours of a section, only zero is killed by all cofillings in the
pulled back data. -/
theorem eq_zero_of_forall_pullMap (x : obj (surface G S))
    (hx : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (pullMap hG map N).hom x = 0) :
    x = 0 := by
  refine SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU x fun M => ?_
  obtain ⟨N, hN⟩ := exists_lift_of_section hG hs (S := S) (T := DecoratedSurface.empty) hS
    (fun _ hp => hp.elim) rfl (marks_empty G) M
  have e := (hZ.map_congr _ _ hN).symm.trans (map_cobordism hG map N rfl (marks_empty G))
  refine (congrArg (fun f : obj (surface G S) ⟶ obj DecoratedSurface.empty => f.hom x) e).trans ?_
  simp only [eqToHom_refl, Category.id_comp]
  exact (congrArg (fun y => ModuleCat.Hom.hom (eqToHom (obj_surfaceWith
    (DecoratedSurface.empty : DecoratedSurface B) (marks_empty G)).symm) y) (hx N)).trans
    (map_zero _)

end Section

end DefectTQFT.RT.Recolour

end
