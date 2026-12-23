import Canon.Lemmas.EtaleDuality.BaseChange
import Canon.Lemmas.EtaleDuality.Engine.DerivedMate
import Canon.Lemmas.EtaleDuality.EtaleShriek
import Canon.Lemmas.EtaleDuality.SheafBaseChange

/-!
# Base change along étale morphisms

The direct image of étale sheaves, and of their complexes, along an arbitrary morphism of schemes
commutes with base change along étale morphisms.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- A composition of four morphisms with known projections. -/
theorem comp_eq_of_projections {C : Type*} [Category* C] {V A A₁ A₂ A₃ A₄ A₅ : C} {a : A ⟶ A₁}
    {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₄} {p₁ : A₁ ⟶ A₅} {p₂ : A₂ ⟶ V} {p₄ : A₄ ⟶ V}
    {p₅ : A₅ ⟶ V} {p : A ⟶ V} {q : V ⟶ A₅} (h₁ : c ≫ d ≫ p₄ = p₂) (h₂ : b ≫ p₂ = p₁ ≫ p₅)
    (h₃ : a ≫ p₁ = p ≫ q) (h₄ : q ≫ p₅ = 𝟙 V) : (a ≫ b ≫ c ≫ d) ≫ p₄ = p ≫ 𝟙 V := by
  simp only [Category.assoc, h₁, h₂, reassoc_of% h₃, h₄]

/-- The values of a presheaf on a composition of four morphisms. -/
theorem map_op_comp₄ {C D : Type*} [Category* C] [Category* D] (P : Cᵒᵖ ⥤ D) {A₀ A₁ A₂ A₃ A₄ : C}
    (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃) (d : A₃ ⟶ A₄) :
    P.map d.op ≫ (P.map c.op ≫ P.map b.op) ≫ P.map a.op = P.map (a ≫ b ≫ c ≫ d).op := by
  simp only [op_comp, Functor.map_comp, Category.assoc]

/-- Whether a mate is an isomorphism does not depend on the choice of the left adjoints. -/
theorem isIso_mate_app_of_isIso {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] {L' M' : A ⥤ A'} {R' : A' ⥤ A} {L M : B ⥤ B'} {R : B' ⥤ B} (adj' : L' ⊣ R')
    (adj : L ⊣ R) (adj₁' : M' ⊣ R') (adj₁ : M ⊣ R) {G : A ⥤ B} {H : A' ⥤ B'} (σ : R' ⋙ G ⟶ H ⋙ R)
    (K : A) [IsIso ((mate adj' adj σ).app K)] : IsIso ((mate adj₁' adj₁ σ).app K) := by
  have h : (adj.leftAdjointUniq adj₁).hom.app (G.obj K) ≫ (mate adj₁' adj₁ σ).app K =
      (mate adj' adj σ).app K ≫ H.map ((adj'.leftAdjointUniq adj₁').hom.app K) := by
    apply (adj.homEquiv _ _).injective
    have h₁ := unit_app_comp_map_mate_app adj' adj σ K
    have h₂ := unit_app_comp_map_mate_app adj₁' adj₁ σ K
    have h₃ := adj.unit_leftAdjointUniq_hom_app adj₁ (G.obj K)
    have h₄ := congrArg G.map (adj'.unit_leftAdjointUniq_hom_app adj₁' K)
    have h₅ := σ.naturality ((adj'.leftAdjointUniq adj₁').hom.app K)
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.comp_obj, Functor.comp_map] at *
    rw [reassoc_of% h₃, h₂, reassoc_of% h₁, ← h₅, reassoc_of% h₄]
  exact IsIso.of_isIso_fac_left h

variable {κ : Type u} [CommRing κ] {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X}
  {f' : Y' ⟶ X'} {g : X' ⟶ X} [Etale g] [Etale g']

omit [Etale g] [Etale g'] in
/-- Morphisms to a base change agree if their compositions with the projection do. -/
theorem etaleBaseChange_hom_ext {U : X.Etale} {V : Y.Etale} {a b : V ⟶ f.etaleBaseChange.obj U}
    (e : a.left ≫ pullback.fst U.hom f = b.left ≫ pullback.fst U.hom f) : a = b :=
  MorphismProperty.Over.Hom.ext
    (pullback.hom_ext e ((Over.w a.hom).trans (Over.w b.hom).symm))

omit [Etale g] [Etale g'] in
/-- The projections of the base change along a composition. -/
theorem etaleBaseChangeComp_inv_app_left {k : Y' ⟶ X} (w : g' ≫ f = k) (V : X.Etale) :
    ((etaleBaseChangeComp g' f k w).inv.app V).left ≫
      pullback.fst (f.etaleBaseChange.obj V).hom g' ≫ pullback.fst V.hom f =
        pullback.fst V.hom k := by
  subst w
  exact MorphismProperty.Over.pullbackComp_left_fst_fst g' f V

omit [Etale g] [Etale g'] in
/-- The projections of the base change along a composition. -/
theorem etaleBaseChangeComp_hom_app_left {k : Y' ⟶ X} (w : g' ≫ f = k) (V : X.Etale) :
    ((etaleBaseChangeComp g' f k w).hom.app V).left ≫ pullback.fst V.hom k =
      pullback.fst (f.etaleBaseChange.obj V).hom g' ≫ pullback.fst V.hom f := by
  have h : ((etaleBaseChangeComp g' f k w).hom.app V).left ≫
      ((etaleBaseChangeComp g' f k w).inv.app V).left = 𝟙 _ :=
    congrArg (·.left) ((etaleBaseChangeComp g' f k w).hom_inv_id_app V)
  rw [← etaleBaseChangeComp_inv_app_left w V, ← Category.assoc, h]
  exact Category.id_comp _

/-- An étale scheme over `X'`, changed to `Y'` and seen over `Y`, maps to its base change to `Y`. -/
def composeBaseChange (w : g' ≫ f = f' ≫ g) (W : X'.Etale) :
    g'.etaleCompose.obj (f'.etaleBaseChange.obj W) ⟶ f.etaleBaseChange.obj (g.etaleCompose.obj W) :=
  MorphismProperty.Over.homMk (pullback.map W.hom f' (W.hom ≫ g) f (𝟙 _) g' g (by simp) w.symm)
    (pullback.lift_snd _ _ _) trivial

/-- The comparison is an isomorphism for a cartesian square. -/
theorem isIso_composeBaseChange (sq : IsPullback g' f' f g) (W : X'.Etale) :
    IsIso (composeBaseChange sq.w W) := by
  have sq₁ : IsPullback (pullback.fst W.hom f') (pullback.snd W.hom f') W.hom f' :=
    IsPullback.of_hasPullback _ _
  have sq₂ : IsPullback (pullback.fst (W.hom ≫ g) f) (pullback.snd (W.hom ≫ g) f) (W.hom ≫ g) f :=
    IsPullback.of_hasPullback _ _
  have sq₃ := sq₁.paste_vert sq.flip
  have h : (composeBaseChange sq.w W).left = (sq₃.isoIsPullback _ _ sq₂).hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans
      (sq₃.isoIsPullback_hom_fst _ _ sq₂).symm))
      ((pullback.lift_snd _ _ _).trans (sq₃.isoIsPullback_hom_snd _ _ sq₂).symm)
  have : IsIso ((Etale.forget Y ⋙ CategoryTheory.Over.forget Y).map (composeBaseChange sq.w W)) :=
    (congrArg IsIso h).mpr inferInstance
  exact isIso_of_reflects_iso _ (Etale.forget Y ⋙ CategoryTheory.Over.forget Y)

namespace EtaleSheaf

theorem restrict_mate_app (w : g' ≫ f = f' ≫ g) (F : EtaleSheaf κ Y) (W : X'.Etale) :
    ((mate (restrictPushAdj κ g') (restrictPushAdj κ g) (pushSquareIso w).hom).app F).hom.app
      (op W) = F.obj.map (composeBaseChange w W).op := by
  have h : (mate (restrictPushAdj κ g') (restrictPushAdj κ g) (pushSquareIso w).hom).app F =
    (restrict κ g).map ((push κ f).map ((restrictPushAdj κ g').unit.app F)) ≫
      (restrict κ g).map ((pushSquareIso w).hom.app _) ≫ (restrictPushAdj κ g).counit.app _ := by
    simp [mate, mateEquiv]
  rw [h]
  let a (j : X' ⟶ X) [Etale j] : j.etaleCompose ⊣ j.etaleBaseChange :=
    MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance trivial
  let b (j : Y' ⟶ Y) [Etale j] : j.etaleCompose ⊣ j.etaleBaseChange :=
    MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance trivial
  change F.obj.map ((b g').counit.app (f.etaleBaseChange.obj (g.etaleCompose.obj W))).op ≫
    (F.obj.map (g'.etaleCompose.map ((etaleBaseChangeComp g' f _ w).inv.app
      (g.etaleCompose.obj W))).op ≫ F.obj.map (g'.etaleCompose.map
        ((etaleBaseChangeComp f' g _ rfl).hom.app (g.etaleCompose.obj W))).op) ≫
      F.obj.map (g'.etaleCompose.map (f'.etaleBaseChange.map ((a g).unit.app W))).op = _
  have hc : g'.etaleCompose.map (f'.etaleBaseChange.map ((a g).unit.app W)) ≫
      g'.etaleCompose.map ((etaleBaseChangeComp f' g _ rfl).hom.app (g.etaleCompose.obj W)) ≫
        g'.etaleCompose.map ((etaleBaseChangeComp g' f _ w).inv.app (g.etaleCompose.obj W)) ≫
          (b g').counit.app (f.etaleBaseChange.obj (g.etaleCompose.obj W)) =
      composeBaseChange w W := by
    refine etaleBaseChange_hom_ext ((comp_eq_of_projections
      (etaleBaseChangeComp_inv_app_left w (g.etaleCompose.obj W))
      (etaleBaseChangeComp_hom_app_left rfl (g.etaleCompose.obj W))
      (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _).symm)
  exact (map_op_comp₄ F.obj _ _ _ _).trans (congrArg (fun φ ↦ F.obj.map φ.op) hc)

omit [Etale g'] in
/-- The direct image of étale sheaves commutes with base change along étale morphisms. -/
theorem isIso_baseChange_of_etale (sq : IsPullback g' f' f g) (F : EtaleSheaf κ Y) :
    IsIso ((baseChange sq.w).app F) := by
  have : Etale g' := MorphismProperty.of_isPullback sq.flip ‹_›
  let φ := (mate (restrictPushAdj κ g') (restrictPushAdj κ g) (pushSquareIso sq.w).hom).app F
  have (W : X'.Etaleᵒᵖ) : IsIso (φ.hom.app W) := by
    have := isIso_composeBaseChange sq W.unop
    exact (congrArg IsIso (restrict_mate_app sq.w F W.unop)).mpr (Functor.map_isIso F.obj _)
  have : IsIso ((sheafToPresheaf X'.smallEtaleTopology (ModuleCat.{u} κ)).map φ) :=
    NatIso.isIso_of_isIso_app φ.hom
  have : IsIso φ := isIso_of_reflects_iso φ (sheafToPresheaf _ _)
  exact isIso_mate_app_of_isIso (restrictPushAdj κ g') (restrictPushAdj κ g) _ _ _ F

end EtaleSheaf

omit [Etale g'] in
/-- The derived direct image of complexes commutes with base change along étale morphisms. -/
theorem EtaleComplex.isIso_baseChange_of_etale (sq : IsPullback g' f' f g)
    (K : EtaleComplex κ Y) : IsIso ((baseChange sq.w).app K) :=
  have : Etale g' := MorphismProperty.of_isPullback sq.flip ‹_›
  isIso_mate_derivedPlus_app (EtaleSheaf.pullPushAdj κ g') (EtaleSheaf.pullPushAdj κ g)
    (EtaleSheaf.pushComp sq.w) (EtaleSheaf.pushComp rfl)
      (fun I _ ↦ EtaleSheaf.isIso_baseChange_of_etale sq I) K

end EtaleDuality
