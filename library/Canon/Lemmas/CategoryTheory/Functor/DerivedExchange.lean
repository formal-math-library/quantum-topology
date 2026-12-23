import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Exchange maps between derived functors

Let `F : C ⥤ C₁` and `F' : C' ⥤ C₁'` have right derived functors, let functors `P` and `P₁`
pass to the localisations, and let `θ : F ⋙ P₁ ⟶ P ⋙ F'` be given. If composition with the
derived functor of `P₁` keeps `RF` a right derived functor, `θ` induces a natural map
`RF ⋙ DP₁ ⟶ DP ⋙ RF'`, invertible on an object that is adapted to `F` and at which the image
of `θ` followed by `F' ⟶ RF'` is invertible.

## Main results

* `CategoryTheory.Functor.derivedExchange`, `CategoryTheory.Functor.derivedExchange_fac`
* `CategoryTheory.Functor.isIso_derivedExchange_app`,
  `CategoryTheory.Functor.isIso_derivedExchange_app_of_square`
-/

noncomputable section

namespace CategoryTheory.Functor

variable {C D C₁ D₁ C' D' C₁' D₁' : Type*} [Category* C] [Category* D] [Category* C₁]
  [Category* D₁] [Category* C'] [Category* D'] [Category* C₁'] [Category* D₁']
  {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W] {L₁ : C₁ ⥤ D₁} {L' : C' ⥤ D'}
  {L₁' : C₁' ⥤ D₁'} {F : C ⥤ C₁} {RF : D ⥤ D₁} (η : F ⋙ L₁ ⟶ L ⋙ RF)
  {F' : C' ⥤ C₁'} {RF' : D' ⥤ D₁'} (η' : F' ⋙ L₁' ⟶ L' ⋙ RF')
  {P : C ⥤ C'} {DP : D ⥤ D'} (eP : L ⋙ DP ≅ P ⋙ L')
  {P₁ : C₁ ⥤ C₁'} {DP₁ : D₁ ⥤ D₁'} (eP₁ : L₁ ⋙ DP₁ ≅ P₁ ⋙ L₁')
  (θ : F ⋙ P₁ ⟶ P ⋙ F')

/-- The map to be descended to the localisation. -/
def exchangeToDerived : (F ⋙ L₁) ⋙ DP₁ ⟶ L ⋙ DP ⋙ RF' where
  app K := eP₁.hom.app (F.obj K) ≫ L₁'.map (θ.app K) ≫ η'.app (P.obj K) ≫
    RF'.map (eP.inv.app K)
  naturality K K' a := by
    have h₁ := eP₁.hom.naturality (F.map a)
    have h₂ := θ.naturality a
    have h₃ := η'.naturality (P.map a)
    have h₄ := eP.inv.naturality a
    dsimp at h₁ h₂ h₃ h₄ ⊢
    rw [reassoc_of% h₁, ← L₁'.map_comp_assoc, h₂, L₁'.map_comp_assoc, reassoc_of% h₃,
      ← RF'.map_comp, h₄, RF'.map_comp]
    simp only [Category.assoc]

variable [(RF ⋙ DP₁).IsRightDerivedFunctor
  (whiskerRight η DP₁ ≫ (associator L RF DP₁).hom) W]

/-- The exchange map `RF ⋙ DP₁ ⟶ DP ⋙ RF'` induced by `θ`. -/
def derivedExchange : RF ⋙ DP₁ ⟶ DP ⋙ RF' :=
  (RF ⋙ DP₁).rightDerivedDesc (whiskerRight η DP₁ ≫ (associator L RF DP₁).hom) W (DP ⋙ RF')
    (exchangeToDerived η' eP eP₁ θ)

/-- The defining property of the exchange map. -/
lemma derivedExchange_fac (K : C) :
    DP₁.map (η.app K) ≫ (derivedExchange W η η' eP eP₁ θ).app (L.obj K) =
      eP₁.hom.app (F.obj K) ≫ L₁'.map (θ.app K) ≫ η'.app (P.obj K) ≫
        RF'.map (eP.inv.app K) := by
  refine Eq.trans ?_ (rightDerived_fac_app (RF ⋙ DP₁)
    (whiskerRight η DP₁ ≫ (associator L RF DP₁).hom) W (DP ⋙ RF')
    (exchangeToDerived η' eP eP₁ θ) K)
  simp [derivedExchange]

/-- The exchange map is invertible at an object adapted to `F` at which the exchange followed by
the map to the derived functor is invertible. -/
theorem isIso_derivedExchange_app (K : C) [IsIso (η.app K)]
    [IsIso (L₁'.map (θ.app K) ≫ η'.app (P.obj K))] :
    IsIso ((derivedExchange W η η' eP eP₁ θ).app (L.obj K)) := by
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ (DP₁.map (η.app K)) _ inferInstance ?_
  rw [derivedExchange_fac, ← Category.assoc (L₁'.map (θ.app K))]
  infer_instance

/-- The exchange map is invertible at an object adapted to `F` at which `θ` lies, through maps
`a₁` and `a` inverted by the localisations, over an invertible exchange into an object adapted to
`F'`. -/
theorem isIso_derivedExchange_app_of_square {E : C ⥤ C'} {E₁ : C₁ ⥤ C₁'} (a : P ⟶ E)
    (a₁ : P₁ ⟶ E₁) (ν : F ⋙ E₁ ⟶ E ⋙ F') (sq : θ ≫ whiskerRight a F' = whiskerLeft F a₁ ≫ ν)
    (K : C) [IsIso (η.app K)] [IsIso (η'.app (E.obj K))] [IsIso (L'.map (a.app K))]
    [IsIso (L₁'.map (a₁.app (F.obj K)))] [IsIso (ν.app K)] :
    IsIso ((derivedExchange W η η' eP eP₁ θ).app (L.obj K)) := by
  have e : (L₁'.map (θ.app K) ≫ η'.app (P.obj K)) ≫ RF'.map (L'.map (a.app K)) =
      L₁'.map (a₁.app (F.obj K)) ≫ L₁'.map (ν.app K) ≫ η'.app (E.obj K) := by
    have h₁ : θ.app K ≫ F'.map (a.app K) = a₁.app (F.obj K) ≫ ν.app K := congr_app sq K
    have h₂ := η'.naturality (a.app K)
    dsimp at h₂
    rw [Category.assoc, ← h₂, ← L₁'.map_comp_assoc, h₁, L₁'.map_comp_assoc]
  have : IsIso ((L₁'.map (θ.app K) ≫ η'.app (P.obj K)) ≫ RF'.map (L'.map (a.app K))) := by
    rw [e]
    infer_instance
  have := IsIso.of_isIso_comp_right (L₁'.map (θ.app K) ≫ η'.app (P.obj K))
    (RF'.map (L'.map (a.app K)))
  exact isIso_derivedExchange_app W η η' eP eP₁ θ K

end CategoryTheory.Functor
