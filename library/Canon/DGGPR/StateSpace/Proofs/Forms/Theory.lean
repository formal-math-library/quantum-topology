import Canon.DGGPR.StateSpace.Proofs.Forms.StateSpaces

/-!
# The theory of the state spaces of bichrome cobordisms

When the red cycles of fillings, and those of cofillings of surfaces with projective points, turn
blue, the state spaces are a symmetric monoidal functor on the cobordisms with blue graphs.

## Main results

* `DGGPR.isFormFamily_bichromeForms`
* `DGGPR.exists_bichromeTheory`
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Set DGGPR.Spanning DGGPR.Universal DGGPR.StateSpace Canon
  FieldTheoryResults.DGGPR Canon.SpinTQFT

universe v

noncomputable section

namespace DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {L : CobordismLaws C}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {Z' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **The pairings with bichrome cofillings are a family of forms** when the red cycles of the
cofillings of surfaces with projective points turn blue. -/
theorem isFormFamily_bichromeForms [Nontrivial C] (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hZ' : IsBichromeExtension θ hF Λ t D dm Z')
    (hcof : ∀ R : DecoratedSurface C, HasProjectivePoints R →
      ∀ M' : BichromeCobordism i R DecoratedSurface.empty, M'.IsAdmissible →
        ∃ (c : k) (Y : DecoratedCobordism R DecoratedSurface.empty), Y.IsAdmissible ∧
          ∀ (N : BichromeCobordism i DecoratedSurface.empty R)
            (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
            N.IsAdmissible → N.toDecorated.IsGluing M'.toDecorated X.toDecorated →
              N.toDecorated.IsGluing Y.blue X'.toDecorated → Z' X = c * Z' X') :
    IsFormFamily (value hZ.congr) (bichromeForms Z' (L := L)) where
  comp_mem := comp_mem_bichromeForms
  value_mem := value_mem_bichromeForms hZ' hZ
  exists_eq_value {R} hR l := by
    rintro ⟨M', hM', hl⟩
    obtain ⟨c, Y, hY, h⟩ := hcof R.surface hR M' hM'
    refine ⟨c, Cob.homMk (T := 𝟙_ (Cob L)) Y hY, fun x => ?_⟩
    obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk x
    obtain ⟨X, hX⟩ := (BichromeCobordism.ofBlue i N).exists_isGluing M'
    obtain ⟨NY, hNY⟩ := N.exists_isGluing Y
    have hNYa := hNY.isAdmissible hN hY
    refine (hl N hN X hX).trans ((h (.ofBlue i N) X (.ofBlue i NY)
      (BichromeCobordism.isAdmissible_ofBlue_iff.2 hN) hX hNY.blue).trans
        (congrArg (c * ·) ((hZ'.apply_ofBlue hZ hNYa).trans ?_)))
    exact (congrArg (value hZ.congr)
      (Cob.homMk_comp (S := 𝟙_ (Cob L)) (U := 𝟙_ (Cob L)) hN hY hNYa hNY)).symm
  exists_mul _ hl _ hl' := exists_mul_mem_bichromeForms hZ' hl hl'

omit [Preadditive C] [BraidedCategory C] in
/-- The class of a composite of blue cobordisms. -/
theorem blueClass_comp {S T : Cob L} (x : 𝟙_ (Cob L) ⟶ S)
    {M : DecoratedCobordism S.surface T.surface} (hM : M.IsAdmissible) :
    blueClass i (x ≫ Cob.homMk M hM) =
      AdmissibleClass.comp (.ofBlue i M) (blueCobordism i M hM).2 (blueClass i x) := by
  obtain ⟨E, hE, rfl⟩ := Cob.exists_homMk x
  obtain ⟨X, hX⟩ := E.exists_isGluing M
  have hXa := hX.isAdmissible hE hM
  exact (congrArg (blueClass i) (Cob.homMk_comp (S := 𝟙_ (Cob L)) hE hM hXa hX)).trans
    (AdmissibleClass.comp_mk (M := .ofBlue i M) _ (blueCobordism i E hE) (blueCobordism i X hXa)
      hX.blue).symm

/-- **The theory of the state spaces.** They are the values of a symmetric monoidal functor on the
cobordisms with blue graphs when the red cycles of fillings, and those of cofillings of surfaces
with projective points, turn blue. -/
theorem exists_bichromeTheory (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hZ' : IsBichromeExtension θ hF Λ t D dm Z')
    (hΦ : IsFormFamily (value hZ.congr) (bichromeForms Z' (L := L)))
    (hfil : ∀ (S : DecoratedSurface C) (N : BichromeCobordism i DecoratedSurface.empty S),
      N.IsAdmissible → ∃ (c : k) (N₀ : DecoratedCobordism DecoratedSurface.empty S),
        N₀.IsAdmissible ∧ ∀ (M' : BichromeCobordism i S DecoratedSurface.empty)
          (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
          M'.IsAdmissible → N.toDecorated.IsGluing M'.toDecorated X.toDecorated →
            N₀.blue.IsGluing M'.toDecorated X'.toDecorated → Z' X = c * Z' X')
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, I.IsAdmissible →
        I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1)
    (hjoin : ∀ X Y : Cob L, Function.Surjective (TensorProduct.lift
      (FillingKernel.join (K := pointedKernel (value hZ.congr)) (X := X) (Y := Y))))
    (hfin : ∀ T : Cob L, Module.Finite k ((pointedKernel (value hZ.congr)).Space T)) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
      (e : ∀ S : DecoratedSurface C, StateSpace k θ hF Λ t D (D / dm) S ≃ₗ[k] obj S)
      (e₀ : ∀ S : DecoratedSurface C, hΦ.kernel.Space (⟨S⟩ : Cob L) ≃ₗ[k] obj S),
      IsAdmissibleTQFT obj map μ u ∧
      (∀ {S T : DecoratedSurface C} {M : DecoratedCobordism S T} (hM : M.IsAdmissible) x,
        map M hM (e S x) =
          e T (StateSpace.map k θ hF Λ t D (D / dm) (.ofBlue i M) (blueCobordism i M hM).2 x)) ∧
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible)
        (x : hΦ.kernel.Space (⟨S⟩ : Cob L)),
        map M hM (e₀ S x) = e₀ T (FillingKernel.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x)) ∧
      ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (hX : X.IsAdmissible),
        map X hX = Z X • 𝟙 (obj DecoratedSurface.empty) := by
  obtain ⟨obj, map, μ, u, e₀, htq, hnat, hval⟩ := hΦ.exists_isAdmissibleTQFT (fun f g => by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact hZ.mul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)) hone hjoin hfin
  choose b hb using fun S : DecoratedSurface C =>
    exists_blueEquiv (S := (⟨S⟩ : Cob L)) hZ' (hfil S)
  refine ⟨obj, map, μ, u, fun S => (b S).symm.trans (e₀ S), e₀, htq,
    fun {S T M} hM x => ?_, hnat, hval⟩
  obtain ⟨y, rfl⟩ := (b S).surjective x
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hnat]
  refine congrArg (e₀ T) ((LinearEquiv.eq_symm_apply _).2 ?_)
  refine LinearMap.congr_fun (f := (b T).toLinearMap ∘ₗ FillingKernel.map
      (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨T⟩) M hM))
    (g := StateSpace.map k θ hF Λ t D (D / dm) (.ofBlue i M) (blueCobordism i M hM).2 ∘ₗ
      (b S).toLinearMap) (FillingKernel.hom_ext fun x => ?_) y
  show b T (FillingKernel.map _ _) = StateSpace.map k θ hF Λ t D (D / dm) _ _ (b S _)
  rw [FillingKernel.map_classOf, hb, hb, blueClass_comp x hM]
  exact congrArg Submodule.Quotient.mk Finsupp.mapDomain_single.symm

end DGGPR

end
