import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting

/-!
# Powers of diagrams by simplicial sets

Maps into the levelwise power of a diagram by a simplicial set form the power of the space of
maps, so restriction of maps over a point is a weak equivalence as soon as it is bijective on
components for every power.  Powers of injectively fibrant diagrams are injectively fibrant.

## Main definitions and results

* `CobordismLow.DimensionOne.powerMapIso`: maps into a power.
* `CobordismLow.DimensionOne.constPower`: the constant points of a power.
* `CobordismLow.DimensionOne.isWeakEquivalence_restriction_of_powers`: the criterion.
* `CobordismLow.DimensionOne.isInjectivelyFibrant_power`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalClosed
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{0}} (Z : J ⥤ SSet.{0}) (K : SSet.{0})

/-- Exchanging the first two of three factors. -/
noncomputable def swapLeft (A B C : SSet.{0}) : A ⊗ (B ⊗ C) ≅ B ⊗ (A ⊗ C) :=
  (α_ A B C).symm ≪≫ whiskerRightIso (β_ A B) C ≪≫ α_ B A C

/-- The exchange is natural in the first factor. -/
theorem whiskerRight_swapLeft {A A' : SSet.{0}} (f : A ⟶ A') (B C : SSet.{0}) :
    f ▷ (B ⊗ C) ≫ (swapLeft A' B C).hom = (swapLeft A B C).hom ≫ B ◁ f ▷ C := by
  simp [swapLeft, ← comp_whiskerRight_assoc]

/-- The exchange is natural in the last factor. -/
theorem whiskerLeft_swapLeft (A B : SSet.{0}) {C C' : SSet.{0}} (f : C ⟶ C') :
    A ◁ B ◁ f ≫ (swapLeft A B C').hom = (swapLeft A B C).hom ≫ B ◁ A ◁ f := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [swapLeft]

/-- Natural families into a power are natural families out of products with the exponent. -/
noncomputable def powerFamilyEquiv (X : J ⥤ SSet.{0}) (C : SSet.{0}) :
    (X ⋙ tensorRight C ⟶ Z ⋙ ihom K) ≃ (X ⋙ tensorRight (K ⊗ C) ⟶ Z) where
  toFun φ :=
    { app := fun j => (swapLeft (X.obj j) K C).hom ≫ uncurry (φ.app j)
      naturality := fun i j a => by
        change X.map a ▷ (K ⊗ C) ≫ _ = _
        rw [← Category.assoc, whiskerRight_swapLeft, Category.assoc, Category.assoc,
          ← uncurry_natural_left, ← uncurry_natural_right]
        exact congrArg (fun t => _ ≫ uncurry t) (φ.naturality a) }
  invFun ψ :=
    { app := fun j => curry ((swapLeft (X.obj j) K C).inv ≫ ψ.app j)
      naturality := fun i j a => by
        change X.map a ▷ C ≫ curry _ = curry _ ≫ (ihom K).map (Z.map a)
        rw [← curry_natural_left, ← curry_natural_right]
        refine congrArg curry ((cancel_epi (swapLeft (X.obj i) K C).hom).1 ?_)
        rw [← Category.assoc, ← whiskerRight_swapLeft, Category.assoc, Iso.hom_inv_id_assoc,
          Category.assoc, Iso.hom_inv_id_assoc]
        exact ψ.naturality a }
  left_inv φ := by
    ext j : 2
    simp
  right_inv ψ := by
    ext j : 2
    simp

variable {Z K}

/-- The correspondence is natural in the space. -/
theorem powerFamilyEquiv_comp (X : J ⥤ SSet.{0}) {C C' : SSet.{0}} (i : C ⟶ C')
    (φ : X ⋙ tensorRight C' ⟶ Z ⋙ ihom K) :
    powerFamilyEquiv Z K X C (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map i) ≫ φ) =
      Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (K ◁ i)) ≫
        powerFamilyEquiv Z K X C' φ := by
  ext j : 2
  change (swapLeft (X.obj j) K C).hom ≫ uncurry (X.obj j ◁ i ≫ φ.app j) =
    X.obj j ◁ K ◁ i ≫ (swapLeft (X.obj j) K C').hom ≫ uncurry (φ.app j)
  rw [uncurry_natural_left, ← Category.assoc, ← whiskerLeft_swapLeft, Category.assoc]

/-- The correspondence is natural in the diagram. -/
theorem powerFamilyEquiv_precomp (f : X ⟶ X') {C : SSet.{0}}
    (φ : X' ⋙ tensorRight C ⟶ Z ⋙ ihom K) :
    powerFamilyEquiv Z K X C (Functor.whiskerRight f (tensorRight C) ≫ φ) =
      Functor.whiskerRight f (tensorRight (K ⊗ C)) ≫ powerFamilyEquiv Z K X' C φ := by
  ext j : 2
  change (swapLeft (X.obj j) K C).hom ≫ uncurry (f.app j ▷ C ≫ φ.app j) =
    f.app j ▷ (K ⊗ C) ≫ (swapLeft (X'.obj j) K C).hom ≫ uncurry (φ.app j)
  rw [uncurry_natural_left, ← Category.assoc, ← whiskerRight_swapLeft, Category.assoc]

variable (Z K)

/-- Maps to spaces of maps into a power are maps to powers of spaces of maps. -/
noncomputable def powerHomEquiv (X : J ⥤ SSet.{0}) (C : SSet.{0}) :
    (C ⟶ mapSpace X (Z ⋙ ihom K)) ≃ (C ⟶ (ihom K).obj (mapSpace X Z)) :=
  (Canon.mapSpace.homEquiv.trans ((powerFamilyEquiv Z K X C).trans
    Canon.mapSpace.homEquiv.symm)).trans
      { toFun := curry
        invFun := uncurry
        left_inv := fun _ => uncurry_curry _
        right_inv := fun _ => curry_uncurry _ }

/-- The correspondence is natural in the space. -/
theorem powerHomEquiv_comp (X : J ⥤ SSet.{0}) {C C' : SSet.{0}} (i : C ⟶ C')
    (ψ : C' ⟶ mapSpace X (Z ⋙ ihom K)) :
    powerHomEquiv Z K X C (i ≫ ψ) = i ≫ powerHomEquiv Z K X C' ψ := by
  simp only [powerHomEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, ← curry_natural_left,
    Canon.mapSpace.homEquiv_comp, powerFamilyEquiv_comp]
  refine congrArg curry (Canon.mapSpace.homEquiv.injective ?_)
  rw [Canon.mapSpace.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Maps into a power form the power of the space of maps. -/
noncomputable def powerMapIso (X : J ⥤ SSet.{0}) :
    mapSpace X (Z ⋙ ihom K) ≅ (ihom K).obj (mapSpace X Z) where
  hom := powerHomEquiv Z K X _ (𝟙 _)
  inv := (powerHomEquiv Z K X _).symm (𝟙 _)
  hom_inv_id := (powerHomEquiv Z K X _).injective (by
    rw [powerHomEquiv_comp, Equiv.apply_symm_apply, Category.comp_id])
  inv_hom_id := by
    rw [← powerHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- The identification respects restriction. -/
theorem precomp_powerMapIso (f : X ⟶ X') :
    Canon.mapSpace.precomp f (Z ⋙ ihom K) ≫ (powerMapIso Z K X).hom =
      (powerMapIso Z K X').hom ≫ (ihom K).map (Canon.mapSpace.precomp f Z) := by
  change _ ≫ powerHomEquiv Z K X _ (𝟙 _) = powerHomEquiv Z K X' _ (𝟙 _) ≫ _
  rw [← powerHomEquiv_comp, Category.comp_id]
  simp only [powerHomEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, ← curry_natural_right]
  refine congrArg curry (Canon.mapSpace.homEquiv.injective ?_)
  rw [Canon.mapSpace.homEquiv_precomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← powerFamilyEquiv_precomp]
  exact congrArg (powerFamilyEquiv Z K X _) (Canon.mapSpace.homEquiv_precomp f (𝟙 _)).symm

/-- Constant points are natural. -/
theorem constantFamilyMaps_naturality {A A' : SSet.{0}} (f : A ⟶ A') :
    f ≫ Canon.constantFamilyMaps K A' = Canon.constantFamilyMaps K A ≫ (ihom K).map f := by
  rw [Canon.constantFamilyMaps, Canon.constantFamilyMaps, ← curry_natural_left,
    ← curry_natural_right, whiskerLeft_snd]

/-- The constant points of a power of a diagram. -/
noncomputable def constPower : Z ⟶ Z ⋙ ihom K where
  app j := Canon.constantFamilyMaps K (Z.obj j)
  naturality _ _ a := constantFamilyMaps_naturality K (Z.map a)

/-- Maps to constant points are the constant maps. -/
theorem postcomp_constPower_powerMapIso (X : J ⥤ SSet.{0}) :
    Canon.mapSpace.postcomp X (constPower Z K) ≫ (powerMapIso Z K X).hom =
      Canon.constantFamilyMaps K (mapSpace X Z) := by
  change _ ≫ powerHomEquiv Z K X _ (𝟙 _) = _
  rw [← powerHomEquiv_comp, Category.comp_id]
  simp only [powerHomEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Canon.constantFamilyMaps]
  refine congrArg curry (Canon.mapSpace.homEquiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  have h : ∀ (j : J), (Canon.mapSpace.homEquiv
        (Canon.mapSpace.postcomp X (constPower Z K))).app j =
      (Canon.mapSpace.homEquiv (𝟙 (mapSpace X Z))).app j ≫ Canon.constantFamilyMaps K (Z.obj j) :=
    fun j => rfl
  rw [← Category.comp_id (snd K (mapSpace X Z)), Canon.mapSpace.homEquiv_comp]
  ext j : 2
  change (swapLeft (X.obj j) K (mapSpace X Z)).hom ≫ uncurry ((Canon.mapSpace.homEquiv
      (Canon.mapSpace.postcomp X (constPower Z K))).app j) =
    X.obj j ◁ snd K (mapSpace X Z) ≫ (Canon.mapSpace.homEquiv (𝟙 (mapSpace X Z))).app j
  rw [h, uncurry_natural_left, Canon.constantFamilyMaps, uncurry_curry, whiskerLeft_snd,
    ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [swapLeft]

/-- The constant point of the power of a point is an isomorphism. -/
instance isIso_constantFamilyMaps_point : IsIso (Canon.constantFamilyMaps K (Δ[0] : SSet.{0})) := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
    uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

variable {K}

/-- Composition on vertices of spaces of maps. -/
theorem ihom_map_ihomVertex {A E : SSet.{0}} (u : K ⟶ A) (q : A ⟶ E) :
    ((ihom K).map q).app _ (Canon.ihomVertex u) = Canon.ihomVertex (u ≫ q) := by
  rw [Canon.ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  rfl

/-- A map is a weak equivalence when composition with it is bijective on homotopy classes of
maps out of every simplicial set. -/
theorem isWeakEquivalence_of_bijective_ihom {A B : SSet.{0}} (q : A ⟶ B)
    (h : ∀ L : SSet.{0}, Function.Bijective (SSet.mapπ₀ ((ihom L).map q))) :
    Canon.IsWeakEquivalence q := by
  obtain ⟨c, hc⟩ := (h B).2 (SSet.π₀.mk (Canon.ihomVertex (𝟙 B)))
  obtain ⟨v, rfl⟩ := c.mk_surjective
  obtain ⟨s, rfl⟩ := Canon.ihomVertex_surjective v
  rw [SSet.mapπ₀_mk, ihom_map_ihomVertex] at hc
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := s) ((h A).1 ?_) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ihom_map_ihomVertex, ihom_map_ihomVertex, Category.assoc,
    Category.id_comp]
  exact (Canon.IsHomotopic.precomp hc q).trans (.of_eq (Category.comp_id q))

variable {Z} (K) {X₀ : J ⥤ SSet.{0}} (i : X₀ ⟶ X) (i' : X₀ ⟶ X')
  (s : (Δ[0] : SSet.{0}) ⟶ mapSpace X₀ Z)

/-- Maps into a power over a constant point form the power of the maps over the point. -/
theorem exists_powerOverIso :
    ∃ (e : pullback (Canon.mapSpace.precomp i (Z ⋙ ihom K))
        (s ≫ Canon.mapSpace.postcomp X₀ (constPower Z K)) ≅
          (ihom K).obj (pullback (Canon.mapSpace.precomp i Z) s)),
      e.hom ≫ (ihom K).map (pullback.fst _ _) = pullback.fst _ _ ≫ (powerMapIso Z K X).hom := by
  have sq := (IsPullback.of_hasPullback (Canon.mapSpace.precomp i Z) s).map (ihom K)
  have h : IsPullback (pullback.fst (Canon.mapSpace.precomp i (Z ⋙ ihom K))
        (s ≫ Canon.mapSpace.postcomp X₀ (constPower Z K)) ≫ (powerMapIso Z K X).hom)
      (pullback.snd _ _ ≫ Canon.constantFamilyMaps K _)
      ((ihom K).map (Canon.mapSpace.precomp i Z)) ((ihom K).map s) := by
    refine (IsPullback.of_hasPullback (Canon.mapSpace.precomp i (Z ⋙ ihom K))
      (s ≫ Canon.mapSpace.postcomp X₀ (constPower Z K))).of_iso (Iso.refl _) (powerMapIso Z K X)
      (asIso (Canon.constantFamilyMaps K _)) (powerMapIso Z K X₀) (by simp) (by simp)
      (precomp_powerMapIso Z K i) ?_
    rw [Category.assoc, postcomp_constPower_powerMapIso, asIso_hom, constantFamilyMaps_naturality]
  exact ⟨h.isoIsPullback _ _ sq, IsPullback.isoIsPullback_hom_fst _ _ _ _⟩

/-- Restriction over a point is a weak equivalence when over the constant point of every power
it is bijective on components. -/
theorem isWeakEquivalence_restriction_of_powers (j : X ⟶ X') (w : i ≫ j = i')
    (r : pullback (Canon.mapSpace.precomp i' Z) s ⟶ pullback (Canon.mapSpace.precomp i Z) s)
    (hr : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Canon.mapSpace.precomp j Z)
    (h : ∀ L : SSet.{0}, ∀ rL : pullback (Canon.mapSpace.precomp i' (Z ⋙ ihom L))
          (s ≫ Canon.mapSpace.postcomp X₀ (constPower Z L)) ⟶
        pullback (Canon.mapSpace.precomp i (Z ⋙ ihom L))
          (s ≫ Canon.mapSpace.postcomp X₀ (constPower Z L)),
      rL ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Canon.mapSpace.precomp j (Z ⋙ ihom L) →
        Function.Bijective (SSet.mapπ₀ rL)) :
    Canon.IsWeakEquivalence r := by
  refine isWeakEquivalence_of_bijective_ihom r fun L => ?_
  obtain ⟨e, he⟩ := exists_powerOverIso L i s
  obtain ⟨e', he'⟩ := exists_powerOverIso L i' s
  let rL := pullback.lift (f := Canon.mapSpace.precomp i (Z ⋙ ihom L))
    (g := s ≫ Canon.mapSpace.postcomp X₀ (constPower Z L))
    (pullback.fst (Canon.mapSpace.precomp i' (Z ⋙ ihom L))
      (s ≫ Canon.mapSpace.postcomp X₀ (constPower Z L)) ≫
        Canon.mapSpace.precomp j (Z ⋙ ihom L)) (pullback.snd _ _)
    (by rw [Category.assoc, ← Canon.mapSpace.precomp_comp, w, pullback.condition])
  have h' := h L rL (pullback.lift_fst _ _ _)
  have key : rL ≫ e.hom = e'.hom ≫ (ihom L).map r := by
    refine ((IsPullback.of_hasPullback (Canon.mapSpace.precomp i Z) s).map (ihom L)).hom_ext ?_
      ((IsTerminal.ofIso SSet.stdSimplex.isTerminalObj₀
        (asIso (Canon.constantFamilyMaps L _))).hom_ext _ _)
    rw [Category.assoc, Category.assoc, he, ← Functor.map_comp, hr, Functor.map_comp,
      reassoc_of% he', ← precomp_powerMapIso]
    exact pullback.lift_fst_assoc _ _ _ _
  have bij : ∀ {A B : SSet.{0}} (f : A ≅ B), Function.Bijective (SSet.mapπ₀ f.hom) := fun f =>
    Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ f.inv,
      fun x => by rw [← SSet.mapπ₀_comp_apply, f.hom_inv_id, SSet.mapπ₀_id_apply],
      fun x => by rw [← SSet.mapπ₀_comp_apply, f.inv_hom_id, SSet.mapπ₀_id_apply]⟩
  have : SSet.mapπ₀ ((ihom L).map r) ∘ SSet.mapπ₀ e'.hom = SSet.mapπ₀ e.hom ∘ SSet.mapπ₀ rL := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← SSet.mapπ₀_comp_apply,
      ← SSet.mapπ₀_comp_apply, key]
  exact (Function.Bijective.of_comp_iff _ (bij e')).1 (this ▸ (bij e).comp h')

section Fibrant

variable (Z) (L : SSet.{0})

/-- A power of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_power {Z : J ⥤ SSet.{0}} (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (Z ⋙ ihom L) := fun A B f hf hw u => by
  have := hf
  have hl : HasLiftingProperty f (Functor.whiskerLeft Z (MonoidalClosed.pre (initial.to L))) :=
    (Canon.mapSpace.hasLiftingProperty_precomp_iff (initial.to L) f).1
      ((Canon.mapSpace.rlp_precomp_of_isLevelwiseWeakEquivalence f hw hZ) _
        (inferInstanceAs (Mono (initial.to L))))
  let t : B ⟶ Z ⋙ ihom (⊥_ SSet.{0}) :=
    { app := fun j => curry ((β_ (⊥_ SSet.{0}) (B.obj j)).hom ≫
        (IsInitial.isInitialObj (tensorLeft (B.obj j)) _ initialIsInitial).to _)
      naturality := fun _ _ _ => uncurry_injective
        (((IsInitial.isInitialObj (tensorRight _) _ initialIsInitial).hom_ext _ _)) }
  have sq : CommSq u f (Functor.whiskerLeft Z (MonoidalClosed.pre (initial.to L))) t :=
    ⟨NatTrans.ext (funext fun j => uncurry_injective
      ((IsInitial.isInitialObj (tensorRight (A.obj j)) _ initialIsInitial).hom_ext _ _))⟩
  exact ⟨sq.lift, sq.fac_left⟩

end Fibrant

end CobordismLow.DimensionOne
