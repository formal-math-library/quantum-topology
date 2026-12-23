import Canon.AlgebraicTopology.DoldKan.Monoidal
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe v u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex
  MonoidalCategory

namespace DoldKanMonoidalSanity

theorem subinterval_zero_zero_zero (h : 0 + 0 ≤ 0) :
    SimplexCategory.subinterval 0 0 h = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

theorem subinterval_one_zero_zero (h : 0 + 0 ≤ 1) :
    SimplexCategory.subinterval 0 0 h = SimplexCategory.δ (1 : Fin 2) := by
  ext i; fin_cases i; rfl

theorem subinterval_one_zero_one (h : 0 + 1 ≤ 1) :
    SimplexCategory.subinterval 0 1 h = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

theorem subinterval_one_one_zero (h : 1 + 0 ≤ 1) :
    SimplexCategory.subinterval 1 0 h = SimplexCategory.δ (0 : Fin 2) := by
  ext i; fin_cases i; rfl

theorem not_isZero_int : ¬ IsZero (AddCommGrpCat.of ℤ) := fun h ↦ by
  have := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ ↦ f.hom 1)
    (h.eq_of_src (𝟙 _) 0)
  simp at this

theorem projectionToN_comp_inclusionOfN {C : Type u} [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteCoproducts C] (Z : SimplicialObject C) :
    Idempotents.DoldKan.projectionToN Z ≫ Idempotents.DoldKan.inclusionOfN Z =
      DoldKan.PInfty := by
  exact congrArg Idempotents.Karoubi.Hom.f
    ((Idempotents.toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv_hom_id_app
      (DoldKan.N₁.obj Z))

/-- `σ₀ : Z_0 → Z_1` followed by `v_1 : C_1(Z) → N_1(Z)` is zero: `v` kills degenerate simplices. -/
theorem σ_comp_projectionToN_f {C : Type u} [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteCoproducts C] (Z : SimplicialObject C) :
    Z.σ 0 ≫ (Idempotents.DoldKan.projectionToN Z).f 1 = 0 := by
  have hvu : Idempotents.DoldKan.inclusionOfN Z ≫ Idempotents.DoldKan.projectionToN Z = 𝟙 _ :=
    congrArg Idempotents.Karoubi.Hom.f
      ((Idempotents.toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom_inv_id_app
        (DoldKan.N₁.obj Z))
  have h : Idempotents.DoldKan.projectionToN Z =
      DoldKan.PInfty ≫ Idempotents.DoldKan.projectionToN Z := by
    rw [← projectionToN_comp_inclusionOfN, Category.assoc, hvu, Category.comp_id]
  rw [h, HomologicalComplex.comp_f]
  exact DoldKan.σ_comp_PInfty_assoc Z (n := 0) 0 _ |>.trans zero_comp

/-- The binary tensor product of `ℤ`-modules, as a functor of a `Fin 2`-indexed family. -/
@[simps]
noncomputable def tensorFin2 : (Fin 2 → ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ where
  obj X := X 0 ⊗ X 1
  map φ := φ 0 ⊗ₘ φ 1

/-- The direct sum of `ℤ`-modules, as a functor of a `Fin 2`-indexed family. -/
@[simps]
noncomputable def biprodFin2 : (Fin 2 → ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ where
  obj X := X 0 ⊞ X 1
  map φ := biprod.map (φ 0) (φ 1)
  map_id _ := by apply biprod.hom_ext' <;> simp
  map_comp _ _ := by apply biprod.hom_ext' <;> simp

/-- The complex with `ℤ` in every degree `n ≥ 0`, `0` below, and zero differential. -/
def halfLine : ChainComplex AddCommGrpCat.{0} ℤ where
  X n := if 0 ≤ n then AddCommGrpCat.of ℤ else AddCommGrpCat.of PUnit
  d _ _ := 0
  shape _ _ _ := rfl

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

instance (n : SimplexCategoryᵒᵖ) : Finite (emptySSet.obj n) := inferInstanceAs (Finite PEmpty)

/-- The tensor product `M ⊗ N` of `ℤ`-modules is multi-additive (`n = 2`).
Catalogue: ht-def-multi-additive-functor. -/
theorem tensor_isMultiAdditive :
    Functor.IsMultiAdditive (A := fun _ : Fin 2 ↦ ModuleCat.{0} ℤ) tensorFin2 := by
  intro X Y φ i f g
  match i with
  | 0 => simp [MonoidalPreadditive.add_tensor]; rfl
  | 1 => simp [MonoidalPreadditive.tensor_add]; rfl

/-- The direct sum `⊕ : A × A → A` is NOT multi-additive: `(1 + 0) ⊕ 1 ≠ 1 ⊕ 1 + 0 ⊕ 1`. `⊕` is additive jointly, not in each variable.
Catalogue: ht-def-multi-additive-functor. -/
theorem biprod_not_isMultiAdditive :
    ¬ Functor.IsMultiAdditive (A := fun _ : Fin 2 ↦ ModuleCat.{0} ℤ) biprodFin2 := by
  intro h
  have h1 := h (fun _ ↦ ModuleCat.of ℤ ℤ) (fun _ ↦ ModuleCat.of ℤ ℤ) (𝟙 _) 0 (𝟙 _) 0
  have h2 : biprod.map (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := by
    have h1' : biprod.map (𝟙 (ModuleCat.of ℤ ℤ) + 0) (𝟙 (ModuleCat.of ℤ ℤ)) =
        biprod.map (𝟙 (ModuleCat.of ℤ ℤ)) (𝟙 (ModuleCat.of ℤ ℤ)) +
          biprod.map (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (𝟙 (ModuleCat.of ℤ ℤ)) := h1
    simpa using h1'
  have h3 := congrArg (fun m ↦ (biprod.inr ≫ m ≫ biprod.snd :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)) h2
  simp only [biprod.map_snd, biprod.inr_snd_assoc, zero_comp, comp_zero] at h3
  have h4 := congrArg (fun m : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ m.hom (1 : ℤ)) h3
  simp at h4

/-- Koszul sign on `F(id, d)` from the summand `F(K_1, L_0)`: `(-1)^1 = -1`.
Catalogue: ht-con-tensor-product-of-chain-complexes-koszul-sign-rule. -/
theorem koszul_ε₂_one_zero :
    ComplexShape.ε₂ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) (1, 0) =
      -1 :=
  Int.negOnePow_one

/-- No sign on `F(d, id)`, even from the summand `F(K_0, L_1)` of odd total degree.
Catalogue: ht-con-tensor-product-of-chain-complexes-koszul-sign-rule. -/
theorem koszul_ε₁_zero_one :
    ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) (0, 1) =
      1 :=
  rfl

/-- The `F(id, d)` part of the differential of `Ch(F)(K, L)` on `F(K_p, L_q)` is
`(-1)^p F(id, d_L)`, for unbounded complexes.
Catalogue: ht-con-tensor-product-of-chain-complexes-koszul-sign-rule. -/
theorem koszul_d₂ {C₁ C₂ D : Type u} [Category.{v} C₁] [Category.{v} C₂] [Category.{v} D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
    (K : ChainComplex C₁ ℤ) (L : ChainComplex C₂ ℤ)
    [HasMapBifunctor K L F (ComplexShape.down ℤ)] (p q : ℤ) :
    mapBifunctor.d₂ K L F (ComplexShape.down ℤ) p q (p + q - 1) =
      p.negOnePow • ((F.obj (K.X p)).map (L.d q (q - 1)) ≫
        ιMapBifunctor K L F (ComplexShape.down ℤ) p (q - 1) (p + q - 1)
          (show p + (q - 1) = p + q - 1 by omega)) := by
  rw [mapBifunctor.d₂_eq K L F _ p (show (ComplexShape.down ℤ).Rel q (q - 1) by simp) _
    (show p + (q - 1) = p + q - 1 by omega)]
  rfl

section AlexanderWhitney

variable {C₁ C₂ D : Type u} [Category.{v} C₁] [Category.{v} C₂] [Category.{v} D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D)
  [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  (X : SimplicialObject C₁) (Y : SimplicialObject C₂)
  [HasMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
    ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ)]

/-- `AW_0` is the inclusion of the summand `F(X_0, Y_0)`.
Catalogue: ht-con-alexander-whitney-map-2. -/
theorem alexanderWhitneyApp_zero :
    SimplicialObject.alexanderWhitneyApp F X Y 0 =
      ιMapBifunctor ((alternatingFaceMapComplex C₁).obj X) ((alternatingFaceMapComplex C₂).obj Y)
        F (ComplexShape.down ℕ) 0 0 0 rfl := by
  rw [SimplicialObject.alexanderWhitneyApp, Fin.sum_univ_one]
  show (F.map (X.map (SimplexCategory.subinterval 0 0 le_rfl).op)).app _ ≫
    (F.obj _).map (Y.map (SimplexCategory.subinterval 0 0 le_rfl).op) ≫ _ = _
  rw [subinterval_zero_zero_zero]
  simp

/-- `AW_1 = F(d_1, id) + F(id, d_0)`: the front vertex on `X`, the back vertex on `Y`.
Catalogue: ht-con-alexander-whitney-map-2. -/
theorem alexanderWhitneyApp_one :
    SimplicialObject.alexanderWhitneyApp F X Y 1 =
      (F.map (X.δ 1)).app (Y _⦋1⦌) ≫
          ιMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
            ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ) 0 1 1 rfl +
        (F.obj (X _⦋1⦌)).map (Y.δ 0) ≫
          ιMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
            ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ) 1 0 1 rfl := by
  rw [SimplicialObject.alexanderWhitneyApp, Fin.sum_univ_two]
  show (F.map (X.map (SimplexCategory.subinterval 0 0 (by omega)).op)).app _ ≫
      (F.obj _).map (Y.map (SimplexCategory.subinterval 0 1 (by omega)).op) ≫
        ιMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
          ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ) 0 1 1 rfl +
    (F.map (X.map (SimplexCategory.subinterval 0 1 (by omega)).op)).app _ ≫
      (F.obj _).map (Y.map (SimplexCategory.subinterval 1 0 (by omega)).op) ≫
        ιMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
          ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ) 1 0 1 rfl = _
  rw [subinterval_one_zero_zero, subinterval_one_zero_one, subinterval_one_one_zero]
  simp [SimplicialObject.δ]

variable [IsIdempotentComplete C₁] [IsIdempotentComplete C₂] [IsIdempotentComplete D]
  [HasFiniteCoproducts C₁] [HasFiniteCoproducts C₂] [HasFiniteCoproducts D]
  [HasMapBifunctor (Idempotents.DoldKan.N.obj X) (Idempotents.DoldKan.N.obj Y) F
    (ComplexShape.down ℕ)]

/-- Precomposed with `v : C_* → N_*`, the normalized map is `P_∞ ≫ AW ≫ Ch(F)(v, v)`, with
`P_∞ = u ∘ v` the projection of `C_*` onto `N_*`.
Catalogue: ht-con-alexander-whitney-map-2. -/
theorem projectionToN_normalizedAlexanderWhitneyApp (p : ℕ) :
    (Idempotents.DoldKan.projectionToN (X.prod' Y ⋙ Functor.uncurry.obj F)).f p ≫
        SimplicialObject.normalizedAlexanderWhitneyApp F X Y p =
      (DoldKan.PInfty (X := X.prod' Y ⋙ Functor.uncurry.obj F)).f p ≫
        SimplicialObject.alexanderWhitneyApp F X Y p ≫
          (mapBifunctorMap (Idempotents.DoldKan.projectionToN X)
            (Idempotents.DoldKan.projectionToN Y) F (ComplexShape.down ℕ)).f p := by
  rw [SimplicialObject.normalizedAlexanderWhitneyApp, ← Category.assoc,
    ← HomologicalComplex.comp_f, projectionToN_comp_inclusionOfN]

/-- In degree `0`, where `N_0 = C_0`: `v_0 ≫ AW^N_0 = AW_0 ≫ Ch(F)(v, v)_0`.
Catalogue: ht-con-alexander-whitney-map-2. -/
theorem projectionToN_normalizedAlexanderWhitneyApp_zero :
    (Idempotents.DoldKan.projectionToN (X.prod' Y ⋙ Functor.uncurry.obj F)).f 0 ≫
        SimplicialObject.normalizedAlexanderWhitneyApp F X Y 0 =
      SimplicialObject.alexanderWhitneyApp F X Y 0 ≫
        (mapBifunctorMap (Idempotents.DoldKan.projectionToN X)
          (Idempotents.DoldKan.projectionToN Y) F (ComplexShape.down ℕ)).f 0 := by
  rw [projectionToN_normalizedAlexanderWhitneyApp, DoldKan.PInfty_f_0, Category.id_comp]

/-- The source's characterising square in degree `1`: `v_1 ≫ AW^N_1 = AW_1 ≫ Ch(F)(v, v)_1`.
In degree `1` the normalization is not the identity: `v_1` kills the `s_0`-degenerate part
`δ_1 ≫ σ_0` of `C_1(F(X, Y))`, and `AW_1 ≫ Ch(F)(v, v)_1` must vanish on it too.
Catalogue: ht-con-alexander-whitney-map-2. -/
theorem projectionToN_normalizedAlexanderWhitneyApp_one :
    (Idempotents.DoldKan.projectionToN (X.prod' Y ⋙ Functor.uncurry.obj F)).f 1 ≫
        SimplicialObject.normalizedAlexanderWhitneyApp F X Y 1 =
      SimplicialObject.alexanderWhitneyApp F X Y 1 ≫
        (mapBifunctorMap (Idempotents.DoldKan.projectionToN X)
          (Idempotents.DoldKan.projectionToN Y) F (ComplexShape.down ℕ)).f 1 := by
  have hQ : (DoldKan.QInfty (X := X.prod' Y ⋙ Functor.uncurry.obj F)).f 1 =
      SimplicialObject.δ (X.prod' Y ⋙ Functor.uncurry.obj F) 1 ≫
        SimplicialObject.σ (X.prod' Y ⋙ Functor.uncurry.obj F) 0 := by
    rw [DoldKan.QInfty_f, DoldKan.decomposition_Q 0 1]
    simp [DoldKan.P_zero]
  have hP := congrArg (fun φ ↦ HomologicalComplex.Hom.f φ 1)
    (DoldKan.PInfty_add_QInfty (X := X.prod' Y ⋙ Functor.uncurry.obj F))
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.id_f] at hP
  rw [projectionToN_normalizedAlexanderWhitneyApp, eq_sub_of_add_eq hP, hQ,
    Preadditive.sub_comp, Category.id_comp, sub_eq_self, alexanderWhitneyApp_one]
  simp only [Category.assoc, Preadditive.add_comp, Preadditive.comp_add, ι_mapBifunctorMap]
  have hX := σ_comp_projectionToN_f X
  have hY := σ_comp_projectionToN_f Y
  simp only [SimplicialObject.σ] at hX hY
  simp only [SimplicialObject.σ, Functor.comp_map, Functor.prod'_map, Functor.uncurry_obj_map,
    Category.assoc]
  dsimp only [Functor.prod'_obj, Nat.reduceAdd]
  rw [NatTrans.naturality_assoc]
  erw [NatTrans.naturality_assoc]
  rw [← Functor.map_comp_assoc, hY]
  simp only [Functor.map_zero, zero_comp, comp_zero, zero_add, SimplicialObject.δ,
    ← Functor.map_comp_assoc]
  rw [← Y.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self' (i := 0) (j := 0) rfl, op_id,
    Y.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← NatTrans.comp_app_assoc, ← F.map_comp, hX]
  simp only [Functor.map_zero, NatTrans.app_zero, zero_comp, comp_zero]

end AlexanderWhitney

section Tensor

variable {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]

/-- `ℤ∅ ⊗ P = 0` in every degree.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem tensorSSet_empty_isZero (P : SimplicialObject B) (n : SimplexCategoryᵒᵖ) :
    IsZero ((SimplicialObject.tensorSSet emptySSet P).obj n) := by
  rw [SimplicialObject.tensorSSet_obj]
  exact (IsZero.iff_id_eq_zero _).mpr
    (biproduct.hom_ext _ _ fun j ↦ PEmpty.elim (show PEmpty from j))

/-- `θ^*` sends the summand `σ` of `ℤK_n ⊗ P_n` to the summand `θ^*σ`, by `P(θ)`.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem ι_tensorSSet_map (K : SSet.{0}) [∀ n, Finite (K.obj n)] (P : SimplicialObject B)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (σ : K.obj n) :
    biproduct.ι (fun _ : K.obj n ↦ P.obj n) σ ≫ (SimplicialObject.tensorSSet K P).map θ =
      P.map θ ≫ biproduct.ι (fun _ : K.obj m ↦ P.obj m) (K.map θ σ) := by
  simp [SimplicialObject.tensorSSet]

/-- A map `f : P ⟶ P'` acts on the summand `σ` of `ℤK_n ⊗ P_n` by `f_n`.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem ι_tensorSSetFunctor_map_app (K : SSet.{0}) [∀ n, Finite (K.obj n)]
    {P P' : SimplicialObject B} (f : P ⟶ P') (n : SimplexCategoryᵒᵖ) (σ : K.obj n) :
    biproduct.ι (fun _ : K.obj n ↦ P.obj n) σ ≫
        ((SimplicialObject.tensorSSetFunctor K).map f).app n =
      f.app n ≫ biproduct.ι (fun _ : K.obj n ↦ P'.obj n) σ :=
  biproduct.ι_map (fun _ : K.obj n ↦ f.app n) σ

/-- A map `g : K ⟶ K'` sends the summand `σ` of `ℤK_n ⊗ P_n` to the summand `g(σ)`.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem ι_tensorSSetMap_app {K K' : SSet.{0}} [∀ n, Finite (K.obj n)] [∀ n, Finite (K'.obj n)]
    (g : K ⟶ K') (P : SimplicialObject B) (n : SimplexCategoryᵒᵖ) (σ : K.obj n) :
    biproduct.ι (fun _ : K.obj n ↦ P.obj n) σ ≫ (SimplicialObject.tensorSSetMap g P).app n =
      biproduct.ι (fun _ : K'.obj n ↦ P.obj n) (g.app n σ) :=
  biproduct.ι_desc _ σ

/-- The identity of `K` induces the identity of `ℤK ⊗ P`.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem tensorSSetMap_id (K : SSet.{0}) [∀ n, Finite (K.obj n)] (P : SimplicialObject B) :
    SimplicialObject.tensorSSetMap (𝟙 K) P = 𝟙 _ := by
  ext n : 2
  refine biproduct.hom_ext' _ _ fun σ ↦ ?_
  rw [ι_tensorSSetMap_app]
  exact (Category.comp_id _).symm

/-- `ℤK ⊗ P` is functorial in `K`: `ℤ(g ≫ g') ⊗ P = (ℤg ⊗ P) ≫ (ℤg' ⊗ P)`.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem tensorSSetMap_comp {K K' K'' : SSet.{0}} [∀ n, Finite (K.obj n)]
    [∀ n, Finite (K'.obj n)] [∀ n, Finite (K''.obj n)] (g : K ⟶ K') (g' : K' ⟶ K'')
    (P : SimplicialObject B) :
    SimplicialObject.tensorSSetMap (g ≫ g') P =
      SimplicialObject.tensorSSetMap g P ≫ SimplicialObject.tensorSSetMap g' P := by
  ext n : 2
  refine biproduct.hom_ext' _ _ fun σ ↦ ?_
  rw [NatTrans.comp_app]
  erw [ι_tensorSSetMap_app, ← Category.assoc, ι_tensorSSetMap_app, ι_tensorSSetMap_app]
  rfl

/-- The two functorialities commute, so `(K, P) ↦ ℤK ⊗ P` is a bifunctor.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
theorem tensorSSetMap_naturality {K K' : SSet.{0}} [∀ n, Finite (K.obj n)]
    [∀ n, Finite (K'.obj n)] (g : K ⟶ K') {P P' : SimplicialObject B} (f : P ⟶ P') :
    SimplicialObject.tensorSSetMap g P ≫ (SimplicialObject.tensorSSetFunctor K').map f =
      (SimplicialObject.tensorSSetFunctor K).map f ≫ SimplicialObject.tensorSSetMap g P' := by
  ext n : 2
  refine biproduct.hom_ext' _ _ fun σ ↦ ?_
  erw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, ← Category.assoc,
    ι_tensorSSetMap_app, ι_tensorSSetFunctor_map_app, ι_tensorSSetFunctor_map_app,
    Category.assoc, ι_tensorSSetMap_app]
  rfl

end Tensor

section HomComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] (M N : ChainComplex A ℤ)

/-- Degree `p` of `Map(M, N)` is Mathlib's group of cochains of degree `-p` from `M` to `N`.
Catalogue: ht-con-enrichment-of-ch-a-over-ch-z. -/
theorem homComplex_X (p : ℤ) :
    (ChainComplex.homComplex M N).X p =
      (CochainComplex.HomComplex ((ChainComplex.cochainComplexEquivalence A).functor.obj M)
        ((ChainComplex.cochainComplexEquivalence A).functor.obj N)).X (-p) :=
  rfl

/-- A chain map `M ⟶ N` is a `0`-cycle of `Map(M, N)`.
Catalogue: ht-con-enrichment-of-ch-a-over-ch-z. -/
theorem homComplex_d_ofHom (φ : M ⟶ N) :
    ((ChainComplex.homComplex M N).d 0 (-1)).hom (CochainComplex.HomComplex.Cochain.ofHom
      ((ChainComplex.cochainComplexEquivalence A).functor.map φ)) = 0 :=
  CochainComplex.HomComplex.δ_ofHom _

/-- In degree `0`, `df = d ∘ f - f ∘ d`, the sign of Lurie's `d(f) = d ∘ f - (-1)^p f ∘ d`.
Catalogue: ht-con-enrichment-of-ch-a-over-ch-z. -/
theorem homComplex_d_zero_v
    (f : CochainComplex.HomComplex.Cochain
      ((ChainComplex.cochainComplexEquivalence A).functor.obj M)
      ((ChainComplex.cochainComplexEquivalence A).functor.obj N) 0) (a : ℤ) :
    (((ChainComplex.homComplex M N).d 0 (-1)).hom f :
        CochainComplex.HomComplex.Cochain
          ((ChainComplex.cochainComplexEquivalence A).functor.obj M)
          ((ChainComplex.cochainComplexEquivalence A).functor.obj N) 1).v a (a + 1) rfl =
      f.v a a (add_zero a) ≫
          ((ChainComplex.cochainComplexEquivalence A).functor.obj N).d a (a + 1) -
        ((ChainComplex.cochainComplexEquivalence A).functor.obj M).d a (a + 1) ≫
          f.v (a + 1) (a + 1) (add_zero _) := by
  have := CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) f a (a + 1) rfl a (a + 1) (by simp) rfl
  rw [Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg] at this
  exact this

end HomComplex

/-- The half-line complex (`ℤ` in degrees `n ≥ 0`) is right-bounded.
Catalogue: ht-not-right-bounded-and-left-bounded-chain-complex-subcategories. -/
theorem halfLine_isRightBounded : ChainComplex.isRightBounded _ halfLine := by
  refine ⟨0, fun k hk ↦ ?_⟩
  have : halfLine.X k = AddCommGrpCat.of PUnit := if_neg (by omega)
  rw [this]
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The half-line complex is not left-bounded: `ℤ ≠ 0` in arbitrarily high degrees.
Catalogue: ht-not-right-bounded-and-left-bounded-chain-complex-subcategories. -/
theorem halfLine_not_isLeftBounded : ¬ ChainComplex.isLeftBounded _ halfLine := by
  intro h
  obtain ⟨n, hn⟩ := h
  have h1 := hn (max n 0 + 1) (by omega)
  have : halfLine.X (max n 0 + 1) = AddCommGrpCat.of ℤ := if_pos (by omega)
  rw [this] at h1
  exact not_isZero_int h1

/-- A complex concentrated in degree `0` is right-bounded.
Catalogue: ht-not-right-bounded-and-left-bounded-chain-complex-subcategories. -/
theorem single_isRightBounded (G : AddCommGrpCat.{0}) :
    ChainComplex.isRightBounded _
      ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj G) :=
  ⟨0, fun k hk ↦ HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩

/-- A complex concentrated in degree `0` is left-bounded.
Catalogue: ht-not-right-bounded-and-left-bounded-chain-complex-subcategories. -/
theorem single_isLeftBounded (G : AddCommGrpCat.{0}) :
    ChainComplex.isLeftBounded _
      ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj G) :=
  ⟨0, fun k hk ↦ HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩

/-- Lurie's cone `C(f)_n = M''_n ⊕ M_{n-1}` with `d(x, y) = (dx + f y, -dy)`: on the summand
`M_{n-1}` the differential of Mathlib's `homotopyCofiber f` is `-d_M` plus `f`.
Catalogue: ht-con-mapping-cone. -/
theorem homotopyCofiber_inlX_d {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] {M M'' : ChainComplex A ℤ} (f : M ⟶ M'') (n : ℤ) :
    homotopyCofiber.inlX f (n - 1) n (by simp) ≫ (homotopyCofiber f).d n (n - 1) =
      -M.d (n - 1) (n - 1 - 1) ≫ homotopyCofiber.inlX f (n - 1 - 1) (n - 1) (by simp) +
        f.f (n - 1) ≫ homotopyCofiber.inrX f (n - 1) :=
  homotopyCofiber.inlX_d f n (n - 1) (n - 1 - 1) (by simp) (by simp)

end DoldKanMonoidalSanity

