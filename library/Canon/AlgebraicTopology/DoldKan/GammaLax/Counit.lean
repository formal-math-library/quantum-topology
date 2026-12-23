import Canon.AlgebraicTopology.DoldKan.GammaLax.Coassoc

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  MonoidalPreadditive DGNerve DGNerve.AW

noncomputable section

namespace DGNerve.AWAssoc

/-- The summand inclusion of a tensor of complexes, or zero. -/
local notation "ιZ" K₁:max K₂:max p:max q:max n:max =>
  ιMapBifunctorOrZero K₁ K₂ (curriedTensor A) (ComplexShape.down ℕ) p q n

/-- The unit `ℤ[0]` of `ChainComplex A ℕ` in degree `0`. -/
abbrev S0 := singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)

variable (hη : EtaCycle)

/-- `π ≫ ηN` in degree `0` is `singleObjXSelf.inv` (`P_∞ = 𝟙` in degree `0`). -/
theorem πη_f0 : (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη).f 0 = S0.inv := by
  rw [HomologicalComplex.comp_f, ηN, mkHomToSingle_f, ← Category.assoc]
  change (πN _ ≫ inclusionOfMooreComplexMap _).f 0 ≫ _ = _
  rw [πN_u, DoldKan.PInfty_f_0]
  exact Category.id_comp _

/-- `π ≫ ηN` vanishes off degree `0`. -/
theorem πη_f_zero (q : ℕ) (hq : q ≠ 0) : (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη).f q = 0 :=
  (isZero_single_obj_X (ComplexShape.down ℕ) 0 (𝟙_ A) q hq).eq_of_tgt _ _

/-- The unit simplicial object has identity faces. -/
theorem unit_map {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) :
    (𝟙_ (SimplicialObject A)).map f = 𝟙 _ :=
  rfl

/-- `u ≫ π = 𝟙` on `N`. -/
theorem u_π (X : SimplicialObject A) : inclusionOfMooreComplexMap X ≫ πN X = 𝟙 _ :=
  (DoldKan.splitMonoInclusionOfMooreComplexMap X).id

/-- The back `n`-face of `⦋n⦌` is the identity. -/
theorem back_self (n : ℕ) : back n n = 𝟙 _ := by
  ext j
  have hj : (j : ℕ) < n + 1 := j.isLt
  exact (show min ((j : ℕ) + (n - n)) n = (j : ℕ) by omega)

/-- The front `n`-face of `⦋n⦌` is the identity. -/
theorem front_self (n : ℕ) : front n n = 𝟙 _ := by
  ext j
  have hj : (j : ℕ) < n + 1 := j.isLt
  exact (show min (j : ℕ) n = (j : ℕ) by omega)

variable (X : SimplicialObject A)

/-- The surviving summand of the left counit: unit in degree `0`. -/
theorem term0_left (n q : ℕ) (hq : q = n) :
    T (𝟙_ (SimplicialObject A)) X n (𝟙 _ ≫ (𝟙_ (SimplicialObject A)).map (front 0 n).op)
        (𝟙 _ ≫ X.map (back q n).op) ≫
        (mapBifunctorMap (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη) (πN X)
          (curriedTensor A) (ComplexShape.down ℕ)).f n =
      (S0.inv ⊗ₘ (πN X).f n) ≫ ιZ (𝟙_ (ChainComplex A ℕ)) (NA.obj X) 0 n n := by
  subst hq
  refine (T_mapBifunctorMap _ _ q _ _).trans ?_
  have h1 : (𝟙 _ ≫ (𝟙_ (SimplicialObject A)).map (front 0 q).op) ≫
      (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη).f 0 = S0.inv := by
    erw [unit_map, Category.id_comp]
    exact πη_f0 hη
  have h2 : (𝟙 _ ≫ X.map (back q q).op) ≫ (πN X).f q = (πN X).f q := by
    rw [back_self]
    erw [op_id, X.map_id, Category.id_comp]
  exact congrArg (· ≫ ιZ (𝟙_ (ChainComplex A ℕ)) (NA.obj X) 0 q q) (congrArg₂ (· ⊗ₘ ·) h1 h2)

/-- The other summands of the left counit vanish under `ηN`. -/
theorem termS_left (n p q : ℕ) {W U : A} (a : W ⟶ (𝟙_ (SimplicialObject A)) _⦋p + 1⦌)
    (c : U ⟶ X _⦋q⦌) :
    T (𝟙_ (SimplicialObject A)) X n a c ≫
        (mapBifunctorMap (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη) (πN X)
          (curriedTensor A) (ComplexShape.down ℕ)).f n = 0 := by
  rw [T_mapBifunctorMap, πη_f_zero hη (p + 1) (by omega), Limits.comp_zero, zero_tensor,
    zero_comp]

/-- The left counit map `C_*(1 ⊗ X) → 1 ⊗ N X` in degree `n`. -/
theorem awM_left (n : ℕ) :
    (awN (𝟙_ _) X).f n ≫ (mapBifunctorMap (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη) (πN X)
        (curriedTensor A) (ComplexShape.down ℕ)).f n =
      (S0.inv ⊗ₘ (πN X).f n) ≫ ιZ (𝟙_ (ChainComplex A ℕ)) (NA.obj X) 0 n n := by
  rw [awN, awD_f, awApp_eq, awG]
  erw [Preadditive.sum_comp]
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · exact term0_left hη X n (n - 0) rfl
  · intro p _
    exact termS_left hη X n p _ _ _

variable (hAW : ∀ X Y : SimplicialObject A, AWComm X Y)

/-- H2d: the left counit law of the normalized Alexander–Whitney maps against the built
`ηN`, for any `hAW`. -/
theorem awCounitL : AWCounitL hAW hη := by
  intro X
  rw [δN_eq _ X hAW]
  simp only [Category.assoc]
  rw [← Category.assoc (NA.map _), incl_map]
  simp only [Category.assoc]
  rw [← tensorHom_id (ηN hη) (NA.obj X), tensorHom_comp_tensorHom, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  change _ = (inclusionOfMooreComplexMap X).f n ≫ (λ_ ((CC X).X n)).inv ≫
    (awN (𝟙_ _) X).f n ≫ (mapBifunctorMap (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη) (πN X)
      (curriedTensor A) (ComplexShape.down ℕ)).f n
  refine Eq.trans ?_ (congrArg (fun t : 𝟙_ A ⊗ (CC X).X n ⟶
    ((𝟙_ (ChainComplex A ℕ)) ⊗ NA.obj X).X n =>
      (inclusionOfMooreComplexMap X).f n ≫ (λ_ ((CC X).X n)).inv ≫ t) (awM_left hη X n)).symm
  rw [ιMapBifunctorOrZero_eq _ _ _ _ 0 n n (zero_add n)]
  change (leftUnitor' (NA.obj X)).inv n = _
  rw [leftUnitor'_inv, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, ← HomologicalComplex.comp_f, u_π,
    HomologicalComplex.id_f, tensorHom_id]
  rfl

/-- The surviving summand of the right counit: unit in degree `0`. -/
theorem term0_right (n q : ℕ) (hq : q = 0) :
    T X (𝟙_ (SimplicialObject A)) n (𝟙 _ ≫ X.map (front n n).op)
        (𝟙 _ ≫ (𝟙_ (SimplicialObject A)).map (back q n).op) ≫
        (mapBifunctorMap (πN X) (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη)
          (curriedTensor A) (ComplexShape.down ℕ)).f n =
      ((πN X).f n ⊗ₘ S0.inv) ≫ ιZ (NA.obj X) (𝟙_ (ChainComplex A ℕ)) n 0 n := by
  subst hq
  refine (T_mapBifunctorMap _ _ n _ _).trans ?_
  have h1 : (𝟙 _ ≫ X.map (front n n).op) ≫ (πN X).f n = (πN X).f n := by
    rw [front_self]
    erw [op_id, X.map_id, Category.id_comp]
  have h2 : (𝟙 _ ≫ (𝟙_ (SimplicialObject A)).map (back 0 n).op) ≫
      (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη).f 0 = S0.inv := by
    erw [unit_map, Category.id_comp]
    exact πη_f0 hη
  exact congrArg (· ≫ ιZ (NA.obj X) (𝟙_ (ChainComplex A ℕ)) n 0 n) (congrArg₂ (· ⊗ₘ ·) h1 h2)

/-- The other summands of the right counit vanish under `ηN`. -/
theorem termS_right (n p q : ℕ) {W U : A} (a : W ⟶ X _⦋p⦌)
    (c : U ⟶ (𝟙_ (SimplicialObject A)) _⦋q⦌) (hq : q ≠ 0) :
    T X (𝟙_ (SimplicialObject A)) n a c ≫
        (mapBifunctorMap (πN X) (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη)
          (curriedTensor A) (ComplexShape.down ℕ)).f n = 0 := by
  rw [T_mapBifunctorMap, πη_f_zero hη q hq, Limits.comp_zero, tensor_zero, zero_comp]

/-- The right counit map `C_*(X ⊗ 1) → N X ⊗ 1` in degree `n`. -/
theorem awM_right (n : ℕ) :
    (awN X (𝟙_ _)).f n ≫ (mapBifunctorMap (πN X) (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη)
        (curriedTensor A) (ComplexShape.down ℕ)).f n =
      ((πN X).f n ⊗ₘ S0.inv) ≫ ιZ (NA.obj X) (𝟙_ (ChainComplex A ℕ)) n 0 n := by
  rw [awN, awD_f, awApp_eq, awG]
  erw [Preadditive.sum_comp]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · exact term0_right hη X n (n - n) (Nat.sub_self n)
  · intro p hp
    exact termS_right hη X n p (n - p) _ _ (by have := Finset.mem_range.1 hp; omega)

/-- H2e: the right counit law of the normalized Alexander–Whitney maps against the
built `ηN`, for any `hAW`. -/
theorem awCounitR : AWCounitR hAW hη := by
  intro X
  rw [δN_eq X _ hAW]
  simp only [Category.assoc]
  rw [← Category.assoc (NA.map _), incl_map]
  simp only [Category.assoc]
  rw [← id_tensorHom (NA.obj X) (ηN hη), tensorHom_comp_tensorHom, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  change _ = (inclusionOfMooreComplexMap X).f n ≫ (ρ_ ((CC X).X n)).inv ≫
    (awN X (𝟙_ _)).f n ≫ (mapBifunctorMap (πN X) (πN (𝟙_ (SimplicialObject A)) ≫ ηN hη)
      (curriedTensor A) (ComplexShape.down ℕ)).f n
  refine Eq.trans ?_ (congrArg (fun t : (CC X).X n ⊗ 𝟙_ A ⟶
    (NA.obj X ⊗ (𝟙_ (ChainComplex A ℕ))).X n =>
      (inclusionOfMooreComplexMap X).f n ≫ (ρ_ ((CC X).X n)).inv ≫ t) (awM_right hη X n)).symm
  rw [ιMapBifunctorOrZero_eq _ _ _ _ n 0 n (add_zero n)]
  change (rightUnitor' (NA.obj X)).inv n = _
  rw [rightUnitor'_inv, rightUnitor_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, ← HomologicalComplex.comp_f, u_π,
    HomologicalComplex.id_f, id_tensorHom]
  rfl

end DGNerve.AWAssoc

end
