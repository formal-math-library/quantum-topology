import Canon.AlgebraicTopology.DoldKan.GammaLax.AWComm

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  MonoidalPreadditive Opposite

noncomputable section

namespace DGNerve.AWBasic

open DGNerve.AW

/-- `EtaCycle`: `d : N_1(𝟙) → N_0(𝟙)` followed by the inclusion is `0`, since the two faces of the
constant simplicial object `𝟙` are both the identity. -/
theorem etaCycle : EtaCycle := by
  change (NA.obj (𝟙_ (SimplicialObject A))).d 1 0 ≫
    (inclusionOfMooreComplexMap (𝟙_ (SimplicialObject A))).f 0 = 0
  rw [← (inclusionOfMooreComplexMap _).comm 1 0, d10]
  change _ ≫ (𝟙 (𝟙_ A) - 𝟙 (𝟙_ A)) = 0
  rw [sub_self, comp_zero]

/-- The summand inclusions of a tensor of complexes commute with `mapBifunctorMap`. -/
theorem ιOrZero_map {K L K' L' : ChainComplex A ℕ} (φ : K ⟶ K') (ψ : L ⟶ L') (p q n : ℕ) :
    ιMapBifunctorOrZero K L (curriedTensor A) (ComplexShape.down ℕ) p q n ≫
        (mapBifunctorMap φ ψ (curriedTensor A) (ComplexShape.down ℕ)).f n =
      (φ.f p ⊗ₘ ψ.f q) ≫
        ιMapBifunctorOrZero K' L' (curriedTensor A) (ComplexShape.down ℕ) p q n := by
  by_cases h : p + q = n
  · rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h,
      ι_mapBifunctorMap, ← Category.assoc, F_tensor]
  · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h,
      ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, zero_comp, comp_zero]

section T

variable (X Y : SimplicialObject A)

/-- `T` followed by `mapBifunctorMap` of two chain maps out of `C_*(X)`, `C_*(Y)`. -/
theorem T_map (n : ℕ) {K L : ChainComplex A ℕ} (φ : (alternatingFaceMapComplex A).obj X ⟶ K)
    (ψ : (alternatingFaceMapComplex A).obj Y ⟶ L) {W V : A} {p q : ℕ} (a : W ⟶ X _⦋p⦌)
    (b : V ⟶ Y _⦋q⦌) :
    T X Y n a b ≫ (mapBifunctorMap φ ψ (curriedTensor A) (ComplexShape.down ℕ)).f n =
      ((a ≫ φ.f p) ⊗ₘ (b ≫ ψ.f q)) ≫
        ιMapBifunctorOrZero K L (curriedTensor A) (ComplexShape.down ℕ) p q n := by
  rw [T, Category.assoc, ιOrZero_map, tensorHom_comp_tensorHom_assoc]

end T

section Nat

variable {X X' Y Y' : SimplicialObject A}

/-- The map of diagonals `diag X Y ⟶ diag X' Y'` of `f ⊗ g` (through `diagIso`). -/
def diagMap (f : X ⟶ X') (g : Y ⟶ Y') : diag X Y ⟶ diag X' Y' :=
  (diagIso X Y).inv ≫ (f ⊗ₘ g) ≫ (diagIso X' Y').hom

/-- The components of `diagMap`. -/
theorem diagMap_app (f : X ⟶ X') (g : Y ⟶ Y') (n : SimplexCategoryᵒᵖ) :
    (diagMap f g).app n = f.app n ⊗ₘ g.app n := by
  change 𝟙 _ ≫ (f ⊗ₘ g).app n ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- The Alexander–Whitney chain map is natural in both variables. -/
theorem aw_natural (h : AWComm X Y) (h' : AWComm X' Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    (alternatingFaceMapComplex A).map (diagMap f g) ≫ alexanderWhitney X' Y' h' =
      alexanderWhitney X Y h ≫ mapBifunctorMap ((alternatingFaceMapComplex A).map f)
        ((alternatingFaceMapComplex A).map g) (curriedTensor A) (ComplexShape.down ℕ) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [comp_f, comp_f]
  change (diagMap f g).app (op ⦋n⦌) ≫
      SimplicialObject.alexanderWhitneyApp (curriedTensor A) X' Y' n =
    SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y n ≫ _
  rw [diagMap_app, awApp_eq, awApp_eq, tensor_awG, awG, awG, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [T_map, T, Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp,
    ← NatTrans.naturality, ← NatTrans.naturality]
  rfl

/-- The projections `π` onto the normalized complexes are natural, inside the tensor. -/
theorem mπ_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    mapBifunctorMap ((alternatingFaceMapComplex A).map f) ((alternatingFaceMapComplex A).map g)
        (curriedTensor A) (ComplexShape.down ℕ) ≫
      mapBifunctorMap (πN X') (πN Y') (curriedTensor A) (ComplexShape.down ℕ) =
    mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ) ≫
      mapBifunctorMap (NA.map f) (NA.map g) (curriedTensor A) (ComplexShape.down ℕ) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [comp_f, comp_f]
  refine mapBifunctor.hom_ext fun p q hpq ↦ ?_
  rw [ι_mapBifunctorMap_assoc, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap, ι_mapBifunctorMap]
  simp only [F_left, F_right, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id]
  rw [← comp_f, ← comp_f, ← comp_f, ← comp_f]
  change ((AlternatingFaceMapComplex.map f ≫ DoldKan.PInftyToNormalizedMooreComplex X').f p ⊗ₘ
      (AlternatingFaceMapComplex.map g ≫ DoldKan.PInftyToNormalizedMooreComplex Y').f q) ≫ _ =
    ((DoldKan.PInftyToNormalizedMooreComplex X ≫ NormalizedMooreComplex.map f).f p ⊗ₘ
      (DoldKan.PInftyToNormalizedMooreComplex Y ≫ NormalizedMooreComplex.map g).f q) ≫ _
  rw [DoldKan.PInftyToNormalizedMooreComplex_naturality,
    DoldKan.PInftyToNormalizedMooreComplex_naturality]

variable (hAW : ∀ X Y : SimplicialObject A, AWComm X Y)

/-- `δN` is natural in both variables: `N(f ⊗ g) ≫ δ = δ ≫ (N f ⊗ N g)`. -/
theorem δN_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    NA.map (f ⊗ₘ g) ≫ δN hAW X' Y' = δN hAW X Y ≫ (NA.map f ⊗ₘ NA.map g) := by
  have e : NA.map (f ⊗ₘ g) ≫ NA.map (diagIso X' Y').hom =
      NA.map (diagIso X Y).hom ≫ NA.map (diagMap f g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, diagMap, Iso.hom_inv_id_assoc]
  have e2 : NA.map (diagMap f g) ≫ inclusionOfMooreComplexMap (diag X' Y') =
      inclusionOfMooreComplexMap (diag X Y) ≫ (alternatingFaceMapComplex A).map (diagMap f g) :=
    (inclusionOfMooreComplex A).naturality (diagMap f g)
  rw [δN, δN, normalizedAW, normalizedAW, ← Category.assoc, e, Category.assoc,
    ← Category.assoc (NA.map (diagMap f g)), e2, Category.assoc, ← Category.assoc
      ((alternatingFaceMapComplex A).map (diagMap f g)), aw_natural (hAW X Y), Category.assoc,
    mπ_natural]
  rfl

/-- H2a, `AWNatL`: naturality of AW in the left variable (Remark 1.2.3.24), for every `hAW`. -/
theorem awNatL : AWNatL hAW := by
  intro X X' f Y
  rw [← tensorHom_id, δN_natural, ← tensorHom_id, CategoryTheory.Functor.map_id]

/-- H2b, `AWNatR`: naturality of AW in the right variable (Remark 1.2.3.24), for every `hAW`. -/
theorem awNatR : AWNatR hAW := by
  intro X Y Y' g
  rw [← id_tensorHom, δN_natural, ← id_tensorHom, CategoryTheory.Functor.map_id]

end Nat

/-- The clamped degeneracy `x ↦ x` up to `i`, `x ↦ x - 1` after, is monotone. -/
theorem collapse_mono (i : ℕ) : Monotone fun x : ℕ ↦ if x ≤ i then x else x - 1 := by
  intro a b h
  dsimp only
  split_ifs <;> omega

/-- The degeneracy `σ i` as a `gop`. -/
theorem σ_eq_gop {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.σ i = gop (n + 1) n _ (collapse_mono i) := by
  ext j
  rw [gop_apply]
  have hj : (j : ℕ) < n + 2 := j.isLt
  have hi := i.isLt
  change ((Fin.predAbove i j : Fin (n + 1)) : ℕ) = _
  rcases lt_or_ge i.castSucc j with h | h
  · rw [Fin.predAbove_of_castSucc_lt _ _ h]
    change (j : ℕ) - 1 = _
    have h' : (i : ℕ) < j := h
    split_ifs <;> omega
  · rw [Fin.predAbove_of_le_castSucc _ _ h, Fin.coe_castPred]
    have h' : (j : ℕ) ≤ i := h
    split_ifs <;> omega

/-- A degeneracy followed by `π` is `0`: `π` factors through `P_∞`, which kills `σ`. -/
theorem σ_π (Z : SimplicialObject A) (m : ℕ) (j : Fin (m + 1)) :
    Z.map (SimplexCategory.σ j).op ≫ (πN Z).f (m + 1) = 0 := by
  have e := HomologicalComplex.congr_hom
    (DoldKan.PInfty_comp_PInftyToNormalizedMooreComplex Z) (m + 1)
  rw [comp_f] at e
  change Z.map (SimplexCategory.σ j).op ≫ (DoldKan.PInftyToNormalizedMooreComplex Z).f (m + 1) = 0
  rw [← e, ← Category.assoc,
    show Z.map (SimplexCategory.σ j).op ≫ DoldKan.PInfty.f (m + 1) = 0 from
      DoldKan.σ_comp_PInfty Z j, zero_comp]

/-- The front face `⦋0..p⦌` of a degenerate simplex `σ_i x` with `i < p` is degenerate. -/
theorem front_σ_π (Z : SimplicialObject A) (n : ℕ) (i : Fin (n + 1)) (p : ℕ)
    (hip : (i : ℕ) < p) (hp : p ≤ n + 1) :
    Z.map (SimplexCategory.σ i).op ≫ Z.map (front p (n + 1)).op ≫ (πN Z).f p = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have e : front (p + 1) (n + 1) ≫ SimplexCategory.σ i =
      SimplexCategory.σ (⟨i, by omega⟩ : Fin (p + 1)) ≫ front p n := by
    rw [σ_eq_gop, σ_eq_gop, front, front, gop_comp, gop_comp]
    refine gop_ext _ _ fun x hx ↦ ?_
    dsimp only
    split_ifs <;> omega
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, e, op_comp, Functor.map_comp,
    Category.assoc, σ_π, comp_zero]

/-- The back face `⦋p..n+1⦌` of a degenerate simplex `σ_i x` with `p ≤ i` is degenerate. -/
theorem back_σ_π (Z : SimplicialObject A) (n : ℕ) (i : Fin (n + 1)) (q : ℕ)
    (hq : n + 1 - q ≤ i) (hq0 : 0 < q) (hqn : q ≤ n + 1) :
    Z.map (SimplexCategory.σ i).op ≫ Z.map (back q (n + 1)).op ≫ (πN Z).f q = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hi := i.isLt
  have e : back (q + 1) (n + 1) ≫ SimplexCategory.σ i =
      SimplexCategory.σ (⟨i - (n - q), by omega⟩ : Fin (q + 1)) ≫ back q n := by
    rw [σ_eq_gop, σ_eq_gop, back, back, gop_comp, gop_comp]
    refine gop_ext _ _ fun x hx ↦ ?_
    dsimp only
    split_ifs <;> omega
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, e, op_comp, Functor.map_comp,
    Category.assoc, σ_π, comp_zero]

section PInfty

variable (X Y : SimplicialObject A)

/-- `AW ≫ (π ⊗ π)` kills every degeneracy `σ_i` of `X ⊗ Y`. -/
theorem σ_aw_π (h : AWComm X Y) (n : ℕ) (i : Fin (n + 1)) :
    (diag X Y).σ i ≫ (alexanderWhitney X Y h ≫
      mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ)).f (n + 1) = 0 := by
  rw [comp_f]
  change (diag X Y).map (SimplexCategory.σ i).op ≫
      SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y (n + 1) ≫ _ = 0
  rw [diag_map, awApp_eq, ← Category.assoc, tensor_awG, awG, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  rw [T_map, Category.comp_id, Category.comp_id, Category.assoc, Category.assoc]
  by_cases hip : (i : ℕ) < p
  · rw [front_σ_π X n i p hip (by omega), zero_tensor, zero_comp]
  · rw [back_σ_π Y n i (n + 1 - p) (by omega) (by omega) (by omega), tensor_zero, zero_comp]

/-- H2f, `AWPInfty`: `P_∞ ≫ AW ≫ (π ⊗ π) = AW ≫ (π ⊗ π)`, for every `h : AWComm X Y`. -/
theorem awPInfty (h : AWComm X Y) : AWPInfty X Y h := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [comp_f]
  have hq : DoldKan.QInfty.f n ≫ (alexanderWhitney X Y h ≫
      mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ)).f n = 0 := by
    refine (DoldKan.degeneraciesVanish_iff_QInfty_f_comp _).1 ?_
    rcases n with _ | n
    · trivial
    · exact (DoldKan.degeneraciesVanish_succ_iff _).2 fun i ↦ σ_aw_π X Y h n i
  have e := DoldKan.PInfty_f_add_QInfty_f (X := diag X Y) n =≫ (alexanderWhitney X Y h ≫
      mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ)).f n
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at e
  exact e

end PInfty

end DGNerve.AWBasic

end
