/-
The value of the loop of an arc ball.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BallLoop.Drawing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Sections
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Words
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The value of the loop of an arc ball

The drawing whose turn is straight outside an interval is cut into the band of the bottom coupon,
the band of the coupon on the left ribbon
and the band of the turn.

## Main results

* `DefectTQFT.FRS.planarValue_ballLoopDrawing`: the composite of the three bands.
* `DefectTQFT.FRS.presentedVal_ballLoopDrawing`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
  Autonomous.WordCat
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue)
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C}
  (a : 𝟙_ C ⟶ X ⊗ Y) (e : X ⟶ (Yᘁ : C))

/-- The section between the two coupons. -/
theorem exists_ballLoopSection_mid :
    (ballLoopDrawing ballLoopTurn_isLoopTurn a e).toSurface.IsCut ((981 / 100) / 40) ∧
      ∃ Z, (ballLoopDrawing ballLoopTurn_isLoopTurn a e).IsLevelSection ((981 / 100) / 40) Z
        [(0 : Fin 2), (1 : Fin 2)]
        [(X, true), (Y, true)] := by
  refine (ballLoopDrawing_isGridDrawing ballLoopTurn_isLoopTurn a e).exists_section
    ⟨by norm_num, by norm_num⟩ ?_
    [((0 : Fin 2), 481 / 900, 14, true), ((1 : Fin 2), 1 / 10, 22, true)] ?_ ?_ ?_
  · show ∀ c : Fin 2, _
    intro c
    fin_cases c <;> norm_num [ballLoopBox]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [ballLoopHeight, quadHeight],
        by norm_num [ballLoopHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [ballLoopHeight, quadHeight],
        by norm_num [ballLoopHeight, deriv_quadHeight],
        (eventually_lt_nhds (show (1 / 10 : ℝ) < 1 / 2 by norm_num)).mono fun s hs => ?_⟩
      simp only [ballLoopAcross, ballLoopTurn]
      rw [smoothStep_of_le (by norm_num) hs.le]
      norm_num
  · norm_num
  · show ∀ r : Fin 2, _
    intro r s hs hw
    fin_cases r <;> simp only [ballLoopHeight, quadHeight, Fin.zero_eta, Fin.mk_one] at hw ⊢
    · obtain rfl : s = 481 / 900 := by linarith
      simp
    · have h : (s - 1 / 10) * (39 * s - 481 / 10) = 0 := by linarith
      obtain rfl : s = 1 / 10 :=
        sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by linarith [hs.2]))
      simp

/-- The section above the coupons. -/
theorem exists_ballLoopSection_top :
    (ballLoopDrawing ballLoopTurn_isLoopTurn a e).toSurface.IsCut ((2021 / 100) / 40) ∧
      ∃ Z, (ballLoopDrawing ballLoopTurn_isLoopTurn a e).IsLevelSection ((2021 / 100) / 40) Z
        [(1 : Fin 2), (1 : Fin 2)]
        [(Y, false), (Y, true)] := by
  refine (ballLoopDrawing_isGridDrawing ballLoopTurn_isLoopTurn a e).exists_section
    ⟨by norm_num, by norm_num⟩ ?_
    [((1 : Fin 2), 9 / 10, 14, false), ((1 : Fin 2), 13 / 30, 22, true)] ?_ ?_ ?_
  · show ∀ c : Fin 2, _
    intro c
    fin_cases c <;> norm_num [ballLoopBox]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [ballLoopHeight, quadHeight],
        by norm_num [ballLoopHeight, deriv_quadHeight],
        (eventually_gt_nhds (show (5 / 6 : ℝ) < 9 / 10 by norm_num)).mono fun s hs => ?_⟩
      simp only [ballLoopAcross, ballLoopTurn]
      rw [smoothStep_of_ge (by norm_num) hs.le]
      norm_num
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [ballLoopHeight, quadHeight],
        by norm_num [ballLoopHeight, deriv_quadHeight],
        (eventually_lt_nhds (show (13 / 30 : ℝ) < 1 / 2 by norm_num)).mono fun s hs => ?_⟩
      simp only [ballLoopAcross, ballLoopTurn]
      rw [smoothStep_of_le (by norm_num) hs.le]
      norm_num
  · norm_num
  · show ∀ r : Fin 2, _
    intro r s hs hw
    fin_cases r <;> simp only [ballLoopHeight, quadHeight, Fin.zero_eta, Fin.mk_one] at hw ⊢
    · exfalso
      linarith [hs.2]
    · have h : (s - 9 / 10) * (39 * s - 169 / 10) = 0 := by linarith
      rcases mul_eq_zero.1 h with h | h
      · obtain rfl : s = 9 / 10 := by linarith
        simp
      · obtain rfl : s = 13 / 30 := by linarith
        simp

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The composite of the bands. -/
theorem ballLoop_bands :
    ((appIso signedObj [] []).hom ≫
      ((tensorListIso signedObj []).inv ≫ a ≫
        (tensorListIso signedObj [(X, true), (Y, true)]).hom) ▷ listObj signedObj [] ≫
        (appIso signedObj [(X, true), (Y, true)] []).inv) ≫
    ((appIso signedObj [(X, true)] [(Y, true)]).hom ≫
      ((tensorListIso signedObj [(X, true)]).inv ≫ e ≫
        (tensorListIso signedObj [(Y, false)]).hom) ▷ listObj signedObj [(Y, true)] ≫
        (appIso signedObj [(Y, false)] [(Y, true)]).inv) ≫
    ((appIso signedObj [(Y, false), (Y, true)] []).hom ≫
      (valuation θ Y).gen (.cap true) ▷ listObj signedObj [] ≫
        (appIso signedObj [] []).inv) =
      (a ≫ e ▷ Y ≫ ε_ Y (Yᘁ : C) : 𝟙_ C ⟶ 𝟙_ C) := by
  have hε : (valuation θ Y).gen (.cap true) = (Yᘁ : C) ◁ (ρ_ _).hom ≫ ε_ Y (Yᘁ : C) := rfl
  have e0 : (tensorListIso signedObj ([] : List (C × Bool))).inv = 𝟙 (𝟙_ C) := rfl
  have e1 : (tensorListIso signedObj [(X, true)]).inv = (ρ_ X).hom := by
    refine Iso.inv_ext ?_
    rw [tensorListIso_singleton_hom]
    exact Iso.inv_hom_id _
  have e2 : (tensorListIso signedObj [(X, true), (Y, true)]).hom =
      (X ◁ (ρ_ Y).inv : X ⊗ Y ⟶ X ⊗ (Y ⊗ 𝟙_ C)) := by
    show 𝟙 _ ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ 𝟙 (𝟙_ C)) = _
    simp
  rw [hε, e0, e1, e2, tensorListIso_singleton_hom]
  simp only [appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append]
  monoidal

variable (hθ : TensorCat.IsRibbon θ)

/-- **The value of the loop between the empty words.** -/
theorem planarValue_ballLoopDrawing :
    ∃ w : (ballLoopRow (C := C)).colWord = [],
      planarValue hθ (ballLoopDrawing ballLoopTurn_isLoopTurn a e)
          (RibbonDiagramB.isCentred_boundary _)
          (RibbonDiagramB.isCentred_boundary _) =
        (castIso signedObj w).hom ≫ (a ≫ e ▷ Y ≫ ε_ Y (Yᘁ : C) : 𝟙_ C ⟶ 𝟙_ C) ≫
          (castIso signedObj w).inv := by
  set D := ballLoopDrawing ballLoopTurn_isLoopTurn a e
  have G := ballLoopDrawing_isGridDrawing ballLoopTurn_isLoopTurn a e
  have hA : (ballLoopRow (C := C)).IsCentred := RibbonDiagramB.isCentred_boundary _
  have wA : (ballLoopRow (C := C)).colWord = [] := Boundary.colWord_empty
  obtain ⟨cut1, Z1, hZ1⟩ := exists_ballLoopSection_mid a e
  obtain ⟨cut2, Z2, hZ2⟩ := exists_ballLoopSection_top a e
  have cutA : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cutB : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have secA : (ballLoopRow (C := C)).toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have secB : (ballLoopRow (C := C)).toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T1, hT1⟩ := D.exists_piece cutA cut1 le_rfl (by norm_num) (by norm_num) secA hZ1.2.1
  obtain ⟨T2, hT2⟩ := D.exists_piece cut1 cut2 (by norm_num) (by norm_num) (by norm_num)
    hZ1.2.1 hZ2.2.1
  obtain ⟨T3, hT3⟩ := D.exists_piece cut2 cutB (by norm_num) (by norm_num) le_rfl hZ2.2.1 secB
  obtain ⟨S2, hS2⟩ := D.exists_piece cutA cut2 le_rfl (by norm_num) (by norm_num) secA hZ2.2.1
  have w1 := hZ1.2.2.choose_spec.2.2.2
  have w2 := hZ2.2.2.choose_spec.2.2.2
  have hmono : ∀ lo hi : ℝ, hi < 67 / 3 → ∀ r : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1,
      ballLoopHeight r s ∈ Icc lo hi → deriv (ballLoopHeight r) s ≠ 0 := fun lo hi h r s _ hab hd =>
    by linarith [(ballLoop_critical hd).2.2, hab.2]
  have v1 := G.value_coupon hθ (T := T1) (a := 0) (b := 981 / 100) (by simpa using hT1)
    (hmono _ _ (by norm_num)) (0 : Fin 2) (by norm_num [ballLoopBox])
    (by
      show ∀ c : Fin 2, _
      intro c
      fin_cases c <;> first | exact Or.inl rfl | norm_num [ballLoopBox])
    hA hZ1.1 true hZ1.2.2.choose_spec.1 hZ1.2.2.choose_spec.2.1 hZ1.2.2.choose_spec.2.2.1
    (p₀ := ((0 : Fin 2), false)) (ps := [((1 : Fin 2), false)]) rfl
    [] [] [(X, true), (Y, true)] []
    (Diagram.index_of_label (l := [(0 : Fin 2), 1]) (x := 0) (n := 0) (by decide))
    rfl rfl wA w1 a rfl
  have v2 := G.value_coupon hθ (T := T2) hT2 (hmono _ _ (by norm_num)) (1 : Fin 2)
    (by norm_num [ballLoopBox])
    (by
      show ∀ c : Fin 2, _
      intro c
      fin_cases c <;> first | exact Or.inl rfl | norm_num [ballLoopBox])
    hZ1.1 hZ2.1 false hZ1.2.2.choose_spec.1 hZ1.2.2.choose_spec.2.1 hZ1.2.2.choose_spec.2.2.1
    (p₀ := ((0 : Fin 2), true)) (ps := []) rfl
    [] [(X, true)] [(Y, false)] [(Y, true)]
    (Diagram.index_of_label (l := [(0 : Fin 2), 1]) (x := 0) (n := 0) (by decide))
    rfl rfl w1 w2 e rfl
  have v3 := G.value_cap hθ (T := T3) (a := 2021 / 100) (b := 40) (by simpa using hT3)
    (by norm_num) (by show ∀ c : Fin 2, _; intro c; fin_cases c <;> norm_num [ballLoopBox])
    (G.hasOneHorizontal (r₀ := (1 : Fin 2)) (s₀ := 2 / 3) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 2, _
        intro r s _ _ hd
        exact ⟨(ballLoop_critical hd).1, (ballLoop_critical hd).2.1⟩))
    hZ2 hA [] [] Y true w2 wA
    (Diagram.index_of_pair (l := [(1 : Fin 2), 1]) (n := 0) (by decide))
  refine ⟨wA, ?_⟩
  rw [planarValue_glue hθ (b := 2021 / 100 / 40) (by norm_num) (by norm_num) hS2 hT3 hD hA hZ2.1
      hA,
    planarValue_glue hθ (b := 981 / 100 / 40) (by norm_num) (by norm_num) hT1 hT2 hS2 hA hZ1.1
      hZ2.1, v1, v2, v3]
  have key : ∀ {a a₁ a₂ b b₁ b₂ : C} (i : a ≅ b) (i₁ : a₁ ≅ b₁) (i₂ : a₂ ≅ b₂)
      (x₁ : b ⟶ b₁) (x₂ : b₁ ⟶ b₂) (x₃ : b₂ ⟶ b),
      ((i.hom ≫ x₁ ≫ i₁.inv) ≫ i₁.hom ≫ x₂ ≫ i₂.inv) ≫ i₂.hom ≫ x₃ ≫ i.inv =
      i.hom ≫ (x₁ ≫ x₂ ≫ x₃) ≫ i.inv := by
    intros
    simp
  exact (key _ _ _ _ _ _).trans
    (congrArg (fun x => (castIso signedObj wA).hom ≫ x ≫ (castIso signedObj wA).inv)
      (ballLoop_bands a e))

variable (k : Type w) [Field k] [Linear k C]

/-- **The value of the loop**: the number of `a ≫ e ▷ Y ≫ ε`. -/
theorem presentedVal_ballLoopDrawing (hC : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (ballLoopDrawing ballLoopTurn_isLoopTurn a e).presentedVal hθ
        (RibbonDiagramB.isCentred_boundary _)
        (RibbonDiagramB.isCentred_boundary _) =
      TensorCat.endScalar k (a ≫ e ▷ Y ≫ ε_ Y (Yᘁ : C)) • 𝟙 (ballLoopRow (C := C)).evalObj := by
  obtain ⟨w, h⟩ := planarValue_ballLoopDrawing a e hθ
  rw [← TensorCat.endScalar_smul_id_eq hC (a ≫ e ▷ Y ≫ ε_ Y (Yᘁ : C))] at h
  simp only [planarValue, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h
  erw [Iso.hom_inv_id, Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  rw [h]
  simp

end DefectTQFT.FRS

end
