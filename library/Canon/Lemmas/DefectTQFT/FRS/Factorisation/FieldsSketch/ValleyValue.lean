/-
The value of the valley below two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.Valley

/-!
# The value of the valley

The valley is a cup of `U'` turning to the left with the coupon of the handle on its left leg, so
where the coupon closes the cup to a multiple of a coevaluation, so is its value.

## Main results

* `DefectTQFT.FRS.planarValue_valleyDrawing`: the value of the valley.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue)
open scoped Topology

universe w v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U V U' V' : C} (F : Feet) (h : (U'ᘁ : C) ⟶ U)

/-- The section above the turn of the valley. -/
theorem exists_valley_section :
    (valleyDrawing V V' F h).toSurface.IsCut (18 / 40) ∧
      ∃ Z, (valleyDrawing V V' F h).IsLevelSection (18 / 40) Z
        [(0 : Fin 4), (2 : Fin 4), (2 : Fin 4), (3 : Fin 4)]
        [(V, true), (U', false), (U', true), (V', true)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 20) (b := -60) (c := 80) (v := 18)
    (l := 3 / 100) (r := 1 / 25) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨b, hb, eb⟩ := exists_quadHeight_eq (a := 20) (b := -60) (c := 80) (v := 18)
    (l := 71 / 100) (r := 18 / 25) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha hb
  refine (valleyDrawing_isGridDrawing F h).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((0 : Fin 4), 9 / 20, 40 * F.v, true), ((2 : Fin 4), a, 40 * F.u, false),
      ((2 : Fin 4), b, 40 * F.u', true), ((3 : Fin 4), 9 / 20, 40 * F.v', true)] ?_ ?_ ?_
  · show ∀ c : Fin 1, _
    intro c
    exact Or.inl (by norm_num [valleyBox])
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [valleyHeight, quadHeight],
        by norm_num [valleyHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
    · refine ⟨⟨by linarith, by linarith⟩, ea, by
        simp [valleyHeight, deriv_quadHeight]; linarith, ?_⟩
      filter_upwards [eventually_le_nhds (show a < 1 / 12 by linarith)] with s hs
      simp only [valleyAcross, smoothStep_of_le (show (1 / 12 : ℝ) < 7 / 12 by norm_num) hs,
        mul_zero, add_zero]
    · refine ⟨⟨by linarith, by linarith⟩, eb, by
        simp [valleyHeight, deriv_quadHeight]; linarith, ?_⟩
      filter_upwards [eventually_ge_nhds (show 7 / 12 < b by linarith)] with s hs
      simp only [valleyAcross, smoothStep_of_ge (show (1 / 12 : ℝ) < 7 / 12 by norm_num) hs]
      ring
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [valleyHeight, quadHeight],
        by norm_num [valleyHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
  · have := F.lt_u
    have := F.lt_u'
    have := F.lt_v'
    simp
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · show ∀ r : Fin 4, _
    intro r s hs e
    obtain ⟨o1, o2, o3⟩ := valley_straight s
    rcases valleyFin_cases r with rfl | rfl | rfl | rfl
    · obtain rfl : s = 9 / 20 := by linarith
      simp
    · exfalso
      linarith [hs.1]
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ b by linarith) ea eb e with rfl | rfl
        <;>
        simp
    · obtain rfl : s = 9 / 20 := by linarith
      simp

/-- The four crossings of the top of the valley. -/
theorem isCrossingList_valleyTop :
    (valleyDrawing V V' F h).IsCrossingList 1
        [((0 : Fin 4), 1), ((1 : Fin 4), 1), ((2 : Fin 4), 1), ((3 : Fin 4), 1)] ∧
      (valleyTop F U V U' V').pointList =
        [((0 : Fin 4), (1 : ℝ)), ((1 : Fin 4), 1), ((2 : Fin 4), 1), ((3 : Fin 4), 1)].map fun p =>
        (((1 / 2 : ℝ), ((valleyDrawing V V' F h).strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)),
          (valleyDrawing V V' F h).crossEnd p) := by
  have hd : ∀ (r : Fin 4) s,
      (deriv ((valleyDrawing V V' F h).strand r) s).2.2 = deriv (valleyHeight r) s / 40 :=
    (valleyDrawing_isGridDrawing F h).deriv_height
  have hpos : ∀ r : Fin 4, 0 < deriv (valleyHeight r) 1 := fun r => by
    fin_cases r <;> norm_num [valleyHeight, deriv_quadHeight]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have key : ∀ r : Fin 4, (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        ((valleyDrawing V V' F h).strand r 1).2.2 = 1 ∧
        (deriv ((valleyDrawing V V' F h).strand r) 1).2.2 ≠ 0 ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), ((valleyDrawing V V' F h).strand r s).2.1 =
          ((valleyDrawing V V' F h).strand r 1).2.1 := fun r => by
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_, ?_, mem_nhdsWithin_of_mem_nhds
        ((valleyAcross_end F r).2.mono fun s hs => ?_)⟩
      · show valleyHeight r 1 / 40 = 1
        fin_cases r <;> norm_num [valleyHeight, quadHeight]
      · rw [hd]
        exact (div_pos (hpos r) (by norm_num)).ne'
      · show valleyAcross F r s / 40 = valleyAcross F r 1 / 40
        rw [hs, (valleyAcross_end F r).1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> exact key _
  · show ∀ r : Fin 4, _
    intro r s hs e
    change valleyHeight r s / 40 = 1 at e
    obtain ⟨o1, o2, o3⟩ := valley_straight s
    obtain ⟨-, -, -, a6⟩ := valley_turn_bounds F hs
    obtain rfl : s = 1 := by
      rcases valleyFin_cases r with rfl | rfl | rfl | rfl
      iterate 2 linarith
      · exact a6 (by linarith)
      · linarith
    rcases valleyFin_cases r with rfl | rfl | rfl | rfl <;> simp
  · have key : ∀ r r' : Fin 4, F.all r < F.all r' →
        ((valleyDrawing V V' F h).strand r 1).2.1 <
          ((valleyDrawing V V' F h).strand r' 1).2.1 := fun r r' hlt => by
      show valleyAcross F r 1 / 40 < valleyAcross F r' 1 / 40
      rw [(valleyAcross_end F r).1, (valleyAcross_end F r').1]
      linarith
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact key _ _ (F.strictMono_all (by decide))
  · intro c q hq
    have := (valleyDrawing_isGridDrawing F h).avoid (a := 40)
      (show ∀ c : Fin 1, _ from fun c => Or.inr (by norm_num [valleyBox])) c q hq
    simpa using this
  · refine (pointList_placeBoundary F.strictMono_all.injective F.all_mem ![V, U, U', V']
      (fun _ => true) F.strictMono_all).trans ?_
    simp only [List.ofFn_succ, List.ofFn_zero]
    have e : ∀ r : Fin 4, ((valleyDrawing V V' F h).strand r 1).2.1 = F.all r ∧
        (valleyDrawing V V' F h).crossEnd (r, 1) = (![V, U, U', V'] r, true) := fun r => by
      refine ⟨?_, Prod.ext rfl (decide_eq_true ?_)⟩
      · show valleyAcross F r 1 / 40 = _
        rw [(valleyAcross_end F r).1]
        ring
      · rw [hd]
        exact div_pos (hpos r) (by norm_num)
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
      (congrArg₂ List.cons ?_ rfl)))
    exacts [Prod.ext (Prod.ext rfl (e 0).1.symm) (Prod.ext rfl (e 0).2.symm),
      Prod.ext (Prod.ext rfl (e 1).1.symm) (Prod.ext rfl (e 1).2.symm),
      Prod.ext (Prod.ext rfl (e 2).1.symm) (Prod.ext rfl (e 2).2.symm),
      Prod.ext (Prod.ext rfl (e 3).1.symm) (Prod.ext rfl (e 3).2.symm)]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The two bands of the valley. -/
theorem valley_bands [ExactPairing U U'] {s : k}
    (hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U' = s • η_ U U') :
    listWhiskerLeft signedObj [(V, true)] ((appIso signedObj [] [(V', true)]).hom ≫
      (valuation θ U').gen (.cup false) ▷ listObj signedObj [(V', true)] ≫
        (appIso signedObj [(U', false), (U', true)] [(V', true)]).inv) ≫
    listWhiskerLeft signedObj [(V, true)]
      ((appIso signedObj [(U', false)] [(U', true), (V', true)]).hom ≫
        ((tensorListIso signedObj [(U', false)]).inv ≫ h ≫
          (tensorListIso signedObj [(U, true)]).hom) ▷ listObj signedObj [(U', true), (V', true)] ≫
          (appIso signedObj [(U, true)] [(U', true), (V', true)]).inv) =
      V ◁ ((λ_ (V' ⊗ 𝟙_ C)).inv ≫ (s • η_ U U') ▷ (V' ⊗ 𝟙_ C) ≫
        (α_ U U' (V' ⊗ 𝟙_ C)).hom) := by
  have hc : (valuation θ U').gen (.cup false) =
      (TensorCat.twistedPairing θ U').coevaluation' ≫ (U'ᘁ : C) ◁ (ρ_ _).inv := rfl
  rw [hc, ← hη, tensorListIso_singleton_hom]
  have e1 : ∀ p : C × Bool,
      (tensorListIso signedObj [p]).inv = (ρ_ (signedObj p)).hom := fun p => by
    have h1 : tensorListIso signedObj [p] = (ρ_ (signedObj p)).symm :=
      Iso.ext (tensorListIso_singleton_hom _ p)
    rw [h1]
    rfl
  rw [e1]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append]
  monoidal

variable (hθ : TensorCat.IsRibbon θ)

/-- **The value of the valley.** -/
theorem planarValue_valleyDrawing [ExactPairing U U'] {s : k}
    (hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U' = s • η_ U U') :
    planarValue hθ (valleyDrawing V V' F h) (isCentred_valleyBottom F V V')
        (isCentred_valleyTop F U V U' V') =
      (castIso signedObj (colWord_valleyBottom F V V')).hom ≫
        (V ◁ ((λ_ (V' ⊗ 𝟙_ C)).inv ≫ (s • η_ U U') ▷ (V' ⊗ 𝟙_ C) ≫
          (α_ U U' (V' ⊗ 𝟙_ C)).hom) :
            V ⊗ (V' ⊗ 𝟙_ C) ⟶ V ⊗ (U ⊗ (U' ⊗ (V' ⊗ 𝟙_ C)))) ≫
        (castIso signedObj (colWord_valleyTop F U V U' V')).inv := by
  set D := valleyDrawing V V' F h
  have G := valleyDrawing_isGridDrawing (V := V) (V' := V') F h
  have hA := isCentred_valleyBottom F V V'
  have hB := isCentred_valleyTop F U V U' V'
  obtain ⟨cut, Z, hZ⟩ := exists_valley_section (V := V) (V' := V') F h
  have cut0 : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec0 : (valleyBottom F V V').toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have sec1 : (valleyTop F U V U' V').toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T₀, hT₀⟩ := D.exists_piece cut0 cut le_rfl (by norm_num) (by norm_num) sec0 hZ.2.1
  obtain ⟨T₁, hT₁⟩ := D.exists_piece cut cut1 (by norm_num) (by norm_num) le_rfl hZ.2.1 sec1
  have w := hZ.2.2.choose_spec.2.2.2
  have v₀ := G.value_cup hθ (a := 0) (b := 18) (T := T₀) (by simpa using hT₀) (by norm_num)
    (show ∀ c : Fin 1, _ from fun c => Or.inl (by norm_num [valleyBox]))
    (G.hasOneHorizontal (r₀ := (2 : Fin 4)) (s₀ := 3 / 8) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 4, _
        intro r s _ _ hd
        exact ⟨(valley_critical hd).1, (valley_critical hd).2.1⟩))
    hA hZ [(V, true)] [(V', true)] U' false (colWord_valleyBottom F V V') w
    (Diagram.index_of_pair (l := [(0 : Fin 4), 2, 2, 3]) (n := 1) (by decide))
  obtain ⟨htop, hlist⟩ := isCrossingList_valleyTop (V := V) (V' := V') F h
  have v₁ := G.value_coupon hθ (T := T₁) (a := 18) (b := 40) (by simpa using hT₁)
    (by
      show ∀ r : Fin 4, _
      intro r s _ hab hd
      linarith [hab.1, (valley_critical hd).2.2])
    (0 : Fin 1) (by norm_num [valleyBox])
    (show ∀ c : Fin 1, _ from fun c => Or.inl (Subsingleton.elim (α := Fin 1) _ _))
    hZ.1 hB true (xs := [((0 : Fin 4), 1), ((1 : Fin 4), 1), ((2 : Fin 4), 1), ((3 : Fin 4), 1)])
    (by simpa using htop) hlist rfl
    (p₀ := ((1 : Fin 4), false)) (ps := []) rfl
    [(V, true)] [(U', false)] [(U, true)] [(U', true), (V', true)]
    (Diagram.index_of_label (l := [(0 : Fin 4), 1, 2, 3]) (x := 1) (n := 1) (by decide))
    rfl rfl w (colWord_valleyTop F U V U' V') h rfl
  rw [planarValue_glue hθ (b := 18 / 40) (by norm_num) (by norm_num) hT₀ hT₁ hD hA hZ.1 hB,
    v₀, v₁]
  have key : ∀ {a b c a' b' c' : C} (i : a ≅ a') (j : b ≅ b') (l : c ≅ c') (x : a' ⟶ b')
      (y : b' ⟶ c'), (i.hom ≫ x ≫ j.inv) ≫ j.hom ≫ y ≫ l.inv = i.hom ≫ (x ≫ y) ≫ l.inv := by
    intros
    simp
  exact (key _ _ _ _ _).trans (congrArg (fun x => (castIso signedObj _).hom ≫ x ≫
    (castIso signedObj _).inv) (valley_bands h hη))

end DefectTQFT.FRS

end
