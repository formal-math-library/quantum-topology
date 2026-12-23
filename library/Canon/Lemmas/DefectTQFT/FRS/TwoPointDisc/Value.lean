/-
The value of the two-point drawing in the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Composite
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Events

/-!
# The value of the two-point drawing

Cut between its five events, the straightened drawing is a cup of the loop on the left, the first
coupon, a cup of the upper leg on the right, the second coupon and a cap of the loop, so its value
is the loop through the two coupons.

## Main results

* `DefectTQFT.TwoPointDisc.presentedVal_discDiagram`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Autonomous Autonomous.WordCat TangleB.RibbonCat
open TangleB (FramedHom)
open DefectTQFT.FrobeniusNetwork DefectTQFT.FRS

noncomputable section

universe w v u

namespace DefectTQFT.TwoPointDisc

/-- The one place of a cup of signs `[false, true]` over one rising strand. -/
theorem turnSlot_loopCup {l r : List Bool} {G : Gen sig} (hG : ∃ s, G = .cup s ∨ G = .cap s)
    (h : [true] = l ++ (G.dom ++ r)) (h' : [false, true, true] = l ++ (G.cod ++ r)) :
    l = [] ∧ G = .cup false ∧ r = [true] := by
  obtain ⟨s, rfl | rfl⟩ := hG <;> rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩ <;>
    simp [Gen.dom, Gen.cod, sig] at h h' ⊢ <;> cases s <;> simp_all

/-- The one place of a cup over the loop below the second coupon. -/
theorem turnSlot_legCup {l r : List Bool} {G : Gen sig} (hG : ∃ s, G = .cup s ∨ G = .cap s)
    (h : [false, true] = l ++ (G.dom ++ r)) (h' : [false, true, true, false] = l ++ (G.cod ++ r)) :
    l = [false, true] ∧ G = .cup true ∧ r = [] := by
  obtain ⟨s, rfl | rfl⟩ := hG <;> rcases l with _ | ⟨x, _ | ⟨x', _ | ⟨x'', l⟩⟩⟩ <;>
    simp [Gen.dom, Gen.cod, sig] at h h' ⊢ <;> cases s <;> (try subst r) <;> simp_all

/-- The two places of a cap of three strands to one falling strand. -/
theorem turnSlot_cap {l r : List Bool} {G : Gen sig} (hG : ∃ s, G = .cup s ∨ G = .cap s)
    (h : [false, true, false] = l ++ (G.dom ++ r)) (h' : [false] = l ++ (G.cod ++ r)) :
    (l = [] ∧ G = .cap true ∧ r = [false]) ∨ (l = [false] ∧ G = .cap false ∧ r = []) := by
  obtain ⟨s, rfl | rfl⟩ := hG <;> rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩ <;>
    simp [Gen.dom, Gen.cod, sig] at h h' ⊢ <;> cases s <;> simp_all

/-- The cap on the right of three strands joins the strand on the left to the top. -/
theorem admits_capRight :
    (FramedHom.stacking.slabClass (⟨[false], .cap false, []⟩ : Slab sig)).Admits
      [true, false, false] [true] :=
  (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[true], [false, false], [true], [], rfl, rfl,
    (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
    (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[false, false], [], [], [], rfl, rfl,
      (admits_genClass_iff _).2 ⟨false, rfl, rfl⟩,
      (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (o : Fin 4 → C) (f : o 3 ⊗ o 0 ⟶ o 2) (g : o 2 ⊗ o 1 ⟶ o 3)

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] in
theorem colWord_point (a : C × Bool) : (RibbonDiagramB.point a).colWord = [a] :=
  Boundary.colWord_of_pts_eq_singleton (a := ((1 / 2, 1 / 2), (1, 0), a.1, a.2)) rfl

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] in
theorem edgePoints_point (a : C × Bool) (top : Bool)
    (i : Fin (RibbonDiagramB.point a).colWord.length) :
    edgePoints (RibbonDiagramB.point a) top i = (1 / 2, level top) := by
  refine Prod.ext ?_ rfl
  exact congrArg (fun z => z.1.2) (show _ = _ from (RibbonDiagramB.point a).mem_pointList.1
    (List.get_mem _ (i.cast (by rw [Boundary.colWord, List.length_map]))))

/-- The value of the two-point drawing between the products of its words. -/
theorem planarValue_discDiagram (hθ : TensorCat.IsRibbon θ)
    (hX : (RibbonDiagramB.point (o 0, true)).IsCentred)
    (hY : (RibbonDiagramB.point (o 1, false)).IsCentred) :
    planarValue hθ (discDiagram o f g) hX hY =
      (castIso signedObj (colWord_point (o 0, true))).hom ≫
        ((ρ_ (o 0)).hom ≫ discComposite k θ (o 3) (o 2) (o 0) (o 1) f g ≫
          (ρ_ ((o 1)ᘁ : C)).inv) ≫
      (castIso signedObj (colWord_point (o 1, false))).inv := by
  have hx := colWord_point (o 0, true)
  have hy := colWord_point (o 1, false)
  obtain ⟨c, hc, R₁, R₂, R₃, R₄, sU, sA, sB, ⟨hU, hU'⟩, hB, hA, hclass, hnU, hnA, hnB⟩ :=
    exists_rows
  obtain ⟨P, E, hE, hup, -, hval, hPh, hPsq, hL⟩ := exists_straightened o f g hθ hX hY
    (L := {1 / 10, 3 / 100, c, -(1 / 20)}) (by simp) (by
      rintro y (rfl | rfl | rfl | rfl) <;> rw [abs_lt] <;> constructor <;>
        linarith [hc.1, hc.2])
    (by
      rintro y (rfl | rfl | rfl | rfl)
      exacts [R₁.deriv_ne_zero, R₂.deriv_ne_zero, R₃.deriv_ne_zero, R₄.deriv_ne_zero])
    (by
      rintro y (rfl | rfl | rfl | rfl) q <;> rcases fin_two_eq q with rfl | rfl <;>
        simp [squareHeight] <;> intros <;> linarith [hc.1, hc.2])
  set D := E.ofShape (P.shape (discColouring o f g)) hE
  rw [show planarValue hθ (discDiagram o f g) hX hY = planarValue hθ D hX hY by
    rw [planarValue, planarValue, hval]]
  have lt : ∀ {y y' : ℝ}, y < y' → cubeLevel y' < cubeLevel y := fun h => strictAnti_cubeLevel h
  have hsq : ∀ {y₁ y₂ : ℝ} (q : Fin 2) (p : ℝ × ℝ), p ∈ unitSquare →
      (D.plaque q p).2.2 ∈ Icc (cubeLevel y₁) (cubeLevel y₂) →
      y₂ ≤ squareHeight q + 1 / 200 ∧ squareHeight q - 1 / 200 ≤ y₁ := fun q p hp h => by
    obtain ⟨y, e, hlo, hhi⟩ := exists_height_square hE hPsq q hp
    rw [e, cubeLevel_mem_Icc] at h
    exact ⟨h.1.trans hhi, hlo.trans h.2⟩
  have hin : ∀ {y₁ y₂ : ℝ} (q : Fin 2), y₂ < squareHeight q - 1 / 200 →
      squareHeight q + 1 / 200 < y₁ → ∀ p ∈ unitSquare,
      (D.plaque q p).2.2 ∈ Ioo (cubeLevel y₁) (cubeLevel y₂) := fun q h2 h1 p hp => by
    obtain ⟨y, e, hlo, hhi⟩ := exists_height_square hE hPsq q hp
    rw [e]
    exact ⟨lt (by linarith), lt (by linarith)⟩
  have hmono : ∀ {y₁ y₂ : ℝ}, (∀ r : Fin 4, ∀ s ∈ Icc (0 : ℝ) 1,
      strokeHeight r s ∈ Icc y₂ y₁ → deriv (strokeHeight r) s ≠ 0) →
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc (cubeLevel y₁) (cubeLevel y₂) →
        (deriv (D.strand r) s).2.2 ≠ 0 := fun h r s hs hm h0 => by
    erw [height_straightened hE hPh r s, cubeLevel_mem_Icc] at hm
    exact h r s hs hm (deriv_strokeHeight_eq_zero hE hPh r h0)
  have hevents : ∀ r : Fin 4, ∀ s ∈ Icc (0 : ℝ) 1, deriv (strokeHeight r) s = 0 →
      (r = 1 ∧ s = sU ∧ strokeHeight r s ∈ Ioo c (1 / 50)) ∨
        (r = 3 ∧ s = sA ∧ strokeHeight r s < -(1 / 20)) ∨
        (r = 3 ∧ s = sB ∧ 1 / 10 < strokeHeight r s) := fun r s hs h => by
    rcases hclass r s hs h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl, hU, hU'⟩, Or.inr (Or.inl ⟨rfl, rfl, hA⟩),
      Or.inr (Or.inr ⟨rfl, rfl, hB⟩)]
  -- the levels
  have t0 : cubeLevel (11 / 40) = 0 := by norm_num [cubeLevel]
  have t5 : cubeLevel (-(11 / 40)) = 1 := by norm_num [cubeLevel]
  have C₀ : D.toSurface.IsCut (cubeLevel (11 / 40)) := by
    simpa [level, t0] using D.toSurface.isCut_level false
  have C₅ : D.toSurface.IsCut (cubeLevel (-(11 / 40))) := by
    simpa [level, t5] using D.toSurface.isCut_level true
  have S₀ : (RibbonDiagramB.point (o 0, true)).toSurface.IsSection D.toSurface.figure
      (cubeLevel (11 / 40)) := by simpa [level, t0] using D.toSurface.isSection_level false
  have S₅ : (RibbonDiagramB.point (o 1, false)).toSurface.IsSection D.toSurface.figure
      (cubeLevel (-(11 / 40))) := by simpa [level, t5] using D.toSurface.isSection_level true
  obtain ⟨C₁, hW₁⟩ := hL (1 / 10) (by simp)
  obtain ⟨W₁, k₁, s₁, w₁, -⟩ := hW₁ _ R₁
  obtain ⟨C₂, hW₂⟩ := hL (3 / 100) (by simp)
  obtain ⟨W₂, k₂, s₂, w₂, -⟩ := hW₂ _ R₂
  obtain ⟨C₃, hW₃⟩ := hL c (by simp)
  obtain ⟨W₃, k₃, s₃, w₃, -⟩ := hW₃ _ R₃
  obtain ⟨C₄, hW₄⟩ := hL (-(1 / 20)) (by simp)
  obtain ⟨W₄, k₄, s₄, w₄, p₄⟩ := hW₄ _ R₄
  replace w₁ : W₁.colWord = [(o 3, false), (o 3, true), (o 0, true)] := w₁
  replace w₂ : W₂.colWord = [(o 3, false), (o 2, true)] := w₂
  replace w₃ : W₃.colWord = [(o 3, false), (o 2, true), (o 1, true), (o 1, false)] := w₃
  replace w₄ : W₄.colWord = [(o 3, false), (o 3, true), (o 1, false)] := w₄
  have b : ∀ {y : ℝ}, -(11 / 40 : ℝ) ≤ y → y ≤ 11 / 40 → cubeLevel y ∈ Icc (0 : ℝ) 1 :=
    fun h h' => by rw [← t0, ← t5, cubeLevel_mem_Icc]; exact ⟨h, h'⟩
  have hc1 := hc.1
  have hc2 := hc.2
  -- the pieces
  obtain ⟨T₁, hT₁⟩ := D.exists_piece C₀ C₁ (b (by norm_num) le_rfl).1 (lt (by norm_num))
    (b (by norm_num) (by norm_num)).2 S₀ s₁
  obtain ⟨T₂, hT₂⟩ := D.exists_piece C₁ C₂ (b (by norm_num) (by norm_num)).1 (lt (by norm_num))
    (b (by norm_num) (by norm_num)).2 s₁ s₂
  obtain ⟨T₃, hT₃⟩ := D.exists_piece C₂ C₃ (b (by norm_num) (by norm_num)).1
    (lt (by linarith)) (b (by linarith) (by linarith)).2 s₂ s₃
  obtain ⟨T₄, hT₄⟩ := D.exists_piece C₃ C₄ (b (by linarith) (by linarith)).1
    (lt (by linarith)) (b (by norm_num) (by norm_num)).2 s₃ s₄
  obtain ⟨T₅, hT₅⟩ := D.exists_piece C₄ C₅ (b (by norm_num) (by norm_num)).1 (lt (by norm_num))
    (b le_rfl (by norm_num)).2 s₄ S₅
  obtain ⟨U₂, hU₂⟩ := D.exists_piece C₁ C₅ (b (by norm_num) (by norm_num)).1 (lt (by norm_num))
    (b le_rfl (by norm_num)).2 s₁ S₅
  obtain ⟨U₃, hU₃⟩ := D.exists_piece C₂ C₅ (b (by norm_num) (by norm_num)).1 (lt (by norm_num))
    (b le_rfl (by norm_num)).2 s₂ S₅
  obtain ⟨U₄, hU₄⟩ := D.exists_piece C₃ C₅ (b (by linarith) (by linarith)).1
    (lt (by linarith)) (b le_rfl (by norm_num)).2 s₃ S₅
  have hD : FrobeniusNetwork.IsPiece D D (cubeLevel (11 / 40)) (cubeLevel (-(11 / 40))) := by
    rw [FrobeniusNetwork.IsPiece, t0, t5, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  rw [IsPiece.planarValue_comp hθ (lt (by norm_num)) (lt (by norm_num)) hT₁ hU₂ hD hX k₁ hY,
    IsPiece.planarValue_comp hθ (lt (by norm_num)) (lt (by norm_num)) hT₂ hU₃ hU₂ k₁ k₂ hY,
    IsPiece.planarValue_comp hθ (lt (by linarith)) (lt (by linarith)) hT₃ hU₄ hU₃ k₂ k₃ hY,
    IsPiece.planarValue_comp hθ (lt (by linarith)) (lt (by norm_num)) hT₄ hT₅ hU₄ k₃ k₄ hY]
  -- the cup of the loop
  rw [hT₁.planarValue_eq_turn hθ hup (lt (by norm_num))
      (fun q p hp hm => by
        have := hsq q p hp hm
        rcases fin_two_eq q with rfl | rfl <;> simp [squareHeight] at this <;> linarith)
      (hasOneHorizontalBetween_straightened hE hPh 3 sB hnB fun r s hs h hm => by
        rcases hevents r s hs h with ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩
        · linarith [hm.1, h'.2]
        · linarith [hm.1]
        · exact ⟨⟨rfl, rfl⟩, h', (abs_lt.1 (abs_strokeHeight_three_lt hE hPh hs)).2⟩)
      hX k₁ (by simp [hx, w₁]) (Lc := []) (Mc := []) (Mc' := [(o 3, false), (o 3, true)])
      (Rc := [(o 0, true)]) (.cup false) rfl rfl
      ((admits_genClass_iff _).2 ⟨o 3, rfl, rfl⟩)
      (fun l G r hG h h' _ => by rw [hx] at h; rw [w₁] at h'; exact turnSlot_loopCup hG h h')
      hx w₁]
  -- the first coupon
  rw [hT₂.planarValue_eq_uprightCoupon hθ hup (fun _ => rfl) (lt (by norm_num))
      (hmono fun r s hs hm h => by
        rcases hevents r s hs h with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
        exacts [by linarith [hm.1, h'.2], by linarith [hm.1], by linarith [hm.2]])
      (c₀ := (0 : Fin 2)) (hin 0 (by norm_num [squareHeight]) (by norm_num [squareHeight]))
      (fun q p hp hm => by
        have := hsq q p hp hm
        rcases fin_two_eq q with rfl | rfl
        · rfl
        · simp [squareHeight] at this; linarith)
      k₁ k₂ (Lc := [(o 3, false)]) (Mc := [(o 3, true), (o 0, true)]) (Mc' := [(o 2, true)])
      (Rc := []) f rfl (fun top => by cases top <;> rfl)
      (fun l r h => by
        rw [w₁] at h
        rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩
        exacts [by simp at h, rfl, absurd (congrArg List.length h) (by simp; omega)])
      w₁ w₂]
  -- the cup of the upper leg
  rw [hT₃.planarValue_eq_turn hθ hup (lt (by linarith))
      (fun q p hp hm => by
        have := hsq q p hp hm
        rcases fin_two_eq q with rfl | rfl <;> simp [squareHeight] at this <;> linarith)
      (hasOneHorizontalBetween_straightened hE hPh 1 sU hnU fun r s hs h hm => by
        rcases hevents r s hs h with ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩
        · exact ⟨⟨rfl, rfl⟩, h'.1, by linarith [h'.2]⟩
        · linarith [hm.1]
        · linarith [hm.2])
      k₂ k₃ (by simp [w₂, w₃]) (Lc := [(o 3, false), (o 2, true)]) (Mc := [])
      (Mc' := [(o 1, true), (o 1, false)]) (Rc := []) (.cup true) rfl rfl
      ((admits_genClass_iff _).2 ⟨o 1, rfl, rfl⟩)
      (fun l G r hG h h' _ => by rw [w₂] at h; rw [w₃] at h'; exact turnSlot_legCup hG h h')
      w₂ w₃]
  -- the second coupon
  rw [hT₄.planarValue_eq_uprightCoupon hθ hup (fun _ => rfl) (lt (by linarith))
      (hmono fun r s hs hm h => by
        rcases hevents r s hs h with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
        exacts [by linarith [hm.2, h'.1], by linarith [hm.1], by linarith [hm.2]])
      (c₀ := (1 : Fin 2))
      (hin 1 (by simp [squareHeight]; linarith) (by simp [squareHeight]; linarith))
      (fun q p hp hm => by
        have := hsq q p hp hm
        rcases fin_two_eq q with rfl | rfl
        · simp [squareHeight] at this; linarith
        · rfl)
      k₃ k₄ (Lc := [(o 3, false)]) (Mc := [(o 2, true), (o 1, true)]) (Mc' := [(o 3, true)])
      (Rc := [(o 1, false)]) g rfl (fun top => by cases top <;> rfl)
      (fun l r h => by
        rw [w₃] at h
        rcases l with _ | ⟨x, _ | ⟨x', _ | ⟨x'', l⟩⟩⟩
        exacts [by simp at h, rfl, by simp at h, absurd (congrArg List.length h) (by simp; omega)])
      w₃ w₄]
  -- the cap of the loop
  rw [hT₅.planarValue_eq_turn hθ hup (lt (by norm_num))
      (fun q p hp hm => by
        have := hsq q p hp hm
        rcases fin_two_eq q with rfl | rfl <;> simp [squareHeight] at this <;> linarith)
      (hasOneHorizontalBetween_straightened hE hPh 3 sA hnA fun r s hs h hm => by
        rcases hevents r s hs h with ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩
        · linarith [hm.2, h'.1]
        · exact ⟨⟨rfl, rfl⟩, (abs_lt.1 (abs_strokeHeight_three_lt hE hPh hs)).1, h'⟩
        · linarith [hm.2])
      k₄ hY (by simp [hy, w₄]) (Lc := []) (Mc := [(o 3, false), (o 3, true)]) (Mc' := [])
      (Rc := [(o 1, false)]) (.cap true) rfl rfl
      ((admits_genClass_iff _).2 ⟨o 3, rfl, rfl⟩)
      (fun l G r hG h h' hcol => by
        rw [w₄] at h
        rw [hy] at h'
        rcases turnSlot_cap hG h h' with h0 | ⟨rfl, rfl, rfl⟩
        · exact h0
        exfalso
        have hn4 : W₄.colWord.length = 3 := by rw [w₄]; rfl
        have hn5 : (RibbonDiagramB.point (o 1, false)).colWord.length = 1 := by rw [hy]; rfl
        obtain ⟨F, hF⟩ := hcol (fun i => decide (i.1 = 0)) (fun _ => true) (by
          rw [List.ofFn_congr hn4, List.ofFn_congr hn5]
          exact admits_capRight)
        obtain ⟨a, ha, hau⟩ := p₄ false ⟨2, by omega⟩
        obtain ⟨u, hu, hPu⟩ := hau (2 : Fin 3) rfl
        have := eq_of_mem_colourings_upperLeg hE hPh (by norm_num) hT₅
          (couponsSeparated_of_isCut C₄ C₅) R₄
          (fun i j hi hj => by fin_cases i <;> fin_cases j <;> simp at hi hj ⊢)
          (i := ⟨2, by omega⟩) (j := ⟨0, by omega⟩)
          (by simpa [level] using ha) (by simpa [level] using edgePoints_point (o 1, false) true _)
          hu hPu hF
        simp at this)
      w₄ hy]
  erw [FramedHom.cval_cup hθ false (o 3), FramedHom.cval_cup hθ true (o 1),
    FramedHom.cval_cap hθ true (o 3)]
  refine Eq.trans ?_ (congrArg (fun φ => (castIso signedObj hx).hom ≫ φ ≫
    (castIso signedObj hy).inv) (slabs_eq_discComposite θ (o 3) (o 2) (o 0) (o 1) f g))
  simp only [Category.assoc, castIso_inv, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]
  rfl

/-- **The value of the two-point drawing** is the loop through its coupons. -/
theorem presentedVal_discDiagram (hθ : TensorCat.IsRibbon θ)
    (hX : (RibbonDiagramB.point (o 0, true)).IsCentred)
    (hY : (RibbonDiagramB.point (o 1, false)).IsCentred) :
    (discDiagram o f g).presentedVal hθ hX hY =
      eqToHom ((Boundary.evalObj_of_pts_eq_singleton' rfl).trans
        (Boundary.ptObj_eq_signedObj ((1 / 2, 1 / 2), (1, 0), o 0, true))) ≫
      discComposite k θ (o 3) (o 2) (o 0) (o 1) f g ≫
      eqToHom ((Boundary.evalObj_of_pts_eq_singleton' rfl).trans
        (Boundary.ptObj_eq_signedObj ((1 / 2, 1 / 2), (1, 0), o 1, false))).symm := by
  have h := planarValue_discDiagram (k := k) o f g hθ hX hY
  have e : ∀ {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {A : Boundary C} (hA : A.pts = {a}),
      (Boundary.evalObjIso A).hom = eqToHom ((Boundary.evalObj_of_pts_eq_singleton' hA).trans
        (Boundary.ptObj_eq_signedObj a)) ≫ (ρ_ (signedObj (a.2.2.1, a.2.2.2))).inv ≫
          (castIso signedObj (Boundary.colWord_of_pts_eq_singleton hA)).inv := fun hA => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Boundary.evalObjIso_hom_of_pts_eq_singleton hA
  rw [planarValue, Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  rw [h, ← cancel_mono (Boundary.evalObjIso (RibbonDiagramB.point (o 1, false))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e rfl, e rfl]
  simp only [Category.assoc, castIso_inv, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]
  dsimp only [signedObj, valuationObj]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end DefectTQFT.TwoPointDisc

end
