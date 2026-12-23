/-
The value of the planar drawing of the pillow.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowStraightened
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Pieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.PlanarProjection
import Canon.Lemmas.Pivotal.Trace

/-!
# The slices of the pillow

Cut at its three rows, the drawing of the pillow is a cup of the loop on the left, the lower
coupon, the upper coupon and a cap of the loop.  So its value is the left partial trace over the
loop of the lower morphism followed by the upper one.

## Main results

* `DefectTQFT.Pillow.presentedVal_pillow`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Autonomous Autonomous.WordCat TangleB.RibbonCat
open TangleB (FramedHom)
open DefectTQFT.FrobeniusNetwork DefectTQFT.FRS

universe v u

noncomputable section

namespace DefectTQFT.Pillow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem colWord_axisBoundary (X : C) : (axisBoundary X).colWord = [(X, true)] :=
  Boundary.colWord_of_pts_eq_singleton (a := ((1 / 2, axisY), (1, 0), X, true)) rfl

/-- The one place of a cup under three strands. -/
theorem turnSlot_cup {l r : List Bool} {G : Gen sig} (hG : ∃ s, G = .cup s ∨ G = .cap s)
    (h : [true] = l ++ (G.dom ++ r)) (h' : [false, true, true] = l ++ (G.cod ++ r)) :
    l = [] ∧ G = .cup false ∧ r = [true] := by
  obtain ⟨s, rfl | rfl⟩ := hG <;> rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩ <;>
    simp [Gen.dom, Gen.cod, sig] at h h' ⊢ <;> cases s <;> simp_all

/-- The one place of a cap over three strands. -/
theorem turnSlot_cap {l r : List Bool} {G : Gen sig} (hG : ∃ s, G = .cup s ∨ G = .cap s)
    (h : [false, true, true] = l ++ (G.dom ++ r)) (h' : [true] = l ++ (G.cod ++ r)) :
    l = [] ∧ G = .cap true ∧ r = [true] := by
  obtain ⟨s, rfl | rfl⟩ := hG <;> rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩ <;>
    simp [Gen.dom, Gen.cod, sig] at h h' ⊢ <;> cases s <;> simp_all

/-- The four slabs of the pillow close up the loop on the left. -/
theorem slabs_eq_leftPartialTrace [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (L M N X X' : C)
    (f : L ⊗ X ⟶ M ⊗ N) (g : M ⊗ N ⟶ L ⊗ X') :
    listWhiskerLeft signedObj [] ((appIso signedObj [] [(X, true)]).hom ≫
        (valuation θ L).gen (.cup false) ▷ listObj signedObj [(X, true)] ≫
          (appIso signedObj [(L, false), (L, true)] [(X, true)]).inv) ≫
      listWhiskerLeft signedObj [(L, false)] ((appIso signedObj [(L, true), (X, true)] []).hom ≫
        ((tensorListIso signedObj [(L, true), (X, true)]).inv ≫ f ≫
          (tensorListIso signedObj [(M, true), (N, true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(M, true), (N, true)] []).inv) ≫
      listWhiskerLeft signedObj [(L, false)] ((appIso signedObj [(M, true), (N, true)] []).hom ≫
        ((tensorListIso signedObj [(M, true), (N, true)]).inv ≫ g ≫
          (tensorListIso signedObj [(L, true), (X', true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(L, true), (X', true)] []).inv) ≫
      listWhiskerLeft signedObj [] ((appIso signedObj [(L, false), (L, true)] [(X', true)]).hom ≫
        (valuation θ L).gen (.cap true) ▷ listObj signedObj [(X', true)] ≫
          (appIso signedObj [] [(X', true)]).inv) =
    (ρ_ X).hom ≫
      @Pivotal.leftPartialTrace C _ _ L (Lᘁ : C) _ (TensorCat.twistedPairing θ L) X X' (f ≫ g) ≫
      (ρ_ X').inv := by
  have key : ∀ (c : 𝟙_ C ⟶ (Lᘁ : C) ⊗ L) (e : (Lᘁ : C) ⊗ L ⟶ 𝟙_ C),
      listWhiskerLeft signedObj [] ((appIso signedObj [] [(X, true)]).hom ≫
          (c ≫ (Lᘁ : C) ◁ (ρ_ L).inv : listObj signedObj [] ⟶
            listObj signedObj [(L, false), (L, true)]) ▷ listObj signedObj [(X, true)] ≫
            (appIso signedObj [(L, false), (L, true)] [(X, true)]).inv) ≫
        listWhiskerLeft signedObj [(L, false)] ((appIso signedObj [(L, true), (X, true)] []).hom ≫
          ((tensorListIso signedObj [(L, true), (X, true)]).inv ≫ f ≫
            (tensorListIso signedObj [(M, true), (N, true)]).hom) ▷ listObj signedObj [] ≫
            (appIso signedObj [(M, true), (N, true)] []).inv) ≫
        listWhiskerLeft signedObj [(L, false)] ((appIso signedObj [(M, true), (N, true)] []).hom ≫
          ((tensorListIso signedObj [(M, true), (N, true)]).inv ≫ g ≫
            (tensorListIso signedObj [(L, true), (X', true)]).hom) ▷ listObj signedObj [] ≫
            (appIso signedObj [(L, true), (X', true)] []).inv) ≫
        listWhiskerLeft signedObj [] ((appIso signedObj [(L, false), (L, true)] [(X', true)]).hom ≫
          ((Lᘁ : C) ◁ (ρ_ L).hom ≫ e : listObj signedObj [(L, false), (L, true)] ⟶
            listObj signedObj []) ▷ listObj signedObj [(X', true)] ≫
            (appIso signedObj [] [(X', true)]).inv) =
      (ρ_ X).hom ≫ ((λ_ X).inv ≫ c ▷ X ≫ (α_ _ L X).hom ≫ (Lᘁ : C) ◁ (f ≫ g) ≫
        (α_ _ L X').inv ≫ e ▷ X' ≫ (λ_ X').hom) ≫ (ρ_ X').inv := by
    intro c e
    dsimp [listWhiskerLeft, signedObj, valuationObj, tensorListIso, tensorListCons,
      Autonomous.appIso, List.map, Autonomous.listObj, tensorList]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv]
    monoidal
  exact key _ _

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {col : pillowGraph.Colouring C} {X Y : C}

/-- The morphism of the lower coupon. -/
def lowerMap (col : pillowGraph.Colouring C) :
    col.ribbon (1 : Fin 5) ⊗ col.ribbon (0 : Fin 5) ⟶
      col.ribbon (2 : Fin 5) ⊗ col.ribbon (3 : Fin 5) :=
  col.coupon (0 : Fin 2)

/-- The morphism of the upper coupon. -/
def upperMap (col : pillowGraph.Colouring C) :
    col.ribbon (2 : Fin 5) ⊗ col.ribbon (3 : Fin 5) ⟶
      col.ribbon (1 : Fin 5) ⊗ col.ribbon (4 : Fin 5) :=
  col.coupon (1 : Fin 2)

/-- The value of the planar drawing of the pillow between the products of its words. -/
theorem planarValue_curves (hθ : TensorCat.IsRibbon θ)
    {D : Diagram (axisBoundary X) (axisBoundary Y)} (h₀ : col.ribbon (0 : Fin 5) = X)
    (h₄ : col.ribbon (4 : Fin 5) = Y) (hD : D.shape = curves.shape col) :
    planarValue hθ D (isCentred_axisBoundary X) (isCentred_axisBoundary Y) =
      (castIso signedObj (colWord_axisBoundary X)).hom ≫ ((ρ_ X).hom ≫ eqToHom h₀.symm ≫
        @Pivotal.leftPartialTrace C _ _ (col.ribbon (1 : Fin 5)) ((col.ribbon (1 : Fin 5))ᘁ : C) _
          (TensorCat.twistedPairing θ _) _ _ (lowerMap col ≫ upperMap col) ≫
        eqToHom h₄ ≫ (ρ_ Y).inv) ≫
      (castIso signedObj (colWord_axisBoundary Y)).inv := by
  obtain ⟨P, E, hE, hup, hval, hPh, hPsq, hL⟩ := exists_straightened hθ h₀ h₄ hD
  set D' := E.ofShape (P.shape col) hE
  have hX := isCentred_axisBoundary X
  have hY := isCentred_axisBoundary Y
  rw [show planarValue hθ D hX hY = planarValue hθ D' hX hY by rw [planarValue, planarValue, hval]]
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := row_bounds
  have hlo : rowLevel false = 1 / 2 - 7 / (50 * cubeLevel) := by
    have := rowLevel_sub false
    simp [outward] at this
    linarith
  have hhi : rowLevel true = 1 / 2 + 7 / (50 * cubeLevel) := by
    have := rowLevel_sub true
    simp [outward] at this
    linarith
  -- the events
  have hor : ∀ r : Fin 5, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D'.strand r) s).2.2 = 0 →
      (D'.strand r s).2.2 = curves.height r s ∧ (r, s) ∈ curves.horizontals := fun r s hs h => by
    refine ⟨congrFun (hPh r) s, hs, ?_⟩
    show deriv (curves.height r) s = 0
    rw [← hPh r]
    exact ((hasDerivAt_ribbonHeight (D := D') r s).deriv).trans h
  have hmono : ∀ {a b : ℝ}, 1 / 2 - 7 / (50 * cubeLevel) ≤ a → b ≤ 1 / 2 + 7 / (50 * cubeLevel) →
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D'.strand r s).2.2 ∈ Icc a b →
        (deriv (D'.strand r) s).2.2 ≠ 0 := fun ha hb r s hs hm h => by
    obtain ⟨e, hh⟩ := hor r s hs h
    have hfar := (horizontals_far hh).2.2.2.1
    rw [e] at hm
    rcases abs_cases (curves.height r s - 1 / 2) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at hfar <;>
      linarith [hm.1, hm.2]
  have hone : ∀ (up : Bool) {a b : ℝ},
      (∀ z, |z - 1 / 2| ∈ Ioo (3 / (20 * cubeLevel)) (1 / 2) → z ∈ Icc a b →
        z ∈ Ioo a b ∧ (1 / 2 < z ↔ up = true)) →
      HasOneHorizontalBetween D' a b := by
    intro up a b hab r s hs hm h
    obtain ⟨e, hh⟩ := hor r s hs h
    rw [e] at hm
    obtain ⟨hI, hside⟩ := hab _ (horizontals_far hh).2.2.2 hm
    refine ⟨by rw [e]; exact hI, ?_, fun r' s' hs' hm' h' => ?_⟩
    · rw [show (fun u => (D'.strand r u).2.2) = curves.height r from hPh r]
      exact (horizontals_far hh).2.2.1
    · obtain ⟨e', hh'⟩ := hor r' s' hs' h'
      rw [e'] at hm'
      have hside' := (hab _ (horizontals_far hh').2.2.2 hm').2
      exact strand_horizontal_unique hs hs' ((hasDerivAt_height r s).deriv.symm.trans hh.2)
        ((hasDerivAt_height r' s').deriv.symm.trans hh'.2) (hside.trans hside'.symm)
  have hsq : ∀ (up : Bool), ∀ q ∈ unitSquare,
      outward up * ((D'.plaque (couponOf up) q).2.2 - 1 / 2) ∈
        Icc (19 / (160 * cubeLevel)) (21 / (160 * cubeLevel)) := fun up q hq => by
    refine curves_span up ?_
    show (P.square (couponOf up) q).2 ∈ _
    erw [hPsq]
    refine ⟨le_add_of_nonneg_right (mul_nonneg ?_ hq.2.1),
      add_le_add_right (mul_le_of_le_one_right ?_ hq.2.2) _⟩ <;>
      norm_num [curves, couponHeight, cubeLevel]
  have hsq₀ := hsq false
  have hsq₁ := hsq true
  simp only [outward, Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul, mem_Icc]
    at hsq₀ hsq₁
  -- the cuts
  obtain ⟨C₁, hW₁⟩ := hL (rowLevel false) (by simp)
  obtain ⟨W₁, k₁, s₁, w₁⟩ := hW₁ _ (isRow_side false)
  obtain ⟨C₂, hW₂⟩ := hL (1 / 2) (by simp)
  obtain ⟨W₂, k₂, s₂, w₂⟩ := hW₂ _ isRow_middle
  obtain ⟨C₃, hW₃⟩ := hL (rowLevel true) (by simp)
  obtain ⟨W₃, k₃, s₃, w₃⟩ := hW₃ _ (isRow_side true)
  replace w₁ : W₁.colWord = [(col.ribbon (1 : Fin 5), false), (col.ribbon (1 : Fin 5), true),
      (col.ribbon (0 : Fin 5), true)] := w₁
  replace w₂ : W₂.colWord = [(col.ribbon (1 : Fin 5), false), (col.ribbon (2 : Fin 5), true),
      (col.ribbon (3 : Fin 5), true)] := w₂
  replace w₃ : W₃.colWord = [(col.ribbon (1 : Fin 5), false), (col.ribbon (1 : Fin 5), true),
      (col.ribbon (4 : Fin 5), true)] := w₃
  rw [hlo] at C₁ s₁
  rw [hhi] at C₃ s₃
  have C₀ : D'.toSurface.IsCut 0 := by simpa [level] using D'.toSurface.isCut_level false
  have C₄ : D'.toSurface.IsCut 1 := by simpa [level] using D'.toSurface.isCut_level true
  have S₀ : (axisBoundary X).toSurface.IsSection D'.toSurface.figure 0 := by
    simpa [level] using D'.toSurface.isSection_level false
  have S₄ : (axisBoundary Y).toSurface.IsSection D'.toSurface.figure 1 := by
    simpa [level] using D'.toSurface.isSection_level true
  set a := 1 / 2 - 7 / (50 * cubeLevel) with ha
  set b := 1 / 2 + 7 / (50 * cubeLevel) with hb
  have a₀ : 0 < a := by linarith
  have a₁ : a < 1 / 2 := by linarith
  have b₀ : 1 / 2 < b := by linarith
  have b₁' : b < 1 := by linarith
  obtain ⟨T₁, hT₁⟩ := D'.exists_piece C₀ C₁ le_rfl a₀ (by linarith) S₀ s₁
  obtain ⟨T₂, hT₂⟩ := D'.exists_piece C₁ C₂ a₀.le a₁ (by norm_num) s₁ s₂
  obtain ⟨T₃, hT₃⟩ := D'.exists_piece C₂ C₃ (by norm_num) b₀ b₁'.le s₂ s₃
  obtain ⟨T₄, hT₄⟩ := D'.exists_piece C₃ C₄ (by linarith) b₁' le_rfl s₃ S₄
  obtain ⟨U₂, hU₂⟩ := D'.exists_piece C₁ C₄ a₀.le (by linarith) le_rfl s₁ S₄
  obtain ⟨U₃, hU₃⟩ := D'.exists_piece C₂ C₄ (by norm_num) (by norm_num) le_rfl s₂ S₄
  have hD' : FrobeniusNetwork.IsPiece D' D' 0 1 := by
    rw [FrobeniusNetwork.IsPiece, ← D'.figure_toSurface, SurfaceDiagram.slabPart_figure]
  have hx : (axisBoundary X).colWord = [] ++ ([] ++ [(col.ribbon (0 : Fin 5), true)]) := by
    rw [h₀]; exact colWord_axisBoundary X
  have hy : (axisBoundary Y).colWord = [] ++ ([] ++ [(col.ribbon (4 : Fin 5), true)]) := by
    rw [h₄]; exact colWord_axisBoundary Y
  rw [IsPiece.planarValue_comp hθ a₀ (by linarith) hT₁ hU₂ hD' hX k₁ hY,
    IsPiece.planarValue_comp hθ a₁ (by norm_num) hT₂ hU₃ hU₂ k₁ k₂ hY,
    IsPiece.planarValue_comp hθ b₀ b₁' hT₃ hT₄ hU₃ k₂ k₃ hY]
  -- the cup of the loop
  rw [hT₁.planarValue_eq_turn hθ hup a₀
      (fun c q hq hm => by
        obtain ⟨up, rfl⟩ := exists_couponOf c
        cases up
        · have := hsq₀ q hq; linarith [hm.1, hm.2]
        · have := hsq₁ q hq; linarith [hm.1, hm.2])
      (hone false fun z hz hm => by
        rcases abs_cases (z - 1 / 2) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at hz
        · linarith [hz.1, hm.2]
        · exact ⟨⟨by linarith [hz.2], by linarith [hz.1]⟩,
            iff_of_false (by linarith [hz.1]) (by simp)⟩)
      hX k₁ (by simp [hx, w₁]) (Lc := []) (Mc := [])
      (Mc' := [(col.ribbon (1 : Fin 5), false), (col.ribbon (1 : Fin 5), true)])
      (Rc := [(col.ribbon (0 : Fin 5), true)]) (.cup false) rfl rfl
      ((admits_genClass_iff _).2 ⟨col.ribbon (1 : Fin 5), rfl, rfl⟩)
      (fun l G r hG h h' _ => by rw [hx] at h; rw [w₁] at h'; exact turnSlot_cup hG h h')
      hx w₁]
  -- the lower coupon
  rw [hT₂.planarValue_eq_uprightCoupon hθ hup (fun _ => rfl) a₁ (hmono le_rfl (by linarith))
      (c₀ := (0 : Fin 2)) (fun q hq => by
        show (D'.plaque (couponOf false) q).2.2 ∈ _
        have := hsq₀ q hq
        exact ⟨by linarith, by linarith⟩)
      (fun c q hq hm => by
        obtain ⟨up, rfl⟩ := exists_couponOf c
        cases up
        · rfl
        · have := hsq₁ q hq; linarith [hm.1, hm.2])
      k₁ k₂ (Lc := [(col.ribbon (1 : Fin 5), false)])
      (Mc := [(col.ribbon (1 : Fin 5), true), (col.ribbon (0 : Fin 5), true)])
      (Mc' := [(col.ribbon (2 : Fin 5), true), (col.ribbon (3 : Fin 5), true)])
      (Rc := []) (lowerMap col) rfl (fun top => by cases top <;> rfl)
      (fun l r h => by
        rw [w₁] at h
        rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩
        exacts [by simp at h, rfl, absurd (congrArg List.length h) (by simp; omega)])
      w₁ w₂]
  -- the upper coupon
  rw [hT₃.planarValue_eq_uprightCoupon hθ hup (fun _ => rfl) b₀ (hmono (by linarith) le_rfl)
      (c₀ := (1 : Fin 2)) (fun q hq => by
        show (D'.plaque (couponOf true) q).2.2 ∈ _
        have := hsq₁ q hq
        exact ⟨by linarith, by linarith⟩)
      (fun c q hq hm => by
        obtain ⟨up, rfl⟩ := exists_couponOf c
        cases up
        · have := hsq₀ q hq; linarith [hm.1, hm.2]
        · rfl)
      k₂ k₃ (Lc := [(col.ribbon (1 : Fin 5), false)])
      (Mc := [(col.ribbon (2 : Fin 5), true), (col.ribbon (3 : Fin 5), true)])
      (Mc' := [(col.ribbon (1 : Fin 5), true), (col.ribbon (4 : Fin 5), true)])
      (Rc := []) (upperMap col) rfl (fun top => by cases top <;> rfl)
      (fun l r h => by
        rw [w₂] at h
        rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩
        exacts [by simp at h, rfl, absurd (congrArg List.length h) (by simp; omega)])
      w₂ w₃]
  -- the cap of the loop
  rw [hT₄.planarValue_eq_turn hθ hup b₁'
      (fun c q hq hm => by
        obtain ⟨up, rfl⟩ := exists_couponOf c
        cases up
        · have := hsq₀ q hq; linarith [hm.1, hm.2]
        · have := hsq₁ q hq; linarith [hm.1, hm.2])
      (hone true fun z hz hm => by
        rcases abs_cases (z - 1 / 2) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at hz
        · exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
            iff_of_true (by linarith [hz.1]) rfl⟩
        · linarith [hz.1, hm.1])
      k₃ hY (by simp [hy, w₃]) (Lc := [])
      (Mc := [(col.ribbon (1 : Fin 5), false), (col.ribbon (1 : Fin 5), true)]) (Mc' := [])
      (Rc := [(col.ribbon (4 : Fin 5), true)]) (.cap true) rfl rfl
      ((admits_genClass_iff _).2 ⟨col.ribbon (1 : Fin 5), rfl, rfl⟩)
      (fun l G r hG h h' _ => by rw [w₃] at h; rw [hy] at h'; exact turnSlot_cap hG h h')
      w₃ hy]
  erw [FramedHom.cval_cup hθ false (col.ribbon (1 : Fin 5)),
    FramedHom.cval_cap hθ true (col.ribbon (1 : Fin 5))]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun φ => (castIso signedObj hx).hom ≫ φ ≫
    (castIso signedObj hy).inv) (slabs_eq_leftPartialTrace θ (col.ribbon (1 : Fin 5))
      (col.ribbon (2 : Fin 5)) (col.ribbon (3 : Fin 5)) _ _ (lowerMap col) (upperMap col))) ?_)
  · simp only [Category.assoc, castIso_inv, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
      Category.id_comp]
    rfl
  · have key : ∀ {A B : C} (hA : A = X) (hB : B = Y) (φ : A ⟶ B)
        (hx' : (axisBoundary X).colWord = [(A, true)])
        (hy' : (axisBoundary Y).colWord = [(B, true)]),
        (castIso signedObj hx').hom ≫ ((ρ_ A).hom ≫ φ ≫ (ρ_ B).inv) ≫
            (castIso signedObj hy').inv =
          (castIso signedObj (colWord_axisBoundary X)).hom ≫ ((ρ_ X).hom ≫ eqToHom hA.symm ≫ φ ≫
            eqToHom hB ≫ (ρ_ Y).inv) ≫ (castIso signedObj (colWord_axisBoundary Y)).inv := by
      rintro A B rfl rfl φ hx' hy'
      simp
    exact key h₀ h₄ _ hx hy

/-- **The value of the pillow** is the left partial trace over the loop of the morphism of the
lower coupon followed by that of the upper one. -/
theorem presentedVal_pillow (hθ : TensorCat.IsRibbon θ)
    {D : Diagram (axisBoundary X) (axisBoundary Y)} (h₀ : col.ribbon (0 : Fin 5) = X)
    (h₄ : col.ribbon (4 : Fin 5) = Y)
    (hD : D.shape = Shape.mk pillowGraph col strand framing fun c q => (1 / 2, curves.square c q)) :
    D.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary Y) =
      eqToHom ((Boundary.evalObj_of_pts_eq_singleton' rfl).trans
        ((Boundary.ptObj_eq_signedObj ((1 / 2, axisY), (1, 0), X, true)).trans h₀.symm)) ≫
      @Pivotal.leftPartialTrace C _ _ (col.ribbon (1 : Fin 5)) ((col.ribbon (1 : Fin 5))ᘁ : C) _
        (TensorCat.twistedPairing θ _) _ _ (lowerMap col ≫ upperMap col) ≫
      eqToHom ((Boundary.evalObj_of_pts_eq_singleton' rfl).trans
        ((Boundary.ptObj_eq_signedObj ((1 / 2, axisY), (1, 0), Y, true)).trans h₄.symm)).symm := by
  obtain ⟨D', hD', hval⟩ := Diagram.exists_planar_presentedVal_eq hθ (isCentred_axisBoundary X)
    (isCentred_axisBoundary Y) (D.ofShape _ hD) curves (isGood_curves h₀ h₄) (fun _ _ => rfl)
    (fun _ _ => rfl) fun r s hs => by
      have h₁ : (framing r s).1 = 1 := Diagram.frontFraming_fst hs (strand_front r hs).2
      refine ⟨lt_of_lt_of_eq one_pos h₁.symm, ?_⟩
      exact Diagram.viewerPart_frontFraming hs (strand_front r hs).2 (strand_front r hs).1
  rw [← D.ofShape_eq _ hD, hval]
  have h := planarValue_curves hθ h₀ h₄ hD'
  rw [planarValue, Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  rw [h, ← cancel_mono (Boundary.evalObjIso (axisBoundary Y)).hom]
  have e := fun Z : C => Boundary.evalObjIso_hom_of_pts_eq_singleton (A := axisBoundary Z)
    (a := ((1 / 2, axisY), (1, 0), Z, true)) rfl
  simp only [← Iso.eq_comp_inv] at e
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e X, e Y]
  simp only [Category.assoc, castIso_inv, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]
  have key : ∀ {E A B B' A' E' Z : C} (p : E = A) (q : A = B) (r : B' = A') (p' : E' = A')
      (φ : B ⟶ B') (ζ : A' ⊗ 𝟙_ C ⟶ Z),
      eqToHom p ≫ (ρ_ A).inv ≫ ((ρ_ A).hom ≫ eqToHom q ≫ φ ≫ eqToHom r ≫ (ρ_ A').inv) ≫ ζ =
        eqToHom (p.trans q) ≫ φ ≫ eqToHom (p'.trans r.symm).symm ≫ eqToHom p' ≫
          (ρ_ A').inv ≫ ζ := by
    rintro E A B B' A' E' Z rfl rfl rfl rfl φ ζ
    simp
  exact key _ _ _ _ _ _

end DefectTQFT.Pillow

end
