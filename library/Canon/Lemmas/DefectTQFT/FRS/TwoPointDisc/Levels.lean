/-
The two-point drawing straightened at the heights between its events.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripShape
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Straight
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Diagram
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Rows
import Canon.Lemmas.RibbonGraph.SectionPlaces
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut

/-!
# The straightened two-point drawing

A slide along the horizontal lines makes the drawing vertical at finitely many heights off its
events, without changing its value, its heights or the order along the lines.  So a row of strokes
at such a height gives a section with the word of that row.

## Main definitions

* `DefectTQFT.TwoPointDisc.cubeLevel`: the height in the cube of a height in the disc.

## Main results

* `DefectTQFT.TwoPointDisc.exists_straightened`: the straightened drawing.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DefectTQFT.FrobeniusNetwork DefectTQFT.FRS
open scoped Topology Manifold

noncomputable section

universe v u

namespace DefectTQFT.TwoPointDisc

/-- The height in the cube over the height `y` of the disc. -/
def cubeLevel (y : ℝ) : ℝ := 1 / 2 - 20 / 11 * y

theorem strictAnti_cubeLevel : StrictAnti cubeLevel := fun x y h => by
  unfold cubeLevel
  linarith

theorem cubeLevel_mem_Icc {y a b : ℝ} :
    cubeLevel y ∈ Icc (cubeLevel b) (cubeLevel a) ↔ y ∈ Icc a b := by
  simp only [mem_Icc, strictAnti_cubeLevel.le_iff_ge]
  exact and_comm

theorem cubeLevel_mem_Ioo {y : ℝ} (h : |y| < 11 / 40) : cubeLevel y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  unfold cubeLevel
  constructor <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (o : Fin 4 → C) (f : o 3 ⊗ o 0 ⟶ o 2) (g : o 2 ⊗ o 1 ⟶ o 3)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
theorem discDiagram_strand_snd (r : Fin 4) (s : ℝ) :
    ((discDiagram o f g).strand r s).2 =
      ((stroke capParam r s).1 + 1 / 2, cubeLevel (strokeHeight r s)) := rfl

/-- **The straightened drawing.** -/
theorem exists_straightened (hθ : TensorCat.IsRibbon θ)
    (hX : (RibbonDiagramB.point (o 0, true)).IsCentred)
    (hY : (RibbonDiagramB.point (o 1, false)).IsCentred) {L : Set ℝ} (hL : L.Finite)
    (hLy : ∀ y ∈ L, |y| < 11 / 40)
    (hLh : ∀ y ∈ L, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, strokeHeight r s = y → deriv (strokeHeight r) s ≠ 0)
    (hLc : ∀ y ∈ L, ∀ c, y ∉ Icc (squareHeight c - 1 / 200) (squareHeight c + 1 / 200)) :
    ∃ (P : PlanarCurves discGraph)
      (E : Diagram (RibbonDiagramB.point (o 0, true)) (RibbonDiagramB.point (o 1, false)))
      (hE : E.shape = P.shape (discColouring o f g)),
      let D' := E.ofShape _ hE
      IsUprightDiagram D' ∧ D'.IsPlanarFramed ∧
      D'.presentedVal hθ hX hY = (discDiagram o f g).presentedVal hθ hX hY ∧
      (∀ r, P.height r = fun s => cubeLevel (strokeHeight r s)) ∧
      (∀ c, ∀ q ∈ unitSquare, (P.square c q).2 = cubeLevel (squarePt c q).2) ∧
      ∀ y ∈ L, D'.toSurface.IsCut (cubeLevel y) ∧
        ∀ {n : ℕ} (w : Fin n → Fin 4 × Bool), IsRow y w →
          ∃ W : Boundary C, W.IsCentred ∧
            W.toSurface.IsSection D'.toSurface.figure (cubeLevel y) ∧
            W.colWord = List.ofFn (fun k => (o (w k).1, (w k).2)) ∧
            ∀ (top : Bool) (i : Fin W.colWord.length), ∃ a, edgePoints W top i = (a, level top) ∧
              ∀ k : Fin n, k.1 = i.1 → ∃ u ∈ Icc (0 : ℝ) 1,
                (P.curve (w k).1 u) = (a, cubeLevel y) := by
  set D := discDiagram o f g with hD
  have hup := isUpright_discDiagram o f g
  obtain ⟨P₀, h₀, hcurve, -⟩ := exists_isRedrawing hup hθ hX hY
  have hh0 : ∀ r, P₀.height r = fun s => cubeLevel (strokeHeight r s) := fun r => funext fun s =>
    congrArg Prod.snd ((hcurve r s).trans (discDiagram_strand_snd o f g r s))
  have hcube : (fun y => cubeLevel y) = cubeLevel := rfl
  have hdh : ∀ r s, deriv (P₀.height r) s = -(20 / 11) * deriv (strokeHeight r) s := fun r s => by
    rw [hh0]
    exact ((((contDiff_strokeHeight r).differentiable (by simp) s).hasDerivAt.const_mul
      (20 / 11)).const_sub (1 / 2)).deriv.trans (neg_mul _ _).symm
  -- the squares of the redrawing
  obtain ⟨a0, a1, a2, a3⟩ := stroke_zero (L := capParam) capParam_mem.1.le
  obtain ⟨b0, b1, b2, b3⟩ := stroke_one (L := capParam) (by linarith [capParam_mem.1])
  have hends : ∀ c top, ∃ r e, (r, e) ∈ discLegs c top ∧
      strokeHeight r (level e) = squareHeight c + (1 - 2 * level top) / 200 := by
    intro c top
    rcases fin_two_eq c with rfl | rfl <;> cases top
    · exact ⟨3, true, by simp [discLegs], by simp [strokeHeight, level, b3, squarePt]⟩
    · exact ⟨2, false, by simp [discLegs], by simp [strokeHeight, level, a2, squarePt]⟩
    · exact ⟨2, true, by simp [discLegs], by simp [strokeHeight, level, b2, squarePt]⟩
    · exact ⟨3, false, by simp [discLegs], by simp [strokeHeight, level, a3, squarePt]⟩
  have hbase : ∀ c top, P₀.low c + P₀.high c * level top =
      cubeLevel (squareHeight c + (1 - 2 * level top) / 200) := by
    intro c top
    obtain ⟨r, e, hre, hh⟩ := hends c top
    obtain ⟨xs, -, -, hF⟩ := h₀.isGood.attached c top
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hre
    have hl := hF.get (i := i.1) i.2 (hF.length_eq ▸ i.2)
    have e1 := congrArg Prod.snd hl.1
    simp only [List.get_eq_getElem] at e1 hi
    erw [hi] at e1
    rw [← hh]
    exact e1.symm.trans (congrFun (hh0 r) (level e))
  have hsq0 : ∀ c x, P₀.low c + P₀.high c * x =
      cubeLevel (squareHeight c + (1 - 2 * x) / 200) := fun c x => by
    have e0 := hbase c false
    have e1 := hbase c true
    simp only [level, Bool.false_eq_true, if_true, if_false] at e0 e1
    simp only [cubeLevel] at e0 e1 ⊢
    linear_combination (1 - x) * e0 + x * e1
  have hspan : ∀ c, P₀.span c = Icc (cubeLevel (squareHeight c + 1 / 200))
      (cubeLevel (squareHeight c - 1 / 200)) := fun c => by
    have e0 := hsq0 c 0
    have e1 := hsq0 c 1
    rw [mul_zero, add_zero] at e0
    rw [mul_one] at e1
    rw [PlanarCurves.span, e1, e0]
    norm_num [sub_eq_add_neg]
  -- general position
  obtain ⟨c₀, hc₀, -, -, -, -, sU, sA, sB, ⟨hU, hU'⟩, hB, hA, hclass, hnU, hnA, hnB⟩ := exists_rows
  have hU0 := hc₀.1.trans hU
  have hmem : ∀ (r : Fin 4) (s : ℝ), (r, s) ∈ P₀.horizontals →
      (r = 1 ∧ s = sU) ∨ (r = 3 ∧ s = sA) ∨ (r = 3 ∧ s = sB) := fun r s hx => hclass r s hx.1 (by
    have := hdh r s
    rw [hx.2] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have hsep : P₀.IsSeparated := by
    refine ⟨fun ⟨r, s⟩ hx => ?_, fun ⟨r, s⟩ hx ⟨r', s'⟩ hx' he => ?_, fun ⟨r, s⟩ hx c hc => ?_,
      fun c c' hne => ?_⟩
    · rw [show deriv (P₀.height r) = fun s => -(20 / 11) * deriv (strokeHeight r) s from
        funext fun s => hdh r s, deriv_const_mul_field]
      refine mul_ne_zero (by norm_num) ?_
      rcases hmem r s hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hnU, hnA, hnB]
    · simp only [hh0, strictAnti_cubeLevel.injective.eq_iff] at he
      rcases hmem r s hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hmem r' s' hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | rfl | linarith
    · simp only [hspan, hh0, cubeLevel_mem_Icc] at hc
      rcases hmem r s hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases fin_two_eq c with rfl | rfl <;> simp [squareHeight] at hc <;>
        linarith [hc.1, hc.2]
    · rw [hspan, hspan, disjoint_left]
      intro v h1 h2
      rcases fin_two_eq c with rfl | rfl <;> rcases fin_two_eq c' with rfl | rfl <;>
        first
          | exact absurd rfl hne
          | (simp [squareHeight, cubeLevel] at h1 h2; linarith [h1.1, h1.2, h2.1, h2.2])
  obtain ⟨P, hP, -, hstr, hspan', hheight, S, hS, hSc, -, -, hSq, -⟩ :=
    exists_isStraightAt h₀ hsep (hL.image cubeLevel)
      (by rintro _ ⟨y, hy, rfl⟩; exact cubeLevel_mem_Ioo (hLy y hy))
      (by
        rintro x hx ⟨y, hy, he⟩
        rw [hh0] at he
        refine hLh y hy x.1 x.2 hx.1 (strictAnti_cubeLevel.injective he).symm ?_
        have := hdh x.1 x.2
        rw [hx.2] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (by norm_num))
      (by
        rintro c _ ⟨y, hy, rfl⟩
        rw [hspan, cubeLevel_mem_Icc]
        exact hLc y hy c)
  obtain ⟨E, hE, hnet, hfr⟩ := hP.exists_upright hup
  have hPh : ∀ r, P.height r = fun s => cubeLevel (strokeHeight r s) := fun r =>
    (hheight r).trans (hh0 r)
  have hPsq : ∀ c, ∀ q ∈ unitSquare, (P.square c q).2 = cubeLevel (squarePt c q).2 := fun c q _ =>
    (hSq c q).trans (hsq0 c q.2)
  refine ⟨P, E, hE, hnet, hfr,
    (congrArg (fun d => Diagram.presentedVal hθ d hX hY) (E.ofShape_eq _ hE)).trans
      (hP.value E hE), hPh, hPsq,
    fun y hy => ?_⟩
  have ht := cubeLevel_mem_Ioo (hLy y hy)
  obtain ⟨hzc, hzs⟩ := hstr _ (mem_image_of_mem cubeLevel hy)
  have hlev : (E.ofShape _ hE).toSurface.IsStraightLevel (cubeLevel y) :=
    { avoid := fun c q hq e => hzc c (by
        rw [← show P.low c + P.high c * q.2 = cubeLevel y from e]
        exact ⟨by nlinarith [hP.isGood.high_pos c, hq.2.1],
          by nlinarith [hP.isGood.high_pos c, hq.2.2]⟩)
      speed_ne := fun r s hs e => (hzs r s hs e).1
      straight := fun r s hs e => (hzs r s hs e).2.mono fun u hu => ⟨Prod.ext rfl hu, rfl, rfl⟩ }
  refine ⟨hlev.isCut (Ioo_subset_Icc_self ht), fun {n} w hw => ?_⟩
  obtain ⟨s, hs, hmono, hsign, hall⟩ := hw
  have hpt : ∀ k, P.curve (w k).1 (s k) = ((P.curve (w k).1 (s k)).1, cubeLevel y) := fun k =>
    Prod.ext rfl ((congrFun (hPh (w k).1) (s k)).trans (by rw [(hs k).2]))
  have ha : StrictMono fun k => (P.curve (w k).1 (s k)).1 := fun i j hij => by
    have e : ∀ k, P₀.curve (w k).1 (s k) =
        ((stroke capParam (w k).1 (s k)).1 + 1 / 2, cubeLevel y) := fun k =>
      ((hcurve _ _).trans (discDiagram_strand_snd o f g _ _)).trans (by rw [(hs k).2])
    show (P.curve _ _).1 < (P.curve _ _).1
    refine lt_of_eq_of_lt (hSc _ _) (lt_of_lt_of_eq ?_ (hSc _ _).symm)
    rw [e, e]
    have h := hmono hij
    simp only at h
    exact hS _ (by linarith : _ < _)
  have hε : ∀ k, (w k).2 = if 0 < deriv (P.height (w k).1) (s k) then discGraph.dir (w k).1
      else !discGraph.dir (w k).1 := fun k => by
    rw [show deriv (P.height (w k).1) (s k) =
        -(20 / 11) * deriv (strokeHeight (w k).1) (s k) from
      (congrArg (deriv · (s k)) (hheight _)).trans (hdh _ _)]
    have h := hsign k
    cases hb : (w k).2 <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h
    · rw [if_neg (by linarith)]
      rfl
    · rw [if_pos (by linarith)]
  obtain ⟨ha', hsec⟩ := Diagram.exists_isSection_places (D := E.ofShape _ hE)
    (fun _ _ _ => ⟨rfl, rfl⟩) ht hlev (fun k => (w k).1) s _ (fun k => (w k).2)
    (fun k => ⟨(hs k).1, hpt k⟩)
    (fun r u hu he => hall r u hu (strictAnti_cubeLevel.injective
      ((congrFun (hPh r) u).symm.trans he)))
    hε ha
  refine ⟨_, isCentred_placeBoundary _ _ _ _, hsec, colWord_placeBoundary _ _ _ _ ha,
    fun top i => ?_⟩
  have hi : i.1 < n := i.2.trans_eq
    ((congrArg List.length (colWord_placeBoundary _ _ _ _ ha)).trans List.length_ofFn)
  refine ⟨(P.curve (w ⟨i, hi⟩).1 (s ⟨i, hi⟩)).1, ?_, fun k hk => ?_⟩
  · rw [edgePoints]
    congr 1
    simp [pointList_placeBoundary _ _ _ _ ha]
  · obtain rfl : k = ⟨i, hi⟩ := Fin.ext hk
    exact ⟨s ⟨i, hi⟩, (hs _).1, hpt _⟩

end DefectTQFT.TwoPointDisc

end
