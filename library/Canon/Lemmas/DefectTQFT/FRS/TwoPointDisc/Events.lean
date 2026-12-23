/-
The events of the straightened two-point drawing.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Levels
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Pieces

/-!
# The events of the straightened drawing

A drawing that keeps the heights of the two-point drawing has its horizontal points and squares at
the same heights.  Below the lowest turn of the loop its trace joins the crossing of the upper leg
to the top, which tells the cap of the loop from one between the loop and the leg.

## Main results

* `DefectTQFT.TwoPointDisc.hasOneHorizontalBetween_straightened`: one horizontal point.
* `DefectTQFT.TwoPointDisc.eq_of_mem_colourings_upperLeg`: the joined points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open DefectTQFT.FrobeniusNetwork DefectTQFT.FRS

noncomputable section

universe v u

namespace DefectTQFT.TwoPointDisc

/-- The strokes are not horizontal at the heights of rows. -/
theorem IsRow.deriv_ne_zero {y : ℝ} {n : ℕ} {w : Fin n → Fin 4 × Bool} (h : IsRow y w) (r : Fin 4)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (he : strokeHeight r s = y) :
    deriv (strokeHeight r) s ≠ 0 := by
  obtain ⟨t, -, -, hsign, hall⟩ := h
  obtain ⟨k, rfl, rfl⟩ := hall r s hs he
  have := hsign k
  cases hb : (w k).2 <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at this <;>
    linarith

/-- A stroke that meets the height of a row once stays below it up to there if it starts below. -/
theorem IsRow.strokeHeight_le {y : ℝ} {n : ℕ} {w : Fin n → Fin 4 × Bool} (h : IsRow y w)
    {r : Fin 4} (hr : ∀ k l, (w k).1 = r → (w l).1 = r → k = l) (h0 : strokeHeight r 0 < y)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hyu : strokeHeight r u = y) {s : ℝ} (hs : s ∈ Icc 0 u) :
    strokeHeight r s ≤ y := by
  by_contra hlt
  obtain ⟨v, hv, hvy⟩ := intermediate_value_Icc hs.1
    (contDiff_strokeHeight r).continuous.continuousOn ⟨h0.le, (not_le.1 hlt).le⟩
  obtain ⟨t, -, -, -, hall⟩ := h
  obtain ⟨k, hk, rfl⟩ := hall r v ⟨hv.1, hv.2.trans (hs.2.trans hu.2)⟩ hvy
  obtain ⟨l, hl, rfl⟩ := hall r u hu hyu
  rw [hr l k hl.symm hk.symm] at hs
  obtain rfl : s = t k := le_antisymm hs.2 hv.2
  exact hlt hvy.le

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {o : Fin 4 → C} {f : o 3 ⊗ o 0 ⟶ o 2} {g : o 2 ⊗ o 1 ⟶ o 3} {P : PlanarCurves discGraph}
  {E : Diagram (RibbonDiagramB.point (o 0, true)) (RibbonDiagramB.point (o 1, false))}
  (hE : E.shape = P.shape (discColouring o f g))
  (hPh : ∀ r, P.height r = fun s => cubeLevel (strokeHeight r s))

include hPh in
/-- The heights of a straightened drawing. -/
theorem height_straightened (r : Fin 4) (s : ℝ) :
    ((E.ofShape _ hE).strand r s).2.2 = cubeLevel (strokeHeight r s) :=
  congrFun (hPh r) s

include hPh in
/-- The derivatives of the heights of a straightened drawing. -/
theorem deriv_height_straightened (r : Fin 4) :
    deriv (P.height r) = fun s => -(20 / 11) * deriv (strokeHeight r) s := funext fun s => by
  rw [hPh]
  exact ((((contDiff_strokeHeight r).differentiable (by simp) s).hasDerivAt.const_mul
    (20 / 11)).const_sub (1 / 2)).deriv.trans (neg_mul _ _).symm

include hPh in
/-- The horizontal points of a straightened drawing are those of the strokes. -/
theorem deriv_strokeHeight_eq_zero (r : Fin 4) {s : ℝ}
    (h : (deriv ((E.ofShape _ hE).strand r) s).2.2 = 0) : deriv (strokeHeight r) s = 0 := by
  have e : (deriv ((E.ofShape _ hE).strand r) s).2.2 = deriv (P.height r) s :=
    (hasDerivAt_ribbonHeight (D := E.ofShape _ hE) r s).deriv.symm
  rw [e, deriv_height_straightened hPh] at h
  exact (mul_eq_zero.1 h).resolve_left (by norm_num)

include hPh in
/-- **One horizontal point** of the straightened drawing between two heights. -/
theorem hasOneHorizontalBetween_straightened {y₁ y₂ : ℝ} (r₀ : Fin 4) (s₀ : ℝ)
    (hn : deriv (deriv (strokeHeight r₀)) s₀ ≠ 0)
    (honly : ∀ r : Fin 4, ∀ s ∈ Icc (0 : ℝ) 1, deriv (strokeHeight r) s = 0 →
      strokeHeight r s ∈ Icc y₂ y₁ → (r = r₀ ∧ s = s₀) ∧ strokeHeight r s ∈ Ioo y₂ y₁) :
    HasOneHorizontalBetween (E.ofShape _ hE) (cubeLevel y₁) (cubeLevel y₂) := by
  intro r s hs hmem h0
  erw [height_straightened hE hPh r, cubeLevel_mem_Icc] at hmem
  obtain ⟨⟨rfl, rfl⟩, h₂, h₁⟩ := honly r s hs (deriv_strokeHeight_eq_zero hE hPh r h0) hmem
  refine ⟨?_, ?_, fun r' s' hs' hm' h0' => ?_⟩
  · erw [height_straightened hE hPh r]
    exact ⟨strictAnti_cubeLevel h₁, strictAnti_cubeLevel h₂⟩
  · show iteratedDeriv 2 (P.height r) s ≠ 0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    erw [deriv_height_straightened hPh r, deriv_const_mul_field]
    exact mul_ne_zero (by norm_num) hn
  · erw [height_straightened hE hPh r', cubeLevel_mem_Icc] at hm'
    exact (honly r' s' hs' (deriv_strokeHeight_eq_zero hE hPh r' h0') hm').1

include hE hPh in
/-- The loop stays strictly inside the cube. -/
theorem abs_strokeHeight_three_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |strokeHeight 3 s| < 11 / 40 := by
  have h2 := ((E.ofShape _ hE).strand_mem_openCube (3 : Fin 4) s hs fun e he _ =>
    absurd ((isFree_discGraph (3 : Fin 4) e).1 he).1 (by decide)).2
  erw [height_straightened hE hPh (3 : Fin 4) s] at h2
  simp only [mem_Ioo, cubeLevel] at h2
  rw [abs_lt]
  constructor <;> linarith [h2.1, h2.2]

/-- The squares of a straightened drawing are at the heights of the drawing. -/
theorem exists_height_square
    (hPsq : ∀ c, ∀ q ∈ unitSquare, (P.square c q).2 = cubeLevel (squarePt c q).2)
    (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ y, ((E.ofShape _ hE).plaque c q).2.2 = cubeLevel y ∧
      squareHeight c - 1 / 200 ≤ y ∧ y ≤ squareHeight c + 1 / 200 :=
  ⟨(squarePt c q).2, hPsq c q hq, by simp only [squarePt]; linarith [hq.2.2],
    by simp only [squarePt]; linarith [hq.2.1]⟩

include hPh in
/-- **The upper leg joins its crossing to the top** in the piece below the lowest turn. -/
theorem eq_of_mem_colourings_upperLeg {W Y : Boundary C} {T : Diagram W Y} {y : ℝ}
    (hy : -(11 / 40) < y) (hT : IsPiece T (E.ofShape _ hE) (cubeLevel y) (cubeLevel (-(11 / 40))))
    (hsep : CouponsSeparated (E.ofShape _ hE) (cubeLevel y) (cubeLevel (-(11 / 40))))
    {n : ℕ} {w : Fin n → Fin 4 × Bool} (hrow : IsRow y w)
    (h1 : ∀ k l, (w k).1 = 1 → (w l).1 = 1 → k = l)
    {i : Fin W.colWord.length} {j : Fin Y.colWord.length} {a : ℝ}
    (hi : edgePoints W false i = (a, 0)) (hj : edgePoints Y true j = (1 / 2, 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hPu : P.curve (1 : Fin 4) u = (a, cubeLevel y))
    {h : Fin W.colWord.length → Bool} {t : Fin Y.colWord.length → Bool}
    {F : planarTrace T → Bool}
    (hF : F ∈ colourings (planarTrace T) (Sum.elim (edgePoints W false) (edgePoints Y true))
      (Sum.elim h t)) : h i = t j := by
  obtain ⟨⟨-, e1, -, -⟩, -⟩ := strokeHeight_ends
  have hyu : strokeHeight 1 u = y := strictAnti_cubeLevel.injective
    ((height_straightened hE hPh (1 : Fin 4) u).symm.trans (congrArg Prod.snd hPu))
  set K := (fun s => scaleTrace (cubeLevel y) (cubeLevel (-(11 / 40)))
    (P.curve (1 : Fin 4) s)) '' Icc 0 u with hKdef
  have hK : K ⊆ planarTrace T := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hT.planarTrace_eq hsep]
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu.2⟩
    refine mem_image_of_mem _ ⟨Or.inl (mem_iUnion.2 ⟨(1 : Fin 4), s, hs1, rfl⟩), ?_⟩
    show ((E.ofShape _ hE).strand (1 : Fin 4) s).2.2 ∈ Icc (cubeLevel y) (cubeLevel (-(11 / 40)))
    erw [height_straightened hE hPh (1 : Fin 4) s]
    rw [cubeLevel_mem_Icc]
    refine ⟨?_, hrow.strokeHeight_le h1 (by rw [e1]; linarith) hu hyu hs⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact e1.ge
    · have h2 := ((E.ofShape _ hE).strand_mem_openCube (1 : Fin 4) s hs1 fun e he h => by
        obtain ⟨-, rfl⟩ := (isFree_discGraph (1 : Fin 4) e).1 he
        simp [level] at h
        linarith).2
      erw [height_straightened hE hPh (1 : Fin 4) s] at h2
      simp only [mem_Ioo, cubeLevel] at h2
      linarith [h2.2]
  have hKc : _root_.IsPreconnected K := isPreconnected_Icc.image _ (by
    have hc : Continuous (P.curve (1 : Fin 4)) :=
      ((E.ofShape _ hE).strand_contDiff (1 : Fin 4)).continuous.snd
    exact (hc.fst.prodMk ((hc.snd.sub continuous_const).div_const _)).continuousOn)
  refine eq_of_mem_colourings hF hKc hK (i := Sum.inl i) (j := Sum.inr j) ?_ ?_
  · exact ⟨u, right_mem_Icc.2 hu.1, by simp [hi, hPu, scaleTrace]⟩
  · refine ⟨0, left_mem_Icc.2 hu.1, ?_⟩
    obtain ⟨top, p, hp, -, -, hv, -⟩ :=
      (E.ofShape _ hE).free_end ((1 : Fin 4), false) ((isFree_discGraph _ _).2 ⟨by decide, rfl⟩)
    have hp1 : p.1 = (1 / 2, 1 / 2) := by cases top <;> exact congrArg Prod.fst hp
    have hx0 : (P.curve (1 : Fin 4) 0).1 = 1 / 2 :=
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hv).trans (congrArg Prod.snd hp1)
    have hy0 : (P.curve (1 : Fin 4) 0).2 = cubeLevel (-(11 / 40)) :=
      (height_straightened hE hPh (1 : Fin 4) 0).trans (by rw [e1])
    rw [Sum.elim_inr, hj]
    exact Prod.ext hx0 (by
      simp only [scaleTrace, hy0]
      exact div_self (sub_pos.2 (strictAnti_cubeLevel hy)).ne')

end DefectTQFT.TwoPointDisc

end
