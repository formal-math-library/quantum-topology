/-
The drawing of the pillow straightened at its rows.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowRows
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.PlaceWord
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Straight
import Canon.Lemmas.RibbonGraph.SectionPlaces
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut

/-!
# The straightened drawing of the pillow

A slide along the horizontal lines makes the planar drawing of the pillow vertical at its three
rows without changing its value, its heights or the order along the lines.  So each row is the
word of a section.

## Main results

* `DefectTQFT.Pillow.exists_straightened`: the straightened drawing.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DefectTQFT.FrobeniusNetwork DefectTQFT.FRS
open scoped Topology ContDiff

universe v u

noncomputable section

namespace DefectTQFT.Pillow

theorem iteratedDeriv_two_eq (f : ℝ → ℝ) (s : ℝ) :
    iteratedDeriv 2 f s = deriv (deriv f) s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

theorem hasDerivAt_height (r : Fin 5) (s : ℝ) :
    HasDerivAt (curves.height r) (deriv (strand r) s).2.2 s :=
  (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
    ((contDiff_strand r).differentiable (by simp) s).hasDerivAt) :)

/-- The heights of the coupons. -/
theorem curves_span (up : Bool) {z : ℝ} (hz : z ∈ curves.span (couponOf up)) :
    outward up * (z - 1 / 2) ∈ Icc (19 / (160 * cubeLevel)) (21 / (160 * cubeLevel)) := by
  have h : (0 : ℝ) < cubeLevel := by norm_num [cubeLevel]
  have e : cubeLevel⁻¹ * 80⁻¹ = 2 / (160 * cubeLevel) := by
    field_simp
    ring
  have e' : 21 / (160 * cubeLevel) = 19 / (160 * cubeLevel) + 2 / (160 * cubeLevel) := by ring
  cases up <;> simp [PlanarCurves.span, curves, couponOf, couponLevel, couponHeight, outward]
      at hz ⊢ <;>
    constructor <;> linarith [hz.1, hz.2]

theorem rowLevel_sub (up : Bool) :
    rowLevel up - 1 / 2 = outward up * (7 / (50 * cubeLevel)) := by
  rw [rowLevel]
  ring

theorem row_bounds :
    19 / (160 * cubeLevel) < 21 / (160 * cubeLevel) ∧
      21 / (160 * cubeLevel) < 7 / (50 * cubeLevel) ∧
      7 / (50 * cubeLevel) < 3 / (20 * cubeLevel) ∧ 3 / (20 * cubeLevel) < 1 / 2 ∧
      0 < 19 / (160 * cubeLevel) := by
  norm_num [cubeLevel]

/-- The three heights of the rows. -/
theorem rowLevels_mem {z : ℝ} (hz : z ∈ ({rowLevel false, 1 / 2, rowLevel true} : Set ℝ)) :
    z ∈ Ioo (0 : ℝ) 1 ∧ |z - 1 / 2| ≤ 7 / (50 * cubeLevel) ∧
      (z = 1 / 2 ∨ |z - 1 / 2| = 7 / (50 * cubeLevel)) := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := row_bounds
  have hrow : ∀ up, rowLevel up ∈ Ioo (0 : ℝ) 1 ∧
      |rowLevel up - 1 / 2| = 7 / (50 * cubeLevel) := fun up => by
    have hp : (0 : ℝ) < 7 / (50 * cubeLevel) := by linarith
    have e := rowLevel_sub up
    refine ⟨?_, ?_⟩
    · cases up <;> simp [outward] at e <;> constructor <;> linarith
    · rw [e, abs_mul, abs_of_pos hp]
      cases up <;> simp [outward]
  rcases hz with rfl | rfl | rfl
  · exact ⟨(hrow _).1, (hrow _).2.le, Or.inr (hrow _).2⟩
  · refine ⟨by norm_num, ?_, Or.inl rfl⟩
    rw [sub_self, abs_zero]
    linarith
  · exact ⟨(hrow _).1, (hrow _).2.le, Or.inr (hrow _).2⟩

/-- The horizontal points of the drawing. -/
theorem horizontals_far {x : Fin 5 × ℝ} (hx : x ∈ curves.horizontals) :
    x.1 = 1 ∧ x.2 ∈ Ioo (0 : ℝ) 1 ∧ iteratedDeriv 2 (curves.height x.1) x.2 ≠ 0 ∧
      |curves.height x.1 x.2 - 1 / 2| ∈ Ioo (3 / (20 * cubeLevel)) (1 / 2) :=
  strand_horizontal x.1 hx.1 ((hasDerivAt_height x.1 x.2).deriv.symm.trans hx.2)

theorem isSeparated_curves : curves.IsSeparated := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := row_bounds
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx c hc => ?_, fun c c' hne => ?_⟩
  · rw [← iteratedDeriv_two_eq]
    exact (horizontals_far hx).2.2.1
  · obtain ⟨h₁, h₂⟩ := strand_horizontal_unique hx.1 hy.1
      ((hasDerivAt_height _ _).deriv.symm.trans hx.2)
      ((hasDerivAt_height _ _).deriv.symm.trans hy.2)
      (Iff.of_eq (congrArg (fun z => (1 / 2 : ℝ) < z) e))
    exact Prod.ext h₁.symm h₂.symm
  · obtain ⟨up, rfl⟩ := exists_couponOf c
    have h := curves_span up hc
    have hfar := (horizontals_far hx).2.2.2.1
    cases up <;> simp [outward] at h <;>
      rcases abs_cases (curves.height x.1 x.2 - 1 / 2) with ⟨ea, -⟩ | ⟨ea, -⟩ <;>
      rw [ea] at hfar <;> linarith [h.1, h.2]
  · rw [Set.disjoint_left]
    intro z h₁ h₂
    obtain ⟨up, rfl⟩ := exists_couponOf c
    obtain ⟨up', rfl⟩ := exists_couponOf c'
    have k₁ := curves_span up h₁
    have k₂ := curves_span up' h₂
    cases up <;> cases up' <;> first
      | exact absurd rfl hne
      | (simp [outward] at k₁ k₂; linarith [k₁.1, k₁.2, k₂.1, k₂.2])

/-- The squares of the coupons run from left to right. -/
theorem across_lt (c : Fin 2) : curves.across c (0, 0) < curves.across c (1, 0) := by
  show (_ : ℝ) / _ < _ / _
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  apply div_lt_div_of_pos_right _ (by norm_num)
  linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {col : pillowGraph.Colouring C} {X Y : C}
  {D : Diagram (axisBoundary X) (axisBoundary Y)}

/-- The planar drawing of the pillow is upright. -/
theorem isUpright_curves (hD : D.shape = curves.shape col) :
    IsUprightDiagram (D.ofShape _ hD) where
  annular _ := rfl
  ends r e c top h := by
    obtain ⟨up, j, -, -, hb⟩ := exists_leg c top (r, e) h
    exact (Prod.mk.inj hb).2
  inPlane _ _ _ := ⟨rfl, one_pos⟩
  upright c := by
    refine ⟨curves.across c (0, 0), curves.across c (1, 0), curves.low c,
      curves.low c + curves.high c, across_lt c, ?_, fun q _ => ?_⟩
    · show (_ : ℝ) < _ + couponHeight
      have : 0 < couponHeight := by norm_num [couponHeight, cubeLevel]
      linarith
    · show ((1 / 2 : ℝ), curves.square c q) = _
      simp only [PlanarCurves.square, curves]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
  legs_ne c := ⟨true, by
    obtain ⟨up, rfl⟩ := exists_couponOf c
    cases up <;> exact List.cons_ne_nil _ _⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The planar drawing is its own redrawing. -/
theorem isRedrawing_curves (hθ : TensorCat.IsRibbon θ) (h₀ : col.ribbon (0 : Fin 5) = X)
    (h₄ : col.ribbon (4 : Fin 5) = Y) (hD : D.shape = curves.shape col) :
    IsRedrawing hθ (isCentred_axisBoundary X) (isCentred_axisBoundary Y) (D.ofShape _ hD)
      curves where
  isGood := isGood_curves h₀ h₄
  across c := ⟨curves.across c (0, 0), curves.across c (1, 0), across_lt c, fun q => by
    simp only [curves]
    ring⟩
  value E hE := by
    rw [← E.ofShape_eq _ hE]
    rfl
  count g := rfl

/-- **The straightened drawing of the pillow.** -/
theorem exists_straightened (hθ : TensorCat.IsRibbon θ) (h₀ : col.ribbon (0 : Fin 5) = X)
    (h₄ : col.ribbon (4 : Fin 5) = Y) (hD : D.shape = curves.shape col) :
    ∃ (P : PlanarCurves pillowGraph) (E : Diagram (axisBoundary X) (axisBoundary Y))
      (hE : E.shape = P.shape col),
      let D' := E.ofShape _ hE
      IsUprightDiagram D' ∧
      D'.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary Y) =
        D.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary Y) ∧
      (∀ r, P.height r = curves.height r) ∧
      (∀ c q, (P.square c q).2 = (curves.square c q).2) ∧
      ∀ z ∈ ({rowLevel false, 1 / 2, rowLevel true} : Set ℝ), D'.toSurface.IsCut z ∧
        ∀ {n : ℕ} (w : Fin n → Fin 5 × Bool), IsRow z w →
          ∃ W : Boundary C, W.IsCentred ∧ W.toSurface.IsSection D'.toSurface.figure z ∧
            W.colWord = List.ofFn fun k => (col.ribbon (w k).1, (w k).2) := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := row_bounds
  set L : Set ℝ := {rowLevel false, 1 / 2, rowLevel true}
  have hup := isUpright_curves hD
  obtain ⟨P, hP, -, hstr, -, hheight, S, hS, hSc, -, -, hSq, -⟩ :=
    exists_isStraightAt (isRedrawing_curves hθ h₀ h₄ hD) isSeparated_curves
      (L := L) (toFinite _) (fun z hz => (rowLevels_mem hz).1)
      (fun x hx hmem => absurd ((horizontals_far hx).2.2.2.1.trans_le (rowLevels_mem hmem).2.1)
        (not_lt.2 b₃.le))
      (fun c z hz hc => by
        obtain ⟨up, hup⟩ := exists_couponOf c
        subst hup
        have h := curves_span up hc
        rcases (rowLevels_mem hz).2.2 with rfl | he
        · rw [sub_self, mul_zero] at h
          linarith [h.1]
        · cases up <;> simp [outward] at h <;>
            rcases abs_cases (z - 1 / 2) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at he <;>
            linarith [h.1, h.2])
  obtain ⟨E, hE, hnet, -⟩ := hP.exists_upright hup
  refine ⟨P, E, hE, hnet, (congrArg (fun d => Diagram.presentedVal hθ d
      (isCentred_axisBoundary X) (isCentred_axisBoundary Y)) (E.ofShape_eq _ hE)).trans
        ((hP.value E hE).trans (congrArg (fun d => Diagram.presentedVal hθ d
          (isCentred_axisBoundary X) (isCentred_axisBoundary Y)) (D.ofShape_eq _ hD))),
    hheight, hSq, fun z hz => ?_⟩
  have ht := (rowLevels_mem hz).1
  obtain ⟨hzc, hzs⟩ := hstr z hz
  have hlev : (E.ofShape _ hE).toSurface.IsStraightLevel z :=
    { avoid := fun c q hq e => hzc c (by
        rw [← show P.low c + P.high c * q.2 = z from e]
        exact ⟨by nlinarith [hP.isGood.high_pos c, hq.2.1],
          by nlinarith [hP.isGood.high_pos c, hq.2.2]⟩)
      speed_ne := fun r s hs e => (hzs r s hs e).1
      straight := fun r s hs e => (hzs r s hs e).2.mono fun u hu => ⟨Prod.ext rfl hu, rfl, rfl⟩ }
  refine ⟨hlev.isCut (Ioo_subset_Icc_self ht), fun {n} w hw => ?_⟩
  obtain ⟨s, hs, hmono, hall⟩ := hw
  have hpt : ∀ k, P.curve (w k).1 (s k) = ((P.curve (w k).1 (s k)).1, z) := fun k =>
    Prod.ext rfl ((congrFun (hheight (w k).1) (s k)).trans (hs k).2.1)
  have ha : StrictMono fun k => (P.curve (w k).1 (s k)).1 := fun i j hij => by
    show (P.curve _ _).1 < (P.curve _ _).1
    refine lt_of_eq_of_lt (hSc _ _) (lt_of_lt_of_eq ?_ (hSc _ _).symm)
    rw [show curves.curve (w i).1 (s i) = ((strand (w i).1 (s i)).2.1, z) from
        Prod.ext rfl (hs i).2.1,
      show curves.curve (w j).1 (s j) = ((strand (w j).1 (s j)).2.1, z) from
        Prod.ext rfl (hs j).2.1]
    exact hS z (hmono hij)
  have hε : ∀ k, (w k).2 = if 0 < deriv (P.height (w k).1) (s k) then pillowGraph.dir (w k).1
      else !pillowGraph.dir (w k).1 := fun k => by
    rw [show deriv (P.height (w k).1) (s k) = (deriv (strand (w k).1) (s k)).2.2 from
      (congrArg (deriv · (s k)) (hheight _)).trans (hasDerivAt_height _ _).deriv]
    have h := (hs k).2.2
    cases hb : (w k).2 <;> rw [hb] at h <;> simp [outward] at h
    · rw [if_neg h.le.not_gt]
      rfl
    · rw [if_pos h]
      rfl
  obtain ⟨ha', hsec⟩ := Diagram.exists_isSection_places (D := E.ofShape _ hE)
    (fun _ _ _ => ⟨rfl, rfl⟩) ht hlev (fun k => (w k).1) s _ (fun k => (w k).2)
    (fun k => ⟨(hs k).1, hpt k⟩)
    (fun r u hu he => hall r u hu ((congrFun (hheight r) u).symm.trans he))
    hε ha
  exact ⟨_, isCentred_placeBoundary _ _ _ _, hsec, colWord_placeBoundary _ _ _ _ ha⟩

end DefectTQFT.Pillow

end
