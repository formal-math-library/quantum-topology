/-
The straight arc with one coupon in the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Rays
import Canon.Lemmas.LatticeConjectures.Skein.Loop.StraightCoupon

/-!
# The arc in the cube

The part `|y| ≤ 11/40` of the straight arc over the disc, in the plane of the centres of the cube:
a coupon of width `δ` with one straight leg on each base, whose value is its colour.

## Main definitions

* `DefectTQFT.TwoPointDisc.arcDiagram`: the diagram.

## Main results

* `DefectTQFT.TwoPointDisc.presentedVal_arcDiagram`: its value.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.TwoPointDisc

/-- The legs of the arc in the column. -/
def columnLeg (r : Fin 2) : ℝ → ℝ × ℝ :=
  vseg (![11 / 40, -(1 / 4)] r) (![1 / 4, -(11 / 40)] r)

/-- The square of the coupon of width `δ`. -/
def columnSquare (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (δ * (q.1 - 1 / 2), 1 / 4 * (1 - 2 * q.2))

/-- The graph of the arc in the column, both ribbons directed into the coupon. -/
abbrev columnGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir := ![true, false]
  annular _ := false
  legs _ top := [if top then (1, false) else (0, true)]
  legs_nodup _ _ := List.nodup_singleton _
  legs_disjoint c top c' top' hne := by
    obtain rfl : c = c' := Subsingleton.elim _ _
    cases top <;> cases top' <;> simp at hne ⊢
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

theorem isFree_columnGraph (b : Fin 2 × Bool) :
    columnGraph.IsFree b ↔ b = (0, false) ∨ b = (1, true) := by
  obtain ⟨r, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    have h0 := h (0 : Fin 1) false
    have h1 := h (0 : Fin 1) true
    fin_cases r <;> cases e <;> simp at h0 h1 ⊢
  · rintro (h | h) <;> rw [h] <;> exact ⟨rfl, fun c top => by cases top <;> simp⟩

theorem contDiff_columnLeg (r : Fin 2) : ContDiff ℝ ∞ (columnLeg r) := contDiff_vseg _ _

theorem contDiff_columnSquare (δ : ℝ) : ContDiff ℝ ∞ (columnSquare δ) := by
  unfold columnSquare
  fun_prop

theorem deriv_columnLeg (r : Fin 2) (s : ℝ) : deriv (columnLeg r) s = (0, -(1 / 40)) := by
  rw [columnLeg, deriv_vseg]
  fin_cases r <;> norm_num

theorem fderiv_cube_columnSquare (δ : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => cubePt (columnSquare δ q)) q v = (0, δ * v.1, 10 / 11 * v.2) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (δ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-(1 / 2) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have e : columnSquare δ = fun q => L q + ((-(δ / 2), 1 / 4) : ℝ × ℝ) := by
    funext q
    simp [columnSquare, L]
    constructor <;> ring
  have h : HasFDerivAt (columnSquare δ) L q := by
    rw [e]
    exact L.hasFDerivAt.add_const _
  rw [show (fun q => cubePt (columnSquare δ q)) = cubePt ∘ columnSquare δ from rfl,
    ((hasFDerivAt_cubePt _).comp q h).fderiv]
  simp [cubeLin_apply, L]
  ring

theorem deriv_cube_columnLeg (r : Fin 2) (s : ℝ) :
    deriv (fun s => cubePt (columnLeg r s)) s = (0, 0, 1 / 22) := by
  rw [show deriv (fun s => cubePt (columnLeg r s)) s = _ from
      ((hasFDerivAt_cubePt _).comp_hasDerivAt
    s ((contDiff_columnLeg r).differentiable (by simp) s).hasDerivAt).deriv, deriv_columnLeg,
    cubeLin_apply]
  norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The arc in the cube.** -/
def arcDiagram {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {X Y : C} (f : X ⟶ Yᘁ) :
    Diagram (RibbonDiagramB.point (X, true)) (RibbonDiagramB.point (Y, false)) where
  graph := columnGraph
  colouring :=
    { ribbon := ![X, Y]
      coupon := fun _ => f }
  strand r s := cubePt (columnLeg r s)
  framing _ _ := (1, 0, 0)
  plaque _ q := cubePt (columnSquare δ q)
  boundary_covered top a ha := by
    cases top
    · obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), X, true) := ha
      refine ⟨((0 : Fin 2), false), (isFree_columnGraph _).2 (Or.inl rfl), ?_⟩
      norm_num [level, cubePt, columnLeg, vseg]
    · obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), Y, false) := ha
      refine ⟨((1 : Fin 2), true), (isFree_columnGraph _).2 (Or.inr rfl), ?_⟩
      norm_num [level, cubePt, columnLeg, vseg]
  plaque_upward c q _ := by norm_num [fderiv_cube_columnSquare]
  strand_contDiff r := contDiff_cubePt.comp (contDiff_columnLeg r)
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_cubePt.comp (contDiff_columnSquare δ)
  framing_independent r s _ := by
    rw [deriv_cube_columnLeg, LinearIndependent.pair_iff]
    intro x y hxy
    simp at hxy
    exact ⟨hxy.2, hxy.1⟩
  plaque_immersion c q _ := fun v w hvw => by
    rw [fderiv_cube_columnSquare, fderiv_cube_columnSquare] at hvw
    simp [hδ.1.ne'] at hvw
    exact Prod.ext hvw.1 hvw.2
  annular_periodic r hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' h := by
    have h' := congrArg Prod.snd (cubePt_injective h)
    obtain ⟨a1, a2⟩ := hs
    obtain ⟨b1, b2⟩ := hs'
    simp only [columnLeg, vseg] at h'
    fin_cases r <;> fin_cases r' <;> simp at h' ⊢ <;>
      norm_num at h' ⊢ <;> linarith
  plaque_injective c c' q q' _ _ h := by
    have h' := cubePt_injective h
    simp only [columnSquare, Prod.mk.injEq] at h'
    refine ⟨Subsingleton.elim _ _, Prod.ext ?_ (by linarith [h'.2])⟩
    linarith [mul_left_cancel₀ hδ.1.ne' h'.1]
  strand_plaque r c s q hs hq h := by
    have h' := congrArg Prod.snd (cubePt_injective h)
    obtain ⟨-, h3, h4⟩ := hq
    obtain ⟨a1, a2⟩ := hs
    simp only [columnLeg, vseg, columnSquare] at h'
    fin_cases r
    · refine ⟨true, false, by simp, ?_, ?_⟩ <;> simp [level] at h' ⊢ <;> linarith
    · refine ⟨false, true, by simp, ?_, ?_⟩ <;> simp [level] at h' ⊢ <;> linarith
  legs_attached c top := by
    refine ⟨[1 / 2], (List.pairwise_singleton _ _).sortedLT, fun x hx => ?_,
      List.Forall₂.cons ?_ List.Forall₂.nil⟩
    · rw [List.mem_singleton.1 hx]
      norm_num
    refine ⟨?_, ⟨0, 1 / 20, by norm_num, ?_⟩, ?_⟩
    · cases top <;> norm_num [cubePt, columnLeg, vseg, columnSquare, level]
    · rw [deriv_cube_columnLeg, fderiv_cube_columnSquare, fderiv_cube_columnSquare]
      cases top <;> simp [outward] <;> norm_num
    · rw [fderiv_cube_columnSquare, fderiv_cube_columnSquare]
      simp [det3]
      linarith [hδ.1]
  strand_mem_openCube r s hs h := by
    obtain ⟨a1, a2⟩ := hs
    have hfree : ∀ e, columnGraph.IsFree (r, e) → s ≠ level e := h
    refine cubePt_mem_openCube (by norm_num [columnLeg, vseg]) (abs_lt.2 ?_)
    simp only [columnLeg, vseg]
    fin_cases r
    · have hs0 : 0 < s := a1.lt_of_ne fun e => hfree false
        ((isFree_columnGraph _).2 (Or.inl rfl)) (by simp [← e, level])
      simp
      constructor <;> linarith
    · have hs1 : s < 1 := a2.lt_of_ne fun e => hfree true
        ((isFree_columnGraph _).2 (Or.inr rfl)) (by simp [e, level])
      simp
      constructor <;> linarith
  plaque_mem_openCube c q hq := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    obtain ⟨d1, d2⟩ := hδ
    refine cubePt_mem_openCube (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩) <;>
      simp only [columnSquare] <;> nlinarith
  free_end := by
    rintro b hb
    rcases (isFree_columnGraph b).1 hb with rfl | rfl
    · refine ⟨false, _, rfl, rfl, by simp [RibbonGraphB.upward], ?_, ?_, ?_⟩
      · norm_num [level, cubePt, columnLeg, vseg]
      · simp
      · exact Filter.Eventually.of_forall fun s => by simp [cubePt, columnLeg, vseg]
    · refine ⟨true, _, rfl, rfl, by simp [RibbonGraphB.upward], ?_, ?_, ?_⟩
      · norm_num [level, cubePt, columnLeg, vseg]
      · simp
      · exact Filter.Eventually.of_forall fun s => by simp [cubePt, columnLeg, vseg]

/-- The value of the arc is the colour of its coupon. -/
theorem presentedVal_arcDiagram [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {X Y : C}
    (f : X ⟶ Yᘁ) (hX : (RibbonDiagramB.point (X, true)).IsCentred)
    (hY : (RibbonDiagramB.point (Y, false)).IsCentred) :
    Arrow.mk ((arcDiagram hδ f).presentedVal hθ hX hY) = Arrow.mk f := by
  refine (LatticeConjectures.Skein.arrow_presentedVal_of_straightCoupon hθ hX hY _
      (c := (0 : Fin 1))
    (fun c => Subsingleton.elim (α := Fin 1) _ _) ?_ (y := fun _ => 1 / 2)
    (h := fun r s => 1 / 2 - 20 / 11 * (columnLeg r s).2)
    (ρ := fun x => δ * (x - 1 / 2) + 1 / 2) (η := fun x => 1 / 2 - 20 / 11 * (1 / 4 * (1 - 2 * x)))
    ?_ (fun r s _ => ?_) (fun r s _ => rfl) ?_ (fun q _ => rfl)).trans rfl
  · intro r
    fin_cases r
    · exact Or.inr (List.mem_singleton.2 rfl)
    · exact Or.inl (List.mem_singleton.2 rfl)
  · intro r a _ b _ hab
    have hd : (![1 / 4, -(11 / 40)] : Fin 2 → ℝ) r - (![11 / 40, -(1 / 4)] : Fin 2 → ℝ) r =
        -(1 / 40) := by
      fin_cases r
      · show (1 / 4 : ℝ) - 11 / 40 = _
        norm_num
      · show (-(11 / 40) : ℝ) - -(1 / 4) = _
        norm_num
    simp only [columnLeg, vseg, hd]
    linarith
  · fin_cases r <;> simp [arcDiagram, cubePt, columnLeg, vseg]
  · intro a _ b _ hab
    simp
    nlinarith [hδ.1]

end DefectTQFT.TwoPointDisc

end
