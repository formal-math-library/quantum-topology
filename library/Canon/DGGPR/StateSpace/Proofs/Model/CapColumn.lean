/-
The coordinates of a column round the coupon of a filling and the arch of a cap.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.ArchProfile
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces

/-!
# The coordinates of a column with a cap

A column round the coupon of a filling which also shows the arch of a cap at one half takes the
places of a row to the abscissae of the ends, the middle part to the two feet of the arch, and its
heights, away from that half, to heights below the bend and, at that half, also up to the top.

## Main definitions

* `FieldTheoryResults.DGGPR.IsCapColumn`: the normalisation of the coordinates.
* `FieldTheoryResults.DGGPR.capLegs`: the abscissae of the feet of the arch.

## Main results

* `FieldTheoryResults.DGGPR.exists_isCapColumn`.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (b : Bool)

/-- The abscissa of the centre of a half. -/
def capCentre : ℝ :=
  9 / 25 * halfSign b

theorem abs_capCentre : |capCentre b| = 9 / 25 := by
  cases b <;> norm_num [capCentre, halfSign, outward]

/-- The abscissae of the feet of the arch at a half, with the ends of colour `D`. -/
def capLegs {C : Type u} (D : C) : List (ℝ × C × Bool) :=
  [(capCentre b - 9 / 50, D, true), (capCentre b + 9 / 50, D, false)]

/-- The coordinates of a column with a cap: `X` takes the coupon to the abscissae from `-6/5` to
`3g + 447/100` and is affine about the middle part; `h₀` are the heights away from the half, and
`h₁` those at the half, which agree up to the top of the coupon and then reach past the arch. -/
structure IsCapColumn (X h₀ h₁ : ℝ → ℝ) : Prop where
  contDiff_abscissa : ContDiff ℝ ∞ X
  deriv_abscissa_pos : ∀ t, 0 < deriv X t
  contDiff_low : ContDiff ℝ ∞ h₀
  deriv_low_pos : ∀ t, 0 < deriv h₀ t
  contDiff_high : ContDiff ℝ ∞ h₁
  deriv_high_pos : ∀ t, 0 < deriv h₁ t
  abscissa_values : X (-(1 / 2)) = -(13 / 10) ∧ X 0 = -(6 / 5) ∧ X 1 = 3 * g + 447 / 100 ∧
    X (3 / 2) = 3 * g + 4471 / 1000
  abscissa_middle : ∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), X y = capCentre b + 72 / 25 * (y - 5 / 8)
  low_values : h₀ (-1) = 891 / 6000 ∧ h₀ (1 / 6) = 3 / 20 ∧ h₀ (1 / 3) = 1 / 6 ∧
    h₀ 2 = 877 / 3000
  high_low : ∀ t ∈ Icc (-1 : ℝ) (1 / 3), h₁ t = h₀ t
  high_middle : ∀ t ∈ Icc (11 / 24 : ℝ) 1, h₁ t = rowTime g 2 + capRange g * (2 * t - 1)
  high_top : h₁ 2 < 1

variable {C : Type u} {g b}

theorem rowSpots_capRow (D : C) :
    rowSpots (capRow D) = [((1 / 4 : ℝ), D, true), ((3 / 4 : ℝ), D, false)] := by
  rw [capRow, rowSpots_tensor]
  simp [rowSpots, RibbonDiagramB.places, RibbonDiagramB.ends, Block.one, Block.app]
  norm_num

/-- **A column with a cap and given abscissae.** -/
theorem exists_isCapColumn (L R : FreeMonoidalCategory (C × Bool)) (D : C)
    (lL lR : List (ℝ × C × Bool)) (hL : lL.map Prod.snd = RibbonDiagramB.ends L)
    (hR : lR.map Prod.snd = RibbonDiagramB.ends R)
    (hL' : lL.Pairwise fun a b => a.1 < b.1) (hR' : lR.Pairwise fun a b => a.1 < b.1)
    (hLb : ∀ a ∈ lL, -(6 / 5) < a.1 ∧ a.1 ≤ capCentre b - 3 / 10)
    (hRb : ∀ a ∈ lR, capCentre b + 3 / 10 ≤ a.1 ∧ a.1 < 3 * g + 447 / 100) :
    ∃ X h₀ h₁ : ℝ → ℝ, IsCapColumn g b X h₀ h₁ ∧
      (rowSpots (L.tensor ((capRow D).tensor R))).map (fun c => (X c.1, c.2)) =
        lL ++ capLegs b D ++ lR ∧
      (rowSpots (L.tensor (FreeMonoidalCategory.unit.tensor R))).map (fun c => (X c.1, c.2)) =
        lL ++ lR := by
  have hg := Nat.cast_nonneg (α := ℝ) g
  obtain ⟨hm1, hm2⟩ := abs_le.1 (abs_capCentre b).le
  set m := capCentre b
  have hP : ∀ c ∈ rowSpots (capRow D), c.1 ∈ Icc (1 / 5 : ℝ) (4 / 5) := fun c hc => by
    rw [rowSpots_capRow] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num
  obtain ⟨A, h, hA, hmid, hlist⟩ := exists_isColumn g L (capRow D) R m lL lR hL hR hL' hR'
    (fun a ha => ⟨(hLb a ha).1, by linarith [(hLb a ha).2]⟩)
    (fun a ha => ⟨by linarith [(hRb a ha).1], (hRb a ha).2⟩) ⟨by linarith, by linarith⟩ hP
  -- about the centre the abscissae are stretched onto the feet of the arch
  have hd : ∀ t : ℝ, deriv (fun y : ℝ => m + 18 / 5 * (y - m)) t = 18 / 5 := fun t => by simp
  obtain ⟨w, hw, hw', wl, wr⟩ := Real.exists_increasing_join (f := id)
    (g := fun y => m + 18 / 5 * (y - m)) (p := -3) (q := 1) (p' := m - 1) (q' := m + 1)
    (a₀ := -2) (a := m - 3 / 10) (b := m - 3 / 50) (b₀ := m + 3 / 50) contDiffOn_id
    (fun t _ => by simp) (by fun_prop) (fun t _ => by rw [hd]; norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by simp only [id]; linarith)
  obtain ⟨G, hG, hG', Gl, Gr⟩ := Real.exists_increasing_join (f := w) (g := id) (p := -3)
    (q := 2) (p' := -1) (q' := 3 * g + 7) (a₀ := -2) (a := m + 3 / 50) (b := m + 3 / 10)
    (b₀ := 3 * g + 5) hw.contDiffOn (fun t _ => hw' t) contDiffOn_id (fun t _ => by simp)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by
      rw [wr _ ⟨by linarith, le_rfl⟩]
      simp only [id]
      linarith)
  have gl : ∀ a, -2 ≤ a → a ≤ m - 3 / 10 → G a = a := fun a h1 h2 =>
    (Gl a ⟨h1, by linarith⟩).trans (wl a ⟨h1, h2⟩)
  have gr : ∀ a, m + 3 / 10 ≤ a → a ≤ 3 * g + 5 → G a = a := fun a h1 h2 => Gr a ⟨h1, h2⟩
  have gm : ∀ u, |u| ≤ 3 / 50 → G (m + u) = m + 18 / 5 * u := fun u hu => by
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    rw [Gl _ ⟨by linarith, by linarith⟩, wr _ ⟨by linarith, by linarith⟩]
    ring
  -- the heights
  obtain ⟨hv1, hv2, hv3, -, -, hv6⟩ := hA.level_values
  set h₀ : ℝ → ℝ := fun t => (h t + 3) / 6 with hh₀
  have h0s : ContDiff ℝ ∞ h₀ := (hA.contDiff_level.add contDiff_const).div_const _
  have h0' : ∀ t, 0 < deriv h₀ t := fun t => by
    rw [show deriv h₀ t = deriv h t / 6 from
      (((hA.contDiff_level.differentiable (by simp) t).hasDerivAt.add_const 3).div_const 6).deriv]
    exact div_pos (hA.deriv_level_pos t) (by norm_num)
  have hβ := capRange_pos g
  have t2 := (rowTime_mem_Ioo g (u := 2) ⟨by norm_num, by norm_num⟩)
  have t13 := (rowTime_mem_Ioo g (u := 1 / 3) ⟨by norm_num, by norm_num⟩)
  have t14 := strictAnti_rowTime g (show (0 : ℝ) < 1 / 4 by norm_num)
  have t34 := strictAnti_rowTime g (show (1 / 4 : ℝ) < 1 / 3 by norm_num)
  rw [rowTime_zero] at t14
  set a := rowTime g 2 with ha
  set β := capRange g with hβdef
  have hab : a + β = rowTime g (1 / 3) := by rw [hβdef, capRange, ← ha]; ring
  set c := rowTime g (1 / 4)
  set e := c - (a + β) with he
  have hlin : ∀ t : ℝ, deriv (fun t : ℝ => a + β * (2 * t - 1)) t = 2 * β := fun t => by
    simp [mul_comm]
  obtain ⟨u, hu, hu', ul, ur⟩ := Real.exists_increasing_join (f := h₀)
    (g := fun t => a + β * (2 * t - 1)) (p := -2) (q := 1) (p' := 0) (q' := 2) (a₀ := -1)
    (a := 1 / 3) (b := 11 / 24) (b₀ := 1) h0s.contDiffOn (fun t _ => h0' t) (by fun_prop)
    (fun t _ => by rw [hlin]; positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      simp only [hh₀, hv3]
      nlinarith [t2.1, t13.2])
  have hlin' : ∀ t : ℝ, deriv (fun t : ℝ => c + e * (t - 2)) t = e := fun t => by simp
  obtain ⟨h₁, h1s, h1', l1, r1⟩ := Real.exists_increasing_join (f := u)
    (g := fun t => c + e * (t - 2)) (p := -2) (q := 3) (p' := 1) (q' := 3) (a₀ := -1) (a := 1)
    (b := 3 / 2) (b₀ := 2) hu.contDiffOn (fun t _ => hu' t) (by fun_prop)
    (fun t _ => by rw [hlin']; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      rw [ur _ ⟨by norm_num, le_rfl⟩]
      linarith)
  obtain ⟨ax0, ax1, ax2, ax3⟩ := hA.abscissa_values
  have hX : ∀ t, deriv (G ∘ A) t = deriv G (A t) * deriv A t := fun t =>
    deriv_comp t (hG.differentiable (by simp) _) (hA.contDiff_abscissa.differentiable (by simp) _)
  have hlist' : (rowSpots (L.tensor ((capRow D).tensor R))).map (fun c => (G (A c.1), c.2)) =
      lL ++ capLegs b D ++ lR := by
    have e' := congrArg (List.map fun c : ℝ × C × Bool => (G c.1, c.2)) hlist
    rw [List.map_map] at e'
    refine e'.trans ?_
    rw [List.map_append, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · exact (List.map_congr_left fun c hc => by
        rw [gl c.1 (by linarith [(hLb c hc).1]) (hLb c hc).2]
        rfl).trans (List.map_id lL)
    · simp only [rowSpots_capRow, List.map_cons, List.map_nil, capLegs, Function.comp_apply,
        List.cons.injEq, Prod.mk.injEq, and_true]
      constructor <;> rw [gm _ (by norm_num)] <;> ring
    · exact (List.map_congr_left fun c hc => by
        rw [gr c.1 (hRb c hc).1 (by linarith [(hRb c hc).2])]
        rfl).trans (List.map_id lR)
  refine ⟨G ∘ A, h₀, h₁, ⟨hG.comp hA.contDiff_abscissa, fun t => ?_, h0s, h0', h1s, h1',
    ⟨?_, ?_, ?_, ?_⟩, fun y hy => ?_, ⟨?_, ?_, ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩,
    hlist', ?_⟩
  · rw [hX]
    exact mul_pos (hG' _) (hA.deriv_abscissa_pos t)
  · rw [Function.comp_apply, ax0, gl _ (by norm_num) (by linarith)]
  · rw [Function.comp_apply, ax1, gl _ (by norm_num) (by linarith)]
  · rw [Function.comp_apply, ax2, gr _ (by linarith) (by linarith)]
  · rw [Function.comp_apply, ax3, gr _ (by linarith) (by linarith)]
  · rw [Function.comp_apply, hmid y hy, gm _ (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
    ring
  · simp only [hh₀, hv1]; norm_num
  · simp only [hh₀, hv2]; norm_num
  · simp only [hh₀, hv3]; norm_num
  · simp only [hh₀, hv6]; norm_num
  · rw [l1 t ⟨ht.1, by linarith [ht.2]⟩, ul t ht]
  · rw [l1 t ⟨by linarith [ht.1], ht.2⟩, ur t ht]
  · rw [r1 2 ⟨by norm_num, le_rfl⟩]
    simp only [sub_self, mul_zero, add_zero]
    exact t14
  · rw [rowSpots_tensor, rowSpots_tensor, List.map_append, List.map_append, List.map_append,
      List.append_assoc] at hlist'
    have lenL : ((rowSpots L).map fun c : ℝ × C × Bool => (c.1 / 2, c.2)).length = lL.length := by
      rw [List.length_map, ← List.length_map (f := Prod.snd), map_snd_rowSpots, ← hL,
        List.length_map]
    obtain ⟨e1, e2⟩ := List.append_inj hlist' (by simpa using lenL)
    obtain ⟨-, e3⟩ := List.append_inj e2 (by
      simp only [List.length_map, capLegs]
      exact (congrArg List.length (rowSpots_capRow D)).trans rfl)
    rw [rowSpots_tensor, rowSpots_tensor, List.map_append, List.map_append, List.map_append]
    refine congrArg₂ (· ++ ·) e1 ?_
    rw [show rowSpots (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) = [] from rfl]
    simpa using e3

end FieldTheoryResults.DGGPR

end
