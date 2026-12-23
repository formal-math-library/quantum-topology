/-
Vertical lines in drawings.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.LabelledTangle
import Canon.Lemmas.Checks.PlanarAlgebra.StraightStrings

/-!
# Vertical lines in drawings

A vertical line in a drawing of a list of slices is a string that no slice touches.

## Main results

* `Checks.BoxTangle.passWord_down`: the line in the list of slices.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy PlanarAlgebraB.Presentation
open ShadedPlanar (Slice)
open Checks.LabelledTangle Checks.PlanarAlgebra

universe u

namespace Checks.BoxTangle

variable {ι : Type} {L : ℕ → Type u} {f : ι → Sigma L}

/-- A string beside a slice passes it, also when the slice is read downwards. -/
theorem passWord_downSlice (g : Slice ι) (p : ℕ) :
    (p < g.pos → straight.passWord (label f (downSlice (colour f) g)) p = some p) ∧
      (g.pos + g.out (colour f) ≤ p →
        straight.passWord (label f (downSlice (colour f) g)) p =
          some (p + g.inp - g.out (colour f))) := by
  have h := passWord_map_shift (i := g.pos) (p := p) _
    (valid_downSlice (f := f) (s := false) (g := g) fun _ _ => rfl)
  rwa [← label_sh, ← downSlice_setPos, Nat.add_zero, setPos_pos] at h

/-- **A vertical line in a drawing is a string that no slice touches.** -/
theorem passWord_down {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {u : List (Slice ι)} {S : Set ℂ}
    (hD : FurtherNotions.PlanarIsotopy.IsDrawing (colour f) v s t r A u B S) {c : ℝ}
    (hc : ∀ y : ℝ, (⟨c, y⟩ : ℂ) ∈ S) :
    straight.passWord (label f (down (colour f) u)) (B ∩ Iio c).ncard =
      some (A ∩ Iio c).ncard := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  have hS := hD.isClosed
  have hr := hD.abs_re_lt
  have hfin : ∀ y, (row S y).Finite := hD.finite_level
  have hline : ∀ (l : Filter ℝ), Tendsto (fun y => (c, y)) l (𝓝 c ×ˢ l) := fun l =>
    tendsto_const_nhds.prodMk tendsto_id
  obtain ⟨N, hN⟩ := exists_storey_eq hz.im_lt (C := fun y => leftCount S ⟨c, y⟩) fun y₀ hy₀ => by
    filter_upwards [(hline _).eventually (eventually_leftCount_of_regular hS hr (hfin y₀)
      (fun a ha => hz.regular _ ha fun k hk h1 => hy₀ k hk (by rw [← h1])) c)] with y hy
    exact hy (iff_of_true (hc y) (hc y₀))
  have key : ∀ k ≤ u.length, straight.passWord (label f (down (colour f) (u.take k))) (N k) =
      some (A ∩ Iio c).ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨y, h1, h2, h3⟩ := hz.exists_storey_eq_nat (Nat.zero_le _) s
      have h4 : row S y = A := ext fun a => hD.below ⟨a, y⟩ (h3 rfl).le
      have h5 := hN y h1
      rw [h2, leftCount_eq] at h5
      simp only at h5
      rw [h4] at h5
      rw [← h5]
      rfl
    | succ k ih =>
      intro hk
      have hev := hz.event k hk
      obtain ⟨x, hx⟩ := hev.hasLegs_below
      obtain ⟨x', hx'⟩ := hev.hasLegs_above
      set e := z k
      set g := u[k]
      have hc' : (⟨c, e.im⟩ : ℂ) ∈ S := hc _
      -- the event does not lie on the line
      have hleg : ∀ {l : Filter ℝ} {x : ℕ → ℝ → ℝ} [l.NeBot], HasLegs S e l 0 x → c ≠ e.re := by
        rintro l x _ h rfl
        obtain ⟨y, hy⟩ := ((hline l).eventually h.mem_iff).exists
        obtain ⟨j, hj, -⟩ := hy.1 (hc y)
        exact Nat.not_lt_zero j hj
      have hne : c ≠ e.re := by
        cases hg : g with
        | max p => exact hleg (by rwa [hg] at hx' : HasLegs S e _ 0 x')
        | min p => exact hleg (by rwa [hg] at hx : HasLegs S e _ 0 x)
        | disc p i => exact hleg (by rwa [hg] at hx : HasLegs S e _ 0 x)
      -- the points on the left of the line slightly below and above the event
      have hnear : ∀ {l : Filter ℝ} {m : ℕ} {x : ℕ → ℝ → ℝ}, l ≤ 𝓝 e.im → HasLegs S e l m x →
          ∀ᶠ y in l, (c < e.re → leftCount S ⟨c, y⟩ = leftCount S ⟨c, e.im⟩) ∧
            (e.re < c → leftCount S ⟨c, y⟩ + 1 = leftCount S ⟨c, e.im⟩ + m) := fun hl hx => by
        rw [eventually_and, eventually_imp_distrib_left, eventually_imp_distrib_left]
        exact ⟨fun h => ((hline _).eventually (eventually_leftCount_left hS hr hl (hfin _) hx
            (hz.regular_row hk) h)).mono fun y hy => hy (iff_of_true (hc y) hc'),
          fun h => ((hline _).eventually (eventually_leftCount_right hS hr hl (hfin _) hx
            (hz.regular_row hk) hev.1 h)).mono fun y hy => hy (iff_of_true (hc y) hc')⟩
      have hst := eventually_storey_near hz.im_lt hk
      obtain ⟨y₁, ⟨h1, h2⟩, h3⟩ := (((hnear nhdsWithin_le_nhds hx).and
        (hst.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      obtain ⟨y₂, ⟨h4, h5⟩, h6⟩ := (((hnear nhdsWithin_le_nhds hx').and
        (hst.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      rw [hN y₁ (h2.1 h3).1, (h2.1 h3).2] at h1
      rw [hN y₂ (h5.2 h6).1, (h5.2 h6).2] at h4
      have hpos : leftCount S e = g.pos := hev.2.1
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, down_append,
        label_append, passWord_append, down_singleton]
      obtain ⟨hleft, hright⟩ := passWord_downSlice (f := f) g (N (k + 1))
      have h7 : straight.passWord (label f (downSlice (colour f) g)) (N (k + 1)) = some (N k) := by
        rcases hne.lt_or_gt with h | h
        · have h8 := leftCount_lt (z := ⟨c, e.im⟩) (z' := e) (hfin _) hc' rfl h
          have h9 := h4.1 h
          rw [hleft (by omega), h1.1 h, h9]
        · have h8 := leftCount_lt (z := e) (z' := ⟨c, e.im⟩) (hfin _) hev.1 rfl h
          have h9 := h1.2 h
          have h10 := h4.2 h
          rw [hright (by omega)]
          exact congrArg some (by omega)
      rw [h7, Option.bind_some]
      exact ih (by omega)
  have h1 : ∀ᶠ y in atTop, ∀ i ∈ {i | i < u.length}, (z i).im < y := by
    rw [eventually_all_finite (finite_lt_nat _)]
    exact fun i _ => eventually_gt_atTop _
  obtain ⟨y, hy, hty⟩ := (h1.and (eventually_ge_atTop t)).exists
  have h2 : row S y = B := ext fun a => hD.above ⟨a, y⟩ hty
  have h3 : storey z u.length y = u.length := storey_eq hz.im_lt le_rfl fun i hi =>
    iff_of_true (hy i hi) hi
  have h4 := hN y fun i hi => (hy i hi).ne
  rw [h3, leftCount_eq] at h4
  have h5 := key _ le_rfl
  rw [List.take_length, ← h4] at h5
  rw [← h2]
  exact h5

end Checks.BoxTangle
