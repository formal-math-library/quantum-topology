/-
Two arcs in a square whose ends are in crossed order meet.
-/
import Canon.Lemmas.Manifold3.Pattern.LevelLines
import Mathlib.Topology.Path

/-!
# Crossed arcs in a square

Two arcs from the bottom to the top of a square, inside the open square except for their ends,
meet if the one that starts to the left ends to the right.

## Main result

* `Export.BoxClosure.not_disjoint_of_crossed`.
-/

open Set

namespace Export.BoxClosure

/-- The path along a curve in the plane. -/
private def curvePath {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1)) : Path (γ 0) (γ 1) where
  toFun t := γ t
  continuous_toFun := hγ.domRestrict
  source' := rfl
  target' := rfl

/-- The straight path between two points of the plane. -/
private def straight (a b : ℝ × ℝ) : Path a b where
  toFun t := (a.1 + (t : ℝ) * (b.1 - a.1), a.2 + (t : ℝ) * (b.2 - a.2))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Arcs from the bottom to the top of a square meet if their ends are in crossed order. -/
theorem not_disjoint_of_crossed {γ δ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hδ : ContinuousOn δ (Icc 0 1)) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (ha : |a| < 1) (hb : |b| < 1) (ha' : |a'| < 1) (hb' : |b'| < 1)
    (hγ0 : γ 0 = (a, -1)) (hγ1 : γ 1 = (b', 1)) (hδ0 : δ 0 = (b, -1)) (hδ1 : δ 1 = (a', 1))
    (hγm : MapsTo γ (Ioo 0 1) (Ioo (-1) 1 ×ˢ Ioo (-1) 1))
    (hδm : MapsTo δ (Ioo 0 1) (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) :
    ¬ Disjoint (γ '' Icc 0 1) (δ '' Icc 0 1) := by
  intro hdis
  rw [abs_lt] at ha hb ha' hb'
  let U := ((straight (-1, -2) (γ 0)).trans (curvePath hγ)).trans (straight (γ 1) (1, 2))
  let V := ((straight (b, -3) (δ 0)).trans (curvePath hδ)).trans (straight (δ 1) (a', 3))
  -- where the arcs are
  have hmemγ : ∀ t : unitInterval, γ t = (a, -1) ∨ γ t = (b', 1) ∨
      γ t ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · exact Or.inl (h ▸ hγ0)
    rcases t.2.2.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl (h1 ▸ hγ1))
    · exact Or.inr (Or.inr (hγm ⟨h, h1⟩))
  have hmemδ : ∀ t : unitInterval, δ t = (b, -1) ∨ δ t = (a', 1) ∨
      δ t ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · exact Or.inl (h ▸ hδ0)
    rcases t.2.2.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl (h1 ▸ hδ1))
    · exact Or.inr (Or.inr (hδm ⟨h, h1⟩))
  have hU : ∀ s, U.extend s ∈ range U := fun s => Path.extend_range U ▸ mem_range_self s
  have hV : ∀ s, V.extend s ∈ range V := fun s => Path.extend_range V ▸ mem_range_self s
  have hUr : ∀ z ∈ range U, (z.2 ≤ -1 ∧ -2 ≤ z.2 ∧ z.1 ≤ a) ∨ (1 ≤ z.2 ∧ z.2 ≤ 2 ∧ b' ≤ z.1) ∨
      ∃ t : unitInterval, γ t = z := by
    intro z hz
    rw [Path.trans_range, Path.trans_range] at hz
    rcases hz with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · have h0 := t.2.1
      have h1 := t.2.2
      left
      simp only [straight, hγ0, Path.coe_mk_mk]
      refine ⟨by linarith, by linarith, by nlinarith⟩
    · exact Or.inr (Or.inr ⟨t, rfl⟩)
    · have h0 := t.2.1
      have h1 := t.2.2
      right; left
      simp only [straight, hγ1, Path.coe_mk_mk]
      refine ⟨by linarith, by linarith, by nlinarith⟩
  have hVr : ∀ z ∈ range V, (z.2 ≤ -1 ∧ z.1 = b) ∨ (1 ≤ z.2 ∧ z.1 = a') ∨
      ∃ t : unitInterval, δ t = z := by
    intro z hz
    rw [Path.trans_range, Path.trans_range] at hz
    rcases hz with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · have h0 := t.2.1
      have h1 := t.2.2
      left
      simp only [straight, hδ0, Path.coe_mk_mk]
      refine ⟨by linarith, by ring⟩
    · exact Or.inr (Or.inr ⟨t, rfl⟩)
    · have h0 := t.2.1
      have h1 := t.2.2
      right; left
      simp only [straight, hδ1, Path.coe_mk_mk]
      refine ⟨by linarith, by ring⟩
  have hVx : ∀ z ∈ range V, -1 ≤ z.1 ∧ z.1 ≤ 1 := fun z hz => by
    rcases hVr z hz with ⟨-, h⟩ | ⟨-, h⟩ | ⟨t, rfl⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · rcases hmemδ t with h | h | h
      · rw [h]
        exact ⟨hb.1.le, hb.2.le⟩
      · rw [h]
        exact ⟨ha'.1.le, ha'.2.le⟩
      · exact ⟨h.1.1.le, h.1.2.le⟩
  have hUy : ∀ z ∈ range U, -3 ≤ z.2 ∧ z.2 ≤ 3 := fun z hz => by
    rcases hUr z hz with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨t, rfl⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · rcases hmemγ t with h | h | h
      · rw [h]
        norm_num
      · rw [h]
        norm_num
      · exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  obtain ⟨s, hs, t, ht, h⟩ := Manifold3.Pattern.exists_eq_of_crossing
    U.continuous_extend.continuousOn V.continuous_extend.continuousOn
    (fun t _ => by rw [U.extend_zero]; exact (hVx _ (hV t)).1)
    (fun t _ => by rw [U.extend_one]; exact (hVx _ (hV t)).2)
    (fun s _ => by rw [V.extend_zero]; exact (hUy _ (hU s)).1)
    (fun s _ => by rw [V.extend_one]; exact (hUy _ (hU s)).2)
  have h1 := hUr _ (hU s)
  have h2 := hVr _ (hV t)
  rw [← h] at h2
  generalize U.extend s = z at h1 h2
  rcases h1 with ⟨h3, -, h4⟩ | ⟨h3, -, h4⟩ | ⟨u, rfl⟩ <;>
    rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨v, h5⟩
  · linarith
  · linarith
  · rw [← h5] at h3 h4
    rcases hmemδ v with h | h | h
    · rw [h] at h4
      linarith
    · rw [h] at h3
      norm_num at h3
    · linarith [h.2.1]
  · linarith
  · linarith
  · rw [← h5] at h3 h4
    rcases hmemδ v with h | h | h
    · rw [h] at h3
      norm_num at h3
    · rw [h] at h4
      linarith
    · linarith [h.2.2]
  · rcases hmemγ u with h | h | h
    · rw [h] at h6
      linarith
    · rw [h] at h5
      norm_num at h5
    · linarith [h.2.1]
  · rcases hmemγ u with h | h | h
    · rw [h] at h5
      norm_num at h5
    · rw [h] at h6
      linarith
    · linarith [h.2.2]
  · exact disjoint_left.1 hdis ⟨u, u.2, rfl⟩ ⟨v, v.2, h5⟩

end Export.BoxClosure
