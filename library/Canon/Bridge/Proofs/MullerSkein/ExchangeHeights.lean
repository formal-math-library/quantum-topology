import Canon.Bridge.Proofs.MullerSkein.Value

/-!
# Heights which put two neighbouring ends at `0` and `1`

For two ends which are neighbours in height at their marked point there are heights with the same
order of the ends at every marked point, with the two ends at `0` and `1` and every other end at
the point at least `6` away from `0`.

## Main results

* `Canon.MarkedSurface.exists_neighbour_heights`: these heights.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Canon.Skein Canon.Skein.Shift

variable {S : MarkedSurface}

/-- The value of an end between which and `m` lies no other value, `n` being the next one. -/
def spreadValue (m n x : ℝ) : ℝ :=
  if x < m then x - m - 6 else if x = m then 0 else if x ≤ n then 1 else x - n + 7

/-- Off the open interval between the two values the spread values keep the strict order. -/
lemma spreadValue_lt {m n x y : ℝ} (hmn : m < n) (hx : ¬(m < x ∧ x < n))
    (hy : ¬(m < y ∧ y < n)) (hxy : x < y) : spreadValue m n x < spreadValue m n y := by
  have hx' : x ≤ m ∨ n ≤ x := by
    by_contra hh; push Not at hh; exact hx hh
  have hy' : y ≤ m ∨ n ≤ y := by
    by_contra hh; push Not at hh; exact hy hh
  unfold spreadValue
  rcases lt_trichotomy x m with p | p | p <;> rcases lt_trichotomy y m with q | q | q <;>
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2 <;> split_ifs <;> linarith

/-- For two ends which are neighbours in height there are valid heights with the same order of
the ends which put them at `0` and `1` and the other ends at their point far away. -/
theorem exists_neighbour_heights (hS : S.BoundaryMarked) {L : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) (a b : L.ends)
    (hp : L.endPoint a = L.endPoint b)
    (hlt : h a.1.1 (endParam a.1.2) < h b.1.1 (endParam b.1.2))
    (hgap : ∀ z : L.ends, L.endPoint z = L.endPoint a →
      ¬(h a.1.1 (endParam a.1.2) < h z.1.1 (endParam z.1.2) ∧
        h z.1.1 (endParam z.1.2) < h b.1.1 (endParam b.1.2))) :
    ∃ h₁ r₁, IsLiftHeight L h₁ r₁ ∧ r₁ ≤ 1 / 4 ∧ h₁ a.1.1 (endParam a.1.2) = 0 ∧
      h₁ b.1.1 (endParam b.1.2) = 1 ∧
      (∀ z : L.ends, L.endPoint z = L.endPoint a → z ≠ a → z ≠ b →
        6 ≤ |h₁ z.1.1 (endParam z.1.2)|) ∧
      ∀ x y : L.ends, L.endPoint x = L.endPoint y →
        (h x.1.1 (endParam x.1.2) < h y.1.1 (endParam y.1.2) ↔
          h₁ x.1.1 (endParam x.1.2) < h₁ y.1.1 (endParam y.1.2)) := by
  classical
  set g : L.ends → ℝ := fun z => h z.1.1 (endParam z.1.2)
  set φ : L.ends → ℝ := fun z =>
    if L.endPoint z = L.endPoint a then spreadValue (g a) (g b) (g z) else g z
  let e : Fin L.numCurves → Bool → ℝ := fun i c =>
    if hi : L.isArc i = true then φ ⟨(i, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩ else 0
  obtain ⟨G, hG, hGe⟩ := exists_heightField hS L e
  set h₁ := fieldHeight G L
  have hφ : ∀ z : L.ends, h₁ z.1.1 (endParam z.1.2) = φ z := fun z => by
    rw [hGe _ (CurveDiagram.isArc_of_mem_ends z)]
    exact dif_pos (CurveDiagram.isArc_of_mem_ends z)
  have hord : ∀ x y : L.ends, L.endPoint x = L.endPoint y → g x < g y → φ x < φ y := by
    intro x y e' hxy
    simp only [φ, ← e']
    split_ifs with hx
    · exact spreadValue_lt hlt (hgap x hx) (hgap y (e'.symm.trans hx)) hxy
    · exact hxy
  have hginj : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y → g x ≠ g y :=
    fun x y e hxy => H.end_ne _ (CurveDiagram.isArc_of_mem_ends x) _ _
      (CurveDiagram.isArc_of_mem_ends y) _ e fun e' => hxy (Subtype.ext (Prod.ext e'.1 e'.2))
  have H₁ : IsLinkHeight L h₁ := hG.isLinkHeight fun i hi x j hj y e' hne => by
    let x' : L.ends := ⟨(i, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let y' : L.ends := ⟨(j, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    show h₁ x'.1.1 (endParam x'.1.2) ≠ h₁ y'.1.1 (endParam y'.1.2)
    rw [hφ, hφ]
    have hxy : x' ≠ y' := fun e'' => hne
      ⟨congrArg (fun z : L.ends => z.1.1) e'', congrArg (fun z : L.ends => z.1.2) e''⟩
    rcases (hginj x' y' e' hxy).lt_or_gt with h1 | h1
    · exact (hord x' y' e' h1).ne
    · exact (hord y' x' e'.symm h1).ne'
  obtain ⟨r₀, H₀⟩ := H₁.exists_isLiftHeight hS
  refine ⟨h₁, min r₀ (1 / 4), H₀.mono (lt_min H₀.width_pos (by norm_num)) (min_le_left _ _),
    min_le_right _ _, ?_, ?_, ?_, fun x y e' => ?_⟩
  · rw [hφ]
    simp [φ, spreadValue]
  · rw [hφ]
    simp only [φ, if_pos hp.symm, spreadValue]
    rw [if_neg (not_lt.2 hlt.le), if_neg hlt.ne', if_pos le_rfl]
  · intro z hz hza hzb
    rw [hφ]
    simp only [φ, if_pos hz, spreadValue]
    have h1 := hginj z a hz hza
    split_ifs with c1 c2
    · rw [abs_of_neg (by linarith)]; linarith
    · exfalso
      have h2 := hginj z b (hz.trans hp) hzb
      exact hgap z hz ⟨lt_of_le_of_ne (not_lt.1 c1) h1.symm, lt_of_le_of_ne c2 h2⟩
    · rw [abs_of_pos (by linarith)]; linarith
  · rw [hφ, hφ]
    refine ⟨hord x y e', fun h1 => ?_⟩
    by_contra hn
    rcases eq_or_ne x y with rfl | hxy
    · exact lt_irrefl _ h1
    · exact lt_asymm h1 (hord y x e'.symm
        (lt_of_le_of_ne (not_lt.1 hn) (hginj y x e'.symm hxy.symm)))

end Canon.MarkedSurface

end
