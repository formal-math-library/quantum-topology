/-
Unions of framed links on two sides of a plane.
-/
import Canon.Bridge.Proofs.SpinModular.Link.Apart

/-!
# One framed link far below another

The union of two framed links on the two sides of a vertical plane is isotopic to every union of
links isotopic to them in which the one lies far below the other.

## Main results

* `Canon.SpatialFramedLink.exists_isIsotopic_join_below_of_sides`
-/

open scoped ContDiff
open Function Set

namespace Canon.SpatialFramedLink

/-- A framed link translated by zero is itself. -/
private theorem moved_zero (F : SpatialFramedLink) :
    F.moved one_ne_zero (0 : EuclideanSpace ℝ (Fin 3)) = F := by
  obtain ⟨⟨n, γ, _, _, _, _⟩, w, _⟩ := F
  simp only [moved]
  congr <;> simp

/-- The coordinates of a point are bounded by its norm. -/
private theorem abs_apply_le (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x k

/-- Two framed links on the two sides of a plane may be replaced by any links isotopic to them,
the one a translate far below the other. -/
theorem exists_isIsotopic_join_below_of_sides {A B G₁ G₂ : SpatialFramedLink} (hap : A.IsApart B)
    (hA : ∀ i t, A.curve i t 0 < 0) (hB : ∀ j t, 0 < B.curve j t 0) (h₁ : A.IsIsotopic G₁)
    (h₂ : B.IsIsotopic G₂) :
    ∃ (c : EuclideanSpace ℝ (Fin 3)) (h : G₁.IsApart (G₂.moved one_ne_zero c)),
      (A.join B hap).IsIsotopic (G₁.join (G₂.moved one_ne_zero c) h) ∧
      ∀ i j s t, (G₂.moved one_ne_zero c).curve j t 2 < G₁.curve i s 2 := by
  obtain ⟨R₁, -, hG₁, hj₁⟩ := h₁.exists_join
  obtain ⟨R₂, hB₂, hG₂, hj₂⟩ := h₂.exists_join
  set S := max R₁ 0 + max R₂ 0 + 2 with hS
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (-S) with hc
  have hc0 : ∀ u : ℝ, (u • c) 0 = 0 := fun u => by simp [hc]
  have hc2 : c 2 = -S := by simp [hc]
  have := le_max_left R₁ 0
  have := le_max_left R₂ 0
  have := le_max_right R₁ 0
  have := le_max_right R₂ 0
  have hside : ∀ u : ℝ, A.IsApart (B.moved one_ne_zero (u • c)) := fun u i j s t e => by
    have h := hB j t
    have h' := hA i s
    rw [e] at h'
    simp only [moved, one_smul, PiLp.add_apply, hc0, zero_add] at h'
    linarith
  have m₀ := join_moved_isIsotopic (A := A) (K := B) (a := fun _ => 1) (fun _ => one_ne_zero)
    (c := fun u : ℝ => u • c) contDiff_const (contDiff_id.smul contDiff_const) hside
  simp only [zero_smul, one_smul, moved_zero] at m₀
  have hlow : ∀ (G : SpatialFramedLink), (∀ j t, ‖G.curve j t‖ ≤ R₂) → ∀ j t,
      (G.moved one_ne_zero c).curve j t 2 < -R₁ := fun G hG j t => by
    simp only [moved, one_smul, PiLp.add_apply, hc2]
    linarith [le_abs_self (G.curve j t 2), abs_apply_le (G.curve j t) 2, hG j t]
  have hfar : ∀ (G : SpatialFramedLink), (∀ j t, ‖G.curve j t‖ ≤ R₂) → ∀ j t,
      R₁ < ‖(G.moved one_ne_zero c).curve j t - 0‖ := fun G hG j t => by
    rw [sub_zero]
    linarith [abs_apply_le ((G.moved one_ne_zero c).curve j t) 2, hlow G hG j t,
      neg_abs_le ((G.moved one_ne_zero c).curve j t 2)]
  have hbelow : ∀ i j s t, (G₂.moved one_ne_zero c).curve j t 2 < G₁.curve i s 2 :=
    fun i j s t => (hlow G₂ hG₂ j t).trans_le (by
      linarith [neg_abs_le (G₁.curve i s 2), abs_apply_le (G₁.curve i s) 2, hG₁ i s])
  have q₂ : G₁.IsApart (B.moved one_ne_zero c) := fun i j s t e => by
    have := hlow B hB₂ j t
    rw [← e] at this
    linarith [neg_abs_le (G₁.curve i s 2), abs_apply_le (G₁.curve i s) 2, hG₁ i s]
  have q₁ : A.IsApart (B.moved one_ne_zero c) := one_smul ℝ c ▸ hside 1
  have m₁ := hj₁ 0 (B.moved one_ne_zero c) (hfar B hB₂) (by rw [moved_zero]; exact q₁)
    (by rw [moved_zero]; exact q₂)
  simp only [moved_zero] at m₁
  have hG : ∀ i s, R₂ < ‖G₁.curve i s - c‖ := fun i s => by
    have h1 := abs_apply_le (G₁.curve i s - c) 2
    rw [PiLp.sub_apply, hc2] at h1
    linarith [le_abs_self (G₁.curve i s 2 - -S), neg_abs_le (G₁.curve i s 2),
      abs_apply_le (G₁.curve i s) 2, hG₁ i s]
  have q₄ : (G₂.moved one_ne_zero c).IsApart G₁ := fun j i t s e =>
    (hbelow i j s t).ne (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e)
  have m₂ := hj₂ c G₁ hG q₂.symm q₄
  exact ⟨c, q₄.symm, (((m₀.trans m₁).trans (join_isIsotopic_comm _)).trans m₂).trans
    (join_isIsotopic_comm _), hbelow⟩

end Canon.SpatialFramedLink
