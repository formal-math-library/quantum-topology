/-
The two poles of the double and the two layers of its straight collar.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionCollar

/-!
# The poles of the double

A triangle of the double has one corner at a pole, that of its own side.  So the layer at the
lower pole lies over the triangles below and the outer layer leaves it where it is: each layer
is straight in the straight collar.

## Main results

* `FieldTheoryResults.Orbifold.doublePattern_vertex_eq_pole`: the corners at the poles.
* `FieldTheoryResults.Orbifold.doublePattern_cornerWeight`: the weight at a pole.
* `FieldTheoryResults.Orbifold.doublePattern_shrink_layerPoint`: the inner layer stays.
-/

open Set Function DefectTQFT
open scoped Manifold
open Canon.StandardSurface (lift)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- **The corner at a pole is the polar corner of a triangle on its side.** -/
theorem doublePattern_vertex_eq_pole {x : RegionIndex g} {c b : Bool} {l : Fin 3}
    (h : (doublePattern hδ hK).tri (doubleIndex g (x, c)) (stdSimplex.vertex l) =
      doublePole g δ b) :
    b = regionAbove x ∧ l = poleIdx (regionAbove x) := by
  rw [doublePattern_tri, doublePole] at h
  have hp := ((lift_eq_lift_iff (hδ.profile_nonneg _ _) (hδ.profile_nonneg _ _)).1 h).1
  obtain ⟨e, -⟩ := (hδ.glue h₀ _ _ _ _).1 hp
  obtain ⟨m, hm, hw⟩ := mem_range_regionCorner h₀ e (m := l) (by simp)
  have hmp : m = poleIdx b := by
    by_contra hne
    simp [hne] at hw
  subst hmp
  rw [show regionCorner (.inr ((0 : Fin (g + 1)), b) : RegionIndex g) (poleIdx b) = poleVertex b
    from (endCorners_idx b _ _).1] at hm
  rcases regionCorner_cases x l with ⟨rfl, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hm
  · refine ⟨?_, rfl⟩
    cases b <;> cases hx : regionAbove x <;> simp [hx, poleVertex] at hm ⊢
  all_goals cases b <;> simp [poleVertex] at hm

/-- The weight at a pole. -/
theorem doublePattern_cornerWeight (x : RegionIndex g) (c b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    (doublePattern hδ hK).cornerWeight (doublePole g δ b)
        ((doublePattern hδ hK).tri (doubleIndex g (x, c)) q) =
      if b = regionAbove x then q (poleIdx b) else 0 := by
  split_ifs with hb
  · subst hb
    exact (doublePattern hδ hK).cornerWeight_of_corner (doublePattern_vertex_pole hδ hK x c) q
  · by_contra hne
    obtain ⟨l, hl⟩ := (doublePattern hδ hK).exists_corner_of_pos hne
    exact hb (doublePattern_vertex_eq_pole hδ hK hl).1

/-- A corner at a pole lies in a triangle on that side. -/
theorem doublePattern_cornersAt {b : Bool}
    (a : (doublePattern hδ hK).CornersAt (doublePole g δ b)) :
    ∃ x c, a.1 = (doubleIndex g (x, c), poleIdx b) ∧ regionAbove x = b := by
  obtain ⟨⟨i, l⟩, hl⟩ := a
  obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex g).surjective i
  obtain ⟨e, e'⟩ := doublePattern_vertex_eq_pole hδ hK hl
  exact ⟨x, c, Prod.ext rfl (e'.trans (congrArg poleIdx e.symm)), e.symm⟩

/-- **The outer layer leaves the inner one in place.** -/
theorem doublePattern_shrink_layerPoint
    (a : (doublePattern hδ hK).CornersAt (doublePole g δ false)) (y : stdSimplex ℝ (Fin 4)) :
    (doublePattern hδ hK).shrink (doublePole g δ true)
        ((doublePattern hδ hK).layerPoint true a.1 y) =
      (doublePattern hδ hK).layerPoint true a.1 y := by
  obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
  obtain ⟨h₁, h₂⟩ := (doublePattern hδ hK).cylinderDiffeomorph_shrink (doublePole g δ true)
    ((doublePattern hδ hK).layerPoint true a.1 y)
  have h0 : (doublePattern hδ hK).cornerWeight (doublePole g δ true)
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doublePattern hδ hK).layerPoint true a.1 y)).2) = 0 := by
    rw [((doublePattern hδ hK).cylinderDiffeomorph_layerPoint true a.1 y).2]
    refine (congrArg (fun p => (doublePattern hδ hK).cornerWeight (doublePole g δ true)
      ((doublePattern hδ hK).tri p (stdSimplex.map a.1.2.predAbove y)))
      (congrArg Prod.fst ha)).trans ?_
    exact (doublePattern_cornerWeight hδ hK x c true _).trans (if_neg (by rw [hx]; decide))
  apply (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective
  refine Prod.ext (Subtype.ext ?_) ?_
  · refine h₁.trans ?_
    rw [SurfacePattern.roof, h0]
    simp
  · exact h₂

end FieldTheoryResults.Orbifold
