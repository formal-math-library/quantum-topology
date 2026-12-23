import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.ShallowWall

/-!
# The walls of a step of flattening at depth zero and along maps of simplices

At depth zero a step of flattening keeps all walls, and it commutes with the maps of extended
simplices.

## Main results

* `CobordismSingularities.Extend.flatWalls_of_depth_eq_zero`: the walls at depth zero.
* `CobordismSingularities.Extend.flatWalls_spatial`: the walls over a map of simplices.
-/

open HigherBord Set Function

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i₀ : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ}

/-- A push of depth zero keeps the points and vectors on the half-line. -/
theorem pushPair_zero {c : ℕ} {y : PointVector} (h : 0 ≤ y.1 c) :
    pushPair c W 0 y = y := by
  simp [pushPair, push, pushRate, pushLine, max_eq_right h]

/-- **At depth zero the walls are kept.** -/
theorem flatWalls_of_depth_eq_zero (h : IsCorrectable p i₀ A W d) (hd : ∀ s, d s = 0) :
    flatWalls W d i₀ p = p.walls := by
  funext i j β
  rw [flatWalls]
  split_ifs with hi hdeep
  · rw [shallowWall_eq h hi, walls_eq, show flatStrata p i₀ A W d i.succ β = p.strata i.succ β from
      flatStrata_of_depth_eq_zero h hd i.succ β]
    refine image_congr fun q hq => Prod.ext rfl ?_
    have hq' : q ∈ X.toStructured.wallDomain i j (flatStrata p i₀ A W d i.succ β) := by
      rwa [flatStrata_of_depth_eq_zero h hd]
    obtain ⟨h0, hmove⟩ := (mem_shallowSource_iff h hi j).1 hq'
    have he : movePush (radialCoord k i₀) W d q.1 = q.1 := by
      rw [movePush_eq, hd, pushPair_zero (W := W) h0]
    have := pushPair_shallowFun hi j hmove
    rw [he, hd, pushPair_zero (by simpa only [shallowFun, update_self] using h0)] at this
    exact this
  · obtain ⟨hi, hj⟩ := hdeep
    let j₀ : Fin ((i₀ : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hX := h.isLink
    have hwide := h.wide i hi β
    show deepWall _ _ W d (p.walls i (upIndex hi j₀) β) = p.walls i (upIndex hi j₀) β
    rw [deepWall_eq hX hi j₀ h.depth hwide h.length_le, walls_eq]
    refine image_congr fun q hq => Prod.ext rfl ?_
    have h0 := coord_nonneg_of_mem hX hi j₀ hwide h.depth.pos hq
    obtain ⟨hpush, hdown, hup⟩ := deepFun_spec hX hi j₀ h.depth hwide h.length_le hq
    have hnn : 0 ≤ (deepIdent W d p β hi j₀ q).1 (radialCoord k i₀) := by
      rcases le_or_gt (q.2.1 (radialCoord i i₀)) (d q.1.1.2.2) with hle | hlt
      · rw [(hdown hle).1]
        exact h0
      · exact ((h.depth.mem _).1.trans_lt (hup hlt)).le
    rw [pushSource, hd, pushPair_zero hnn, pushPair_zero h0] at hpush
    exact hpush
  · rfl

/-- The walls after the step commute with the maps of simplices. -/
theorem flatWalls_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    flatWalls W (fun s => d (ExtSimplex.map f s)) i₀ (p.spatial f) i j β =
      WallGraph.map f ⁻¹' flatWalls W d i₀ p i j β := by
  unfold flatWalls
  split_ifs <;> rfl

end CobordismSingularities.Extend
