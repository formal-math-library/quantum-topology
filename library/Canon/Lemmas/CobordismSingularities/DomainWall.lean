import Canon.CobordismSingularities.DomainWall

/-!
# Both sides of a domain wall

The link of a wall of `CobordismSingularities.wallDatum` has a point of each side, so next to
every point of a wall of a bordism there are regular points of both labels.

## Main results

* `CobordismSingularities.wallDatum_exists_point`: the two points.
* `CobordismSingularities.wallDatum_exists_both_sides`: both labels occur at every wall.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n : ℕ}

/-- The link of a wall of `wallDatum` has, at every time of its box, a point of each side: the
positive one at the place `0`, the negative one at the place `1`, with last frame value the radial
component on the positive and its negative on the negative side. -/
theorem wallDatum_exists_point (s : Bool) {t : Fin (n + 1) → ℝ}
    (ht : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0)) (v : Fin (n + 1) → ℝ) :
    ∃ z ∈ (wallDatum n).link 0 PUnit.unit 0,
      z.2.proj.ofTopology = s ∧ z.1.1.2.1 = t ∧ z.1.2.2 = v ∧
        z.1.1.1 0 = (if s then 0 else 1) ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n) =
          if s then v 0 else -v 0 := by
  let β : Fin 2 := if s then 0 else 1
  have hs : wallPointSide β = s := by cases s <;> rfl
  refine ⟨(((shiftInf ((β : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, v)),
    ⟨WithTopology.toTopology ⊥ (wallPointSide β), wallFrame n (wallPointSide β) v⟩),
      Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩, hs, rfl, rfl, ?_, ?_⟩
  · cases s <;> simp [β, shiftInf]
  · show wallFrame n (wallPointSide β) v (Fin.last n) = _
    rw [hs]
    show (CobordismProgram.halfIntervalFrame n).repr.symm (WithLp.toLp 2 fun d =>
      (if s = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ) (v d))
        (Fin.last n) = _
    rw [← OrthonormalBasis.sum_repr_symm]
    refine (CobordismProgram.sum_halfIntervalFrame_last n _).trans ?_
    cases s <;> simp

/-- **Both sides at every wall** of `wallDatum`: over a point of the singular stratum of a bordism
there are, at the same time and with radial coordinate `0`, regular points of both labels. -/
theorem wallDatum_exists_both_sides {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((wallDatum n).bord.obj m).obj K).obj L)
    (β : Fin m) {zS : (wallDatum n).toShape.Graph 1 L.unop.len}
    (hS : zS ∈ p.1.2 1 β) (s : Bool) :
    ∃ z ∈ p.1.2 0 β, z.2.proj.ofTopology = s ∧ z.1.1.2 = zS.1.1.2 ∧ z.1.1.1 0 = 0 := by
  obtain ⟨⟨t, q⟩, ht⟩ : (boxFamily (linkIntervals (n + 1) 0)).Nonempty :=
    ⟨(fun i => ((linkIntervals (n + 1) 0 i).a 0 (ExtSimplex.vertex 0) +
        (linkIntervals (n + 1) 0 i).b (Fin.last _) (ExtSimplex.vertex 0)) / 2,
      ExtSimplex.vertex 0), fun i => by
        have := (linkIntervals (n + 1) 0 i).lt 0 (ExtSimplex.vertex 0)
        have := (linkIntervals (n + 1) 0 i).b_mono 0 (Fin.last _) (Fin.zero_le _)
          (ExtSimplex.vertex 0)
        constructor <;> linarith⟩
  obtain rfl : q = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨zE, hE, hs, -, hv, -, -⟩ :=
    wallDatum_exists_point s ht (linkDirection (n + 1) 0 0 zS.2.snd)
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 0 0 β
  let z : (wallDatum n).toShape.Graph 0 L.unop.len :=
    (((Pi.single (radialCoord 1 0) 0 + linkEmb 1 0 zE.1.1.1 + zS.1.1.1, zS.1.1.2),
      (Pi.single (radialCoord 1 0) 0 + linkEmb 1 0 zE.1.2.1 + zS.1.2.1, zS.1.2.2)), zE.2)
  have h0 : z.1.1.1 0 = 0 := by
    have h1 : linkEmb 1 0 zE.1.1.1 0 = 0 := Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => by
      simp [linkCoord] at hq
    have h2 : zS.1.1.1 0 = 0 := (p.2.2.1 1 β zS hS 0 (by simp [stratumCoords])).1
    show (Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) 0 + linkEmb 1 0 zE.1.1.1 0 + zS.1.1.1 0 =
      0
    simp [h1, h2]
  refine ⟨z, (hε z ?_).2 ⟨zS, hS, zE, hE, 0, 0, le_rfl, rfl, rfl, hv, rfl⟩, hs, rfl, h0⟩
  show z.1.1.1 (radialCoord 1 0) < ε zS.1.1.2
  exact lt_of_eq_of_lt h0 (hpos _ (SingularityShape.Tuple.subset_box p _ β hS))

end CobordismSingularities
