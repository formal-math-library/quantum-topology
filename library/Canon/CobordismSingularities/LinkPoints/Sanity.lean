import Canon.CobordismSingularities.LinkPoints
import Canon.CobordismSingularities.Datum.Sanity
import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.LinkEvaluation
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.MarkedCircles

/-!
# Tests for the points of the strata of links

The link of a domain wall has exactly its two labelled points and the end of the half-interval
one, although the cylinders over them are uncountable; an empty link has none, the labels of the
cone points each have the points of their own link, and the marked
circles have as singular points exactly the marks and as regular points only points of the side
`x₀ ≥ 0`.
-/


namespace CobordismSingularities.LinkPointsSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open DatumSanity (twoLabelDatum)

/-- The link of a domain wall is two points: the positive one at the place `0`, the negative one
at the place `1`. -/
theorem wallDatum_linkPoints (n : ℕ) :
    (wallDatum n).linkPoints (0 : Fin 1) PUnit.unit (0 : Fin 1) =
      {(shiftInf 0 0, true), (shiftInf 1 0, false)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨h1, -, -, h4⟩ := mem_wallPoints.1 hβ
    fin_cases β
    · exact Or.inl (Prod.ext (by simpa using h1) (congrArg (fun y => y.proj.ofTopology) h4))
    · exact Or.inr (Prod.ext (by simpa using h1) (congrArg (fun y => y.proj.ofTopology) h4))
  · intro p hp
    let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
    have ht : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals (n + 1) 0) := by
      intro d
      simp only [linkIntervals, Nat.not_lt_zero, if_false]
      by_cases hd : (d : ℕ) = 0
      · simp only [hd, if_true, t]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      · simp only [hd, if_false, t]
        exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    rcases hp with rfl | rfl
    · exact ⟨(((shiftInf (((0 : Fin 2) : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, 0)),
        ⟨WithTopology.toTopology ⊥ true, wallFrame n true 0⟩),
        Set.mem_iUnion.2 ⟨0, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩,
        Prod.ext (congrArg (fun a => shiftInf a 0) Nat.cast_zero) rfl⟩
    · exact ⟨(((shiftInf (((1 : Fin 2) : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, 0)),
        ⟨WithTopology.toTopology ⊥ false, wallFrame n false 0⟩),
        Set.mem_iUnion.2 ⟨1, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩,
        Prod.ext (congrArg (fun a => shiftInf a 0) Nat.cast_one) rfl⟩

/-- They are two. -/
theorem wallDatum_linkPoints_encard (n : ℕ) :
    ((wallDatum n).linkPoints (0 : Fin 1) PUnit.unit (0 : Fin 1)).encard = 2 := by
  rw [wallDatum_linkPoints]
  exact Set.encard_pair fun h => Bool.noConfusion (congrArg Prod.snd h)

/-- The link of a manifold with free boundary is one point, at the origin. -/
theorem halfIntervalEnd_linkPoints (n : ℕ) :
    (halfIntervalEnd n).datum.linkPoints 0 (halfIntervalEnd n).singularLabel 0 =
      {(0, Link.regularLabel 0)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact Prod.ext ((StrSimplex.mem_graphInf_box _ _ _ w).1 hw).1 rfl
  · rintro _ rfl
    let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
    refine ⟨_, ⟨(((0, (t, ExtSimplex.vertex 0)), (0, 0)),
      ⟨PUnit.unit, ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
        (CobordismProgram.halfIntervalFrame n).repr.symm.toLinearEquiv) 0⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun d => ?_, rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [linkIntervals, Fin.val_zero, Nat.not_lt_zero, if_false]
    by_cases hd : (d : ℕ) = 0
    · simp only [hd, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hd, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- A stratum of a link has a point exactly when its cylinder is not empty. -/
theorem linkPoints_eq_empty {n k : ℕ} (X : SingularityDatum n k) (i : Fin k)
    (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1)) :
    X.linkPoints i x j = ∅ ↔ X.link i x j = ∅ :=
  Set.image_eq_empty

/-- Of the two labels of cone points of `twoLabelDatum` the first has no points of its link, the
second some. -/
theorem twoLabelDatum_linkPoints (n : ℕ) :
    (twoLabelDatum n).linkPoints (0 : Fin 1) (false : Bool) (0 : Fin 1) = ∅ ∧
      ((twoLabelDatum n).linkPoints (0 : Fin 1) (true : Bool) (0 : Fin 1)).Nonempty :=
  ⟨Set.image_empty _, (DatumSanity.pointLink_nonempty n).image _ |>.image _⟩

/-- The places of the singular points of `r` marked circles are the `r` marks. -/
theorem markedCircles_linkPoints (n r : ℕ) :
    Prod.fst '' (markedCirclesDatum n r).linkPoints (1 : Fin 2) PUnit.unit (1 : Fin 2) =
      (fun c : ℕ => extendZero 3 ![0, 0, (c : ℝ)]) '' Set.Iio r :=
  (Set.image_image _ _ _).trans (markedCirclesDatum_singular n r PUnit.unit)

/-- The places of the regular stratum of marked circles keep to the side `x₀ ≥ 0` of their
vertices, although the velocities there point to both sides. -/
theorem markedCircles_regular_linkPoints (n r : ℕ) :
    ∀ p ∈ (markedCirclesDatum n r).linkPoints (1 : Fin 2) PUnit.unit (0 : Fin 2),
      0 ≤ p.1 0 := by
  rintro _ ⟨_, ⟨y, -, hy, u, -, -, rfl⟩, rfl⟩
  exact hy 0 Nat.zero_lt_one

end CobordismSingularities.LinkPointsSanity
