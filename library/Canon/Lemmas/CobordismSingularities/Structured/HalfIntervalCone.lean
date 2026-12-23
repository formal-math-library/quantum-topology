import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Structured.ProductGraphs

/-!
# The cone on the end of the half-interval

Near the free boundary a bordism of the datum of the end of the half-interval is the boundary
times the half-line: the framing of a vector is that of its component along the boundary,
followed by the component across it.

## Main results

* `CobordismSingularities.mem_coneGraph_halfIntervalEnd_iff`: the points and values of the cone.
-/

open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {d l : ℕ}

/-- In the frame of the half-interval a vector with component `b` across the boundary and `v`
along it is `v` followed by `b`. -/
theorem splitLast_halfIntervalFrame (b : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    splitLast ((CobordismProgram.halfIntervalFrame d).repr.symm
      (WithLp.toLp 2 (linkDirection (d + 1) 0 b v))) = (b, v) := by
  rw [← OrthonormalBasis.sum_repr_symm]
  refine Prod.ext ?_ ?_
  · exact (CobordismProgram.sum_halfIntervalFrame_last d (linkDirection (d + 1) 0 b v)).trans
      (by simp [linkDirection])
  · ext p
    simp only [splitLast]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p.succ]
    · simp [CobordismProgram.halfIntervalFrame, linkDirection, EuclideanSpace.basisFun_apply,
        finRotate_symm_apply, eq_sub_iff_add_eq, Fin.coeSucc_eq_succ]
    · intro i _ hi
      simp only [CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex_apply,
        EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply]
      rw [if_neg, smul_zero]
      intro h
      refine hi ?_
      rw [← (finRotate (d + 1)).apply_symm_apply i, ← h, finRotate_apply,
        Fin.coeSucc_eq_succ]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- A vector of a framing is determined by its first vectors and its last component. -/
theorem splitLast_injective : Function.Injective (splitLast (d := d)) := fun v w h => by
  ext p
  cases p using Fin.lastCases with
  | last => exact congrArg Prod.fst h
  | cast p => exact congrArg (fun x : EuclideanSpace ℝ (Fin d) => x p) (congrArg Prod.snd h)

/-- The stratum of codimension `0` of the cone on the end of the half-interval over a graph of
boundaries. -/
theorem mem_coneGraph_halfIntervalEnd_iff
    (H : Set ((halfIntervalEnd d).datum.toShape.Graph (Fin.succ 0) l))
    (z : (halfIntervalEnd d).datum.toShape.Graph 0 l) :
    z ∈ (halfIntervalEnd d).datum.toShape.coneGraph 0 0 H ↔
      ∃ zS ∈ H, ∃ a b : ℝ, 0 ≤ a ∧
        z.1.1 = (Pi.single 0 a + zS.1.1.1, zS.1.1.2) ∧
        z.1.2 = (Pi.single 0 b + zS.1.2.1, zS.1.2.2) ∧ splitLast z.2.snd = (b, zS.2.snd) := by
  have h0 : linkEmb 1 0 (0 : ℕ → ℝ) = 0 := funext fun p => by
    by_cases h : ∃ q, linkCoord 1 0 q = p
    · obtain ⟨q, rfl⟩ := h
      exact linkEmb_apply_linkCoord (Nat.zero_le 1) _ q
    · exact linkEmb_eq_zero (fun q hq => h ⟨q, hq⟩) _
  have hlink : ∀ (x : (halfIntervalEnd d).datum.toShape.Label (Fin.succ 0))
      (zE : StratumGraph (d + 1) 0 ((halfIntervalEnd d).datum.toShape.Label 0) 0),
      zE ∈ (halfIntervalEnd d).datum.toShape.link 0 x 0 ↔
        zE.1.1.1 = 0 ∧ zE.1.1.2 ∈ boxFamily (linkIntervals (d + 1) 0) ∧ zE.1.2.1 = 0 ∧
          zE.2.snd = (CobordismProgram.halfIntervalFrame d).repr.symm
            (WithLp.toLp 2 zE.1.2.2) := by
    intro x zE
    have hg := ((Link.baseDatum (0 : Fin (d + 1))).baseInclusion_graphs
      (Link.regularLabel (0 : Fin (d + 1)).val) _ (halfIntervalEnd d).cell).2.1
    have e : (halfIntervalEnd d).datum.toShape.link 0 x 0 =
        (Link.baseDatum (0 : Fin (d + 1))).baseGraph (Link.regularLabel (0 : Fin (d + 1)).val) ''
          (halfIntervalEndSimplex d).graphInf := congrFun hg 0
    rw [e]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
      refine ⟨h1, h2, h3, ?_⟩
      show w.2.snd = _
      rw [h4]
      rfl
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨(zE.1, ⟨PUnit.unit, (CobordismProgram.halfIntervalFrame d).repr.symm
        (WithLp.toLp 2 zE.1.2.2)⟩), (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, h2, h3, rfl⟩,
        Prod.ext rfl ?_⟩
      rw [← h4]
      obtain ⟨⟨⟨a⟩⟩, v⟩ := zE.2
      rfl
  constructor
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    obtain ⟨e1, -, e3, e4⟩ := (hlink _ _).1 hE
    refine ⟨zS, hS, a, b, ha, ?_, ?_, ?_⟩
    · rw [h1, e1]
      show ((Pi.single 0 a + linkEmb 1 0 0 + zS.1.1.1, zS.1.1.2) : TotalInf (d + 1) l) = _
      rw [h0, add_zero]
    · rw [h2, e3]
      show ((Pi.single 0 b + linkEmb 1 0 0 + zS.1.2.1, zS.1.2.2) :
        (ℕ → ℝ) × (Fin (d + 1) → ℝ)) = _
      rw [h0, add_zero]
    · rw [h4, e4, h3]
      exact splitLast_halfIntervalFrame b zS.2.snd
  · rintro ⟨zS, hS, a, b, ha, h1, h2, h3⟩
    let t : Fin (d + 1) → ℝ := fun q => if (q : ℕ) = 0 then 7 / 8 else 1 / 2
    let s : ExtSimplex 0 := ExtSimplex.map (fun _ => 0) zS.1.1.2.2
    let zE : StratumGraph (d + 1) 0 ((halfIntervalEnd d).datum.toShape.Label 0) 0 :=
      (((0, (t, s)), (0, linkDirection (d + 1) 0 b zS.2.snd)), z.2)
    have hE : zE ∈ (halfIntervalEnd d).datum.toShape.link 0 zS.2.proj.ofTopology 0 := by
      refine (hlink _ _).2 ⟨rfl, fun q => ?_, rfl, splitLast_injective ?_⟩
      · show (linkIntervals (d + 1) 0 q).a 0 s < t q ∧
          t q < (linkIntervals (d + 1) 0 q).b (Fin.last _) s
        by_cases hq : (q : ℕ) = 0
        · simp only [t, linkIntervals, if_neg (Nat.not_lt_zero _), if_pos hq, upperInterval]
          norm_num
        · simp only [t, linkIntervals, if_neg (Nat.not_lt_zero _), if_neg hq,
            IntSimplex.unitFamily]
          norm_num
      · exact h3.trans (splitLast_halfIntervalFrame b zS.2.snd).symm
    refine ⟨zS, hS, zE, hE, a, b, ha, ?_, ?_, rfl, rfl⟩
    · show _ = ((Pi.single 0 a + linkEmb 1 0 0 + zS.1.1.1, zS.1.1.2) : TotalInf (d + 1) l)
      rw [h0, add_zero]
      exact h1
    · show _ = ((Pi.single 0 b + linkEmb 1 0 0 + zS.1.2.1, zS.1.2.2) :
        (ℕ → ℝ) × (Fin (d + 1) → ℝ))
      rw [h0, add_zero]
      exact h2

end CobordismSingularities
