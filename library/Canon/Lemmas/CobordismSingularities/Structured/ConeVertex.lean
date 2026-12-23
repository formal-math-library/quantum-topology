import Canon.CobordismSingularities.Structured.Evaluation
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismSingularities.ConeStrata
import Canon.Lemmas.CobordismSingularities.Structured.HalfCellStrata

/-!
# The vertex of the cone on a smoothed link

At its vertex the cone on the link at a smoothed frame is framed by that frame, so it determines the
frame.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.exists_mem_cone_last`: the vertical vectors at
  the vertex.
* `CobordismSingularities.StructuredSingularityDatum.snd_eq_of_mem_cone_last`: their values.
* `CobordismSingularities.StructuredSingularityDatum.forgetSmoothing_eq_of_cone_eq`: frames with the
  same cone are equal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- Every vertical vector occurs at the vertex of the cone. -/
theorem exists_mem_cone_last (s : X.smoothFrames _⦋0⦌) (v : Fin (n - (k + 1)) → ℝ) :
    ∃ z ∈ (X.cone s).1.2.1 (Fin.last (k + 1)) (0 : Fin 1),
      ∀ q : Fin (n - (k + 1)), z.1.2.2 ⟨k + 1 + q, by omega⟩ = v q := by
  let d := n - (k + 1)
  let zS : (halfIntervalEnd d).datum.toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (Fin.cons 0 v : Fin (d + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ (halfIntervalEnd d).singularLabel,
        vertexFrame (halfIntervalEnd d).datum.length_le (Fin.cons 0 v)⟩)
  have hS : zS ∈ (((halfIntervalSuspensionCell k d X.length_eq).app
      ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (ULift.up ⟨(𝟙 _, 1), fun h =>
        absurd h (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)⟩)).1.2.1.2
          (Fin.last 1) (0 : Fin 1) := by
    rw [halfIntervalSuspensionCell_graphs X.length_eq
      (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)]
    refine ((halfIntervalEnd d).datum.coneGraphs_last
      (halfIntervalEnd d).singularLabel (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun q hq => ?_, rfl⟩
    · rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
      norm_num [zS]
    · rw [show q = 0 from Fin.ext (Nat.lt_one_iff.1 hq)]
      rfl
  refine ⟨(productVector (wallSlotEmb k) zS.1 0, _),
    (X.productBdryStrata_last _ _ _ _ (0 : Fin 1)).symm.subset ⟨zS, hS, rfl, rfl⟩, fun q => ?_⟩
  simp [productVector, lastTimes, zS, show ¬ (k + 1 + (q : ℕ) < k) by omega,
    show k + 1 + (q : ℕ) - k = q + 1 by omega, ← Fin.succ_mk]

/-- At the vertex of the cone a vertical vector has as value the combination of the frame with its
last components as coefficients. -/
theorem snd_eq_of_mem_cone_last (s : X.smoothFrames _⦋0⦌)
    {z : X.toStructuredShape.Graph (Fin.last (k + 1)) 0}
    (hz : z ∈ (X.cone s).1.2.1 (Fin.last (k + 1)) (0 : Fin 1)) :
    z.2 = (⟨(s.1.1 (ExtSimplex.vertex 0)).proj, (s.1.1 (ExtSimplex.vertex 0)).basis.repr.symm
      (WithLp.toLp 2 fun p => z.1.2.2 ⟨k + 1 + p, by omega⟩)⟩ : X.topBundle.Total) := by
  obtain ⟨zS, hS, h1, h2⟩ := (X.productBdryStrata_last _ _ _ _ (0 : Fin 1)).subset hz
  rw [halfIntervalSuspensionCell_graphs X.length_eq
    (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)] at hS
  obtain ⟨-, -, -, -, -, h6⟩ :=
    ((halfIntervalEnd (n - (k + 1))).datum.coneGraphs_last _ (0 : Fin 1)).subset hS
  have e : zS.2.snd = WithLp.toLp 2 fun p : Fin (n - (k + 1)) =>
      z.1.2.2 ⟨k + 1 + p, by omega⟩ := by
    rw [h1, h6]
    refine congrArg (WithLp.toLp 2) (funext fun p => ?_)
    show zS.1.2.2 _ = lastTimes n k 0 zS.1.2.2 _
    rw [lastTimes, if_neg (by show ¬ (k + 1 + (p : ℕ) < k); omega)]
    exact congrArg _ (Fin.ext (by show 1 + (p : ℕ) = k + 1 + p - k; omega))
  rw [h2, Subsingleton.elim zS.1.1.2.2 (ExtSimplex.vertex 0), e]

/-- The cone on the link at a smoothed frame determines the frame. -/
theorem forgetSmoothing_eq_of_cone_eq {s s' : X.smoothFrames _⦋0⦌} (h : X.cone s = X.cone s') :
    X.forgetSmoothing.app (op ⦋0⦌) s = X.forgetSmoothing.app (op ⦋0⦌) s' := by
  have key : ∀ v : Fin (n - (k + 1)) → ℝ,
      (⟨(s.1.1 (ExtSimplex.vertex 0)).proj, (s.1.1 (ExtSimplex.vertex 0)).basis.repr.symm
        (WithLp.toLp 2 v)⟩ : X.topBundle.Total) =
      ⟨(s'.1.1 (ExtSimplex.vertex 0)).proj, (s'.1.1 (ExtSimplex.vertex 0)).basis.repr.symm
        (WithLp.toLp 2 v)⟩ := fun v => by
    obtain ⟨z, hz, h1⟩ := X.exists_mem_cone_last s v
    obtain rfl : _ = v := funext h1
    exact (X.snd_eq_of_mem_cone_last s hz).symm.trans (X.snd_eq_of_mem_cone_last s' (h ▸ hz))
  have hβ : ∀ β β' : X.TopFrame, (∀ v : Fin (n - (k + 1)) → ℝ,
      (⟨β.proj, β.basis.repr.symm (WithLp.toLp 2 v)⟩ : X.topBundle.Total) =
        ⟨β'.proj, β'.basis.repr.symm (WithLp.toLp 2 v)⟩) → β = β' := by
    rintro ⟨x, b⟩ ⟨x', b'⟩ hb
    obtain rfl : x = x' := congrArg Bundle.TotalSpace.proj (hb 0)
    refine congrArg (Bundle.TotalSpace.mk x) (DFunLike.coe_injective (funext fun i => ?_))
    have hi := eq_of_heq (Bundle.TotalSpace.mk.inj (hb (Pi.single i 1))).2
    exact (b.repr_symm_single i).symm.trans (hi.trans (b'.repr_symm_single i))
  refine ContinuousMap.ext fun (t : ExtSimplex 0) => ?_
  obtain rfl : t = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  exact hβ _ _ key

/-- The cones along a smoothed frame and along a rotated one differ. -/
theorem cone_smul_ne {g : (orthogonalSing (n - (k + 1))) _⦋0⦌} (hg : g ≠ oneApp _ _)
    (s : X.smoothFrames _⦋0⦌) :
    X.cone (smulApp (orthogonalSing (n - (k + 1))) X.smoothFrames g s) ≠ X.cone s := fun h => by
  refine hg (CobordismLow.smulApp_frames_injective (E := X.topBundle.Fiber) (op ⦋0⦌)
    (X.forgetSmoothing.app (op ⦋0⦌) s) ?_)
  exact (X.forgetSmoothing_eq_of_cone_eq h).trans (oneApp_smulApp _ _ _).symm

/-- The cone is not the empty bordism. -/
theorem unitPoint_cone_ne (s : X.smoothFrames _⦋0⦌) :
    (unitPoint (Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (X.cone s) ≠ X.cone s := fun h => by
  obtain ⟨z, hz, -⟩ := X.exists_mem_cone_last s 0
  have e : unitPoint (Functor.uncurry.obj X.bord) ((1 : ℕ), op (morphismIndex n (k + 1))) =
      (X.bord.map (toBasePoint (1 : ℕ))).app (op (morphismIndex n (k + 1))) := by
    simp [unitPoint, Functor.uncurry]
  rw [← h, e] at hz
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨hf, -⟩ := Set.mem_iUnion.1 hβ
  exact absurd hf (Fin.succ_ne_zero _).symm

end CobordismSingularities.StructuredSingularityDatum
