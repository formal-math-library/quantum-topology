import Canon.CobordismSingularities.Collar.Proofs.PointBelow
import Canon.CobordismSingularities.Structured.Proofs.Collar.EncodeRotation
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointRotation

/-!
# The bordisms of the point datum are framed bordisms equivariantly

A matrix of size `m = n - (c + 1)` rotates a framed bordism of dimension `m + 1`, with or without
free boundary, by `diag(g, 1)`.  Its strata as a bordism of the point of codimension `c + 1`, or
of the datum below it, are then rotated.

## Main definitions

* `CobordismSingularities.Collar.rotateFrGraph γ z`: a triple rotated by `diag(γ, 1)`.
* `CobordismSingularities.Collar.framedRotationModObj m n i`: `O(m)` on framed bordisms of
  dimension `m + 1` in `n` directions.

## Main results

* `CobordismSingularities.Collar.pointGraphs_rotate`, `pointBelowGraphs_rotate`: rotated strata.
* `CobordismSingularities.Collar.pointBelowHomIsModHom`: the map from framed bordisms is
  equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow

noncomputable section

namespace CobordismSingularities.Collar

open CobordismProgram.Fold (FrGraph frameCoord)

variable {n c m d a b l : ℕ}

/-- Reading a vector in the same dimension commutes with `diag(g, 1)`. -/
theorem reframe_blockMatrix (hab : a = b) (h : d ≤ a) (h' : d ≤ b)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin a)) :
    reframe b (orthogonalLinearEquiv (blockMatrix h g) v) =
      orthogonalLinearEquiv (blockMatrix h' g) (reframe b v) := by
  subst hab
  have e : ∀ w : EuclideanSpace ℝ (Fin a), reframe a w = w := fun w => by
    ext ⟨q, hq⟩
    exact reframe_apply w hq hq
  rw [e, e]

/-- A triple of a framed bordism of dimension `m + 1` rotated by `diag(γ, 1)`. -/
def rotateFrGraph (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin m) ℝ) (z : FrGraph m n l) :
    FrGraph m n l :=
  GraphInf.post (rotateTotal fun s => blockMatrix (Nat.le_succ m) (γ s)) z

variable (hc : c + 1 ≤ n)
  (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ)
  (GW : Set (FrGraph (n - (c + 1)) n l))

include hc in
/-- The product with the point of a rotated graph is rotated. -/
theorem linkProduct_rotate (ι L : ℕ → ℕ) (h : n - (c + 1) ≤ n - c) :
    linkProduct ι L c (rotateFrGraph γ '' GW) (pointEnd n c c) =
      rotateStratumGraph (fun s => blockMatrix h (γ s)) ''
        linkProduct ι L c GW (pointEnd n c c) := by
  rw [linkProduct_pointEnd hc, linkProduct_pointEnd hc]
  simp only [Set.image_image]
  refine Set.image_congr fun z _ => Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
  exact reframe_blockMatrix (show n - (c + 1) + 1 = n - c by omega) _ h _ _

include hc in
/-- **The strata of a rotated bordism with free boundary** are rotated. -/
theorem pointGraphs_rotate (j : Fin (c + 2)) :
    pointGraphs n c (rotateFrGraph γ '' GW) j =
      rotateStratumGraph (fun s => strataBlock (sub_succ_le_sub le_rfl) j (γ s)) ''
        pointGraphs n c GW j := by
  induction j using Fin.lastCases with
  | last =>
    rw [pointGraphs_last, pointGraphs_last]
    -- the frames of the wall are the first vectors
    have key : ∀ (zW : FrGraph (n - (c + 1)) n l) (q : Fin (n - (c + 1))),
        frameCoord (rotateFrGraph γ zW) q.castSucc = orthogonalLinearEquiv (γ zW.1.1.2.2)
          (WithLp.toLp 2 fun p : Fin (n - (c + 1)) => frameCoord zW p.castSucc) q :=
      fun zW q => (orthogonalLinearEquiv_blockMatrix _ _ _ q.castSucc).trans (dif_pos q.isLt)
    have hfull : ∀ (g : Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ)
        (h : n - (c + 1) ≤ n - (c + 1)) (v : EuclideanSpace ℝ (Fin (n - (c + 1)))),
        orthogonalLinearEquiv (blockMatrix h g) v = orthogonalLinearEquiv g v := fun g h v => by
      ext q
      exact (orthogonalLinearEquiv_blockMatrix _ _ _ q).trans (dif_pos q.isLt)
    ext z
    constructor
    · rintro ⟨_, ⟨zW, hW, rfl⟩, h0, hv, h1, h2, h3, h4⟩
      refine ⟨(z.1, ⟨z.2.proj, WithLp.toLp 2 fun p => frameCoord zW p.castSucc⟩),
        ⟨zW, hW, h0, hv, h1, h2, h3, fun q => rfl⟩,
        Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))⟩
      refine (hfull _ _ _).trans (PiLp.ext fun q => ((h4 q).trans ?_).symm)
      rw [key zW q, show zW.1.1.2.2 = z.1.1.2.2 from
        (congrArg (fun y : TotalInf n l => y.2.2) h1 :).symm]
      rfl
    · rintro ⟨w, ⟨zW, hW, h0, hv, h1, h2, h3, h4⟩, rfl⟩
      refine ⟨_, ⟨zW, hW, rfl⟩, h0, hv, h1, h2, h3, fun q => ?_⟩
      refine Eq.trans ?_ (key zW q).symm
      show orthogonalLinearEquiv _ w.2.snd q = _
      rw [show w.1.1.2.2 = zW.1.1.2.2 from (congrArg (fun y : TotalInf n l => y.2.2) h1 :),
        show WithLp.toLp 2 (fun p : Fin (n - (c + 1)) => frameCoord zW p.castSucc) = w.2.snd from
          PiLp.ext fun p => (h4 p).symm]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (n - (c + 1))) => v q) (hfull _ _ _)
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      rw [pointGraphs_bulk, pointGraphs_bulk]
      exact linkProduct_rotate hc γ GW _ _ _
    | cast j =>
      rw [pointGraphs_eq_empty _ (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt),
        pointGraphs_eq_empty _ (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt)]
      exact (Set.image_empty _).symm

include hc in
/-- **The strata of a rotated framed bordism** in the datum below the point are rotated. -/
theorem pointBelowGraphs_rotate (j : Fin (c + 1)) :
    pointBelowGraphs n c (rotateFrGraph γ '' GW) j =
      rotateStratumGraph (fun s => strataBlock (sub_succ_le_sub (Nat.le_succ c)) j (γ s)) ''
        pointBelowGraphs n c GW j := by
  induction j using Fin.lastCases with
  | last =>
    rw [pointBelowGraphs_last, pointBelowGraphs_last]
    exact linkProduct_rotate hc γ GW _ _ _
  | cast j =>
    rw [pointBelowGraphs_castSucc, pointBelowGraphs_castSucc]
    exact (Set.image_empty _).symm

/-- The action of `O(m)` on the framed bordisms of dimension `m + 1` in `n` directions through
`g ↦ diag(g, 1)`. -/
abbrev framedRotationModObj (m n : ℕ) (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin m) ℝ))
      ((Functor.uncurry.obj (PBordFrGamma (m + 1) n)).obj i) :=
  ((Mod.comap (extSing.map (blockInclusion m))).obj
    (((PBordFrGamma.mod (m + 1) n).obj i.1).obj i.2)).mod

/-- **The framed bordisms map to those of the datum below the point equivariantly.** -/
theorem pointBelowHomIsModHom (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (framedRotationModObj (n - (c + 1)) n i)
      (shapeModObj (isRotationStableGraphs_pointBelow hc) i) ((pointBelowHom hc).app i) := by
  let _ := framedRotationModObj (n - (c + 1)) n i
  let _ := shapeModObj (isRotationStableGraphs_pointBelow hc) i
  exact ⟨by
    ext L p
    exact Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
      pointBelowGraphs_rotate hc (fun s => (show C(ExtSimplex _, _) from p.1) s) _ j))⟩

end CobordismSingularities.Collar
