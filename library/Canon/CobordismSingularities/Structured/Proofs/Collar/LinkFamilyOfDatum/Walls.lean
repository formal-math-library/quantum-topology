import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Fibre
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily

/-!
# The walls over the points of the links of a datum

The representatives over the points of a link of a singularity datum are those of a fibre read
through a frame, so they have wall maps into it, zero on the radial vector, none at the stratum
`0`, keeping corners, and their points lie on the walls and corners of their strata.

## Main results

* `CobordismSingularities.Collar.walls_ofShape`, `radial_ofShape`, `corner_ofShape`,
  `walls_zero_ofShape`: the walls.
* `CobordismSingularities.Collar.wall_zero_ofShape`, `corner_zero_ofShape`: the points.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n k) {I : Fin k}
  {f : (ofShape X.toStructuredShape).Frame I.succ} {e : ℕ → ℝ}

/-- The fibres of the links of a shorter shape of a datum. -/
theorem isLinkFibre_truncate (i : Fin (I : ℕ))
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1))
      ((X.toStructuredShape.truncate I I.isLt.le).bundle i.succ).Fiber) :
    (X.toStructuredShape.truncate I I.isLt.le).IsLinkFibre i α :=
  X.isLink (i.castLE I.isLt.le) α

/-- No walls over the points of the stratum `0`. -/
theorem walls_zero_ofShape {r : StratumRep ((ofShape X.toStructuredShape).cutLength I) 0}
    (h : (e, r) ∈ (ofShape X.toStructuredShape).link I f 0) : r.walls = fun _ ↦ ∅ := by
  rw [show r.walls = _ from h.2.1]
  funext j'
  exact Set.eq_empty_of_forall_notMem fun w ⟨_, i', _, hi', _⟩ ↦ Nat.succ_ne_zero _ hi'

variable {i : Fin (I : ℕ)} {r : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ}
  (h : (e, r) ∈ (ofShape X.toStructuredShape).link I f i.succ)
include h

/-- The walls over a point are wall maps. -/
theorem walls_ofShape : IsWalls i r :=
  ((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 h).isWalls
      (I.isLt.le.trans X.length_le)
    (isLinkFibre_truncate X i _)

/-- The walls are zero on the radial vector. -/
theorem radial_ofShape (j : ℕ) (e' pt V : ℕ → ℝ) (a : Fin n → ℝ)
    (ha : ∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) (hw : ((e', (0, a)), (pt, V)) ∈ r.walls j) : V = 0 :=
  ((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 h).eq_zero_of_radial ha hw

/-- The walls keep the corners. -/
theorem corner_ofShape (i' : Fin (i : ℕ)) (j : ℕ) (hj : j ≤ (i' : ℕ))
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ r.walls j)
    (he : w.1.1 (radialCoord i i') = 0) : w.2.1 (radialCoord I i') = 0 := by
  obtain ⟨⟨e', U⟩, pt, V⟩ := w
  have hr := (mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 h
  obtain ⟨ε, -, hε, hn⟩ := (linkFibreTuple X.isDatumShape (X.isLink I f)).2.2.2.2.2.1 i i'
    ⟨j, Nat.lt_succ_of_le hj⟩ 0
  exact (hr.walls_at_corner (I.isLt.le.trans X.length_le) (isLinkFibre_truncate X i _)
    (j₁ := ⟨j, Nat.lt_succ_of_le hj⟩) hn (hε _ hr.mem_box) hw he).1

/-- The points have radial coordinate zero on their wall. -/
theorem wall_zero_ofShape : e (radialCoord I i) = 0 := by
  refine (((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 h).support ?_).1
  have := i.isLt
  simp only [radialCoord, stratumCoords, mem_ofPred_eq, Fin.val_succ]
  omega

/-- The points have radial coordinates zero at their corners. -/
theorem corner_zero_ofShape (i' : Fin (i : ℕ)) : e (radialCoord I i') = 0 := by
  refine (((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 h).support ?_).1
  have := i'.isLt
  have := i.isLt
  simp only [radialCoord, stratumCoords, mem_ofPred_eq, Fin.val_succ]
  omega

end CobordismSingularities.Collar
