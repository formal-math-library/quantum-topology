import Canon.CobordismSingularities.Test.Proofs.Inclusion
import Canon.CobordismSingularities.Walls.Proofs.Lift
import Canon.CobordismSingularities.Walls.Proofs.SideParts

/-!
# The framed bordisms on the two sides

The comparison map carries a framed bordism with the label of the positive side to that bordism
on the positive side, and one with the other label to that bordism on the negative side sheared
along the place of the negative point, which is homotopic to it naturally.

## Main results

* `CobordismSingularities.Walls.baseInclusion_comparisonMap_true`: the positive side.
* `CobordismSingularities.Walls.baseInclusion_comparisonMap_false`: the negative side.
* `CobordismSingularities.Walls.areNaturallyHomotopic_baseInclusion`: both, up to homotopy.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {n l : ℕ}

/-- The odd coordinate that the place of the negative point uses. -/
def wallCoord : ℕ := linkCoord 1 0 0

/-- It is not the first coordinate. -/
theorem wallCoord_ne_zero : wallCoord ≠ 0 := by
  rw [wallCoord, linkCoord_one_zero]
  omega

/-- The place of the positive point is the origin. -/
theorem linkPos_wallPos_true : linkPos (wallPos true) = 0 := by
  rw [linkPos, wallPos, if_pos rfl, show shiftInf (0 : ℝ) 0 = 0 from funext fun p => by
    cases p <;> rfl]
  exact Test.linkEmb_zero 1 0

/-- Translating back from the place of the negative point is a shear of a triple at height one. -/
theorem add_neg_linkPos_wallPos_false (v : ℕ → ℝ) :
    shiftInf 1 v + -linkPos (wallPos false) = shearSeq wallCoord (-1) (shiftInf 1 v) := by
  funext i
  have hinj : Function.Injective (linkCoord 1 0) := fun p q e => by
    rw [linkCoord_one_zero, linkCoord_one_zero] at e
    omega
  by_cases hi : ∃ p, linkCoord 1 0 p = i
  · obtain ⟨p, rfl⟩ := hi
    have hp : linkPos (wallPos false) (linkCoord 1 0 p) = shiftInf 1 0 p := by
      rw [linkPos, linkEmb, hinj.extend_apply, wallPos, if_neg Bool.false_ne_true]
    show _ + -(linkPos (wallPos false) (linkCoord 1 0 p)) = _
    rw [hp]
    cases p with
    | zero =>
      simp [shearSeq, wallCoord]
      rfl
    | succ q =>
      have : linkCoord 1 0 (q + 1) ≠ wallCoord := fun e => Nat.succ_ne_zero q (hinj e)
      simp [shearSeq, this, shiftInf]
  · have hne : i ≠ wallCoord := fun e => hi ⟨0, e.symm⟩
    show _ + -(linkPos (wallPos false) i) = _
    rw [linkPos, linkEmb, Function.extend_apply' _ _ _ hi]
    simp [shearSeq, hne]

/-- The shear does nothing to a vector without first component. -/
theorem shearSeq_shiftInf_zero (c : ℕ) (t : ℝ) (v : ℕ → ℝ) :
    shearSeq c t (shiftInf 0 v) = shiftInf 0 v := by
  funext i
  by_cases hi : i = c
  · subst hi
    have : shiftInf (0 : ℝ) v 0 = 0 := rfl
    simp [shearSeq, this]
  · simp [shearSeq, hi]

/-- Flipping the last value is negating it. -/
theorem flipLast_true (v : EuclideanSpace ℝ (Fin (n + 1))) :
    flipLast n true v = negLast n v := by
  refine PiLp.ext fun i => ?_
  rw [flipLast_apply, negLast_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    simp
    ring
  · simp [hi]

variable {M : SegalGamma} {A : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (p : (((PBordFrGamma (n + 1) (n + 1)).obj M).obj A).obj L) (β : Fin M)

/-- The half of a side of a framed bordism with the label of a side. -/
theorem halfMap_baseInclusion (s s' : Bool) :
    ((((((wallDatum n).baseInclusion s ≫ halfMap n s').app M).app A).app L) p).1.1.2 β =
      unlabel '' (sideTriple (X := wallShape n) wallPos wallSgn (endShape n) s' ''
        ((GraphInf.shift 1 '' ((wallDatum n).below.labelGraph s '' p.1.2 β)) ∩
          {w | w.2.proj.ofTopology = s'})) :=
  rfl

/-- A framed bordism with one label has an empty half of the other side. -/
theorem halfMap_baseInclusion_of_ne {s s' : Bool} (h : s ≠ s') :
    ((((((wallDatum n).baseInclusion s ≫ halfMap n s').app M).app A).app L) p).1.1.2 β = ∅ := by
  rw [halfMap_baseInclusion]
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨_, ⟨_, ⟨⟨_, ⟨z, -, rfl⟩, rfl⟩, hw⟩, rfl⟩, rfl⟩
  exact h hw

/-- A framed bordism with the label of a side in the half of that side. -/
theorem halfMap_baseInclusion_self (s : Bool) :
    ((((((wallDatum n).baseInclusion s ≫ halfMap n s).app M).app A).app L) p).1.1.2 β =
      (fun z : FrGraph n (n + 1) L.unop.len =>
        (((shiftInf 1 z.1.1.1 + -linkPos (wallPos s), z.1.1.2),
          (shiftInf 0 z.1.2.1, z.1.2.2)),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit
            (flipLast n (wallSgn s) (frameCoord z)))) '' p.1.2 β := by
  rw [halfMap_baseInclusion]
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, -⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- **The positive side is carried to the positive side.** -/
theorem baseInclusion_comparisonMap_true (n : ℕ) :
    (wallDatum n).baseInclusion true ≫ comparisonMap n = wallSideInclusion n true := by
  refine wallMap_ext ?_ ?_
  · rw [Category.assoc, comparisonMap, glueMap_plusPart]
    ext M A L p : 8
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    refine (halfMap_baseInclusion_self p β true).trans ((plus_sideTrue p β).trans ?_).symm
    refine Set.image_congr fun z _ => Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl)
      (TotalSpace.ext rfl (heq_of_eq ?_))
    · show shiftInf 1 z.1.1.1 = shiftInf 1 z.1.1.1 + -linkPos (wallPos true)
      rw [linkPos_wallPos_true, neg_zero, add_zero]
    · show frameCoord z = flipLast n (wallSgn true) (frameCoord z)
      refine PiLp.ext fun i => ?_
      rw [flipLast_apply]
      simp [wallSgn]
  · rw [Category.assoc, comparisonMap, glueMap_minusPart]
    ext M A L p : 8
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    exact (halfMap_baseInclusion_of_ne p β (by decide)).trans (minus_sideTrue p β).symm

/-- **The negative side is carried to the sheared negative side.** -/
theorem baseInclusion_comparisonMap_false (n : ℕ) :
    (wallDatum n).baseInclusion false ≫ comparisonMap n =
      wallSideInclusion n false ≫ shearWall n (n + 1) wallCoord_ne_zero := by
  refine wallMap_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, comparisonMap, glueMap_plusPart]
    ext M A L p : 8
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    exact (halfMap_baseInclusion_of_ne p β (by decide)).trans
      (plus_shearSideFalse p β wallCoord_ne_zero).symm
  · rw [Category.assoc, Category.assoc, comparisonMap, glueMap_minusPart]
    ext M A L p : 8
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    refine (halfMap_baseInclusion_self p β false).trans
      ((minus_shearSideFalse p β wallCoord_ne_zero).trans ?_).symm
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun z _ => Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
      (TotalSpace.ext rfl (heq_of_eq ?_))
    · exact (add_neg_linkPos_wallPos_false z.1.1.1).symm
    · exact shearSeq_shiftInf_zero _ _ z.1.2.1
    · exact (flipLast_true (frameCoord z)).symm

/-- **The comparison map is compatible with both sides up to natural homotopy.** -/
theorem areNaturallyHomotopic_baseInclusion (n : ℕ) (s : Bool) :
    AreNaturallyHomotopic
      (Functor.uncurry.map ((wallDatum n).baseInclusion s ≫ comparisonMap n))
      (Functor.uncurry.map (wallSideInclusion n s)) := by
  cases s
  · rw [baseInclusion_comparisonMap_false]
    exact Relation.EqvGen.symm _ _
      (areNaturallyHomotopic_comp_shearWall n (n + 1) wallCoord_ne_zero _)
  · rw [baseInclusion_comparisonMap_true]
    exact Relation.EqvGen.refl _

end CobordismSingularities.Walls
