import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.LevelFibration
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.SlidePaths
import Canon.CobordismProgram.Descent.Proofs.Fibre
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# The fibre over the empty family above the level zero

The empty family above the level zero is a vertex of the first degree of the families above
levels; the fibre over it is the families below zero.  Between the two squares over sliding these
families come up as paths, so coming up is a weak equivalence once the square of diagonals gives
the homotopy fibre at this vertex.

## Main definitions

* `CobordismProgram.Delooping.zeroVertex`: the vertex.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_belowPath_of_fibre`
-/

open CategoryTheory Limits Simplicial Opposite Set Filter
open CobordismProgram.Submanifolds CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open scoped Topology unitInterval SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}

variable (D i d) in
/-- The empty family above the level zero. -/
def zeroVertex : Δ[0] ⟶ (upperLevels (isCuttable_nullClass D i d)).obj (op ⦋0⦌) :=
  SSet.yonedaEquiv.symm ⟨OrderHom.const _ 0, fun _ => emptyMember D,
    isMember_null_of_lower isMember_lowerClass_empty,
    fun _ => ⟨fun e he => by simp [carrier_emptyMember] at he,
      fun _ e he => by simp [carrier_emptyMember] at he⟩⟩

/-- At the vertex without levels the member is empty. -/
theorem vertexMember_zeroVertex : vertexMember (zeroVertex D i d) = emptyMember D :=
  rfl

/-- The slid vertex is the empty member. -/
theorem zeroVertex_upperSlide :
    zeroVertex D i d ≫ vertexToDiag _ ≫ upperSlide D i d = emptyVertex D i d := by
  ext L y
  refine Subtype.ext (funext fun s => ?_)
  show slideMember i _ s 1 (cutAbove _ _ (emptyMember D)) = emptyMember D
  rw [show cutAbove (height i) _ (emptyMember D) = emptyMember D from
    funext fun e => by simp [cutAbove, Submanifolds.restrict, emptyMember], slideMember_emptyMember]

/-- In the fibre over the vertex sliding is coming up. -/
theorem levelFibre_lowerSlide :
    levelFibre (zeroVertex D i d) ≫ vertexToDiag _ ≫ lowerSlide D i d =
      belowPath D i d (vertexLevels (zeroVertex D i d) 0) ≫
        FamilyClass.inclHom (F := lowerPaths D i d)
          (G := (nullClass D i d).pathsTo (lowerClass D i d)) fun _ hv => hv.1 := by
  ext L K
  refine Subtype.ext (funext fun s => funext fun t => ?_)
  show slideMember i (fun k => vertexLevels (zeroVertex D i d)
      ((SimplexCategory.isTerminalZero.from L.unop).toOrderHom k)) s (σ t)
        (joinMember (K.1 s) (vertexMember (zeroVertex D i d))) = comeUp i t (K.1 s)
  rw [vertexMember_zeroVertex, joinMember_emptyMember, slideMember_comp]
  exact slideMember_eq_comeUp _ (K.2.2 s) t

/-- Coming up is a weak equivalence once the square of diagonals gives the homotopy fibre over
the vertex. -/
theorem isWeakEquivalence_belowPath_of_fibre
    {w : (pullback.fst ((lowerToUpper D i d).app (op ⦋0⦌)) (zeroVertex D i d) ≫ vertexToDiag _ ≫
        lowerSlide D i d) ≫ (nullClass D i d).startHom (lowerClass D i d) =
      pullback.snd _ _ ≫ (zeroVertex D i d ≫ vertexToDiag _ ≫ upperSlide D i d)}
    (h : HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w)) :
    Canon.IsWeakEquivalence (belowPath D i d (vertexLevels (zeroVertex D i d) 0)) := by
  have := (nullClass D i d).fibration_startHom (F' := lowerClass D i d)
    fun _ hv => isMember_null_of_lower hv
  have hR : IsPullback
      (FamilyClass.inclHom (F := lowerPaths D i d)
        (G := (nullClass D i d).pathsTo (lowerClass D i d)) fun _ hv => hv.1)
      (SSet.stdSimplex.isTerminalObj₀.from _) ((nullClass D i d).startHom (lowerClass D i d))
      (zeroVertex D i d ≫ vertexToDiag _ ≫ upperSlide D i d) :=
    zeroVertex_upperSlide.symm ▸ isPullback_lowerPaths D i d
  have hL := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst hR)
  let e := (isPullback_levelFibre (zeroVertex D i d)).isoPullback
  refine (Canon.IsWeakEquivalence.comp_iff_left hL).1 ?_
  convert (Canon.IsWeakEquivalence.of_isIso e.hom).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h) using 1
  have hfst := levelFibre_lowerSlide (D := D) (i := i) (d := d)
  apply HigherCat.hoPullback.hom_ext
  · simp only [Category.assoc, HigherCat.hoPullback.lift_fst, e,
      IsPullback.isoPullback_hom_fst_assoc]
    exact hfst.symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, HigherCat.hoPullback.lift_path, e,
      IsPullback.isoPullback_hom_fst_assoc]
    rw [reassoc_of% hfst]

end CobordismProgram.Delooping
