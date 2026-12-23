/-
The three gradings of the Khovanov complex of an annular diagram.
-/
import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# The triply graded complex of an annular diagram

The chains of a diagram on the annulus are the direct sum of their parts of one tridegree.  When the
puncture `X` is forgotten the annular degree is lost, and the parts of one homological and one
quantum degree are those of the Khovanov complex of the diagram in the plane.

## Main results

* `Checks.AnnularGrading.isInternal_annularPiece`: the chains are the direct sum of the parts.
* `Checks.AnnularGrading.iSup_annularPiece_eq_bracketPiece`: forgetting the annular degree.
-/

namespace Checks.AnnularGrading

open Diagram KhovanovB Cancellation

universe u

variable (R : Type u) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation)

/-- The chains of one tridegree are those supported in this tridegree. -/
theorem mem_annularPiece_iff_supportedIn {t : ℤ × ℤ × ℤ} {f : EnhancedState A.toPD → R} :
    f ∈ annularPiece R A o t.1 t.2.1 t.2.2 ↔ SupportedIn (orientedTriDegree A o) t f := by
  rw [← mem_span_iff_supportedIn, annularPiece]
  simp only [orientedTriDegree, Prod.ext_iff]

/-- **The chains are the direct sum of the parts of one tridegree.** -/
theorem isInternal_annularPiece :
    DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => annularPiece R A o t.1 t.2.1 t.2.2 := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun t => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro f hf hf'
    have hker : (⨆ s, ⨆ (_ : s ≠ t), annularPiece R A o s.1 s.2.1 s.2.2) ≤
        LinearMap.ker (restrictTo (R := R) (orientedTriDegree A o) t) :=
      iSup₂_le fun s hs g hg => by
        rw [LinearMap.mem_ker, restrictTo_of_supportedIn
          ((mem_annularPiece_iff_supportedIn R A o).1 hg), if_neg hs.symm]
    have h := LinearMap.mem_ker.1 (hker hf')
    rwa [restrictTo_of_supportedIn ((mem_annularPiece_iff_supportedIn R A o).1 hf), if_pos rfl] at h
  · rw [eq_top_iff]
    intro f _
    rw [← sum_restrictTo (orientedTriDegree A o) f]
    exact sum_mem fun t _ => Submodule.mem_iSup_of_mem t
      ((mem_annularPiece_iff_supportedIn R A o).2 (supportedIn_restrictTo _ _ _))

/-- **Forgetting the annular degree.**  The parts of homological degree `i` and quantum degree `j`
make up the part of the bigraded Khovanov complex of the diagram in the plane. -/
theorem iSup_annularPiece_eq_bracketPiece (i j : ℤ) :
    ⨆ k, annularPiece R A o i j k = bracketPiece R A.toPD
      (i + (Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = -1).card) := by
  have hdeg : ∀ x : EnhancedState A.toPD,
      (x.homologicalDegree o = i ∧ x.quantumDegree o = j) ↔
      x.height = i + (Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = -1).card ∧
      x.qDegree = j - (Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = -1).card := fun x => by
    simp only [EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height]
    omega
  refine le_antisymm (iSup_le fun k f hf x hx => ?_) fun f hf => ?_
  · have h := (mem_annularPiece_iff_supportedIn R A o (t := (i, j, k))).1 hf x hx
    exact (hdeg x).1 ⟨congrArg (·.1) h, congrArg (·.2.1) h⟩
  · rw [← sum_restrictTo (kDegree A) f]
    refine sum_mem fun k _ => Submodule.mem_iSup_of_mem k
      ((mem_annularPiece_iff_supportedIn R A o (t := (i, j, k))).2 fun x hx => ?_)
    rw [restrictTo_apply] at hx
    split_ifs at hx with hk
    · obtain ⟨h1, h2⟩ := (hdeg x).2 (hf x hx)
      exact Prod.ext h1 (Prod.ext h2 hk)
    · exact absurd rfl hx

end Checks.AnnularGrading
