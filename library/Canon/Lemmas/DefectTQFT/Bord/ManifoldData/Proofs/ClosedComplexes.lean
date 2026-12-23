/-
Homeomorphic closed complexes over defect data are equivalent.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CurveHomeomorphism
import Canon.Lemmas.DefectTQFT.Bord.Proofs.HomeomorphicBordisms
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SurfaceHomeomorphism
import Canon.Lemmas.DefectTQFT.SmoothBord.ClosedBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.RaisedPart

/-!
# Homeomorphic complexes

Complexes of dimension at most three that are modelled on defect data are piecewise linearly
homeomorphic if they are homeomorphic, with labels and orientations.

## Main results

* `DefectTQFT.StratifiedComplex.equivalent_of_isTopIso`
* `DefectTQFT.StratifiedComplex.equivalent_of_isTopIso_one`: complexes of shift one.
-/

universe u

namespace DefectTQFT.StratifiedComplex

open FurtherTheory.PointDefects

variable {n : ℕ}

/-- **Homeomorphic complexes are equivalent**, in positive dimension at most three: a homeomorphism
that keeps labels and orientations may be replaced by a piecewise linear one. -/
theorem equivalent_of_isTopIso (hn : n + 1 ≤ 3) {D : DefectData.{u} (n + 1)}
    {P Q : StratifiedComplex D.Label 0} (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v)
    (hQ : ∀ v ∈ Q.vertices, IsModelledAt D.adjacency Q v) {g : P.Space ≃ₜ Q.Space}
    (hg : IsTopIso g) : P.Equivalent Q := by
  have key : (DefectBordism.ofComplex P hP).toPrebordism.IsoRelEnds
      (DefectBordism.ofComplex Q hQ).toPrebordism := by
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    exacts [DefectBordism.isoRelEnds_of_homeomorph_one _ _ g hg (fun _ x => isEmptyElim x)
        fun _ x => isEmptyElim x,
      DefectBordism.isoRelEnds_of_homeomorph_two _ _ g hg (fun _ x => isEmptyElim x)
        fun _ x => isEmptyElim x,
      DefectBordism.isoRelEnds_of_homeomorph_three _ _ g hg (fun _ x => isEmptyElim x)
        fun _ x => isEmptyElim x]
  obtain ⟨i, -⟩ := key
  exact ⟨i⟩

/-- Homeomorphic complexes of shift one are equivalent. -/
theorem equivalent_of_isTopIso_one (hn : n + 1 ≤ 3) {D : DefectData.{u} (n + 2)}
    {P Q : StratifiedComplex D.Label 1} (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v)
    (hQ : ∀ v ∈ Q.vertices, IsModelledAt D.adjacency Q v) {g : P.Space ≃ₜ Q.Space}
    (hg : IsTopIso g) : P.Equivalent Q := by
  obtain ⟨P, rfl⟩ := exists_raise_eq P
  obtain ⟨Q, rfl⟩ := exists_raise_eq Q
  have hg' : IsTopIso ((raiseSpace P).trans (g.trans (raiseSpace Q).symm)) := by
    refine ⟨fun x => Option.map_injective raiseLabel_injective ?_,
      fun {k s t} hs ht hsP htQ x hx hgx => ?_⟩
    · have h := hg.labelAt_eq (raiseSpace P x)
      simp only [labelAt] at h ⊢
      rwa [support_eq_of_faces faces_raise, support_eq_of_faces faces_raise] at h
    · obtain ⟨f, hf, hfx⟩ := hg.orientation hs ht (isTop_raise.2 hsP) (isTop_raise.2 htQ)
        (raiseSpace P x) ((support_eq_of_faces faces_raise _).trans hx)
        ((support_eq_of_faces faces_raise _).trans hgx)
      refine ⟨f, hf, ?_⟩
      filter_upwards [(raiseSpace P).continuous.continuousAt.eventually hfx] with y hy hys
      exact hy ((support_eq_of_faces faces_raise _).trans hys)
  exact equivalent_raise.2 (equivalent_of_isTopIso (D := tail D) hn
    (fun v hv => isModelledAt_tail_iff.2 (hP v (faces_raise.superset hv)))
    (fun v hv => isModelledAt_tail_iff.2 (hQ v (faces_raise.superset hv))) hg')

end DefectTQFT.StratifiedComplex
