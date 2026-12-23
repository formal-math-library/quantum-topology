/-
The first homology of a manifold with a surgery presentation, and blow-ups of presentations.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Kirby.Admissible
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Manifold3.LinkingClassSymm
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.UnitFramedBracket

/-!
# Homology of surgery presentations

The first homology of a manifold presented by a framed link has the order `|det|` of the linking
matrix, so links with framings `±1` and linking numbers `0` present integral homology spheres.  A
blow-up of the link of a presentation presents the same manifold.

## Main results

* `Export.SurgeryPresentation.firstHomologyOrder_eq`: the order of the first homology.
* `Export.SurgeryPresentation.isIntegralHomologySphere`: admissible links give homology spheres.
* `Export.SurgeryPresentation.exists_of_isFennRourkeBlowDown`: blow-ups.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Export.SurgeryPresentation

/-- The first homology of a manifold with a surgery presentation has as many elements as the
absolute value of the determinant of the linking matrix says, `0` standing for infinitely many. -/
theorem firstHomologyOrder_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (P : SurgeryPresentation o) :
    Manifold3.firstHomologyOrder M =
      (P.link.toLink.linkingMatrix P.link.framing).det.natAbs := by
  obtain ⟨T, hf, hg⟩ := P.exists_isSurgeryAlong
  rw [hg.isOrientedDehnSurgery.firstHomologyOrder_eq_natAbs_det]
  congr 2
  ext i j
  rw [Manifold3.surgeryRelationMatrix_apply, funext hf]
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A framed link with framings `±1` and linking numbers `0` presents an integral homology
sphere. -/
theorem isIntegralHomologySphere (P : SurgeryPresentation o)
    (hP : DehnSurgery.IsAdmissible P.link) : Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨T, hf, hg⟩ := P.exists_isSurgeryAlong
  have hs := hg.isOrientedDehnSurgery
  have hu : ∀ i, ∃ ε : ℤˣ, P.link.framing i = ε := fun i =>
    (hP.2 i).elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩
  choose ε hε using hu
  exact hs.isIntegralHomologySphere_of_framing
    (fun i => (T.hasFraming_iff_corePair hs.2.1 i (ε i)).2 ((hf i).trans (hε i)))
    fun i j h => (Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber h).2 (hP.1 i j h)

/-- If the link of a presentation arises from a framed link by surgery on an unknot framed `±1`,
that framed link presents the same manifold. -/
theorem exists_of_isFennRourkeBlowDown [T2Space M] (P : SurgeryPresentation o) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsFennRourkeBlowDown L P.link) :
    ∃ Q : SurgeryPresentation o, Q.components = n ∧ HEq Q.link L := by
  obtain ⟨k, ι, ψ, hι, hk, hψ, hψk, hb⟩ := h
  obtain ⟨T, hf, hg⟩ := P.exists_isSurgeryAlong
  obtain ⟨T', hf', hg'⟩ := SphereGluing.exists_isSurgeryMap_blowUp hι hk hψ hψk hb hf hg
  exact ⟨⟨n, L, _, T', hf', hg'⟩, rfl, HEq.rfl⟩

end Export.SurgeryPresentation

end
