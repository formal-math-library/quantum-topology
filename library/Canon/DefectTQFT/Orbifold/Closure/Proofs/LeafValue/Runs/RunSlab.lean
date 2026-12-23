/-
Slabs seen from the front from shown paths.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.SlabEdges
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairPasses
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunPiece

/-!
# Slabs seen from the front

A slab in which every point inside the cube is on a shown path, with ribbons that are no annuli
and upright coupons, is seen from the front when the coupons are avoided and the double points
are in windows: at centred faces the ribbons are vertical and framed to the viewer.

## Main results

* `FurtherProofs.Orbifold.isFrontSlab_of_shown`: the slab.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **At a centred face a ribbon is framed to the viewer** and seen. -/
theorem seen_of_face (hA : A.IsCentred) (hB : B.IsCentred) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : (D.strand r s).2.2 ∉ Ioo (0 : ℝ) 1) :
    (deriv (D.strand r) s).2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) := by
  have hne := deriv_height_ne_zero_of_face hs hz
  refine ⟨fun h => hne (congrArg Prod.snd h), fun _ => ?_⟩
  obtain ⟨e, he, rfl⟩ : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
    by_contra h
    push Not at h
    exact hz (D.strand_mem_openCube r s hs h).2
  obtain ⟨top, a, ha, -, -, -, hν, -⟩ := D.free_end _ he
  have hc : a.2.1 = (1, 0) := by
    cases top
    exacts [(hA a ha).2, (hB a ha).2]
  simp only [hν, hc, viewerPart, one_mul, zero_mul, add_zero, mul_zero, sub_zero]
  positivity

/-- **A slab of shown paths is seen from the front.** -/
theorem isFrontSlab_of_shown (hA : A.IsCentred) (hB : B.IsCentred) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) {W : Finset (ℝ × ℝ)}
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b → D.graph.annular r = false)
    (hupright : ∀ c, (∃ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b) →
      ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
        ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hshown : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b ∩ Ioo 0 1 →
      ∃ X d γ I, ∃ t ∈ I, ShowsPath D.figure X d γ I ∧ D.strand r s = γ t)
    (havoid : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (D.strand r s).2.2 ∈ Icc a b →
      (D.strand r s).2 = (D.plaque c q).2 →
        ∃ e top, (r, e) ∈ D.graph.legs c top ∧ s = level e ∧ q.2 = level top)
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2.2 ∈ Icc a b → (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2) :
    IsFrontSlab D a b W := by
  have hseen : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) := by
    intro r s hs hz
    by_cases h01 : (D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1
    · obtain ⟨X, d, γ, I, t, ht, hγ, e⟩ := hshown r s hs ⟨hz, h01⟩
      obtain ⟨-, hv, κ, hκ, hd⟩ := pass_of_showsPath hγ ht hs e
      refine ⟨?_, hv⟩
      rw [hd, Prod.smul_snd]
      exact smul_ne_zero (fun h0 => by simp [h0] at hκ) (hγ t ht).2.1
    · exact seen_of_face hA hB hs h01
  exact ⟨fun r s hs hz => exists_slabArc ha hb (hann r s hs hz) hs hz, hupright,
    fun r s hs hz => (hseen r s hs hz).1, havoid, fun r s hs hz => (hseen r s hs hz).2, hdouble⟩

end FurtherProofs.Orbifold

end
