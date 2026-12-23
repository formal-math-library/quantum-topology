/-
The type of one side of a separating curve in a closed surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.SideCollar
import Canon.Lemmas.Surface.StandardSmooth

/-!
# One side of a curve in a closed surface

An open set of a closed surface whose frontier is a simple closed curve, with a connected closure
that does not contain a neighbourhood of any point of the curve, is closed up by that curve to a
surface with one boundary circle.

## Main results

* `Checks.SuturedDiagrams.exists_isOfType_closure`
-/

open Set Topology Surface

noncomputable section

namespace Checks.SuturedDiagrams

/-- One side of a curve in a standard surface has one boundary circle. -/
private theorem exists_isOfType_closure_standard {g : ℕ} {U : Set (standard g)} (hU : IsOpen U)
    (hK : IsSimpleClosedCurve (frontier U)) (hout : frontier U ⊆ closure (closure U)ᶜ)
    (hconn : IsConnected (closure U)) : ∃ k, IsOfType ↥(closure U) k 1 0 := by
  have hchart : ∀ x : standard g, ∃ e : OpenPartialHomeomorph (standard g) ℂ, x ∈ e.source :=
    fun y => by
      obtain ⟨c, hc⟩ := StandardModel.exists_chart g y
      exact ⟨c.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, hc, trivial⟩
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨c, hc, hc0, hcU⟩ := exists_sideCollar hchart hU hK hout
  let κ : Unit → Circle × ℝ → standard g := fun _ p => c (p.1, -p.2)
  have hκ : ∀ i, IsOpenEmbedding (κ i) := fun _ => hc.comp
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  have hmem : ∀ i p, κ i p ∈ closure U ↔ 0 ≤ p.2 := fun i p => by
    rw [closure_eq_self_union_frontier, ← hc0, mem_union, hcU, le_iff_lt_or_eq]
    refine or_congr (by simp) ⟨?_, fun h => ⟨p.1, by simp [κ, ← h]⟩⟩
    rintro ⟨z, hz⟩
    have := congrArg Prod.snd (hc.injective hz)
    simpa [eq_comm] using this
  obtain ⟨k, n, hkn, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hchart
    (Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther) hκ
    (fun i j h => absurd (Subsingleton.elim i j) h) isClosed_closure.isCompact hconn hmem
    fun y hy => by
      rw [closure_eq_self_union_frontier, ← hc0] at hy
      exact hy.imp (fun h => interior_maximal subset_closure hU h) fun ⟨z, hz⟩ =>
        ⟨(), z, by simpa [κ] using hz⟩
  -- one circle
  have hn : n = 1 := by
    obtain ⟨D, P, hD, hDd, hDP, -, ⟨e⟩⟩ := id hkn
    have h1 := card_connectedComponents_not_isPlanarAt_of_homeomorph D (P : Set (standard k))
      (StandardModel.exists_chart k) (fun j => (hD j).continuous) (fun j => (hD j).injective)
      hDd P.finite_toSet hDP e
    let r : Circle → {x : ↥(closure U) // ¬ IsPlanarAt x} := fun z =>
      ⟨⟨κ () (z, 0), (hmem () _).2 le_rfl⟩, (hnp _).2 ⟨(), z, rfl⟩⟩
    have hr : Function.Surjective r := fun x => by
      obtain ⟨i, z, hz⟩ := (hnp x.1).1 x.2
      exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
    have hrc : Continuous r :=
      (((hκ ()).continuous.comp (by fun_prop)).subtype_mk _).subtype_mk _
    have := hr.connectedSpace hrc
    exact h1.symm.trans Nat.card_unique
  exact ⟨k, hn ▸ hkn⟩

/-- **One side of a curve.** An open set of a closed surface whose frontier is a simple closed
curve with points of the outside near each of its points becomes, with the curve, a surface with
one boundary circle, when it is connected. -/
theorem exists_isOfType_closure {Y : Type*} [TopologicalSpace Y] {g : ℕ} (hY : IsOfType Y g 0 0)
    {U : Set Y} (hU : IsOpen U) (hK : IsSimpleClosedCurve (frontier U))
    (hout : frontier U ⊆ closure (closure U)ᶜ) (hconn : IsConnected (closure U)) :
    ∃ k, IsOfType ↥(closure U) k 1 0 := by
  obtain ⟨e⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hY
  obtain ⟨k, hk⟩ := exists_isOfType_closure_standard (e.isOpenMap U hU) (by
      obtain ⟨c, hc, hr⟩ := hK
      exact ⟨e ∘ c, e.isEmbedding.comp hc, by rw [range_comp, hr, e.image_frontier]⟩) (by
      rw [← e.image_frontier, ← e.image_closure, ← image_compl_eq e.bijective, ← e.image_closure]
      exact image_mono hout) (by
      rw [← e.image_closure]
      exact hconn.image e e.continuous.continuousOn)
  refine ⟨k, hk.of_homeomorph (e.subtype fun x => ?_).symm⟩
  rw [← e.image_closure]
  exact (e.injective.mem_set_image).symm

end Checks.SuturedDiagrams

end
