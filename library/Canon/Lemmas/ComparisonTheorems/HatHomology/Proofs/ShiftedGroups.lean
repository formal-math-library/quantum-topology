/-
Lemmas only: the groups of a diagram of the knot of a link are those of its grid diagrams up to a
shift.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedCopies
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedDiagram
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.SymmetricLevels
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.TotalRank
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MovedCopies
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ReadDiagrams

/-!
# The groups of a diagram

A link in the three-sphere becomes a knot in a connected sum of copies of `S² × S¹`.  This knot has
a diagram with belts over a grid diagram of the link, on which rectangles count the holomorphic
disks.  Its groups are copies of those of any diagram of the knot with two basepoints.  So, after
cancelling the copies, the groups of such a diagram are those of the grid diagram, up to a shift of
the Alexander grading.

## Main results

* `ComparisonTheorems.HatHomology.holdsForGenericPath_exists_shift`: the groups of a diagram.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The groups of graded parts are finitely generated. -/
theorem GradedPart.finite_group {D : FarFloer.Based.BasedDiagram} {z : Finset D.Surface}
    (N : GradedPart D z) {A : FarFloer.Based.AnalyticData D} (o : FarFloer.Based.Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (U : Set ℤ)
    (m : ℤ) : Module.Finite ℤ (N.group o J U m) := by
  have := D.finite_generator
  infer_instance

/-- A shift of the second degree shifts the groups. -/
theorem nonempty_piece_linearEquiv {R α : Type*} [CommRing R] (δ : Module.End R (α →₀ R))
    (M A : α → ℤ) (c e i : ℤ) : Nonempty (IsHatHomology.piece δ M (fun x => A x + c) e i ≃ₗ[R]
      IsHatHomology.piece δ M A e (i - c)) := by
  have h : ∀ k, {x | M x = k ∧ A x + c = i} = {x | M x = k ∧ A x = i - c} := fun k =>
    Set.ext fun x => and_congr_right fun _ => eq_sub_iff_add_eq.symm
  rw [IsHatHomology.piece, IsHatHomology.piece, h, h]
  exact ⟨.refl R _⟩

variable {m n : ℕ} {G : Diagram n} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}

/-- **The groups of a diagram** of the knot of a link, for a generic path and a system of
orientations with free homology, are the hat groups of a grid diagram of the link up to a shift of
the Alexander grading, and this is half the greatest degree for the second basepoint. -/
theorem holdsForGenericPath_exists_shift
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hG : G.Presents L) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) {D : AnalyticDiagram o}
    {z : D.Surface} (hd : 0 < D.genus + 1 - 1) (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) (or : D.Orientations) :
    D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) →
      ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      IsLinkHatHomology.HasTopDegreeZero (hatAt D J D.basepoint) M →
      ∃ c : ℤ, (∀ e i, Nonempty (IsHatHomology.piece (bothDifferential ℤ or J z) M A e i ≃ₗ[ℤ]
          hatGroup G S u (e, i + c))) ∧
        IsGreatest (classDegrees (hatAt D J z) fun x => M x - 2 * A x) (2 * c) := by
  have hz := mem_offCurves_of_isKnotDiagram hD
  have hA' := AnalyticBridge.isAdmissible_pointed D hd hA
  obtain ⟨_, _, Q, hkQ, haQ, hQ, AQ, hAQ⟩ := exists_belted hG S hK
  let X : Canon.ClosedOrientedManifold 3 := ⟨Y, o.toOther⟩
  have : ConnectedSpace X.carrier := ‹ConnectedSpace Y›
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data hd
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_isGreatest_second hK hD hd hA or G S u)
      (holdsForGenericPath_finrank_group hK hD hd hA hz or))
    (holdsForGenericPath_hasCopies (M := X) (isPlacedAlong_pointed hd hD) rfl
      (isFiltered_pointed hd hD hK hA') (toBasedData (AnalyticBridge.data D hd)) or).and_isPath) ?_
  rintro J ⟨⟨hsecond, hrank⟩, hcop, hpath⟩ hfree M A hMA htop
  let N := gradedPart hd hz hMA
  have := GradedPart.finite_group N (A := toBasedData (AnalyticBridge.data D hd)) or J
  -- the groups of the belted diagram are copies of those of the given one
  obtain ⟨o', N', hN'⟩ := hcop N Q hQ haQ (n := n - 1)
    (by have := DomainDetermines.one_le_k Q.1; omega) AQ
  obtain ⟨J', hW, hb⟩ := hAQ hN'
  obtain ⟨hr, hC₀, hC₁⟩ := hrank hfree M A hMA htop
  obtain ⟨c, hc, hW₀, hW₁⟩ := hb o' N' (finsum_finrank_eq_of_copies (hW univ ordConnected_univ) hr)
  have key : ∀ b : ℤ × ℤ, Nonempty (IsHatHomology.piece (bothDifferential ℤ or J z) M A b.1 b.2 ≃+
      hatGroup G S u (b + (0, -c.2))) := fun b => by
    obtain ⟨f⟩ := nonempty_addEquiv_hatGroup_of_belted u hG.card_eq hW hc hW₀ hW₁ hC₀ hC₁ b
    have hb : b - (0, c.2) = b + (0, -c.2) := by
      rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
    exact ⟨(nonempty_group_linearEquiv_piece hd hz hMA or hpath b.1 b.2).some.symm.toAddEquiv.trans
      (hb ▸ f)⟩
  refine ⟨-c.2, fun e i => ?_, hsecond hfree M A hMA htop _ key⟩
  obtain ⟨f⟩ := key (e, i)
  rw [Prod.mk_add_mk, add_zero] at f
  exact ⟨f.toIntLinearEquiv⟩

end ComparisonTheorems.HatHomology

end
