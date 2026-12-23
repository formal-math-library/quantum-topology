/-
Lemmas only: the hat homology read on a diagram of the knot of a link is the one of its grid
diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.GenusZero
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ShiftedGroups
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.FreeTop

/-!
# The homology read on a diagram

A link in the three-sphere becomes a knot in a connected sum of copies of `S² × S¹`.  The groups of
a diagram of this knot are those of the grid diagrams of the link up to a shift of the Alexander
grading, and there is no shift when the gradings are counted from the top for both basepoints.  So
the homology read on such a diagram is the one of the grid diagrams.

## Main results

* `ComparisonTheorems.HatHomology.holdsForGenericPath_nonempty_hatGroup`: the groups of every diagram.
* `ComparisonTheorems.HatHomology.isReadOn_iff_nonempty_linearEquiv_hatGroup`: the homology read on a
  diagram.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open Module (nontrivial_of_finrank_pos)
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {m n : ℕ} {G : Diagram n} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}

/-- **Every diagram** of the knot of a link has the groups of the grid diagrams of the link. -/
theorem holdsForGenericPath_nonempty_hatGroup
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hG : G.Presents L) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) {D : AnalyticDiagram o}
    {z : D.Surface} (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) (or : D.Orientations) :
    D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) →
      ∀ M A : D.Generator → ℤ, IsLinkHatHomology.IsGrading SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J M A →
        ∀ e i : ℤ, Nonempty (IsHatHomology.piece (bothDifferential ℤ or J z) M A e i ≃ₗ[ℤ]
          hatGroup G S u (e, i)) := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · obtain rfl := eq_zero_of_genus_eq_zero hK hD hg
    cases hK with
    | join _ h => cases h
    | knot =>
      refine AnalyticDiagram.holdsForGenericPath_mono
        (holdsForGenericPath_nonempty_hatHomology hG S u hg hD or) fun J h _ M A hMA e i => ?_
      have hl : (e : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = e := by simp [hG.card_eq]
      have f := h M A hMA e i
      rw [← hl] at f
      exact f
  refine AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_exists_shift hG S u hK (by omega) hA hD or) fun J h hf M A hMA e i => ?_
  obtain ⟨c, g, hc⟩ := h hf M A hMA.1 hMA.2.1
  -- the greatest degree for the second basepoint is zero, so there is no shift
  have h₀ : IsGreatest (classDegrees (hatAt D J z) fun x => M x - 2 * A x) 0 := hMA.2.2
  obtain rfl : c = 0 := by
    have := hc.unique h₀
    omega
  have g := g e i
  rwa [add_zero] at g

/-- **The homology read on a diagram** of the knot of a link is the one of the grid diagrams of the
link. -/
theorem isReadOn_iff_nonempty_linearEquiv_hatGroup
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hG : G.Presents L) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (H : ℤ → ℤ → ModuleCat.{0} ℤ) :
    IsLinkHatHomology.IsReadOn ℤ o K H ↔ ∀ e i, Nonempty (H e i ≃ₗ[ℤ] hatGroup G S u (e, i)) := by
  constructor
  · rintro ⟨D, z, or, hA, hD, hJ⟩ e i
    obtain ⟨J, ⟨hf, M, A, hMA, f⟩, h⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and hJ
        (holdsForGenericPath_nonempty_hatGroup hG S u hK hA hD or))
    exact ⟨(f e i).some.trans (h hf M A hMA e i).some⟩
  · intro f
    obtain ⟨D, hd, z, M, A, or, hD, hA, h, hor⟩ := exists_free_bigraded hK
    have hMA := isRelativeGrading_of_isBigraded (mem_offCurves_of_isKnotDiagram hD) h
    refine ⟨D, z, or, hA, hD, AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticDiagram.holdsForGenericPath_and hor (AnalyticDiagram.holdsForGenericPath_and
        (exists_isGreatest_of_free hd hA or fun _ _ _ hm => sub_eq_of_isBigraded h hm)
        (holdsForGenericPath_exists_shift hG S u hK hd hA hD or))) ?_⟩
    rintro J ⟨⟨hf, hr⟩, ht, hc⟩
    obtain ⟨t, ht⟩ := ht hf (nontrivial_of_finrank_pos (R := ℤ) (hr ▸ by positivity))
    -- the gradings counted from the top
    have hMt : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z (fun x => M x - t) A :=
      ⟨fun x y φ μ k hμ hk => (sub_sub_sub_cancel_right _ _ _).trans (hMA.1 x y φ μ k hμ hk), hMA.2⟩
    obtain ⟨c, g, hc⟩ := hc hf _ A hMt (isGreatest_classDegrees_sub ht)
    refine ⟨hf, fun x => M x - t, fun x => A x + c, ⟨⟨hMt.1, fun x y φ k l hk hl =>
      (add_sub_add_right_eq_sub _ _ _).trans (hMA.2 x y φ k l hk hl)⟩,
      isGreatest_classDegrees_sub ht, ?_⟩, fun e i => ?_⟩
    · have h₀ : (fun x => M x - t - 2 * (A x + c)) = fun x => M x - t - 2 * A x - 2 * c :=
        funext fun x => by ring
      have := isGreatest_classDegrees_sub hc
      exact h₀ ▸ this
    · have g := (g e (i - c)).some
      rw [sub_add_cancel] at g
      exact ⟨(f e i).some.trans (g.symm.trans (nonempty_piece_linearEquiv
        (bothDifferential ℤ or J z) (fun x => M x - t) A c e i).some.symm)⟩

end ComparisonTheorems.HatHomology

end
