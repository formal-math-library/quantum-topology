/-
Pushing strands until a plane diagram is in one piece.
-/
import Canon.Lemmas.Diagram.BigonSeifertCircles
import Canon.Lemmas.Diagram.BigonSite
import Canon.Lemmas.Diagram.ClosestPair
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.SphereKit
import Canon.Diagram.PlaneMoves

/-!
# Putting a diagram into one piece

A strand pushed across a shortest segment between two parts of a diagram, which is a second
Reidemeister move creating two crossings, makes the two parts meet and keeps the number of Seifert
circles.  Repeating this puts the diagram into one piece.

## Main results

* `Diagram.PlaneDiagram.exists_meetsConnected`: the diagram in one piece.
-/

namespace Diagram

namespace PlaneDiagram

open Set

variable {k : ℕ}

/-- Diagrams that carry one marking have the same pairs of components with a common point. -/
theorem Meets.of_isMarking {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par)
    (hm' : P.IsMarking o D' comp par) {l m : Fin k} (h : D.Meets l m) : D'.Meets l m := by
  by_cases hlm : l = m
  · subst hlm
    exact ⟨0, 0, rfl⟩
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨d, d', hdd, rfl, rfl⟩ :=
    hm.exists_darts_of_meets hlm ⟨_, ⟨s, rfl⟩, t, hst.symm⟩
  refine ⟨par d, par d', ?_⟩
  rw [hm'.apply_dart_eq d, hm'.apply_dart_eq d', hdd]

/-- One push: fewer pairs of components are apart. -/
theorem exists_join (D : PlaneDiagram k) (hD : ¬ D.MeetsConnected) :
    ∃ D' : PlaneDiagram k,
      Relation.ReflTransGen (fun X Y : PlaneDiagram k => X.SphereIsotopic Y ∨
        (X.IsOmega2 Y ∧ Y.crossingNumber = X.crossingNumber + 2)) D D' ∧
      D.ReidemeisterEquivalent D' ∧
      {x : Fin k × Fin k | ¬ Relation.ReflTransGen D'.Meets x.1 x.2}.ncard <
        {x : Fin k × Fin k | ¬ Relation.ReflTransGen D.Meets x.1 x.2}.ncard ∧
      ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
        P.Presents o D → P'.Presents o' D' → P'.numSeifertCircles o' = P.numSeifertCircles o := by
  obtain ⟨i, j, s, t, hij, hu, hoff, hs, ht, hds, hdt⟩ := D.exists_gap hD
  obtain ⟨D₁, D₂, c, r, a, b, a', b', p, q, hpl, hmark, hk, -⟩ :=
    D.exists_addsBigon_of_segment i j s t hu hoff hs ht hds hdt
  obtain ⟨P₀, o₀, comp, par, hm⟩ := PD.exists_presents D
  have hm₁ := hmark _ _ _ _ hm
  have hij₁ : ¬ Relation.ReflTransGen D₁.Meets i j := fun h =>
    hij (Relation.ReflTransGen.mono (fun _ _ h' => Meets.of_isMarking hm₁ hm h') _ _ h)
  refine ⟨D₂, Relation.ReflTransGen.tail (b := D₁) ?_
      (Or.inr ⟨Or.inl ⟨c, r, i, j, a, b, a', b', p, q, hk⟩, hk.crossingNumber_eq⟩),
    Relation.EqvGen.trans _ D₁ _ (Relation.EqvGen.rel _ _ (Or.inl hpl))
      (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inl (Or.inl ⟨c, r, i, j, a, b, a', b', p, q, hk⟩))))), ?_, ?_⟩
  · exact Relation.ReflTransGen.single (Or.inl hpl.sphereIsotopic)
  · refine Set.ncard_lt_ncard ⟨fun x hx hx' => hx ?_, fun hh => ?_⟩ (Set.toFinite _)
    · exact Relation.ReflTransGen.mono
        (fun _ _ h' => hk.meets_of_meets (Meets.of_isMarking hm hm₁ h')) _ _ hx'
    · exact hh (a := (i, j)) hij (Relation.ReflTransGen.single hk.meets)
  · rintro P o P' o' ⟨comp', par', hP⟩ hP'
    exact hk.numSeifertCircles_eq hij₁ ⟨comp', par', hmark _ _ _ _ hP⟩ hP'

/-- **A diagram in one piece.**  By isotopies of the sphere and second moves that create two
crossings every diagram is turned into a diagram in one piece, related to it by moves in the
plane, with as many Seifert circles. -/
theorem exists_meetsConnected (D : PlaneDiagram k) :
    ∃ D₁ : PlaneDiagram k,
      Relation.ReflTransGen (fun X Y : PlaneDiagram k => X.SphereIsotopic Y ∨
        (X.IsOmega2 Y ∧ Y.crossingNumber = X.crossingNumber + 2)) D D₁ ∧
      D₁.MeetsConnected ∧ D.ReidemeisterEquivalent D₁ ∧
      ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
        P.Presents o D → P'.Presents o' D₁ →
          P'.numSeifertCircles o' = P.numSeifertCircles o := by
  induction hn : {x : Fin k × Fin k | ¬ Relation.ReflTransGen D.Meets x.1 x.2}.ncard
    using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hD : D.MeetsConnected
    · exact ⟨D, Relation.ReflTransGen.refl, hD, Relation.EqvGen.refl D,
        fun P o P' o' h h' => h.numSeifertCircles_eq h'⟩
    obtain ⟨D', hr, he, hlt, hs⟩ := exists_join D hD
    obtain ⟨D₁, hr₁, hD₁, he₁, hs₁⟩ := ih _ (hn ▸ hlt) D' rfl
    refine ⟨D₁, hr.trans hr₁, hD₁, Relation.EqvGen.trans _ D' _ he he₁, fun P o P' o' h h' => ?_⟩
    obtain ⟨Q, oQ, hQ⟩ := PD.exists_presents D'
    rw [hs₁ Q oQ P' o' hQ h', hs P o Q oQ h hQ]

end PlaneDiagram

end Diagram
