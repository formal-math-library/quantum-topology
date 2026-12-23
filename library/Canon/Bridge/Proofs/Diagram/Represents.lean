import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Knot.CrossingNumber
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents

/-!
# Unoriented diagrams, diagrams in the sphere and crossing numbers

A code `Diagram.PD` is a diagram of a link, for some choice of directions, exactly when it
represents the link of period one as an unoriented code with fixed slots. The diagrams of links in
the 3-sphere are reached through `Knot.Link.toSphere`, and the two notions of crossing number
agree.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {n : ℕ} {P P' : PD} {o : P.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Forgetting the directions after the translation gives the code of the unoriented code, up to
half turns of the crossings. -/
theorem isIso_toLinkDiagram_toUnoriented (P : PD) (o : P.Orientation) :
    (P.toLinkDiagram o).toUnorientedDiagram.IsIso P.toUnoriented := by
  refine ⟨rfl, Equiv.refl _, fun c => decide (P.underInPos o c ≠ P.slotShift c), ?_⟩
  intro φ x
  have hφ : ∀ y : Fin P.numCrossings × Fin 4, P.slotMap (φ y) = P.slotDart o y := by
    rintro ⟨c, s⟩
    refine Prod.ext rfl ?_
    have key : ∀ (b a₀ a₁ : Bool) (t : Fin 4) (k : ZMod 4),
        k = (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) →
        ((t + if decide (k ≠ if b then 0 else 1) = true then 2 else 0 : Fin 4) : ZMod 4) +
          (if b then 0 else 1) = k + (ZMod.finEquiv 4) t := by decide
    exact key (P.oddOver c) _ _ s _ rfl
  apply P.slotMap.injective
  erw [hφ, slotDart_toLinkDiagram_edge, slotMap_edge_toUnoriented, hφ]

/-- Codes whose translations are isomorphic after forgetting directions differ by a relabelling. -/
theorem iso_of_isIso_toUnoriented (h : P.toUnoriented.IsIso P'.toUnoriented) : P.Iso P' :=
  ((iso_ofUnoriented_toUnoriented P).symm.trans
    (h.iso_ofUnoriented P.isPlanar_toUnoriented P'.isPlanar_toUnoriented)).trans
    (iso_ofUnoriented_toUnoriented P')

/-- A code is a diagram of a link, in some direction, exactly when it represents the link of
period one as an unoriented code. -/
theorem exists_isDiagramOf_iff_represents :
    (∃ o : P.Orientation, P.IsDiagramOf o L) ↔ P.toUnoriented.Represents L.toPeriodOne := by
  constructor
  · rintro ⟨o, h⟩
    exact Canon.UnorientedDiagram.Represents.of_linkDiagram (isDiagramOf_iff_represents.1 h)
      (isIso_toLinkDiagram_toUnoriented P o)
  · rintro ⟨E, hE, (r : Fin n → Bool), hr⟩
    rw [← Knot.Link.toPeriodOne_reorient] at hr
    obtain ⟨P', o', hP'⟩ := exists_toLinkDiagram_isIso_of_represents hr
    have hd : P'.IsDiagramOf o' (L.reorient r) :=
      isDiagramOf_iff_represents.2 (hr.of_isIso hP'.symm)
    have hi : P'.toUnoriented.IsIso P.toUnoriented :=
      ((isIso_toLinkDiagram_toUnoriented P' o').symm.trans hP'.toUnoriented).trans hE
    obtain ⟨D, hp, hD⟩ := hd
    obtain ⟨o, ho⟩ := hp.of_iso (iso_of_isIso_toUnoriented hi)
    obtain ⟨o₂, ho₂⟩ := Skein.KauffmanSphere.isDiagramOf_reorient ⟨D, ho, hD⟩ r
    refine ⟨o₂, ?_⟩
    have hrr : (L.reorient r).reorient r = L :=
      Knot.Link.ext fun i t => congrArg (L i) (Knot.Link.flip_flip (r i) t)
    rwa [hrr] at ho₂

/-- An oriented code is a diagram of a link in the 3-sphere exactly when its translation
represents a link of period one whose form of period `2π` gives that link in the sphere. -/
theorem isDiagramOfSphere_iff_represents
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    P.IsDiagramOfSphere o K ↔ ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n,
      K.IsotopicB L.toSphere ∧ (P.toLinkDiagram o).Represents L.toPeriodOne :=
  exists_congr fun _ => and_congr_right fun _ => isDiagramOf_iff_represents

end PD

end Diagram

namespace Knot

variable {n : ℕ}

end Knot
