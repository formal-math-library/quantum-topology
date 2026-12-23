/-
The chains of a disc's inside without crossings.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialExists

/-!
# Chains inside a disc

The segments of a diagram in a disc that holds none of its crossings follow each other in chains.
The chains that reach the rim are arcs, each with a point where it comes in and one where it goes
out, and the others are loops.  The arcs are nested when their ends do not interlace on the rim.

## Main definitions

* `FloerLinks.LocalMaps.InnerChains`: the chains.
* `FloerLinks.LocalMaps.InnerChains.IsNested`: the ends do not interlace.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.LocalMaps

/-- The chains of the segments of a diagram in a disc: `k` arcs, named by where they come in and go
out, and `l` loops. -/
structure InnerChains (U : Set (ℝ × ℝ)) (D : DrawnDiagram) (k l : ℕ) where
  /-- The chain of a segment. -/
  name : {e // InDisc D U e} → Fin k ⊕ Fin l
  /-- Where an arc comes in. -/
  source : Fin k → ℝ × ℝ
  /-- Where an arc goes out. -/
  target : Fin k → ℝ × ℝ
  /-- Every chain has a segment. -/
  surjective : Function.Surjective name
  /-- Following segments are in one chain. -/
  name_next : ∀ e e', D.head e.1 = D.tail e'.1 → name e = name e'
  /-- The segments of a chain follow each other. -/
  chained : ∀ e e', name e = name e' →
    Relation.EqvGen
      (fun x y : {e // InDisc D U e} => D.head x.1 = D.tail y.1) e e'
  /-- A segment that starts on the rim starts an arc. -/
  tail_rim : ∀ e, D.tail e.1 ∉ interior U → ∃ j, name e = .inl j ∧ D.tail e.1 = source j
  /-- A segment that ends on the rim ends an arc. -/
  head_rim : ∀ e, D.head e.1 ∉ interior U → ∃ j, name e = .inl j ∧ D.head e.1 = target j
  /-- An arc starts on the rim. -/
  source_rim : ∀ j, source j ∉ interior U ∧ ∃ e, name e = .inl j ∧ D.tail e.1 = source j
  /-- An arc ends on the rim. -/
  target_rim : ∀ j, target j ∉ interior U ∧ ∃ e, name e = .inl j ∧ D.head e.1 = target j

/-- The ends of the arcs on the circle about `o` of radius `ρ` do not interlace: in the order of
their angles from one place, the one end of an arc is between those of another exactly when both
are. -/
def InnerChains.IsNested {U : Set (ℝ × ℝ)} {D : DrawnDiagram} {k l : ℕ}
    (C : InnerChains U D k l) (o : ℝ × ℝ) (ρ : ℝ) : Prop :=
  ∃ (θ₀ : ℝ) (φ : Fin k × Bool → ℝ), Function.Injective φ ∧
    (∀ x, φ x ∈ Ioo θ₀ (θ₀ + 2 * Real.pi)) ∧
    (∀ j, C.source j = Canon.circlePlanePoint o ρ (φ (j, false)) ∧
      C.target j = Canon.circlePlanePoint o ρ (φ (j, true))) ∧
    Canon.Link.DescendingArcs.IsUnlinked φ

end FloerLinks.LocalMaps

end
