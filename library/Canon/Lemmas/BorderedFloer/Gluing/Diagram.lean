/-
The pointed Heegaard diagram glued from two bordered diagrams.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.BorderedFloer.Gluing.Connectivity

/-!
# The glued diagram

For diagrams with boundaries `-W` and `W` the glued surface with both families of circles and the
basepoint in the neck is a pointed Heegaard diagram with one basepoint.

## Main definitions

* `BorderedFloer.Gluing.lowerIndex`, `BorderedFloer.Gluing.upperIndex`: the numbering of the
  circles.
* `BorderedFloer.Gluing.gluedDiagram`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- The numbering of the lower circles. -/
def lowerIndex : Fin (H₁.genus + H₂.genus) ≃
    (Fin H₁.alphaCount ⊕ Fin H₂.alphaCount) ⊕ Fin (2 * k) :=
  ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans
    (finCongr (show H₁.alphaCount + H₂.alphaCount + 2 * k = H₁.genus + H₂.genus by
      simp only [AnalyticBorderedDiagram.genus]; omega)))).symm

/-- The numbering of the upper circles. -/
def upperIndex : Fin (H₁.genus + H₂.genus) ≃ Fin H₁.genus ⊕ Fin H₂.genus :=
  finSumFinEquiv.symm

/-- Renumbering keeps the union of the circles. -/
theorem circleSet_comp {ι κ M : Type*} (γ : κ → Circle → M) (e : ι ≃ κ) :
    circleSet (γ ∘ e) = circleSet γ :=
  e.surjective.iUnion_comp fun i => range (γ i)

/-- A basepoint off curves with connected complement is alone in every component. -/
theorem existsUnique_basepoint {X : Type*} [TopologicalSpace X] {L : Set X}
    (h : IsPreconnected Lᶜ) {b : X} (hb : b ∉ L) (p : X) (hp : p ∉ L) :
    ∃! _m : Fin 1, b ∈ connectedComponentIn Lᶜ p :=
  ⟨0, h.subset_connectedComponentIn hp Subset.rfl hb, fun _ _ => Subsingleton.elim _ _⟩

/-- The pointed Heegaard diagram glued from two bordered diagrams. -/
def gluedDiagram (hd : 0 < H₁.genus + H₂.genus) : FloerAnalysis.PointedDiagram where
  genus := H₁.genus + H₂.genus
  k := 1
  d := H₁.genus + H₂.genus
  d_add_one := rfl
  d_pos := hd
  Surface := GluedSurface H₁ H₂
  nonemptySurface := ⟨gluedBasepoint H₁ H₂⟩
  isOfType := isOfType_gluedSurface H₁ H₂
  lower := lowerCircle H₁ H₂ ∘ lowerIndex H₁ H₂
  upper := upperCircle H₁ H₂ ∘ upperIndex H₁ H₂
  w _ := gluedBasepoint H₁ H₂
  lower_isSmoothEmbedding i := (lowerCircle_spec H₁ H₂).1 _
  upper_isSmoothEmbedding j := (upperCircle_spec H₁ H₂).1 _
  lower_disjoint _ _ h := (lowerCircle_spec H₁ H₂).2 ((lowerIndex H₁ H₂).injective.ne h)
  upper_disjoint _ _ h := (upperCircle_spec H₁ H₂).2 ((upperIndex H₁ H₂).injective.ne h)
  transverse _ _ := crosses H₁ H₂ _ _
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem _ := by
    rintro (h | h)
    · exact (isPreconnected_compl_lowerCircle H₁ H₂).2 (circleSet_comp _ (lowerIndex H₁ H₂) ▸ h)
    · exact (isPreconnected_compl_upperCircle H₁ H₂).2 (circleSet_comp _ (upperIndex H₁ H₂) ▸ h)
  lower_component p hp := by
    obtain ⟨hc, hb⟩ := isPreconnected_compl_lowerCircle H₁ H₂
    rw [← circleSet_comp _ (lowerIndex H₁ H₂)] at hc hb
    exact existsUnique_basepoint hc hb p hp
  upper_component p hp := by
    obtain ⟨hc, hb⟩ := isPreconnected_compl_upperCircle H₁ H₂
    rw [← circleSet_comp _ (upperIndex H₁ H₂)] at hc hb
    exact existsUnique_basepoint hc hb p hp

end BorderedFloer.Gluing
