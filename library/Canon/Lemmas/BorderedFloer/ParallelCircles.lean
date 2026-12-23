/-
Diagrams of genus one with parallel circles do not represent the ball.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.MarkedDiscs
import Canon.Lemmas.Manifold3.CrossingDiscs
import Canon.Lemmas.Manifold3.Handlebody

/-!
# Parallel circles

A bordered Heegaard diagram without arcs on the torus whose circles `α` and `β` are parallel does
not represent a simply connected manifold: the circles bound discs on the two sides of the torus,
and then some loop of the torus is not contractible in the manifold.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.not_represents_of_parallel`.
-/

open Set Topology BorderedFloer.PointedMatchedCircle.Surface
open scoped Manifold ContDiff

namespace BorderedFloer.AnalyticBorderedDiagram

/-- A diagram without arcs on the torus whose two circles are parallel, and off the puncture, does
not represent a simply connected manifold. -/
theorem not_represents_of_parallel {Z : PointedMatchedCircle 0} (H : AnalyticBorderedDiagram Z)
    (h1 : H.alphaCount = 1) (g : Circle × Circle ≃ₜ H.Surface) {p : Circle × Circle}
    (hp : g p = H.puncture) {a b : Circle} (ha : p.2 ≠ a) (hb : p.2 ≠ b)
    (hα : ∀ i, range (H.alpha i) = g '' {q | q.2 = a})
    (hβ : ∀ j, range (H.beta j) = g '' {q | q.2 = b}) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) :
    ¬ H.Represents o φ := by
  rintro ⟨hY, e, Hα, Hβ, turn, he, hemb, -, -, hcov, hint, ⟨hout, hdisc⟩, hfβ, hfα, hβd, hαd, -, -⟩
  have := hY.compactSpace
  have hφ := hY.isEmbedding_boundary.1
  have hg : H.genus = 1 := by simp [genus, h1]
  rw [hg] at hfα hfβ
  obtain ⟨k, hk⟩ := Manifold3.exists_homeomorph_handlebody_one
  have hq : ∀ q, q ≠ p → g q ≠ H.puncture := fun q hq h => hq (g.injective (h.trans hp.symm))
  have hset : e ∘ g '' {p}ᶜ = e '' {H.puncture}ᶜ := by
    rw [image_comp, image_compl_eq g.bijective, image_singleton, hp]
  have hbd : ∀ q ≠ p, ∀ x, φ x ≠ e (g q) := fun q hq' x hx =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (he _ (hq q hq')).1
      (hY.isEmbedding_boundary.2.subset ⟨x, hx⟩)
  have hc : ∀ t, φ (markedCircle Z t) ∈ φ '' markedComplement Z ∩ φ '' markedDisc Z := fun t =>
    ⟨⟨_, ⟨1 / 2, t, by norm_num, rfl⟩, rfl⟩, ⟨_, ⟨1 / 2, t, by norm_num, rfl⟩, rfl⟩⟩
  have hS : ∀ D, range (fun t => φ (markedCircle Z t)) ⊆ D →
      e ∘ g '' {p}ᶜ ∪ D = e '' {H.puncture}ᶜ ∪ range (fun t => φ (markedCircle Z t)) ∪ D :=
    fun D hD => by rw [hset, union_assoc, union_eq_right.2 hD]
  refine Manifold3.SolidTorus.not_parallel (B := ![Hα, Hβ])
    (D := ![φ '' markedComplement Z, φ '' markedDisc Z]) (p := p) (e := e ∘ g) (a := ![a, b])
    ?_ ?_ ?_ ?_ ?_ hcov ?_ ?_ ?_
  · exact hemb.comp (g.sets (ext fun q => not_congr (hp ▸ g.injective.eq_iff.symm))).isEmbedding
  · exact Fin.forall_fin_two.2 ⟨exists_disc_markedComplement hφ, exists_disc_markedDisc hφ⟩
  · exact Fin.forall_fin_two.2 ⟨hout ▸ inter_subset_left, hdisc ▸ inter_subset_left⟩
  · exact Fin.forall_fin_two.2 ⟨fun q hq' ⟨x, _, hx⟩ => hbd q hq' x hx,
      fun q hq' ⟨x, _, hx⟩ => hbd q hq' x hx⟩
  · obtain ⟨f, hf⟩ := hfα
    obtain ⟨f', hf'⟩ := hfβ
    refine Fin.forall_fin_two.2 ⟨⟨f.trans k, fun y => ?_⟩, f'.trans k, fun y => ?_⟩
    · change (y : Y) ∈ e ∘ g '' {p}ᶜ ∪ φ '' markedComplement Z ↔ _
      rw [hS _ (range_subset_iff.2 fun t => (hc t).1)]
      exact (hf y).trans (hk (f y))
    · change (y : Y) ∈ e ∘ g '' {p}ᶜ ∪ φ '' markedDisc Z ↔ _
      rw [hS _ (range_subset_iff.2 fun t => (hc t).2)]
      exact (hf' y).trans (hk (f' y))
  · change Hα ∩ Hβ = e ∘ g '' {p}ᶜ ∪ φ '' markedComplement Z ∩ φ '' markedDisc Z
    rw [hint, hset]
    refine congrArg _ (subset_antisymm (range_subset_iff.2 hc) fun y hy => ?_)
    rw [← hout, ← hdisc] at hy
    refine (hint.subset ⟨hy.1.1, hy.2.1⟩).resolve_left ?_
    rintro ⟨x, hx, rfl⟩
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (he x hx).1
      (hY.isEmbedding_boundary.2.subset hy.1.2)
  · exact Fin.forall_fin_two.2 ⟨ha, hb⟩
  · obtain ⟨F, hF, hFB, -, hFe⟩ := hαd (Fin.cast h1.symm 0)
    obtain ⟨G, hG, hGB, -, hGe⟩ := hβd (Fin.cast hg.symm 0)
    refine Fin.forall_fin_two.2 ⟨⟨F, hF, hFB, ?_⟩, G, hG, hGB, ?_⟩
    · change e ∘ g '' {q | q.2 = a} ⊆ range F
      rw [image_comp, ← hα, ← hFe]
      exact image_subset_range _ _
    · change e ∘ g '' {q | q.2 = b} ⊆ range G
      rw [image_comp, ← hβ, ← hGe]
      exact image_subset_range _ _

end BorderedFloer.AnalyticBorderedDiagram
