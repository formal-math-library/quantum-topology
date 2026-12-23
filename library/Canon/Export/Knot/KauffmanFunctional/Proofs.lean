import Canon.Export.Knot.KauffmanFunctional.Statements
import Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations

/-!
# The functional on the Kauffman skein module of the 3-sphere: proof
-/

open scoped Manifold

namespace Export

-- The statement takes the smoothness of the sphere from its analytic structure; the instances
-- brought in by the lemma files get low priority so that the type below is the same term.
attribute [local instance 10] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1

/-- A linear form on the Kauffman skein module of the 3-sphere takes the value `1` on the class of
the empty link.

Route: the published argument turns Kauffman's invariant `Λ` into a function on framed links
through their diagrams, shows that the relations of the module respect it, and extends it by `1`
to the empty link. The library proves this in the stronger form
`Skein.KauffmanSkeinModule.kauffman_sphere`, where Kauffman's invariant is itself constructed and
the module is shown free of rank one on the empty link; the form wanted is the coordinate in that
basis. Departure: the hypotheses on `Φ` are not used, because the existence of such an invariant
is proved there and not assumed. -/
theorem exists_linearMap_kauffmanSkeinModule_proved {R : Type*} [CommRing R] (a x : Rˣ)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Φ : Diagram.PD → R) (_hΦ : LinkPoly.SatisfiesKauffmanRelations a (x : R) Φ)
    (_hloop : ∀ D : Diagram.PD, D.numCrossings + D.loops ≠ 0 →
      Φ D.addLoop = (((x⁻¹ : Rˣ) : R) * ((a : R) + ((a⁻¹ : Rˣ) : R)) - 1) * Φ D) :
    ∃ φ : Skein.KauffmanSkeinModule o R a x →ₗ[R] R,
      φ (kauffmanSkeinModule.toReduced o R a x ∅) = 1 := by
  obtain ⟨-, ⟨b, hb⟩, -, -⟩ := Skein.KauffmanSkeinModule.kauffman_sphere a x o
  exact ⟨b.coord 0, by simp [← hb]⟩

end Export
