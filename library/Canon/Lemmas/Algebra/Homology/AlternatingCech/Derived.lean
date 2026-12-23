import Canon.Lemmas.Algebra.Homology.AlternatingCech.Homotopy
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend

/-!
# Alternating Čech complexes descend to derived categories

If the values at the subsets are exact functors, the total complex of the diagram of a complex
respects quasi-isomorphisms and cones, so `CochainComplex.descend` gives a triangulated functor
between derived categories.

## Main results

* `CategoryTheory.AlternatingCech.quasiIso_totalOn_map`, and the instances of
  `CochainComplex.MapsQuasiIsos` and `CochainComplex.MapsConeTriangles` for `totalOn Φ hU`.
-/

universe w v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Abelian E]
  {A : Type u} [Category.{v} A] [Abelian A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

instance : CochainComplex.MapsConeTriangles (totalOn Φ hU) :=
  ⟨fun φ ↦ ⟨totalTriangleIso Φ hU φ⟩⟩

variable [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]

/-- The functor on complexes preserves quasi-isomorphisms. -/
lemma quasiIso_totalOn_map {K L : CochainComplex E ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((totalOn Φ hU).map f) :=
  quasiIso_mapTotal hU ((system Φ).map f) fun s _ ↦
    inferInstanceAs (QuasiIso
      (((Φ ⋙ (evaluation (Finset ι) A).obj s).mapHomologicalComplex (ComplexShape.up ℤ)).map f))

instance : CochainComplex.MapsQuasiIsos (totalOn Φ hU) :=
  ⟨fun f _ ↦ quasiIso_totalOn_map Φ hU f⟩

end CategoryTheory.AlternatingCech
