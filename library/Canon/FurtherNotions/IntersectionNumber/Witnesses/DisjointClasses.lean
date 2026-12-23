/-
Classes carried by disjoint sets do not intersect.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberPiece
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.TopManifold.Basic

/-!
# Classes of disjoint sets

Two classes that come from spaces with disjoint images have the intersection number zero.

## Main results

* `FurtherNotions.Wall.isIntersectionNumber_zero_of_disjoint`
-/

open AlgebraicTopology CategoryTheory Set TopManifold

noncomputable section

namespace FurtherNotions.Wall

/-- **Disjoint images.**  Two maps into a manifold with disjoint images, the second closed and in
the interior, carry classes to classes with the intersection number zero. -/
theorem isIntersectionNumber_zero_of_disjoint {P Q X : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace X] {k : ℕ} (hX : IsTopologicalManifold (k + k) X)
    (hk : 0 < k) (o : Orientation (k + k) X) (f : C(P, X)) (g : C(Q, X)) (hg : IsClosed (range g))
    (hg' : ∀ q, g q ∈ manifoldInterior (k + k) X) (h : ∀ p q, f p ≠ g q) (x y) :
    MixedLemmas.IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom g)).hom y) 0 := by
  have := hX.2.1
  let i : C(↥(range g)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Topology.IsOpenEmbedding i := hg.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨o', ho'⟩ := exists_orientation_preservesOn hi o
  let f' : C(P, ↥(range g)ᶜ) := ⟨fun p => ⟨f p, fun ⟨q, hq⟩ => h p q hq.symm⟩, by fun_prop⟩
  obtain ⟨m, hm⟩ := MixedLemmas.exists_isIntersectionNumber (hX.of_isOpenEmbedding hi) hk o'
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f')).hom x) 0
  have h0 := hm.zero_of_disjoint hi ho' g hg' (fun q ⟨u, hu⟩ => u.2 ⟨q, hu.symm⟩) y
  rwa [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp] at h0

end FurtherNotions.Wall
