/-
The image of the part of the twisted product over two sets of points.
-/
import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Cosets
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation

/-!
# The image of convolution on points

The convolution map commutes with translations by arcs, so the image of a part over sets that are
stable under arcs is stable.  It contains `t^(l+m)` once the sets contain `t^l` and `t^m`.

## Main results

* `HopfAlgebra.BorelTorus.arcOrbit_add_subset_image`: the orbit of the sum lies in the image.
* `HopfAlgebra.BorelTorus.closure_arcOrbit_add_subset_image`: with its closure, for a closed image.
* `AlgebraicGeometry.translate_mem_closure`: closures of stable sets are stable.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]

attribute [local instance] zariskiTopologyPoints

/-- The closure of a set of points that is stable under a loop is stable under it. -/
theorem translate_mem_closure {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    {b : LoopGroup k H k} (hs : ∀ g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s →
      loopQuotientPoint k H (CommAlgCat.of k k) (b * g) ∈ s)
    {g : LoopGroup k H k} (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure s) :
    loopQuotientPoint k H (CommAlgCat.of k k) (b * g) ∈ closure s := by
  obtain ⟨f, hf, hf'⟩ := exists_homeomorph_loopQuotient_translation k H b
  rw [← hf']
  refine map_mem_closure hf.continuous hg fun y hy => ?_
  obtain ⟨x, rfl⟩ := loopQuotientPoint_ground_surjective y
  rw [hf']
  exact hs x hy

/-- The image of convolution is stable under a loop that stabilises the first set. -/
theorem translate_mem_image {s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    {b : LoopGroup k H k} (hs : ∀ g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s →
      loopQuotientPoint k H (CommAlgCat.of k k) (b * g) ∈ s)
    {z : LoopGroup k H k} (hz : loopQuotientPoint k H (CommAlgCat.of k k) z ∈
      (convolutionMul k H).app (CommAlgCat.of k k) '' twistedLocus k H s t) :
    loopQuotientPoint k H (CommAlgCat.of k k) (b * z) ∈
      (convolutionMul k H).app (CommAlgCat.of k k) '' twistedLocus k H s t := by
  obtain ⟨_, ⟨g, x, hg, hx, rfl⟩, e⟩ := hz
  rw [convolutionMul_point] at e
  refine ⟨_, ⟨b * g, x, hs g hg, hx, rfl⟩, ?_⟩
  rw [convolutionMul_point]
  have h := loopQuotientPoint_ground_eq_iff.1 e
  exact loopQuotientPoint_ground_eq_iff.2
    (by simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h)

end AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

attribute [local instance] zariskiTopologyPoints

/-- An orbit is stable under arcs. -/
theorem arc_mul_mem_arcOrbit (l : X →+ ℤ) (a : ArcGroup k H k) {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) :
    loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k a * g) ∈
      P.arcOrbit l := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨a * c, ?_⟩
  have h := loopQuotientPoint_ground_eq_iff.1 hc
  exact loopQuotientPoint_ground_eq_iff.2
    (by simpa only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h)

/-- The orbit of `t^(l+m)` is in the image of the part over two arc-stable sets with `t^l` and
`t^m`. -/
theorem arcOrbit_add_subset_image {s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : ∀ (a : ArcGroup k H k) g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s →
      loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k a * g) ∈ s)
    {l m : X →+ ℤ} (hl : P.grassmannianPoint l ∈ s) (hm : P.grassmannianPoint m ∈ t) :
    P.arcOrbit (l + m) ⊆
      (convolutionMul k H).app (CommAlgCat.of k k) '' twistedLocus k H s t := by
  rintro _ ⟨a, rfl⟩
  refine translate_mem_image (fun g hg => hs a g hg) ?_
  refine ⟨_, ⟨P.loopPoint l, P.loopPoint m, hl, hm, rfl⟩, ?_⟩
  rw [convolutionMul_point, P.loopPoint_add]

/-- A closed image of the part over the closures of two orbits contains the closure of the orbit
of the sum. -/
theorem closure_arcOrbit_add_subset_image {l m : X →+ ℤ}
    (hcl : IsClosed ((convolutionMul k H).app (CommAlgCat.of k k) ''
      twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m)))) :
    closure (P.arcOrbit (l + m)) ⊆ (convolutionMul k H).app (CommAlgCat.of k k) ''
      twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m)) :=
  closure_minimal (P.arcOrbit_add_subset_image
    (fun a g hg => translate_mem_closure (fun _ => P.arc_mul_mem_arcOrbit l a) hg)
    (subset_closure ⟨1, by dsimp only; rw [map_one, one_mul]; rfl⟩)
    (subset_closure ⟨1, by dsimp only; rw [map_one, one_mul]; rfl⟩)) hcl

end HopfAlgebra.BorelTorus
