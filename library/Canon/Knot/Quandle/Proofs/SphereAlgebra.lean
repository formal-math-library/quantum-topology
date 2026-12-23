/-
Composition, inversion and reversal for orientations of homeomorphisms.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph

/-!
# Orientations carried by homeomorphisms of closed manifolds

* `Knot.homeomorphPreserves_comp`, `Knot.homeomorphPreserves_inv`,
  `Knot.homeomorphPreserves_reversed`: orientation-preserving homeomorphisms of manifolds without
  boundary compose and invert, and preserve the pair of reversed orientations.
* `Knot.not_homeomorphPreserves_and_neg`: a homeomorphism of nonempty manifolds modelled on `ℝⁿ`
  does not both preserve and reverse orientation.
-/

open scoped Manifold

namespace Knot

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) 1 M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'']
  [IsManifold (𝓡 n) 1 M'']
  {o : Manifold.Orientation (𝓡 n) M} {o' : Manifold.Orientation (𝓡 n) M'}
  {o'' : Manifold.Orientation (𝓡 n) M''} {h : M ≃ₜ M'} {h' : M' ≃ₜ M''}

/-- Composites of orientation-preserving homeomorphisms preserve orientation. -/
theorem homeomorphPreserves_comp (hh : o.HomeomorphPreserves o' h)
    (hh' : o'.HomeomorphPreserves o'' h') : o.HomeomorphPreserves o'' (h.trans h') :=
  hh.trans_of_isInteriorPoint hh' fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The inverse of an orientation-preserving homeomorphism preserves orientation. -/
theorem homeomorphPreserves_inv (hh : o.HomeomorphPreserves o' h) :
    o'.HomeomorphPreserves o h.symm :=
  hh.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint

/-- An orientation-preserving homeomorphism preserves the pair of reversed orientations. -/
theorem homeomorphPreserves_reversed (hh : o.HomeomorphPreserves o' h) :
    (-o).HomeomorphPreserves (-o') h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hh x hx
  exact ⟨A, U, G, (Manifold.Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)).trans
    (congrArg Neg.neg hA), hU, hG, hv⟩

/-- Where the identity carries one orientation to another, its differential does so at every
point. -/
private theorem preservesAt_id_of_homeomorphPreserves_refl {o₁ o₂ : Manifold.Orientation (𝓡 n) M}
    (hh : o₁.HomeomorphPreserves o₂ (Homeomorph.refl M)) (x : M) :
    o₁.PreservesAt o₂ id x := by
  refine (o₁.preservesAt_iff_other o₂ id x).2 ?_
  refine ((o₁.homeomorphPreserves_toOther_iff o₂ _).2 hh).preservesOrientation (f := id)
    mdifferentiableAt_id ?_
  show Function.Bijective (mfderiv (𝓡 n) (𝓡 n) id x)
  rw [mfderiv_id]
  exact Function.bijective_id

/-- No homeomorphism of nonempty manifolds modelled on `ℝⁿ` both preserves and reverses
orientation. -/
theorem not_homeomorphPreserves_and_neg [Nonempty M] (hh : o.HomeomorphPreserves o' h) :
    ¬ o.HomeomorphPreserves (-o') h := by
  intro hn
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : o.HomeomorphPreserves o (Homeomorph.refl M) :=
    Manifold.Orientation.homeomorphPreserves_id o
  have h2 := homeomorphPreserves_comp hn (homeomorphPreserves_inv (homeomorphPreserves_reversed hh))
  rw [Homeomorph.self_trans_symm] at h2
  exact (preservesAt_id_of_homeomorphPreserves_refl h1 x).not_neg
    (preservesAt_id_of_homeomorphPreserves_refl h2 x)

end Knot
