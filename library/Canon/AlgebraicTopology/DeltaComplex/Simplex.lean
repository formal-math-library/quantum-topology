import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

open Finset

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {n : ℕ}

/-- The canonical linear homeomorphism from the standard `n`-simplex `Δⁿ` onto the `n`-simplex
`[v₀, …, vₙ]`, preserving the order of the vertices: `(t₀, …, tₙ) ↦ ∑ tᵢ vᵢ`, the affine
combination of the vertices with weights `t`. It is a bijection because the vertices are affinely
independent, continuous because it is affine on `ℝⁿ⁺¹`, and a homeomorphism because `Δⁿ` is
compact and `P` is Hausdorff.

See more: Gathmann, Algebraic Topology of Smooth Manifolds; Adams-Florou, Homeomorphisms, homotopy
equivalences and chain complexes, arXiv:1205.3024, Definition 4.6.
Catalogue: ht-con-barycentric-coordinates. -/
noncomputable def stdSimplexHomeomorph (s : Simplex ℝ P n) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ s.closedInterior :=
  have hc : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) ↦
      univ.affineCombination ℝ s.points t.1 :=
    (univ.affineCombination ℝ s.points).continuous_of_finiteDimensional.comp continuous_subtype_val
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun t ↦ ⟨univ.affineCombination ℝ s.points t.1,
        t.1, t.2.2, fun i ↦ mem_Icc_of_mem_stdSimplex t.2 i, rfl⟩)
      ⟨fun t₁ t₂ h ↦ Subtype.ext <|
          (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).1 s.independent
            t₁.1 t₂.1 t₁.2.2 t₂.2.2 (congrArg Subtype.val h),
        fun ⟨_, w, hw, hw01, hp⟩ ↦ ⟨⟨w, fun i ↦ (hw01 i).1, hw⟩, Subtype.ext hp⟩⟩)
    (hc.subtype_mk _)

/-- The barycentric coordinates `(t₀, …, tₙ)` of a point `p = ∑ tᵢ vᵢ` of the `n`-simplex
`[v₀, …, vₙ]`: the point of `Δⁿ` sent to `p` by `stdSimplexHomeomorph`. They are non-negative,
sum to `1`, and `tᵢ` is the coefficient of the `i`-th vertex in the order of `s`.

See more: Gathmann, Algebraic Topology of Smooth Manifolds; Adams-Florou, Homeomorphisms, homotopy
equivalences and chain complexes, arXiv:1205.3024, Definition 4.6.
Catalogue: ht-con-barycentric-coordinates. -/
noncomputable def barycentricCoords (s : Simplex ℝ P n) (p : s.closedInterior) :
    stdSimplex ℝ (Fin (n + 1)) :=
  s.stdSimplexHomeomorph.symm p

end Affine.Simplex

namespace stdSimplex

/-- The boundary `∂Δⁿ` of the standard `n`-simplex: the union of the faces of `Δⁿ`, that is, of
the images of the `n + 1` face maps `δᵢ = stdSimplex.map (Fin.succAbove i) : Δⁿ⁻¹ → Δⁿ`, each of
which inserts a `0` in coordinate `i`. The face `δᵢ(Δⁿ⁻¹)` is the simplex spanned by the vertices
other than `eᵢ`, in their order in `Δⁿ`. For `n = 0` there are no faces (`Δ⁻¹ = ∅`) and
`∂Δ⁰ = ∅`.

See more: Friedl, Algebraic Topology I–VI, §41.1, first definition (simplex, boundary, open simplex);
barycentric coordinates: Miller, Lectures on Algebraic Topology, Def. 1.1; Gallier, The
Classification Theorem for Compact Surfaces, arXiv:0805.0562; Gallier, Notes on Convex Sets,
arXiv:0805.0292.
Catalogue: ht-def-boundary-of-a-simplex. -/
noncomputable def boundary (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  ⋃ i : Fin (n + 1), Set.range (stdSimplex.map (S := ℝ) (Fin.succAbove i))

/-- The open `n`-simplex `Δⁿ - ∂Δⁿ`, the interior of `Δⁿ` in the sense of simplices: the points
all of whose barycentric coordinates are positive. For `n = 0` it is the whole point `Δ⁰`.

See more: Friedl, Algebraic Topology I–VI, §41.1, first definition (simplex, boundary, open simplex);
barycentric coordinates: Miller, Lectures on Algebraic Topology, Def. 1.1; Gallier, The
Classification Theorem for Compact Surfaces, arXiv:0805.0562; Gallier, Notes on Convex Sets,
arXiv:0805.0292.
Catalogue: ht-def-boundary-of-a-simplex. -/
noncomputable def openSimplex (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  (boundary n)ᶜ

end stdSimplex
