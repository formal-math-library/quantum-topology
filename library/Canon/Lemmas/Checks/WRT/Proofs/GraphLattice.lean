/-
The vectors of 3-manifolds with coloured trivalent graphs lie in the integral lattice.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BundleIdempotents
import Canon.Skein.StripGraph
import Canon.WRT.IntegralLattice

/-!
# Coloured graphs and the integral lattice of a surface

Gilmer and Masbaum span their lattice `S_p` by the vectors of 3-manifolds with coloured banded
graphs that end in the coloured points of the surface.  The lattice of the library is spanned by the
vectors of 3-manifolds with banded tangles.  A coloured graph is a combination of tangles, and the
coefficients of the Jones–Wenzl idempotents of the colours up to `p - 2` lie in `O_p`, so the graphs
give no more vectors.  Conversely a tangle has the vector of the graph in which the idempotents are
put in at the points (`Checks.ColouredGraphs.mkLinear_eq_mk`).

## Main definitions

* `Checks.GraphLattice.IsGraphChart`: a banded graph in a 3-manifold.
* `Checks.GraphLattice.IsGraphVector`: the vector of a 3-manifold with a coloured banded graph.

## Main results

* `Checks.GraphLattice.repr_jonesWenzl_mem_integralRing`: the coefficients of the idempotents.
* `Checks.GraphLattice.IsGraphVector.mem_lattice`: the vectors of graphs lie in the lattice.
* `Checks.GraphLattice.IsGraphVector.mem_connected`: the same for connected 3-manifolds.
-/

open scoped Manifold ContDiff
open BordismB Set WRT
open TemperleyLiebB (Diagram TL jonesWenzl)

noncomputable section

namespace Checks.GraphLattice

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (colour : Fin nE → ℕ) {S : ExtendedSurface}
  (P : BandedPoints S) {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
  (H : ExtendedBordismB E.1 S)

/-- A **banded graph in the 3-manifold `H`** that ends in the coloured points of its boundary: the
map `κ` embeds the neighbourhood `U` of the graph in the thickened surface on which the graph `G` is
drawn at height zero, and the ends of the graph at its univalent vertices are the points. -/
structure IsGraphChart (U : Set H.toBordismB.carrier) (κ : H.toBordismB.carrier → F × ℝ) :
    Prop where
  /-- The neighbourhood is open. -/
  isOpen : IsOpen U
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ U
  /-- The map is injective. -/
  injOn : InjOn κ U
  /-- The map is an immersion. -/
  injective_mfderiv : ∀ y ∈ U,
    Function.Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)
  /-- The graph lies in the 3-manifold and meets the boundary in the banded points only. -/
  inside : ∀ x ∈ G.pointSurface, ∃ y ∈ U, κ y = (x, 0) ∧
    (y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier → ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1,
      H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t) = y)
  /-- A banded point is an end of an edge of its colour at a univalent vertex. -/
  ends : ∀ i, ∃ h ∈ G.pointEnds, colour h.1 = P.colour i ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t) ∈ U ∧
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
        (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0)
  /-- Every end of the graph is a banded point. -/
  points : ∀ h ∈ G.pointEnds, ∃ i,
    κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0)

/-- The vector `v` is that of the 3-manifold `H` **with the coloured graph** `G`: the edges are
cabled, the Jones–Wenzl idempotents are put in and expanded, and the cables are joined at the
vertices without crossings or turnbacks, which gives flat tangles at height zero. -/
def IsGraphVector (p : ℕ) (A : ℂˣ) (v : PointStateSpace p A P) : Prop :=
  ∃ (U : Set H.toBordismB.carrier) (κ : H.toBordismB.carrier → F × ℝ)
    (T : (∀ e, Diagram (colour e) (colour e)) →
      {T : Set H.toBordismB.carrier // P.IsTangle H.toBordismB.outCollar T}),
    IsGraphChart G colour P H U κ ∧
    (∀ D, (T D : Set H.toBordismB.carrier) ⊆ U ∧ κ '' T D ⊆ univ ×ˢ {0} ∧ ∃ K C,
      Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ
        (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) (T D) K ∧
      κ '' K = C ×ˢ {0} ∧ G.IsTangleState colour D C) ∧
    v = ∑ D, (∏ e, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (colour e)).repr
      (jonesWenzl ℂ _ (colour e)) (D e)) • PointStateSpace.mk p A ⟨E, H, T D⟩

section Prime

variable {p : ℕ} {A : ℂˣ} (hp : p.Prime) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hodd hA

/-- **The coefficients of the Jones–Wenzl idempotents** of the colours up to `p - 2` lie in
`O_p`. -/
theorem repr_jonesWenzl_mem_integralRing {c : ℕ} (hc : c + 2 ≤ p) (D : Diagram c c) :
    (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) c).repr (jonesWenzl ℂ _ c) D ∈
      integralRing p A := by
  obtain ⟨d, hd, hu⟩ := FurtherTheorems.GraphLikeBasis.exists_loopValue hp hodd hA rfl
  rw [← FurtherTheorems.GraphLikeBasis.mapCoeff_jonesWenzl (integralRing p A).subtype hd
    fun j hj => hu j (by omega)]
  exact SetLike.coe_mem _

variable {G colour P H} {v : PointStateSpace p A P} (h : IsGraphVector G colour P H p A v)
  (hc : ∀ e, colour e + 2 ≤ p)
include h hc

/-- The vector of a coloured graph in every submodule over `O_p` that has the vectors of the
tangles. -/
theorem IsGraphVector.mem_of_forall {N : Submodule (integralRing p A) (PointStateSpace p A P)}
    (hN : ∀ T, PointStateSpace.mk p A ⟨E, H, T⟩ ∈ N) : v ∈ N := by
  obtain ⟨U, κ, T, -, -, rfl⟩ := h
  exact N.sum_mem fun D _ => N.smul_mem ⟨_, Subring.prod_mem _ fun e _ =>
    repr_jonesWenzl_mem_integralRing hp hodd hA (hc e) (D e)⟩ (hN (T D))

/-- **The vector of a coloured graph lies in the lattice**: the 3-manifold has no closed
component. -/
theorem IsGraphVector.mem_lattice (hH : ∀ x : H.toBordismB.carrier,
    (connectedComponent x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty) :
    v ∈ PointStateSpace.lattice p A P :=
  h.mem_of_forall hp hodd hA hc fun T => Submodule.subset_span ⟨⟨E, H, T⟩, hH, rfl⟩

/-- The vector of a coloured graph in a connected 3-manifold lies in the lattice of the connected
3-manifolds. -/
theorem IsGraphVector.mem_connected [ConnectedSpace H.toBordismB.carrier] :
    v ∈ PointStateSpace.connectedLattice p A P :=
  h.mem_of_forall hp hodd hA hc fun T => Submodule.subset_span ⟨⟨E, H, T⟩, ‹_›, rfl⟩

end Prime

end Checks.GraphLattice
