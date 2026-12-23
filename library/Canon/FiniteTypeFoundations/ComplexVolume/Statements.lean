/-
The complex volume formula for cusped hyperbolic 3-manifolds.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.FiniteTypeFoundations.NonrealLimit
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.StructureHolonomy
import Canon.FurtherNotions.OrderSign
import Canon.FurtherNotions.ReorderedFlattening
import Canon.FurtherNotions.ShapedTriangulation
import Canon.QuantumHyperbolic.DTriangulation

/-!
# The complex volume from a strongly flattened ideal triangulation
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace FiniteTypeFoundations

universe u v

/-- The complex volume formula for a non-compact, connected, oriented, complete hyperbolic
3-manifold `(M, o)` of finite volume, with hyperbolic structure `S`. At a flattening of real
shape the extended Rogers dilogarithm `R` is its limit over flattenings of non-real shape whose
log-parameters tend to those of the given one, and there are such flattenings arbitrarily near.
The Chern–Simons invariant of `(M, o)` has a value.

Every ideal triangulation `K` of `M` whose shapes solve the gluing and completeness equations and
develop with the holonomy of `S` has a strong flattening. Let `F` be one, and `c` a value of the
Chern–Simons invariant. If orders of the vertices of the tetrahedra agree on the
faces of `K`, then `∑ εⱼ R (zⱼ; pⱼ, qⱼ)` is `i (Vol M + i c)` modulo `π²`, where `(zⱼ; pⱼ, qⱼ)` are
the flattenings of `F` with the vertices in these orders and `εⱼ` the signs of the orders; in the
order `0, 1, 3, 2` they are `F` itself and the signs are `1`. For every `K`, with such orders or
without, the sum `∑ R (zⱼ; pⱼ, qⱼ)` over `F` itself is `i (Vol M + i c)` up to a multiple of `π²/6`,
and without them this multiple can be needed (`FreeNumbering.exists_sum_extendedRogers_ne`).

First proved or stated (we believe): Neumann (1992), Combinatorics of triangulations and the Chern–Simons invariant for hyperbolic 3-manifolds (up to a constant); Neumann (2004), Extended Bloch group and the Cheeger–Chern–Simons class (exact formula).
See more: ohtsuki-problems-invariants p.116 ; neumann-extended-bloch-group p.42
Convention: the sum carries the signs `εⱼ` of vertex orders that agree on the faces, assumed as by Neumann (p.42): else it holds modulo `π²/6` (p.40), not always `π²`; the third parity is `p+q+1`, as the printed `-p-q` contradicts the edge equations; in the order `0, 1, 3, 2` the shape is Neumann's cross-ratio.
Catalogue: qt-thm-w-neumann-s-complex-volume-formula-for-cusped-hype -/
theorem complexVolume_formula {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    [NoncompactSpace M] (o : Manifold.Orientation (𝓡 3) M) (S : Hyperbolic.CompleteStructure M)
    (hS : IsOrientedUniformisation o S) (hvol : S.volume < ⊤) :
    (∀ F : FlattenedBloch.Flattening, F.z.1.im = 0 →
      IsLimitFromNonreal extendedRogers F (extendedRogers F)) ∧
    (∃ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c) ∧
    ∀ (x : M) (ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsHolonomy ρ → ∀ K : FurtherNotions.ShapedTriangulation.{u, v} o ρ,
        K.tri.IsCompleteShape K.shape →
        (∃ F, FurtherNotions.IsStrongFlattening K.tri K.shape F) ∧
        ∀ F, FurtherNotions.IsStrongFlattening K.tri K.shape F →
          ∀ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c →
            (∀ (b : K.tri.Tet → Equiv.Perm (Fin 4)) (G : K.tri.Tet → FlattenedBloch.Flattening),
              QuantumHyperbolic.IsBranching K.tri b →
              (∀ t, FurtherNotions.IsReordering (b t * Equiv.swap 2 3) (F t) (G t)) →
                ∑ t, K.orderSign b t • extendedRogers (G t) =
                  QuotientAddGroup.mk (Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c))) ∧
            ∃ k : ℤ, ∑ t, extendedRogers (F t) =
              QuotientAddGroup.mk (Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c) +
                k * ((π : ℂ) ^ 2 / 6)) := by
  sorry

end FiniteTypeFoundations

end
