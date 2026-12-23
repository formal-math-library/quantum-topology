/-
The theorems of Gordon and Litherland on spanning surfaces that need not be connected: statements.
-/
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Manifold.HomologyIntersectionForm
import Canon.Manifold.Signature
import Canon.FurtherTheorems.GordonLitherland

/-!
# The theorems of Gordon and Litherland for surfaces that need not be connected

The signature of a spanning surface of a link, corrected by half its slope, is the Murasugi invariant
of the link; it is also the signature of the double cover of the 4-ball branched along the pushed-in
surface, whose intersection form is the Gordon–Litherland form.  The surface need be neither
orientable nor connected.

Links and surfaces lie in `ℝ³`, the complement of a point in `S³ = ∂B⁴`.  As in the source, every
component of a spanning surface has non-empty boundary.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Knot

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ}

/-- **The signature formula.**  A link `L` with `n` components has exactly one Murasugi invariant
`ξ`, the average of its signatures over its orientations.  Let `F` be a spanning surface of `L`,
connected or not, orientable or not.  It carries exactly one Gordon–Litherland form
`(a, b) ↦ lk (a, τ b)` on all of `H₁(F; ℤ)`, which is symmetric, and has exactly one signature `k`,
that of this form, and exactly one slope `s`.  Then `k - s / 2 = ξ`, whatever the surface.  Moreover,
for every orientation of `L`, with signature `σ` and oriented Euler number `e` of `F`, one has
`σ = k + e / 2`.

Catalogue: qt-thm-w-part-gordon-litherland-signature-1
See more: kindred-geometric-flyping p.4
Convention: `L` and `F` lie in `ℝ³`, the 3-sphere minus a point; every component of `F` has non-empty boundary, as the source asks of spanning surfaces (p.4). -/
theorem surfaceSignature_sub_half_slope_eq_murasugiInvariant
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ξ : ℚ, (∀ ξ', IsMurasugiInvariant L ξ' ↔ ξ' = ξ) ∧
      ∀ F : Set (EuclideanSpace ℝ (Fin 3)), L.IsSpanningSurface F →
        ∃ (G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))) (k : ℤ) (s : ℚ),
          (∀ G', IsGordonLitherlandForm F G' ↔ G' = G) ∧ G.IsSymm ∧
          (∀ k', IsSurfaceSignature F k' ↔ k' = k) ∧ (∀ s', IsSlope L F s' ↔ s' = s) ∧
          k - s / 2 = ξ ∧
          ∀ ε : Fin n → Bool, ∃ σ e : ℤ, (∀ σ', IsSignature (L.reorient ε) σ' ↔ σ' = σ) ∧
            (∀ e', (L.reorient ε).IsBoundaryEulerNumber F e' ↔ e' = e) ∧
            (σ : ℚ) = k + (e : ℚ) / 2 :=
  sorry

/-- **The branched double cover.**  Let `F` be a spanning surface of a link `L` with `n`
components in `ℝ³ ⊂ S³ = ∂B⁴`, connected or not, orientable or not, with its Gordon–Litherland form
`G` on `H₁(F; ℤ)` and its signature `k`.  The interior of `F` can be pushed into the ball; for every
push-in `F'` there is a double cover `M` of the ball branched along `F'`, with the orientation lifted
from the ball; and every such cover `M` has exactly one intersection form `Q` on `H₂(M; ℤ)`, there is
a group isomorphism `φ : H₁(F) → H₂(M)` with `Q (φ a) (φ b) = G a b`, and `k` is the one signature of
the 4-manifold `M`.

Catalogue: qt-thm-w-part-gordon-litherland-signature-2
See more: kindred-geometric-flyping p.4
Convention: `L` and `F` lie in `ℝ³`, the 3-sphere minus a point; every component of `F` has non-empty boundary, as the source asks of spanning surfaces (p.4). -/
theorem intersectionForm_branchedDoubleCover_eq_gordonLitherlandForm
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) :
    ∃ (G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))) (k : ℤ),
      (∀ G', IsGordonLitherlandForm F G' ↔ G' = G) ∧ (∀ k', IsSurfaceSignature F k' ↔ k' = k) ∧
      (∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F') ∧
      ∀ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' →
        (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
          (_ : IsManifold (𝓡∂ 4) ∞ M) (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)), Manifold.IsBranchedDoubleCoverOfBall o π F') ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
          [IsManifold (𝓡∂ 4) ∞ M] (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)), Manifold.IsBranchedDoubleCoverOfBall o π F' →
            (∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
              (∀ Q', Manifold.IsHomologyIntersectionForm o Q' ↔ Q' = Q) ∧
              ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ≃+
                  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
                ∀ a b, Q (φ a) (φ b) = G a b) ∧
            ∀ k', Manifold.IsSignature 1 o k' ↔ k' = k :=
  sorry

end FurtherTheorems.GordonLitherland
