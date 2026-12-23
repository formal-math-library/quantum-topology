/-
The theorems of Gordon and Litherland on spanning surfaces: statements.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Knot.Signature
import Canon.Knot.SpanningSurface
import Canon.Knot.SurfaceEulerNumber
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Manifold.HomologyIntersectionForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The theorems of Gordon and Litherland

For a spanning surface `F` of a link, orientable or not, the Gordon–Litherland form is the
intersection form of the double cover of the 4-ball branched along the pushed-in surface; its
signature, corrected by half the Euler number of the surface, is the signature of the link; and
that Euler number is minus one half of the linking number of the link with its double push-off.

Links and surfaces lie in `ℝ³`, the complement of a point in `S³ = ∂B⁴`; every surface with
nonempty boundary in the sphere can be rotated off that point.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Knot

variable {n : ℕ}

/-- Let `F` be a connected spanning surface, orientable or not, of a link `L` with `n ≥ 1` components, in
`ℝ³ ⊂ S³ = ∂B⁴`.  The first homology of `F` is free abelian of finite rank and carries exactly
one Gordon–Litherland form `(a, b) ↦ lk (a, τ b)`, which is symmetric.  The interior of `F` can
be pushed into the ball; for every push-in `F'` there is a double cover `M` of the ball branched
along `F'`, with the orientation lifted from the ball; and for every such cover `M` has exactly
one intersection form `Q` on `H₂(M; ℤ)` and there is a group isomorphism `φ : H₁(F) → H₂(M)`
with `Q (φ a) (φ b) = lk (a, τ b)`.

Catalogue: qt-thm-w-gordonlitherland-form-as-the-intersection-form-o
First proved or stated (we believe): Gordon, Litherland (1978), On the signature of a link. -/
theorem exists_addEquiv_intersectionForm_eq_gordonLitherlandForm (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) (hconn : IsConnected F) :
    Module.Free ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ∧
    Module.Finite ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ∧
    ∃ G : LinearMap.BilinForm ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)),
      IsGordonLitherlandForm F G ∧ G.IsSymm ∧
      (∀ G', IsGordonLitherlandForm F G' → G' = G) ∧
      (∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F') ∧
      ∀ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' →
        (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
          (_ : IsManifold (𝓡∂ 4) ∞ M) (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)),
            Manifold.IsBranchedDoubleCoverOfBall o π F') ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
          [IsManifold (𝓡∂ 4) ∞ M] (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)),
            Manifold.IsBranchedDoubleCoverOfBall o π F' →
              ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
                Manifold.IsHomologyIntersectionForm o Q ∧
                (∀ Q', Manifold.IsHomologyIntersectionForm o Q' → Q' = Q) ∧
                ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ≃+
                    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
                  ∀ a b, Q (φ a) (φ b) = G a b :=
  sorry

/-- The **Gordon–Litherland signature formula**.  Let `F` be a connected spanning surface,
orientable or not, of an oriented link `L` with `n ≥ 1` components; the orientation of `L` need not come from
the surface.  The form `G (a, b) = lk (a, τ b)` on the free abelian group `H₁(F; ℤ)` is well
defined and symmetric, and with `sign G` the signature of its matrix in any basis and
`e = -lk (L, L̂)` the Euler number of the surface, the signature `σ(L)` satisfies
`σ(L) = sign G + e / 2`, that is `2 σ(L) = 2 sign G + e`.

Catalogue: qt-thm-w-gordonlitherland-formula-for-the-signature-of-an
First proved or stated (we believe): Gordon, Litherland (1978), On the signature of a link. -/
theorem signature_eq_gordonLitherlandForm_add_half_eulerNumber (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) (hconn : IsConnected F) :
    ∃ (G : LinearMap.BilinForm ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))
      (e σ : ℤ),
      IsGordonLitherlandForm F G ∧ G.IsSymm ∧
      (∀ G', IsGordonLitherlandForm F G' → G' = G) ∧
      L.IsBoundaryEulerNumber F e ∧ (∀ e', L.IsBoundaryEulerNumber F e' → e' = e) ∧
      IsSignature L σ ∧ (∀ σ', IsSignature L σ' → σ' = σ) ∧
      (∃ r, Nonempty (Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))) ∧
      ∀ (r : ℕ) (v : Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))),
        2 * σ = 2 * ((LinearMap.BilinForm.toMatrix v G).map (Int.cast : ℤ → ℝ)).signature + e :=
  sorry

/-- Let `F` be a spanning surface, connected or not, orientable or not, of an oriented link `L`
with `n ≥ 1` components in `ℝ³ ⊂ S³ = ∂B⁴`, and let `L^F` be the double push-off of `L`, the ends of
short normal segments of `F` along `L`, oriented along `L`.  The numbers `m i j = lk (Lᵢ, τ Lⱼ)` make
sense, and their sum is `lk (L, L^F)`.  The interior of `F` can be pushed into the ball, and
every push-in has an Euler number `e (F, L)`, whatever the Seifert surface and the normal
section chosen: it is `-lk (L, L^F) / 2`, that is `2 e = -lk (L, L^F)`.

Catalogue: qt-thm-w-gordonlitherland-correction-term-equals-the-norm
First proved or stated (we believe): Gordon, Litherland (1978), On the signature of a link. -/
theorem eulerNumber_eq_neg_half_linkingNumber_doublePushOff (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) :
    ∃ m : Fin n → Fin n → ℤ,
      (∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) ∧
      (∀ i j k, IsTransferLinkingNumber F (L i) (L j) k → k = m i j) ∧
      (∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F') ∧
      ∀ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' →
        (∃ e, L.IsEulerNumber F' e) ∧
        ∀ e, L.IsEulerNumber F' e → 2 * e = -∑ i, ∑ j, m i j :=
  sorry

end Knot
