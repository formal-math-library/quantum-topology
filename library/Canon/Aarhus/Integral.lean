/-
The Århus integral of framed links with invertible linking matrix and of 3-manifolds.
-/
import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.Symmetrization
import Canon.Kontsevich.CheckedStringLink
import Canon.Tangle.StringLinkClosure
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Kirby.Surgery
import Canon.Bordism.Basic
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The Århus integral

Bar-Natan, Garoufalidis, Rozansky and Thurston compute from a framed string link with invertible
linking matrix a series of trivalent graphs: its normalised Kontsevich integral, carried to open
diagrams by the inverse of the symmetrisation map, is Gaussian, and is integrated. Divided by
powers of the values of the two unknots with framings `±1` it is the Århus integral of the
rational homology sphere obtained by surgery on the closure.

## Main definitions

* `Aarhus.symmetrizedIntegral T w`: the series `σ Ž(T)`.
* `Aarhus.preIntegral T L`: the prenormalised integral `Å₀`.
* `Aarhus.unknotIntegral ε`: its value for the unknot with framing `ε`.
* `Aarhus.integral T L`: the Århus integral computed from `T` and its closure `L`.
* `Aarhus.IsValue M z`: the series `z` is a value of the Århus integral of `M`.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

/-- The formal Poincaré–Birkhoff–Witt isomorphism `χ : B(m) ≃ A(↑_m)`. -/
def pbwEquiv (m : ℕ) :
    TangleSpace ℂ (colourKinds m) ≃ₗ[ℂ] TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  symmetrizationEquiv ℂ (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h)

/-- The inverse of the symmetrisation map keeps the degree. -/
theorem pbwEquiv_symm_mem_degreePart {m d : ℕ}
    {y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hy : y ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d) :
    (pbwEquiv m).symm y ∈ TangleSpace.degreePart ℂ (colourKinds m) d := by
  refine TangleSpace.mem_degreePart_of_map_mem (pbwEquiv m).toLinearMap (fun e x hx => ?_)
    (pbwEquiv m).injective (by simpa using hy)
  exact symmetrization_mem_span (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (P := fun D => D.degree = e)
    (fun _ _ _ h _ => h) hx

/-- The composite `σ ∘ Ž` of the first two of the three maps that make up the prenormalised
integral `Å₀ = ∫ ∘ σ ∘ Ž` of a pure tangle: the normalised Kontsevich integral
`Kontsevich.checkedStringLinkIntegral T w` of a framed string link, carried term by term to open
diagrams, coloured by the strands, by the inverse `σ` of the symmetrisation map. It is the only
series of open diagrams whose symmetrisation, the mean over all orders of the legs on the strands,
is this integral (`Aarhus.eq_symmetrizedIntegral_iff`). It is the integrand of the formal Gaussian
integration in `Aarhus.preIntegral`. For a Morse string link it is Gaussian
(`Aarhus.isGaussian_symmetrizedIntegral`).

See more: bgrt-aarhus-integral-rational p.8
See more: bgrt-aarhus-integral-rational p.2
See more: bgrt-aarhus-integral-rational p.61
Convention: only `σ ∘ Ž`, the first two arrows of `Å₀` (`∫` is applied in `Aarhus.preIntegral`); strand `i` gives colour `i`; `σ = χ⁻¹`, `χ` the average over orders of legs; complex coefficients; domain: pure tangles (Morse string links, `w` framings), on other tangles the same formula as default. -/
def symmetrizedIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m)) :=
  GradedCompletion.mk _ fun d =>
    ⟨(pbwEquiv m).symm (GradedCompletion.component _ d (Kontsevich.checkedStringLinkIntegral T w)),
      pbwEquiv_symm_mem_degreePart (GradedCompletion.component_mem _ _)⟩

/-- The linking matrix of a framed link of `ℝ³`, seen in the 3-sphere, with the framings on the
diagonal, as a complex matrix. -/
def matrixOf {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    Matrix (Colour m) (Colour m) ℂ :=
  (L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℂ)

/-- The prenormalised Århus integral `Å₀ = ∫ σ Ž(T)` of a string link `T` that closes to the
framed link `L`, the strands having the framings of the components: the formal Gaussian integral
of `σ Ž(T)` for the linking matrix of `L`. If the linking matrix is invertible, it depends on `L`
alone (`Checks.ArhusUnknot.preIntegral_eq_of_closesTo`). The matrix is the only one for which
`σ Ž(T)` is Gaussian (`Aarhus.isGaussian_symmetrizedIntegral_iff`), so that `Å₀` is the formal
Gaussian integral of this series alone (`Aarhus.preIntegral_eq_iff`).

See more: bgrt-aarhus-integral-rational p.61
Convention: domain: a regular pure tangle, a Morse string link `T` with closure `L` (`TangleB.ClosesTo`, unique up to isotopy) and invertible linking matrix; other pairs are outside, the same formula as default; a strand's framing number is its component's, the closing arcs being planar. -/
def preIntegral {m : ℕ} (T : TangleB m 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Space.Completed ℂ :=
  gaussianIntegral (matrixOf L) (symmetrizedIntegral T L.framing)

/-- The straight string link on one strand, in the box of width and height `1`: with the framing `1`
or `-1` it is the string link whose closure is the unknot with that framing. The knots to which it
closes are those isotopic to the unknot (`Aarhus.straightStrand_closesTo_iff`).

See more: bgrt-aarhus-integral-rational p.62
Convention: the strand lies over the middle of the box; its framing is given beside it, as an integer. -/
def straightStrand : TangleB 1 0 :=
  TangleB.verticalStrands 1 1 one_pos one_pos (fun _ => 1 / 2)
    (fun i j _ => Subsingleton.elim i j) (fun _ => by norm_num)

/-- The prenormalised integral `Å₀(U_ε) = ∫ σ Ž(U_ε)` of the straight strand with framing `ε`,
whose closure is the unknot with framing `ε`, for the matrix `(ε)`. For `ε ≠ 0` every Morse string
link that closes to this unknot has the same integral
(`Checks.ArhusUnknot.preIntegral_eq_unknotIntegral`).

See more: bgrt-aarhus-integral-rational p.62
Convention: used for `ε = 1` and `ε = -1`. -/
def unknotIntegral (ε : ℤ) : Space.Completed ℂ :=
  gaussianIntegral (Matrix.of fun _ _ => (ε : ℂ)) (symmetrizedIntegral straightStrand fun _ => ε)

/-- The Århus integral computed from a string link `T` that closes to the framed link `L`:

`Å = Å₀(U₊) ^ (-σ₊) · Å₀(U₋) ^ (-σ₋) · Å₀(T)`,

`σ₊` and `σ₋` being the numbers of positive and of negative eigenvalues of the linking matrix of
`L`, with the disjoint union product of trivalent graphs.  For Morse string links it depends on
the surgered manifold alone: `Aarhus.integral_invariant_proved`.  The integral is the only series
`z` with `Å₀(U₊) ^ σ₊ · Å₀(U₋) ^ σ₋ · z = Å₀(T)` (`Aarhus.eq_integral_iff`).

See more: bgrt-aarhus-integral-rational p.62
Convention: negative powers are powers of `Ring.inverse`, the inverse here, as the series begin with `1`; complex coefficients. -/
def integral {m : ℕ} (T : TangleB m 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Space.Completed ℂ :=
  Ring.inverse (unknotIntegral 1) ^
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
    Ring.inverse (unknotIntegral (-1)) ^
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
    preIntegral T L

/-- The series `z` is a value of the Århus integral `Å(M)` of the closed oriented 3-manifold
`M`: there are a framed link `L` with invertible linking matrix, surgery on which gives `M` with
its orientation, and a Morse string link `T` closing to `L`, such that `z` is the Århus integral
computed from them. For a rational homology sphere this is the LMO invariant whose term of degree
`n` is divided by the `n`-th power of the order of the first homology
(`Aarhus.isValue_iff_isNormalizedValue`). A rational homology sphere has exactly one value, and its
coefficients are rational (`Aarhus.exists_rational_eq_lmo`).

See more: bgrt-aarhus-integral-rational p.62
Convention: a relation, as independence of the link and of the string link is a theorem; a manifold that is no rational homology sphere has no value, its linking matrices being singular. -/
def IsValue (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : TangleB m 0),
    (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 ∧
      Kirby.IsSurgery L.toSphere M.carrier M.orientation ∧
      T.IsMorse ∧ T.ClosesTo L.toLink ∧ integral T L = z

end Aarhus

end
