/-
The Reidemeister torsion of a polarised manifold as a half-density on the residual fields.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Gauge.ReidemeisterTorsion
import Canon.EulerStructure.Canonical
import Canon.Geometry.Manifold.DifferentialCharacter
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The torsion half-density of abelian BF theory

The Gaussian integral over the fluctuations of abelian BF theory on a polarised manifold `M` is
`T_M = ξ τ(M, ∂₁M)`: the Reidemeister torsion of the pair, a half-density on the residual fields,
times a phase `ξ` made of powers of `2πħ` and `-iħ` fixed by the Betti numbers of `(M, ∂₁M)`.
The torsion is that of the simplicial cochains of a `C¹` triangulation that vanish on `∂₁M`,
read in bases of `H(M, ∂₁M)` by the periods of closed forms.

## Main definitions

* `BVBFV.facePeriod T η s`: the integral of a form over a simplex of a triangulation.
* `BVBFV.IsRelativeTorsion P h t`: the number `t` is the torsion of `(M, ∂₁M)` in the bases `h`.
* `BVBFV.phase ħ β`: the phase `ξ`.
* `BVBFV.IsTorsionHalfDensity P ħ T`: the half-density `T_M`.
-/

open scoped Manifold ContDiff Matrix
open Module MeasureTheory Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The point with barycentric coordinates `y` on the vertices of `s` in increasing order. -/
def facePoint {N q : ℕ} (s : Finset (Fin N)) (h : s.card = q + 1)
    (y : stdSimplex ℝ (Fin (q + 1))) : Fin N → ℝ :=
  fun v => ∑ i, if (s.orderIsoOfFin h i : Fin N) = v then y.1 i else 0

theorem facePoint_mem {N q : ℕ} (s : Finset (Fin N)) (h : s.card = q + 1)
    (y : stdSimplex ℝ (Fin (q + 1))) :
    facePoint s h y ∈ AbstractSimplicialComplex.closedFace s := by
  refine ⟨⟨fun v => Finset.sum_nonneg fun i _ => ?_, ?_⟩, fun v hv => Finset.sum_eq_zero fun i _ => ?_⟩
  · split_ifs
    exacts [y.2.1 i, le_rfl]
  · rw [show (∑ v, facePoint s h y v) = ∑ i, y.1 i from ?_]
    · exact y.2.2
    simp only [facePoint]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ _)
  · exact if_neg fun he : (s.orderIsoOfFin h i : Fin N) = v => hv (he ▸ (s.orderIsoOfFin h i).2)

/-- A simplex of a triangulation in the coordinates of the affine simplex, its vertices taken in
increasing order; off the affine simplex the value is that at the first vertex. -/
def faceParametrisation (T : TriangulationB P.M) {q : ℕ} (s : Finset (Fin T.numVertices))
    (hs : s ∈ T.faces) (h : s.card = q + 1) (x : Fin q → ℝ) : P.M :=
  open Classical in
  T.toHomeomorph ⟨facePoint s h
      (if hx : x ∈ Manifold.affineSimplex q then Manifold.affineSimplex.toStdSimplex ⟨x, hx⟩
        else stdSimplex.vertex 0),
    Set.mem_biUnion hs (facePoint_mem s h _)⟩

/-- The integral of a form of degree `q` over the simplex with vertex set `s` of a triangulation,
oriented by the increasing order of the vertices; zero unless `s` is such a simplex. -/
def facePeriod (T : TriangulationB P.M) {q : ℕ}
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (s : Finset (Fin T.numVertices)) : ℝ :=
  open Classical in
  if h : s ∈ T.faces ∧ s.card = q + 1 then
    ∫ x in Manifold.affineSimplex q, η (faceParametrisation T s h.1 h.2 x) fun i =>
      mfderivWithin 𝓘(ℝ, Fin q → ℝ) (𝓡∂ (n + 1)) (faceParametrisation T s h.1 h.2)
        (Manifold.affineSimplex q) x (Pi.single i (1 : ℝ))
  else 0

/-- The faces of a triangulation that do not lie in `∂₁M`. -/
def relativeFaces (P : PolarisedManifold n) (T : TriangulationB P.M) :
    Finset (Finset (Fin T.numVertices)) :=
  open Classical in (faces T).filter fun s => ¬ T.simplex s ⊆ P.incl '' P.aPart

/-- The transition matrices of the trivial local system of rank one. -/
def trivialSystem (N : ℕ) : Finset (Fin N) → Finset (Fin N) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => 1

/-- The positive number `t` is the **Reidemeister torsion** of `(M, ∂₁M)` in the bases `h p` of
`H^p(M, ∂₁M)`: for a triangulation of class `C¹` with `∂₁M` a union of simplices, it is the
torsion of the cochains vanishing on these simplices, in the cohomology bases given by the harmonic
cocycles cohomologous to the periods of closed forms of the classes `h p j`.

See more: cmr-perturbative-quantum-gauge p.38
See more: standard textbooks
Convention: the torsion up to sign, as a positive number, in the normalisation of `Gauge.IsReidemeisterTorsion.value`: it is multiplied by `det θ ^ ((-1) ^ (p + 1))` when the basis in degree `p` changes by `θ`, as the source's `T_M` for `k = 1`; on some `C¹` triangulation (Whitehead), as a relation. -/
def IsRelativeTorsion (P : PolarisedManifold n) {k : ℕ → ℕ}
    (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)) (t : ℝ) : Prop :=
  ∃ (T : TriangulationB P.M)
    (Z : ∀ p, Matrix (Face (relativeFaces P T) p × Fin 1) (Fin (k p)) ℝ),
    T.IsOfClass (𝓡∂ (n + 1)) 1 ∧
    (∀ x ∈ P.incl '' P.aPart, ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart) ∧
    (∀ p, (∀ m, coboundary (relativeFaces P T) (trivialSystem T.numVertices) m p * Z p = 0 ∧
        (coboundary (relativeFaces P T) (trivialSystem T.numVertices) p m)ᵀ * Z p = 0) ∧
      ∀ j, ∃ α : P.closedA p, P.classA p α = h p j ∧
        ∃ c, ∀ a, Z p a j = facePeriod T α.1.1 a.1.1 +
          (coboundary (relativeFaces P T) (trivialSystem T.numVertices) p (p - 1)).mulVec c a) ∧
    (∀ p, (Gauge.IsReidemeisterTorsion.laplacian (relativeFaces P T) (trivialSystem T.numVertices) p + Z p * (Z p)ᵀ).det ≠ 0 ∧
      ((Z p)ᵀ * Z p).det ≠ 0) ∧
    t = value (relativeFaces P T) (trivialSystem T.numVertices) Z

/-- The exponent of `2πħ`, for `e = (-1) ^ k / 4`, or of `-iħ`, for `e = -(-1) ^ k / 4`, in the
phase: `∑ (e + j (-1) ^ (j - 1) / 2) β j` over `j ≤ d`. -/
def phaseExponent (d : ℕ) (β : ℕ → ℕ) (e : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), (e + 1 / 2 * (j : ℂ) * (-1) ^ (j + 1)) * (β j : ℂ)

/-- The phase `ξ` of abelian BF theory in dimension `d`, with fields `A` in `Ω(M)[k]`, for Betti
numbers `β` of `(M, ∂₁M)`: the product of `(2πħ) ^ (∑ ((-1) ^ k / 4 + j (-1) ^ (j-1) / 2) β j)` and
`(e ^ (-πi/2) ħ) ^ (∑ (-(-1) ^ k / 4 + j (-1) ^ (j-1) / 2) β j)`.  It is written for `k = 0` and
`k = 1` and depends on the parity of `k` alone.

See more: cmr-perturbative-quantum-gauge p.38
Convention: principal powers, so `e ^ (-πi/2)` has argument `-π/2`; meant for positive `ħ`; the shift `k` is one where it is not written. -/
def phase (d : ℕ) (ħ : ℝ) (β : ℕ → ℕ) : (k : ℕ := 1) → ℂ
  | 0 => ((2 * Real.pi * ħ : ℝ) : ℂ) ^ phaseExponent d β (1 / 4) *
      (-Complex.I * ħ) ^ phaseExponent d β (-(1 / 4))
  | 1 => ((2 * Real.pi * ħ : ℝ) : ℂ) ^ phaseExponent d β (-(1 / 4)) *
      (-Complex.I * ħ) ^ phaseExponent d β (1 / 4)
  | k + 2 => phase d ħ β k

/-- A graded basis `e` of the residual fields is made of the bases `hA` and `hB` of the two kinds
of classes: in every degree its members are exactly theirs. -/
def IsMadeOf {k : ℕ → ℕ} (hA : ∀ p, Fin (k p) → P.cohomologyA p)
    (hB : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)) (e : GradedBasis (ResidualFields P)) :
    Prop :=
  ∀ (g : ℤ) (v : ResidualFields P g), v ∈ Set.range (e g) ↔
    (∃ p ≤ n + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields P g) = ⟨1 - p, residualA P p (hA p i)⟩) ∨
      ∃ p ≤ n + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields P g) =
        ⟨(n : ℤ) - 1 - (n + 1 - p : ℕ), residualB P (n + 1 - p) (hB p i)⟩

/-- The half-density `T` on the residual fields is `T_M = ξ τ(M, ∂₁M)`: it transforms as a
half-density, and in a basis made of bases `hA` of `H(M, ∂₁M)` and the bases of `H(M, ∂₂M)` dual to
them for the BV pairing its value is the phase times the torsion in the bases `hA`.  Exactly one `T`
satisfies this.

See more: cmr-perturbative-quantum-gauge p.38
Convention: the case `k = 1`, meant for positive `ħ`; the source's `T_M` is defined up to sign, here it is the one of the positive torsion; the torsion is that of Reidemeister, as in the source's formula: the analytic one differs by `2 ^ (χ(∂M) / 4)` and does not glue. -/
def IsTorsionHalfDensity (P : PolarisedManifold n) (ħ : ℝ)
    (T : GradedBasis (ResidualFields P) → ℂ) : Prop :=
  IsHalfDensity T ∧
  ∃ b, IsResidualPairing P b ∧
    ∃ (k : ℕ → ℕ) (hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p))
      (hB : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)) (e : GradedBasis (ResidualFields P))
      (t : ℝ),
      (∀ p ≤ n + 1, ∀ i j, b ((n : ℤ) - 1 - (n + 1 - p : ℕ)) (1 - p)
        (residualB P (n + 1 - p) (hB p i)) (residualA P p (hA p j)) = if i = j then 1 else 0) ∧
      IsMadeOf (fun p => hA p) hB e ∧ IsRelativeTorsion P hA t ∧ T e = phase (n + 1) ħ k * t

end BVBFV
