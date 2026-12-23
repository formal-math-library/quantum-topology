/-
The formula of Morton and Manchón for the satellites of torus knots.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Homfly.IdempotentClosure
import Canon.Homfly.FramedPolynomial
import Canon.Homfly.TorusKnotTube
import Canon.RootSystem.AdamsOperation
import Canon.RootSystem.SlPartition
import Canon.ColoredJones.RossoJones
import Canon.Combinatorics.Young.ContentSum
import Canon.SymmetricFunction.PowerSum
import Mathlib.RingTheory.Localization.Basic

/-!
# Satellites of torus knots in the skein of the annulus: the statement

The skein has the parameter `x = 1`.  The coefficients are `ℤ[v^±1, w^±1]` with every
`w ^ (2 m r) - 1`, `r ≥ 1`, made invertible: for `s = w ^ m` this is the ring
`Λ = ℤ[v^±1, s^±1]`, localised at the `s^r - s^(-r)`, with `s^(1/m)` adjoined, and `Λ` itself
for `m = 1`.

* `Homfly.Annulus.pushMap_idempotentClosure_torusKnot`: the satellite of the torus knot with the
  pattern `Q_λ`, its invariant and its values at `v = s ^ (-N)`.
-/

noncomputable section

namespace Homfly.Annulus

open MvPolynomial

/-- **Morton–Manchón formula.**  Let `C` be the framed Homfly skein of the annulus over
`Λ[s^(1/m)]`, `m ≥ 1` and `n` coprime.  Stacking makes `C` a commutative algebra.  The closed idempotents `Q_μ` exist, they form a basis of
the span `C⁺` of the closed braids, and `Q_μ ↦ s_μ` is an isomorphism of algebras of `C⁺` with
the symmetric functions.  A positive full twist of the framing multiplies `Q_μ` by
`f_μ = v^(-|μ|) s^(κ_μ)`.  If `ψ_m s_λ = ∑ c_μ s_μ` for the endomorphism `ψ_m : p_k ↦ p_(mk)`,
then `T(m, n) * Q_λ = ∑ c_μ v^(-n |λ|) s^(n κ_μ / m) Q_μ`, and the value `⟨·⟩` in the skein of
three-space carries this identity to the coloured invariants.  At `v = s^(-N)`, `⟨Q_μ⟩` is
`dim_q V_μ` of `sl_N` or, if `μ` has more than `N` rows, `0`, `f_μ = θ_μ s^(|μ|²/N)`, the `c_μ`
expand `ψ_m V_λ`, with `V_λ = 0` if `λ` has more than `N` rows, and the invariant of the knot is
`s^(n m |λ|²/N) ∑ c_μ θ_μ^(n/m) dim_q V_μ` for every `λ`.

Catalogue: qt-thm-w-mortonmanchon-plethysm-formula-for-torus-knot-sa
Convention: w is s^(1/m); at the specialisation w = u^N and v = u^(-m N²), so q^(1/2) = s = u^(m N); dim_q and θ are read at the parameter s, θ^(1/m) is the twist scalar of u; the sl_N invariant meant is the specialised Homfly invariant at x = 1; for N = 1 every module V_μ is trivial.
First proved or stated (we believe): Morton, Manchón (2008), Geometrical relations and plethysms in the Homfly skein of the annulus; Lin, Zheng (2006), On the Hecke algebras and the colored HOMFLY polynomial [preprint, plane value with plethysm coefficients]; Rosso, Jones (1993), On the invariants of torus knots derived from quantum groups [sl_N case]. -/
theorem pushMap_idempotentClosure_torusKnot (m : ℕ) (hm : 0 < m) (n : ℤ)
    (hmn : Int.gcd m n = 1) (R : Type*) [CommRing R] [Algebra (MvPolynomial (Fin 2) ℤ) R]
    [IsLocalization (Submonoid.closure
      (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℤ) ∪
        Set.range fun r : ℕ => (X 1 : MvPolynomial (Fin 2) ℤ) ^ (2 * m * (r + 1)) - 1)) R]
    (v w : Rˣ) (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (X 0))
    (hw : (w : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (X 1)) :
    let x : Rˣ := 1
    let s : Rˣ := w ^ m
    let z : R := (s : R) - ↑s⁻¹
    let κ : YoungDiagram → ℤ := fun μ => 2 * μ.contentSum
    let twist : YoungDiagram → Rˣ := fun μ => v ^ (-(μ.cells.card : ℤ)) * s ^ κ μ
    let e : ClosedSkein region x v z := ClosedSkein.mk x v z (ClosedLink.empty region)
    let M := mul x v z
    let Map := EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
    let reg : Fin 1 → Set ℂ := fun _ => region
    (∀ a b c, M a b = M b a ∧ M (M a b) c = M a (M b c) ∧ M e a = a) ∧
    (∃ Q : YoungDiagram → ClosedSkein region x v z,
      ∀ μ, IsIdempotentClosure x v s μ (Q μ)) ∧
    (∃ E : Map, IsTorusKnotTube m n E) ∧
    (∃ E : Map, IsTorusKnotTube 1 1 E) ∧
    (∃! X₀ : ClosedSkein Set.univ x v z →ₗ[R] R, IsFramedHomflyPolynomial x v z X₀) ∧
    (∃! ψ, SymmetricFunction.IsPowerSumPlethysm m ψ) ∧
    ∀ Q : YoungDiagram → ClosedSkein region x v z,
      (∀ μ, IsIdempotentClosure x v s μ (Q μ)) →
    (LinearIndependent R Q ∧
      Submodule.span R (Set.range Q) = ⨆ k : ℕ, closureSpan x v z k ∧
      ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z,
        f 1 = e ∧ (∀ p q, f (p * q) = M (f p) (f q)) ∧
        Function.Injective f ∧ LinearMap.range f = ⨆ k : ℕ, closureSpan x v z k ∧
        ∀ μ, f (SymmetricFunction.schur R μ) = Q μ) ∧
    (∀ (E : Map)
      (hE : IsEmbeddingFamily reg region (fun _ : Fin 1 => E)), IsTorusKnotTube 1 1 E →
      ∀ μ, ClosedSkein.pushMap hE x v z (fun _ => Q μ) =
        (twist μ : R) • Q μ) ∧
    ∀ X₀ : ClosedSkein Set.univ x v z →ₗ[R] R, IsFramedHomflyPolynomial x v z X₀ →
    ∃ hI : IsEmbeddingFamily reg Set.univ
        (fun _ : Fin 1 => (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))),
    let ev : YoungDiagram → R := fun μ => X₀ (ClosedSkein.pushMap hI x v z (fun _ => Q μ))
    let u : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let dimq : ℕ → YoungDiagram → RatFunc ℚ := fun N μ =>
      RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ (m * N))
        (QuantumGroup.slQuantumDimension N μ)
    let IsSpec : ℕ → (R →+* RatFunc ℚ) → Prop := fun N φ =>
      φ w = ((u ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∧
      φ v = ((u ^ (-((m : ℤ) * N ^ 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
    (∀ N : ℕ, 0 < N → ∃ φ, IsSpec N φ ∧ ∀ μ, φ (ev μ) = dimq N μ ∧
      (μ.colLen 0 ≤ N → φ (twist μ : R) =
        (((QuantumGroup.slDatum N).twistScalar (u ^ m) (μ.slWeight N) *
          u ^ ((m : ℤ) * μ.cells.card ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) ∧
    ∀ lam, ∃ c : YoungDiagram →₀ ℤ,
      (∀ μ ∈ c.support, μ.cells.card = m * lam.cells.card) ∧
      (∀ ψ, SymmetricFunction.IsPowerSumPlethysm m ψ →
        ψ (SymmetricFunction.schur ℤ lam) =
          c.sum (fun μ a => a • SymmetricFunction.schur ℤ μ)) ∧
      (∀ N : ℕ, 0 < N →
        let cN := (c.filter (·.colLen 0 ≤ N)).mapDomain (·.slWeight N)
        if lam.colLen 0 ≤ N then
          (QuantumGroup.slDatum N).IsAdamsExpansion m (lam.slWeight N) cN else cN = 0) ∧
      let T : YoungDiagram → R := fun μ =>
        ((v ^ (-(n * lam.cells.card)) * w ^ (n * κ μ) : Rˣ) : R)
      ∀ (E : Map)
        (hE : IsEmbeddingFamily reg region (fun _ : Fin 1 => E)), IsTorusKnotTube m n E →
      ClosedSkein.pushMap hE x v z (fun _ => Q lam) =
        c.sum (fun μ a => ((a : R) * T μ) • Q μ) ∧
      ∃ hE' : IsEmbeddingFamily reg Set.univ (fun _ : Fin 1 => E),
      let P : R := X₀ (ClosedSkein.pushMap hE' x v z (fun _ => Q lam))
      P = c.sum (fun μ a => (a : R) * T μ * ev μ) ∧
      ∀ (N : ℕ) (φ : R →+* RatFunc ℚ), 0 < N → IsSpec N φ →
        φ P = ((u ^ (n * (m : ℤ) ^ 2 * lam.cells.card ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          c.sum fun μ a => (a : RatFunc ℚ) *
            (((QuantumGroup.slDatum N).twistScalar u (μ.slWeight N) ^ n : (RatFunc ℚ)ˣ) :
              RatFunc ℚ) * dimq N μ := sorry

end Homfly.Annulus
