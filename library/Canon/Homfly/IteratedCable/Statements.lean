/-
The elliptic Hall deformation of the coloured HOMFLYPT invariants of iterated cables.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.Homfly.AlgebraicCable
import Canon.Homfly.IteratedCable
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The deformed invariants of iterated cables of the unknot

The field `R` is `ℚ(s, v)` and the field `L` is `ℚ(σ, σ̄, v)`, given as fields of fractions of
`ℚ[X₀, X₁]` and `ℚ[X₀, X₁, X₂]`.  Substituting `s` for both `σ` and `σ̄` takes `ℚ[X₀, X₁, X₂]`
to `ℚ[X₀, X₁]`.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra

/-- For every partition `μ` and every sequence `x₁, …, x_r` of primitive vectors `(m, n)` with
`m ≥ 1` the rational function `W_μ(σ, σ̄, v) = ε(G₁)`, where `G_(r+1) = s_μ` and
`G_j = ρ(G_(j+1)^(x_j)) 1`, has a value at `σ = σ̄ = s`, and `s^a v^b` times this value is the
HOMFLYPT invariant `⟨F₁⟩` of the iterated cable of the 0-framed unknot coloured by `Q_μ`, where
`F_(r+1) = Q_μ` and `F_j = F_(j+1)^(x_j) · ∅`; the integers `a`, `b` depend only on the vectors
and on `|μ|`.  The same `F₁` is the image of `Q_μ` under the maps which the inclusions of the
neighbourhoods of the successive cables induce: the curve of slope `(m, n)` glued to the boundary
is the algebraic cable `m L - n M`, for the meridian `M` of linking number `+1`.  Here `f^x`
substitutes `(σ^(-k) - σ^k) u_(k x)`, the lift of `Ψ(P_(k x))`, for `p_k`, and `ε` is Macdonald's
evaluation `p_k ↦ (1 - u^k) / (1 - t^k)` at `u = v²`, `t = σ̄⁻²`, its coarm and coleg lengths
counted from `0`.

Catalogue: qt-thm-w-elliptic-hall-deformation-of-coloured-homflypt-f
First proved or stated (we believe): Morton, Samuelson (2014), The HOMFLYPT skein algebra of the torus and the elliptic Hall algebra.
See more: morton-samuelson-homflypt-skein-algebra p.30
Convention: ρ has the printed formulas at q = σ⁻², t = σ̄⁻² (HallAlgebra σ² σ̄²), so σ = σ̄ = s is q = t = s⁻²; (0, 1) is the meridian for which gluing onto ∂V has those formulas, of linking number -1 with the core; existence of Q_μ and unique existence of ⟨·⟩, ρ and f^x are conjuncts. -/
theorem exists_deformation_eval_cable {R L : Type} [Field R] [Field L]
    [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
    [Algebra (MvPolynomial (Fin 3) ℚ) L] [IsFractionRing (MvPolynomial (Fin 3) ℚ) L]
    (s v : Rˣ) (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
    (σ σ' w : Lˣ) (hσ : (σ : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0))
    (hσ' : (σ' : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1))
    (hw : (w : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 2)) :
    let q : L := (σ : L) ^ 2
    let t : L := (σ' : L) ^ 2
    let c : ℕ → L := fun k => (σ : L)⁻¹ ^ k - (σ : L) ^ k
    let ε : MvPolynomial ℕ L →ₐ[L] L := principalSpecialization t⁻¹ ((w : L) ^ 2)
    let atS : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 0, X 1]
    (∃! ev, IsUnknotEvaluation v s ev) ∧
    (∀ μ : YoungDiagram, ∃ Q, IsIdempotentClosure v s μ Q) ∧
    (∀ x : {x : ℤ × ℤ // x ≠ 0}, 0 < (x : ℤ × ℤ).1 → Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1 →
      ∃! φ : MvPolynomial ℕ L →ₐ[L] nonnegative q t, IsRayMap c x φ) ∧
    (∃! ρ, IsMacdonaldRepresentation q t ρ) ∧
    ∀ ρ, IsMacdonaldRepresentation q t ρ → ∀ ev, IsUnknotEvaluation v s ev →
    ∀ xs : List {x : ℤ × ℤ // x ≠ 0},
      (∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1) →
      ∀ d : ℕ, ∃ a b : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
        ∀ φ : {x : ℤ × ℤ // x ≠ 0} → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
          (∀ x ∈ xs, IsRayMap c x (φ x)) →
          let G := xs.foldr (fun x G => ρ (φ x G) 1) (schur L μ)
          ∃ P D : MvPolynomial (Fin 3) ℚ, atS D ≠ 0 ∧
            ε G * algebraMap _ L D = algebraMap _ L P ∧
            ∀ Q, IsIdempotentClosure v s μ Q →
            ∀ γs δs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
              γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map Subtype.val →
              δs.map (fun δ => (δ 0 0, -δ 1 0)) = xs.map Subtype.val →
              let F := γs.foldr
                (fun γ F => boundaryAction v s (TorusAlgebra.decorate _ _ _ γ F) 1) Q
              F = δs.foldr (fun δ F => FurtherTheory.algebraicCableMap v s δ F) Q ∧
                ((s ^ a * v ^ b : Rˣ) : R) * (algebraMap _ R (atS P) / algebraMap _ R (atS D)) =
                  ev F := by
  sorry

end Homfly.FramedAnnulus
