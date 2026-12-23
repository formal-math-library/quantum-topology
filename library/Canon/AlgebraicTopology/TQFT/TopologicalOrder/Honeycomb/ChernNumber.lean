import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Lp.lpSpace

open Complex

noncomputable section

/-- The correlation length `ξ = |Im q|⁻¹` of a dispersion `ε`, analytically continued to complex
momenta `q ∈ ℂᵈ`, for `q` the complex zero of `ε` closest to the real momenta (`|Im q|` the
Euclidean norm). For the two-valued `ε = ±√(ε²)` one passes `ε²`. A real zero (gapless) gives
`ξ = ∞`; a dispersion with no complex zero gives `ξ = 0`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §8, unnumbered, p. 28.
Catalogue: qt-def-coherence-correlation-length-of-a-gapped-spectrum. -/
def correlationLength {d : ℕ} (ε : (Fin d → ℂ) → ℂ) : ENNReal :=
  (⨅ (q : Fin d → ℂ) (_ : ε q = 0), ENNReal.ofReal √(∑ i, (q i).im ^ 2))⁻¹

namespace HoneycombLattice

/-- The Bloch matrix `iÃ(θ) = [[Δ(θ), i f(θ)], [-i f̄(θ), -Δ(θ)]]` of the honeycomb model with
couplings `J = (J_x, J_y, J_z)` and three-spin coupling `κ` induced by the magnetic field
(Eq. (48)), `f(θ) = 2 (J_x e^{iθ₁} + J_y e^{iθ₂} + J_z)`, `Δ = gapFunction κ`, in reduced
coordinates.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 26, prose.
Catalogue: qt-not-notation-b-for-phase-b-in-a-magnetic-field-of-chern-number. -/
def fieldBlochMatrix (J : Fin 3 → ℝ) (κ : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let f : ℂ := 2 * ((J 0 : ℂ) * exp (θ.1 * I) + (J 1 : ℂ) * exp (θ.2 * I) + (J 2 : ℂ))
  !![((gapFunction κ θ : ℝ) : ℂ), I * f; -I * (starRingEnd ℂ) f, -((gapFunction κ θ : ℝ) : ℂ)]

/-- The phase `Bν`: the parameters `(J, κ)` with `J` in the (closed) region `B` of the phase
diagram, `|J_α| ≤ |J_β| + |J_γ|` for all `α` (written `2|J_α| ≤ ∑ |J_β|`), the spectrum gapped
at every momentum (`det iÃ(θ) ≠ 0`), and spectral Chern number `ν` of `P̃ = (1 - sgn iÃ)/2`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 26, prose.
Catalogue: qt-not-notation-b-for-phase-b-in-a-magnetic-field-of-chern-number. -/
def gappedPhaseB (ν : ℤ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | (∀ α, 2 * |p.1 α| ≤ ∑ β, |p.1 β|) ∧ (∀ θ, (fieldBlochMatrix p.1 p.2 θ).det ≠ 0) ∧
    Matrix.spectralChernNumber
      (fun θ => (1 / 2 : ℂ) • (1 - cfc Real.sign (fieldBlochMatrix p.1 p.2 θ))) = ν}

end HoneycombLattice

namespace lp

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The projector `Π^S` onto the sites of `S` on `ℓ²(α, V)`: multiplication by the indicator of
`S` (the operator form of `Matrix.siteProjector`).
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (130), §C.3.3, p. 56.
Catalogue: qt-con-auxiliary-operators-for-the-integrality-of-the-chern-number. -/
def siteProjector (S : Set α) : lp (fun _ : α => V) 2 →L[ℂ] lp (fun _ : α => V) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨S.indicator (fun j => f j),
        (lp.memℓp f).mono' fun _ => norm_indicator_le_norm_self _ _⟩
      map_add' := fun f g => by
        ext i
        change S.indicator (fun j => (f + g) j) i =
          S.indicator (fun j => f j) i + S.indicator (fun j => g j) i
        by_cases hi : i ∈ S <;>
          simp only [AddSubgroup.coe_add, PreLp.add_apply, hi, not_false_eq_true,
            Set.indicator_of_mem, Set.indicator_of_notMem, add_zero]
      map_smul' := fun c f => by
        ext i
        change S.indicator (fun j => (c • f) j) i = c • S.indicator (fun j => f j) i
        by_cases hi : i ∈ S <;>
          simp only [lp.coeFn_smul, Pi.smul_apply, hi, not_false_eq_true, Set.indicator_of_mem,
            Set.indicator_of_notMem, smul_zero] }
    1 fun f => by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) fun i => norm_indicator_le_norm_self _ _

/-- The half-plane projectors of Eq. (128) on `ℓ²(ℤ², V)`: `Π^(x) = halfPlaneProjector 0` onto the
right half-plane `{x ≥ 0}` (quadrants 1 and 4), `Π^(y) = halfPlaneProjector 1` onto the upper
half-plane `{y ≥ 0}` (quadrants 1 and 2); the axes belong to the quadrants with `x ≥ 0`, `y ≥ 0`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (130), §C.3.3, p. 56.
Catalogue: qt-con-auxiliary-operators-for-the-integrality-of-the-chern-number. -/
def halfPlaneProjector (i : Fin 2) :
    lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2 :=
  siteProjector {p | 0 ≤ p i}

/-- The compressions `Q^(x) = P Π^(x) P` (`i = 0`) and `Q^(y) = P Π^(y) P` (`i = 1`) of the
half-plane projectors by an operator `P` (a quasidiagonal orthogonal projector in the source).
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (130), §C.3.3, p. 56.
Catalogue: qt-con-auxiliary-operators-for-the-integrality-of-the-chern-number. -/
def halfPlaneCompression (P : lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2)
    (i : Fin 2) : lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2 :=
  P * halfPlaneProjector i * P

/-- The flux-insertion operator `U^(x) = exp(2πi Q^(y))`, where `Q^(y)` is the half-plane
compression `halfPlaneCompression P 1` of `P`; the source describes its behaviour in the
direction `x` when `P` is a quasidiagonal orthogonal projector.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (130), §C.3.3, p. 56.
Catalogue: qt-con-auxiliary-operators-for-the-integrality-of-the-chern-number. -/
def chernFluxUnitaryX (P : lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2) :
    lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2 :=
  NormedSpace.exp ((2 * Real.pi * I) • halfPlaneCompression P 1)

/-- The flux-insertion operator `U^(y) = exp(-2πi Q^(x))`, where `Q^(x)` is the half-plane
compression `halfPlaneCompression P 0` of a quasidiagonal orthogonal projector `P`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (130), §C.3.3, p. 56.
Catalogue: qt-con-auxiliary-operators-for-the-integrality-of-the-chern-number. -/
def chernFluxUnitaryY (P : lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2) :
    lp (fun _ : Fin 2 → ℤ => V) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ => V) 2 :=
  NormedSpace.exp ((-(2 * Real.pi * I)) • halfPlaneCompression P 0)

end lp

namespace Kuperberg

variable {n : ℕ}

/-- The sign string `s` with the signs at the cyclically adjacent positions `j`, `j + 1` swapped
(for `j = n - 1` the swap across the cyclic boundary, positions `n - 1` and `0`).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §8.4, unnumbered, p. 32.
Catalogue: qt-con-holonomy-of-h-maps-around-the-cyclic-boundary. -/
def signSwap (s : Fin n → ℤˣ) (j : Fin n) : Fin n → ℤˣ := s ∘ Equiv.swap j (finRotate n j)

variable {B : (Fin n → ℤˣ) → Type*}

/-- One step of a path of `H`-maps: the `H`-map `B(s) → B(s')` across positions `j`, `j + 1` when
the two signs differ, and the identity when they agree (then `s' = s` and no `H` is attached).
`H` is the family of `H`-map bijections between basis-web sets `B(s)`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §8.4, unnumbered, p. 32.
Catalogue: qt-con-holonomy-of-h-maps-around-the-cyclic-boundary. -/
def hStep (H : ∀ s j, s j ≠ s (finRotate n j) → B s ≃ B (signSwap s j)) (s : Fin n → ℤˣ)
    (j : Fin n) : B s ≃ B (signSwap s j) :=
  if h : s j = s (finRotate n j) then
    Equiv.cast (congrArg B (funext fun i => by
      simp only [signSwap, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> simp only [h, finRotate_apply])).symm
  else H s j h

/-- The composite bijection `B(s) → B(s_k)` of the `H`-map steps at positions `j₁, …, j_k`
(applied in this order) carrying the sign string `s` to `s_k = l.foldl signSwap s`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §8.4, unnumbered, p. 32.
Catalogue: qt-con-holonomy-of-h-maps-around-the-cyclic-boundary. -/
def hMapPath (H : ∀ s j, s j ≠ s (finRotate n j) → B s ≃ B (signSwap s j)) :
    (l : List (Fin n)) → (s : Fin n → ℤˣ) → B s ≃ B (l.foldl signSwap s)
  | [], _ => Equiv.refl _
  | j :: l, s => (hStep H s j).trans (hMapPath H l (signSwap s j))

/-- The holonomy of `H`-maps around the cyclic boundary: the self-bijection of `B(s)` obtained by
carrying the sign at position `0` once around the boundary (steps `0, 1, …, n - 1`, the last one
across the cyclic boundary), when this returns the sign string to `s`. It need not be the identity.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §8.4, unnumbered, p. 32.
Catalogue: qt-con-holonomy-of-h-maps-around-the-cyclic-boundary. -/
def hMapHolonomy (H : ∀ s j, s j ≠ s (finRotate n j) → B s ≃ B (signSwap s j))
    (s : Fin n → ℤˣ) (h : (List.finRange n).foldl signSwap s = s) : Equiv.Perm (B s) :=
  (hMapPath H (List.finRange n) s).trans (Equiv.cast (congrArg B h))

end Kuperberg

end
