import Canon.Algebra.Vertex.FreeBoson.HigherGenus
import Mathlib.Topology.Covering.Basic

/-!
# Double covers and Prym differentials

A twist structure on a closed surface with chosen homology cycles gives an unramified double cover.
The one-forms of the first kind on the cover that change their sign when the sheets are interchanged
are the Prym differentials, and their periods form a lattice whose quotient is the Prym variety.

The propagator, the solitons and the classical factor of a boson that changes its sign with the
sheet are written with these periods.
-/

open Complex Set Matrix TopologicalRecursion
open scoped Real ContDiff Manifold

noncomputable section

variable {n g : ℕ}

namespace FreeBoson

/-- A twist structure `[δ; ε]`, as `(2δ, 2ε) ∈ (ℤ/2)^g × (ℤ/2)^g`: branch cut along `2(δ·A + ε·B)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.17)-(7.18), p. 119.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
abbrev TwistStructure (g : ℕ) : Type := (Fin g → ZMod 2) × (Fin g → ZMod 2)

namespace TwistStructure
variable {H : Type*} [AddCommGroup H]

/-- The branch cycle `2(δ·A + ε·B) = Σ_i (2δ_i) A_i + (2ε_i) B_i` in the homology group `H`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.17)-(7.18), p. 119.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
def branchCycle (A B : Fin g → H) (s : TwistStructure g) : H :=
  ∑ i, (((s.1 i).val : ℤ) • A i + ((s.2 i).val : ℤ) • B i)

/-- The sign monodromy around `γ`: `γ · (branch cycle)` mod 2 (`1` means `φ ↦ -φ`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.17)-(7.18), p. 119.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
def monodromy (pairing : H →+ H →+ ℤ) (A B : Fin g → H) (s : TwistStructure g) (γ : H) : ZMod 2 :=
  (pairing γ (s.branchCycle A B) : ZMod 2)

/-- The monodromy around a symplectic basis: `2ε_i` around `A_i` (`inl i`), `2δ_i` around `B_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.17)-(7.18), p. 119.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
def cycleMonodromy (s : TwistStructure g) : Fin g ⊕ Fin g → ZMod 2 := Sum.elim s.2 s.1

/-- The canonical twist `[δ; ε] = [0, …, 0, ½; 0, …, 0]`: branch cut along `A_g` alone (the
source writes it `[0, …, 0; 0, …, 0, ½]`, in its `[ε; δ]` order, Eq. (7.27)-(7.28)).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.17)-(7.18), p. 119.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
def canonical (n : ℕ) : TwistStructure (n + 1) := (Pi.single (Fin.last n) 1, 0)

end TwistStructure
end FreeBoson

namespace RiemannSurface

/-- The unramified double cover `π : Σ̃ → Σ` of the twisted sector `s` (cycles `A_i, B_i`): a
holomorphic covering map onto `Σ` whose fibres are the orbits `{x, t x}` of a fixed-point-free
holomorphic involution `t` (so every point of `Σ` has exactly two preimages), a lift of `A_i`
(`B_i`) from `x` ending at `t^m x`, `m` the monodromy of `s`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.18), p. 119-120.
Catalogue: qt-con-unramified-double-cover-associated-to-a-twisted-sector. -/
structure TwistDoubleCover.{u} (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (A B : Fin g → ℝ → X) (s : FreeBoson.TwistStructure g) where
  /-- The total space `Σ̃`. -/ Cover : Type u
  /-- Its topology. -/ [topologicalSpace : TopologicalSpace Cover]
  /-- Its complex charts. -/ [chartedSpace : ChartedSpace ℂ Cover]
  /-- Its transitions are holomorphic. -/ [isManifold : IsManifold 𝓘(ℂ) ω Cover]
  /-- The projection `π`. -/ proj : Cover → X
  /-- `π` is a covering map. -/ isCoveringMap_proj : IsCoveringMap proj
  /-- `π` is onto `Σ`. -/ surjective_proj : Function.Surjective proj
  /-- `π` is holomorphic. -/ contMDiff_proj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω proj
  /-- The sheet interchange `t`. -/ involution : Cover → Cover
  /-- `t` is holomorphic. -/ contMDiff_involution : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω involution
  /-- `t ∘ t = id`. -/ involutive : Function.Involutive involution
  /-- `π ∘ t = π`. -/ proj_involution : ∀ x, proj (involution x) = proj x
  /-- `t` has no fixed point. -/ involution_ne : ∀ x, involution x ≠ x
  /-- Each fibre is `{x, t x}`. -/ eq_or_eq_involution :
    ∀ x y, proj y = proj x → y = x ∨ y = involution x
  /-- A lift of a basis cycle changes sheet by its monodromy. -/ lift_monodromy :
    ∀ (c : Fin g ⊕ Fin g) (γ : ℝ → Cover), ContinuousOn γ (Icc 0 1) →
      (∀ r ∈ Icc (0 : ℝ) 1, proj (γ r) = Sum.elim A B c r) →
      γ 1 = involution^[(s.cycleMonodromy c).val] (γ 0)

attribute [instance] TwistDoubleCover.topologicalSpace TwistDoubleCover.chartedSpace
  TwistDoubleCover.isManifold

/-- The family `Ã_1, B̃_1, …, Ã_{g-1}, B̃_{g-1}`, their `t`-images, and `Ã_g, 2B̃_g` in `H₁(Σ̃)`,
as one indexed family; in an adapted basis it is a `ℤ`-basis (the symplectic condition of
`IsAdaptedHomologyBasis` orders it as `A`-side `Ã_i, tÃ_i, Ã_g`, `B`-side `B̃_i, tB̃_i, 2B̃_g`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 120, prose and Fig. 13.
Catalogue: qt-con-homology-basis-on-the-double-cover-adapted-to-the-branch-cyc. -/
def adaptedFamily {H' : Type*} [AddCommGroup H'] (tStar : H' →+ H') (A' B' : Fin n → H')
    (Alast B2last : H') : ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ⊕ Fin 2 → H' :=
  Sum.elim (Sum.elim (Sum.elim A' B') (Sum.elim (tStar ∘ A') (tStar ∘ B'))) ![Alast, B2last]

/-- A canonical homology basis of `Σ̃` adapted to the canonical twist, for `π_*`, `t_*` and the
intersection form `ω'` of `Σ̃`: `Ã_1, …, Ã_{g-1}, tÃ_1, …, tÃ_{g-1}, Ã_g` and
`B̃_1, …, B̃_{g-1}, tB̃_1, …, tB̃_{g-1}, 2B̃_g` are a symplectic basis for `ω'` (Fig. 13), `π_*`
sends `Ã_i, B̃_i` to `A_i, B_i` (`i < g`), `Ã_g` to `A_g`, `2B̃_g` to `2 B_g`; `t_*` fixes `Ã_g` and
`2B̃_g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 120, prose and Fig. 13.
Catalogue: qt-con-homology-basis-on-the-double-cover-adapted-to-the-branch-cyc. -/
structure IsAdaptedHomologyBasis {H H' : Type*} [AddCommGroup H] [AddCommGroup H']
    (piStar : H' →+ H) (tStar : H' →+ H') (ω' : H' →+ H' →+ ℤ) (A B : Fin (n + 1) → H)
    (A' B' : Fin n → H') (Alast B2last : H') : Prop where
  /-- The family is a canonical (symplectic) basis of `H'` for `ω'`. -/ isSymplecticBasis :
    IsSymplecticBasis ω' (Fin.append (Fin.append A' (tStar ∘ A')) ![Alast])
      (Fin.append (Fin.append B' (tStar ∘ B')) ![B2last])
  /-- `π_* Ã_i = A_i`. -/ piStar_A : ∀ i, piStar (A' i) = A i.castSucc
  /-- `π_* B̃_i = B_i`. -/ piStar_B : ∀ i, piStar (B' i) = B i.castSucc
  /-- `π_* Ã_g = A_g`. -/ piStar_Alast : piStar Alast = A (Fin.last n)
  /-- `π_* (2B̃_g) = 2 B_g`. -/ piStar_B2last : piStar B2last = 2 • B (Fin.last n)
  /-- `t_* Ã_g = Ã_g`. -/ tStar_Alast : tStar Alast = Alast
  /-- `t_* (2B̃_g) = 2B̃_g`. -/ tStar_B2last : tStar B2last = B2last

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The pullback `f^*η` of a one-form, `(f^*η)(p) = η(f p) · (ζ_{f p} ∘ f ∘ ζ_p⁻¹)'(ζ_p p)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.19a)-(7.19b), p. 120.
Catalogue: qt-def-prym-differentials. -/
def pullbackForm (f : Y → Y) (η : Y → ℂ) (p : Y) : ℂ :=
  η (f p) * deriv (extChartAt 𝓘(ℂ) (f p) ∘ f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)

/-- A Prym differential for `t`: a holomorphic one-form odd under `t`, `t^*v = -v`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.19a)-(7.19b), p. 120.
Catalogue: qt-def-prym-differentials. -/
def IsPrymDifferential (t : Y → Y) (v : Y → ℂ) : Prop :=
  IsFirstKind v ∧ ∀ p, pullbackForm t v p = -v p

/-- The Prym period `∮_γ v - ∮_{t γ} v`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.19a)-(7.19b), p. 120.
Catalogue: qt-def-prym-differentials. -/
def prymPeriod (t : Y → Y) (v : Y → ℂ) (γ : ℝ → Y) : ℂ :=
  integralAlong v γ - integralAlong v (t ∘ γ)

/-- The normalized Prym differentials `v_1, …, v_{g-1}`: Prym differentials spanning all of them
(off a discrete set) with `∮_{Ã_i} v_j - ∮_{tÃ_i} v_j = δ_ij`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.19a)-(7.19b), p. 120.
Catalogue: qt-def-prym-differentials. -/
structure IsPrymBasis (t : Y → Y) (A' : Fin n → ℝ → Y) (v : Fin n → Y → ℂ) : Prop where
  /-- Each `v_i` is a Prym differential. -/ isPrymDifferential : ∀ i, IsPrymDifferential t (v i)
  /-- The `v_i` span the Prym differentials. -/ exists_eventuallyEq_sum : ∀ η,
    IsPrymDifferential t η → ∃ c : Fin n → ℂ, ∀ᶠ p in Filter.codiscrete Y, η p = ∑ i, c i * v i p
  /-- `A`-normalized. -/ prymPeriod_A : ∀ i j, prymPeriod t (v j) (A' i) = if i = j then 1 else 0

/-- The Prym period matrix `Π = P_B P_A⁻¹`, `(P_C)_ij = ∮_{C_i} v_j - ∮_{tC_i} v_j`; for the
normalized basis (`P_A = 1`) this is `Π_ij = ∮_{B̃_i} v_j - ∮_{tB̃_i} v_j`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.19a)-(7.19b), p. 120.
Catalogue: qt-def-prym-differentials. -/
def prymPeriodMatrix (t : Y → Y) (A' B' : Fin n → ℝ → Y) (v : Fin n → Y → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  of (fun i j => prymPeriod t (v j) (B' i)) * (of fun i j => prymPeriod t (v j) (A' i))⁻¹

/-- The period lattice `ℤ^{g-1} + Π ℤ^{g-1} ⊆ ℂ^{g-1}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 121, unnumbered prose.
Catalogue: qt-def-prym-variety. -/
def prymLattice (P : Matrix (Fin n) (Fin n) ℂ) : AddSubgroup (Fin n → ℂ) :=
  (AddMonoidHom.mk' (fun mk : (Fin n → ℤ) × (Fin n → ℤ) => fun i => (mk.1 i : ℂ) +
    ∑ j, P i j * mk.2 j) fun a b => by
      ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add,
        Finset.sum_add_distrib]; ring).range

/-- The Prym variety `ℂ^{g-1} / (ℤ^{g-1} + Π ℤ^{g-1})`, with the quotient topology.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 121, unnumbered prose.
Catalogue: qt-def-prym-variety. -/
abbrev PrymVariety (P : Matrix (Fin n) (Fin n) ℂ) : Type := (Fin n → ℂ) ⧸ prymLattice P

end RiemannSurface

namespace FreeBoson

/-- The twisted prime form
`E_t(z, w) = E(z, w) / E(z, t w) · exp[iπ ∫_w^z ω_g - ½ iπ τ_gg]` of an unramified double cover `Σ̃`
of a surface `Σ`: `E` is the prime form of `Σ̃` and `t` interchanges the sheets. They change along
the `B`-cycle of one handle `g` of `Σ`. The form `ω_g` is the normalized differential of this
handle, pulled back to `Σ̃` and given by an Abelian integral `a`, so that `∫_w^z ω_g = a z - a w`;
`τ_gg` is its `B`-period on `Σ`, the `(g, g)` entry of the period matrix.
The source, Eq. (7.48), prints this formula without the integral `iπ ∫_w^z ω_g`, that is for
`a = 0`. This is a departure: without the integral, one turn around the closed lift of twice the
`B`-cycle multiplies the quotient by `exp(-2πi τ_gg)`, which is no phase, so that neither the
quotient nor the propagator built from it belongs to the surface `Σ̃`. With it the turn changes
nothing, and `E_t(t z, w) = -1 / E_t(z, w)` on a torus, with the printed constant.
The declaration is wider than the page: it takes any functions `E`, `t`, `a` and any number `τgg`.
At `z = t w`, where `E_t` has a pole, the value here is `0` by the convention `x / 0 = 0`; at
`z = w` the numerator is `0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.46)-(7.48), p. 129.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
def twistedPrimeForm {Y : Type*} (E : Y → Y → ℂ) (t : Y → Y) (τgg : ℂ) (a : Y → ℂ) (z w : Y) : ℂ :=
  E z w / E z (t w) * cexp (I * π * (a z - a w) - (1 / 2) * I * π * τgg)

end FreeBoson

namespace ComplementaryLemmas

/-- The propagator of the boson on a closed surface,
`F(z, w) = |E(z, w)|² exp[-2π Im(∫_w^z ω)·(Im τ)⁻¹·Im(∫_w^z ω)]`, with `⟨φ(z) φ(w)⟩ = -log F(z, w)`:
`τ` is the period matrix, `E` the prime form, and `∫_w^z ω = u(z) - u(w)` for an Abel map `u`. -/
def bosonPropagator {Y J : Type*} [Fintype J] [DecidableEq J] (τ : Matrix J J ℂ) (u : Y → J → ℂ)
    (E : Y → Y → ℂ) (z w : Y) : ℝ :=
  ‖E z w‖ ^ 2 * Real.exp (-2 * π * ((fun j => (u z j - u w j).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ
    fun j => (u z j - u w j).im))

end ComplementaryLemmas

namespace FreeBoson

/-- The twisted propagator `F_t(z, w) = F(z, w) / F(z, t w)` of the boson that changes its sign with
the sheet of a double cover: `F` is the propagator of the cover, with period matrix `τ`, Abel map
`u` and prime form `E`, and `t` interchanges the sheets. When `z` or `w` moves to the other sheet
`F_t` turns into `1 / F_t`.
With the Prym period matrix `Π` and the integrals `U(z) = ∫_{t z}^z v` of the normalized Prym
differentials this is `|E_t(z, w)|² exp[4π Im U(z)·(Im Π)⁻¹·Im U(w)]`, with `E_t` as in
`twistedPrimeForm`. The source prints this formula with `E_t` without the integral over the handle
that `t` fixes, with the number `2π`, and with both integrals up to `z`; read literally, that formula does not turn into its inverse. At `z = t w`, where `F_t` has a pole, the value here is `0` by the convention
`x / 0 = 0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.46)-(7.48), p. 129.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
def twistedPropagator {Y J : Type*} [Fintype J] [DecidableEq J] (τ : Matrix J J ℂ)
    (u : Y → J → ℂ) (E : Y → Y → ℂ) (t : Y → Y) (z w : Y) : ℝ :=
  ComplementaryLemmas.bosonPropagator τ u E z w / ComplementaryLemmas.bosonPropagator τ u E z (t w)

/-- The classical soliton `φ_cl = -½ iπR (m - Π̄ n)·(Im Π)⁻¹·u + c.c.` of winding
`(m, n) ∈ ℤ^{g-1} × ℤ^{g-1}` (the input `k` is the page's `n`), `Π̄` the entrywise complex
conjugate of `Π`. This is the formula of Eq. (7.21). The page's integral is the input `u`: the body
is the printed formula for `u ẑ = ∫_{ι(ẑ)}^{ẑ} ν`, the vector of the integrals of the normalized
Prym differentials from `ι(ẑ)` to `ẑ` (twice the image of `ẑ - ι(ẑ)` under the Abel map of Eq.
(7.20)), `ẑ` a point of the double cover and `ι` its sheet interchange. The declaration is wider
than the page: it takes any map `u`, any real `R` and any square complex matrix `Π`, where the page
has the Prym period matrix; where `Im Π` is not invertible its inverse is `0` here and the value `0`
carries no meaning. `Π̄ n` is read as the matrix `Π̄` applied to the column `n`, and `+ c.c.` as
twice the real part. The input `m` is rational, so that the half-integer windings of the branched
cover (p. 134) can be given; `k` is integral, as the page's `n` is in every printed clause. The
declaration is the printed formula at every rational `m`, wider than the labels: which `m` are
labels is said by `classicalLabels` (module `TwistCorrelator`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.21), p. 121.
Catalogue: qt-con-classical-soliton-part-of-the-twisted-field-phi-cl. -/
def classicalSoliton {Y : Type*} (R : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (u : Y → Fin n → ℂ)
    (m : Fin n → ℚ) (k : Fin n → ℤ) (z : Y) : ℝ :=
  2 * (-(1 / 2) * I * π * R * ((((fun i => (m i : ℂ)) - P.map (starRingEnd ℂ) *ᵥ
    fun i => (k i : ℂ)) ᵥ* ((P.map im)⁻¹.map ofReal)) ⬝ᵥ u z)).re

/-- The classical factor of the canonical twist at the characteristic `γ`,
`c = ϑ[γ; 0](0 | 2Π) / ϑ[γ 0; 0 ⋯ 0 ½](0 | 2τ)`. This is the quotient of Eqs. (7.27)-(7.28). The
input `γ : Fin n → ℤ` stands for the printed half-characteristic, `γ_i = γ i / 2`, in the convention
of `riemannThetaChar` (upper row `α = b/2`, lower row `β = a/2`, Eq. (7.8)): the `Π`-theta has
`b = γ`, `a = 0`; the `τ`-theta has `b = (γ, 0)` and `a = e_g`, so `β = ½` only on the twisted
handle `g`. The page adds that the value does not depend on `γ`: that independence is not a clause
of this declaration and is not asserted here; it is a statement about period matrices. The declaration is wider than the page: it takes any two square
complex matrices, where the page has the period matrix `τ` of `Σ` and the Prym period matrix `Π`,
and any integer vector `γ`; where the denominator is `0` the value is `0` by the convention
`x / 0 = 0` and carries no meaning.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.27)-(7.28), p. 123.
Catalogue: qt-def-classical-factor-c-epsilon-delta. -/
def classicalFactor (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (γ : Fin n → ℤ) : ℂ :=
  riemannThetaChar (2 • P) 0 γ 0 /
    riemannThetaChar (2 • τ) (Pi.single (Fin.last n) 1) (Fin.snoc (α := fun _ => ℤ) γ 0) 0

end FreeBoson
