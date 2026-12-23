/-
The topological recursion on the curve of an A-polynomial.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve

/-!
# The topological recursion on a compact Riemann surface

A curve `Pol(m ^ d, ℓ) = 0` has a smooth model, a compact Riemann surface, on which `m ^ d` and `ℓ`
are meromorphic functions.  The functions `u = log m` and `v = log ℓ` make it a spectral curve.
They are many-valued, but `du`, `dv` and the differences of `v` at neighbouring points are not.  A
basis of cycles fixes the Bergman kernel, and the recursion of Eynard and Orantin gives the forms
`ω^h_n`.

## Main definitions

* `EynardOrantin.SpectralCurve x ℓ A B d`: the spectral curve of `u = (log x) / d` and `v = log ℓ`
  with the cycles `A`, `B`.  The number `d` is `2` where it is left out.
* `EynardOrantin.SpectralCurve.form`: its forms `ω^h_n`.
-/

noncomputable section

namespace EynardOrantin

open Filter TopologicalRecursion
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The integral of the one-form `η` from `w` to `z` along the segment in the chart at `a`. -/
def chartIntegral (η : X → ℂ) (a : X) (w z : ℂ) : ℂ :=
  (z - w) * ∫ t in (0 : ℝ)..1, chartCoeff η a (w + t * (z - w))

/-- The coefficient at `(w, z)` of the form `η` in two points, in the chart at `a`. -/
def chartCoeff₂ (η : X → X → ℂ) (a : X) (w z : ℂ) : ℂ :=
  chartCoeff (fun p => chartCoeff (η p) a z) a w

/-- A spectral curve `(X, u, v)` endowed with a symplectic basis of cycles `A`, `B`, which fixes its
Bergman kernel.  The compact connected Riemann surface `X` is the smooth model of a plane curve
`Pol(m ^ d, ℓ) = 0` with the functions `x = m ^ d` and `ℓ`, and `u = log m = (log x) / d`,
`v = log ℓ`: every meromorphic function on `X` is a rational function of `x` and `ℓ`
(`EynardOrantin.nonempty_spectralCurve_iff_rational`).

Convention: the spectral curve of p.8 with the cycles of p.20, for every plane curve `P(m ^ d, ℓ) = 0` but `ℓ = 0`, not only components of A-polynomials. `d = 2` is p.8, `d = 1` p.15; `m ^ d` is a function on `X`. At a ramification point `ℓ ≠ 0, ∞` and `dv ≠ 0`, see `v'` on p.21. In full: every plane curve is allowed, not only the components of A-polynomials of p.8: those of torus knots, p.13 of the second source, have a parameter. The A-spectral curves of p.15 are those with a marked point at which `m ^ 2 = ℓ ^ 2 = 1` and with a torsion symbol `{m, ℓ}`, see `ComplementaryLemmas.IsASpectralPoint`; the recursion of p.20 uses neither, and other curves have none. `d = 2` is the curve of p.8, `d = 1` that of p.15; `m ^ d` is a function on `X`, `m` need not be. `ℓ` has no zero or pole at a ramification point, where `v` has no value else. `dv` has no zero there: p.20 does not say so, but the values on p.21 have `v'` in the denominator. The simple zeros of p.15 are those of `du`, as on p.20.

The A-polynomial of a knot is even in `m`.  Its curve in the variables `m ^ 2` and `ℓ` has `d = 2`,
the one in the variables `m` and `ℓ`, with distinct points `(m, ℓ)` and `(-m, ℓ)`, has `d = 1`.

The ramification points, the zeros of `du`, are simple.  At such a point `v` is regular and `dv` is
not zero, and the local involution `conj`, of which only the germ there matters, exchanges the
points near it at which `u` agrees.  So `v` differs at conjugate points to first order, as the
recursion kernel needs.  Two structures with the same functions and cycles have the same forms in
the recursion, at points that are no ramification points and, for two points in genus zero,
different: `EynardOrantin.SpectralCurve.form_congr`.

See more: borot-eynard-all-order-asymptotics p.20
See more: borot-eynard-all-order-asymptotics p.8
See more: bem-torus-knots-mirror p.13 -/
structure SpectralCurve [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ}
    (x ℓ : X → ℂ) (A B : Fin g → ℝ → X) (d : ℕ := 2) where
  /-- The functions are meromorphic. -/
  meromorphic : ∀ p, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
    MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- They separate all but finitely many points. -/
  exists_finite_injOn : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun p => (x p, ℓ p)) sᶜ
  /-- They satisfy the equation of a plane curve.  Any two meromorphic functions on `X` do. -/
  exists_irreducible : ∃ P : MvPolynomial (Fin 2) ℂ, Irreducible P ∧
    ∀ p, AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
      AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
        MvPolynomial.eval ![x p, ℓ p] P = 0
  /-- `ℓ` is not the zero function, so that `v = log ℓ` has values. -/
  exists_regular : ∃ a, AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0
  /-- The cycles are a symplectic basis. -/
  isMarking : IsMarking A B
  /-- The Bergman kernel. -/
  bergman : X → X → ℂ
  /-- It is the one that is normalised on the `A` cycles. -/
  isNormalised : IsNormalised isMarking bergman
  /-- The ramification points. -/
  ramification : Finset X
  /-- They are the zeros of `du`. -/
  mem_ramification : ∀ a, a ∈ ramification ↔
    0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a)
  /-- The local involution at a ramification point, in the chart there. -/
  conj : X → ℂ → ℂ
  /-- The zeros of `du` are simple, and `conj` exchanges the points where `u` agrees. -/
  isDeckInvolution_conj : ∀ a ∈ ramification,
    IsDeckInvolution (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) (conj a)
  /-- At a ramification point `v` is regular. -/
  regular : ∀ a ∈ ramification,
    AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0
  /-- There `dℓ` is not zero, and so `dv = dℓ / ℓ` is not. -/
  deriv_ne_zero : ∀ a ∈ ramification,
    deriv (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ≠ 0

namespace SpectralCurve

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ}
  {A B : Fin g → ℝ → X} {d : ℕ}

/-- The differential of `u`. -/
def du (_ : SpectralCurve x ℓ A B d) (p : X) : ℂ :=
  dlog x p / d

/-- The differential of `v`. -/
def dv (_ : SpectralCurve x ℓ A B d) : X → ℂ :=
  dlog ℓ

variable (S : SpectralCurve x ℓ A B d)

/-- The recursion kernel `K(p₀, p)` at the point `p` with coordinate `z` in the chart at the
ramification point `a`: minus one half of the integral of the Bergman kernel from the conjugate
point of `p` to `p`, divided by `(v(p) - v(p̄)) du(p)`. -/
def kernel (a p₀ : X) (z : ℂ) : ℂ :=
  -(1 / 2) * chartIntegral (S.bergman p₀) a (S.conj a z) z /
    (chartIntegral S.dv a (S.conj a z) z * chartCoeff S.du a z)

/-- The forms `ω^h_n` of the topological recursion.  They start with `ω^0_1 = v du` and the Bergman
kernel `ω^0_2`.  For `2h - 2 + n > 0` the value of `ω^h_n` at `p₀, p₁, …` is the sum over the
ramification points `a` of the residues at `p = a` of the kernel `K(p₀, p)` times the sum of
`ω^(h-1)_(n+1)(p, p̄, p₁, …)` and of all products `ω^k(p, p_J) ω^(h-k)(p̄, p_K)`, where `J` and `K`
split the points `p₁, …` and no factor is `ω^0_1`.  The forms with `2h - 2 + n > 0` are symmetric
(`TopologicalRecursion.form_comp_perm`), and `ω^0_3(p₀, p₁, p₂)` is the sum of
`B(p₀, a) B(p₁, a) B(p₂, a) / (u''(a) v'(a))` over the ramification points `a`, in a coordinate with
`u'' = 2` the formula of the first source (`EynardOrantin.SpectralCurve.form_zero_three`).  A form
with `2h - 2 + n > 0` is meromorphic in each of its points while the others are no ramification
points, with poles at ramification points only and without residues
(`TopologicalRecursion.isMeromorphicForm_form`).

See more: borot-eynard-all-order-asymptotics p.21
See more: bem-torus-knots-mirror p.13
Convention: in `ω^0_1` the many-valued `v` has the principal value of `log ℓ`, another value adds a multiple of `2πi du` to `ω^0_1` and changes no other form; the case `n = 0`, which is no part of the recursion, has the value `0`; at a ramification point, a pole, the value has no meaning. -/
def form : (h n : ℕ) → (Fin n → X) → ℂ
  | _, 0, _ => 0
  | 0, 1, p => Complex.log (ℓ (p 0)) * S.du (p 0)
  | 0, 2, p => S.bergman (p 0) (p 1)
  | h, n + 1, p => ∑ a ∈ S.ramification, residue (fun z =>
      S.kernel a (p 0) z * deriv (S.conj a) z * chartCoeff₂ (fun q q' =>
        (if _h : h = 0 then 0 else
          form (h - 1) (n + 2) (Fin.cons q (Fin.cons q' (Fin.tail p)))) +
        ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
          if _h : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
            form k (J.card + 1) (Fin.cons q (J.subtuple (Fin.tail p))) *
              form (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple (Fin.tail p))))
        a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a)
termination_by h n _ => 2 * h + n
decreasing_by
  all_goals first
    | omega
    | (have := k.isLt; have := J.card_le_univ; simp only [Fintype.card_fin] at *; omega)
    | (have := k.isLt; have := J.card_le_univ; rw [Finset.card_compl]
       simp only [Fintype.card_fin] at *; omega)

end SpectralCurve

end EynardOrantin
