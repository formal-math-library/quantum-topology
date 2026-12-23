import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.ChernSimons.Volume
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Chern–Simons theory with a complex gauge group

The Chern–Simons action of a connection with complex gauge group on an oriented three-manifold,
Wilson loops and links, and the integrals of the Wilson loops against a supplied measure on the
space of connections.

* `ChernSimons.GaugeTrace`: the trace on a real form, with orthonormal generators.
* `ChernSimons.GaugeField`: a one-form with values in the complexified Lie algebra.
* `ChernSimons.chernSimonsAction`: the action at couplings `t = k + i s`, `t̄ = k - i s`.
* `ChernSimons.wilsonLine`: the trace of the path-ordered exponential around a loop.
-/

open MeasureTheory Set Complex
open scoped Manifold ContDiff Real

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ChernSimons

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}

/-- The basis `T_a` is orthonormal up to sign for the bilinear form `B`: each `B(T_a, T_a)` is `1`
or `-1`, and `B(T_a, T_b) = 0` for `a ≠ b`. For the trace on a compact real form, as `su(2)`,
every sign is `-1`.
See more: gukov-a-polynomial p.2
See more: gukov-a-polynomial, §1.1, with the signs that the matrix trace of a real form needs. -/
def GaugeTrace.IsOrthonormal {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (T : Module.Basis κ ℝ V) : Prop :=
  (∀ a, B (T a) (T a) = 1 ∨ B (T a) (T a) = -1) ∧ Pairwise fun a b ↦ B (T a) (T b) = 0

variable (𝔤 ι) in
/-- The trace on a real form: a realisation of the real Lie algebra `𝔤` in `gl(n, ℂ)` as a real
form of the complex span of its image, the restriction `(X, Y) ↦ Tr(X Y)` of the matrix trace,
which is real on `𝔤`, and generators `T_a`, a real basis of `𝔤` orthonormal up to sign for it. In
particular the trace is non-degenerate (`GaugeTrace.nondegenerate`). The realisation itself is
not part of the data, only that one exists: the action depends only on the form and the bracket.
The group is not carried, so the image is not asked to be the Lie algebra of a closed subgroup.
See more: gukov-a-polynomial p.2
See more: gukov-a-polynomial, Eq. (1.1).
Catalogue: qt-def-chern-simons-action-complex-gauge-group. -/
structure GaugeTrace where
  /-- The trace form `(X, Y) ↦ Tr(X Y)`. -/
  form : LinearMap.BilinForm ℝ 𝔤
  /-- The generators `T_a`. -/
  basis : Module.Basis ι ℝ 𝔤
  /-- The form is the matrix trace in a realisation of `𝔤` as a real form in `gl(n, ℂ)`: the
  images of the generators are linearly independent over `ℂ`. -/
  exists_realisation : ∃ (n : ℕ) (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ),
    LinearIndependent ℂ (fun a ↦ ρ (basis a)) ∧
      ∀ X Y, (form X Y : ℂ) = Matrix.trace (ρ X * ρ Y)
  /-- The generators are orthonormal up to sign: `Tr(T_a T_b) = ε_a δ_ab`, `ε_a = ±1`. -/
  isOrthonormal : GaugeTrace.IsOrthonormal form basis

omit [Fintype ι] in
/-- The trace form is symmetric. -/
theorem GaugeTrace.isSymm (tr : GaugeTrace 𝔤 ι) : tr.form.IsSymm := by
  obtain ⟨n, ρ, -, h⟩ := tr.exists_realisation
  refine ⟨fun X Y ↦ Complex.ofReal_injective ?_⟩
  simp only [h]
  exact Matrix.trace_mul_comm _ _

omit [Fintype ι] in
/-- The trace form is invariant. -/
theorem GaugeTrace.lieInvariant (tr : GaugeTrace 𝔤 ι) : tr.form.lieInvariant 𝔤 := by
  obtain ⟨n, ρ, -, h⟩ := tr.exists_realisation
  intro X Y Z
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_neg, h, h, LieHom.map_lie, LieHom.map_lie,
    LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, neg_sub]
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle (ρ Y) (ρ Z) (ρ X),
    Matrix.trace_mul_cycle (ρ Y) (ρ X) (ρ Z)]

omit [Fintype ι] in
/-- The trace form is non-degenerate. -/
theorem GaugeTrace.nondegenerate (tr : GaugeTrace 𝔤 ι) : tr.form.Nondegenerate :=
  LinearMap.IsOrthoᵢ.nondegenerate_of_not_isOrtho_basis_self tr.basis tr.isOrthonormal.2
    fun a h ↦ by rcases tr.isOrthonormal.1 a with h' | h' <;> simp [h] at h'

variable (M o) in
/-- An oriented volume on the oriented three-manifold `(M, o)`: a continuous volume form
positive for `o` with the measure of its density (`OrientedVolumeN` in dimension three). It is the
means by which three-forms are integrated over `M`.
See more: gukov-a-polynomial p.2
Convention: any such volume serves, the integral of a three-form not depending on it. -/
abbrev OrientedVolume : Type _ := OrientedVolumeN 3 (𝓡 3) M o

/-- The integral `∫_M f` over the oriented manifold `(M, o)` of a complex three-form `f`
given as a function of three tangent vectors, computed with an oriented volume (`OrientedVolumeN.integral`).
See more: gukov-a-polynomial p.2
Convention: `f` is read on the standard frame, which is harmless for alternating forms; the value is `0` off integrable forms; on a Lindelöf `M` with its Borel sets it is the same for every oriented volume `V`. -/
def OrientedVolume.integral (V : OrientedVolume M o)
    (f : ∀ x : M, TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → ℂ) : ℂ :=
  OrientedVolumeN.integral V fun x v ↦ f x (v 0) (v 1) (v 2)

variable (ι M) in
/-- A gauge connection on the smooth three-manifold `M`: a one-form `A = Σ_a A^a T_a` with values in
the complexified Lie algebra, given by the real and imaginary parts `w^a`, `e^a` of its coefficient
forms `A^a = w^a + i e^a` relative to generators `T_a` indexed by `ι`; `Ā` is `⟨w, -e⟩`. It is a
connection in a trivialisation of the bundle.
See more: gukov-a-polynomial p.2
Convention: `ι` indexes the generators of a `GaugeTrace`, a real basis of the real form and so a complex basis of `g_ℂ`; smoothness is `GaugeField.IsSmooth`, and off it the values built on a connection are defaults. -/
structure GaugeField [IsManifold (𝓡 3) ∞ M] where
  /-- `w = Re A`, the real parts of the coefficient forms. -/
  re : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)
  /-- `e = Im A`, the imaginary parts of the coefficient forms. -/
  im : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)

/-- The coefficients `A^a(u) = w^a(u) + i e^a(u)` of `A = w + i e` on a tangent vector `u`. Only this
decomposition is defined here, not the action rewritten in `(w, e)`.
See more: gukov-a-polynomial, Eq. (1.5). -/
def GaugeField.coeff (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) : ℂ :=
  A.re x u a + I * A.im x u a

/-- The connection `A` is smooth: its coefficient forms `Re A` and `Im A` are smooth as maps
`TM → ℝ^ι`, as a one-form on a smooth manifold is.
See more: gukov-a-polynomial p.2 -/
structure GaugeField.IsSmooth (A : GaugeField ι M) : Prop where
  contMDiff_re :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ι → ℝ) ∞ fun v : TangentBundle (𝓡 3) M ↦ A.re v.1 v.2
  contMDiff_im :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ι → ℝ) ∞ fun v : TangentBundle (𝓡 3) M ↦ A.im v.1 v.2

variable (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

/-- The exterior derivative `dβ_x(v, z)` of a vector-valued one-form `β`, computed in the chart at
`x`: `dβ_x(v, z) = D_vβ(z) - D_zβ(v)`, so that `(dx ∧ dy)(∂_x, ∂_y) = 1`.
See more: gukov-a-polynomial p.2
Convention: the value is `0` where the form is not differentiable in the chart at `x`, which does not happen for smooth forms. -/
def dForm (β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M)
    (v z : TangentSpace (𝓡 3) x) : ι → ℝ :=
  extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
    (0 : Fin 1) (β ((extChartAt (𝓡 3) x).symm y) ∘L
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) (extChartAt (𝓡 3) x x) ![v, z]

/-- The Chern–Simons three-form `Tr(A ∧ dA + ⅔ A ∧ A ∧ A)` of `A = Σ A^a T_a`, with the trace
extended complex-bilinearly: `Σ_{a,b} Tr(T_a T_b) (A^a ∧ dA^b) + 2 Σ_{a,b,c} Tr([T_a, T_b] T_c)
A^a(u) A^b(v) A^c(z)`, by `Tr(A ∧ A ∧ A)(u, v, z) = 3 Tr([A u, A v] A z)`.
See more: gukov-a-polynomial p.2 -/
def csForm (A : GaugeField ι M) (x : M) (u v z : TangentSpace (𝓡 3) x) : ℂ :=
  let d : TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → ι → ℂ :=
    fun v z b ↦ dForm A.re x v z b + I * dForm A.im x v z b
  (∑ a, ∑ b, (tr.form (tr.basis a) (tr.basis b) : ℂ) * (A.coeff x u a * d v z b -
    A.coeff x v a * d u z b + A.coeff x z a * d u v b)) + 2 * ∑ a, ∑ b, ∑ c,
    (tr.form ⁅tr.basis a, tr.basis b⁆ (tr.basis c) : ℂ) * A.coeff x u a * A.coeff x v b *
      A.coeff x z c

/-- The Chern–Simons action of the connection `A` at complex `k`, `s`, with `t = k + i s` and
`t̄ = k - i s`: `I = (t/8π) ∫_M Tr(A∧dA + ⅔A∧A∧A) + (t̄/8π) ∫_M Tr(Ā∧dĀ + ⅔Ā∧Ā∧Ā)`, where
`Ā = w - i e` is the conjugate of `A = w + i e` for the real form.
See more: gukov-a-polynomial p.2
Convention: `∫_M` is the integral over the oriented `M`, computed with an oriented volume `V` of that orientation, the value being the same for each (`ChernSimons.VolumeIndep.integral_eq`: `M` Lindelöf, Borel sets); off smooth connections with integrable integrands the value is a default. -/
def chernSimonsAction (k s : ℂ) (A : GaugeField ι M) : ℂ :=
  (k + I * s) / (8 * π) * V.integral (csForm tr A) +
    (k - I * s) / (8 * π) * V.integral (csForm tr ⟨A.re, -A.im⟩)

/-- The integral `∫ DA exp(i I(A))` of the partition function `Z(M)` against a supplied measure
`DA` on connections. No path-integral measure is constructed, so this is not the value of the
source; a non-integrable integrand gives `0`.
See more: gukov-a-polynomial, Eq. (1.2). -/
def partitionFunction [MeasurableSpace (GaugeField ι M)] (DA : Measure (GaugeField ι M))
    (k : ℤ) (s : ℂ) : ℂ :=
  ∫ A, exp (I * chernSimonsAction tr V k s A) ∂DA

variable (M) in
/-- A closed contour in the three-manifold `M`: a smooth map `γ : ℝ → M` of period `1`, not asked to
be embedded.
See more: alekseev-grosse-schomerus-i p.4
See more: alekseev-grosse-schomerus-i p.5
See more: gukov-a-polynomial p.3 -/
structure SmoothLoop [IsManifold (𝓡 3) ∞ M] where
  /-- The parametrisation. -/
  toFun : ℝ → M
  periodic : Function.Periodic toFun 1
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ toFun

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- The Wilson loop observable `W_R(γ) = Tr_R P exp ∮_γ A` of a connection `A` in a
finite-dimensional representation `ρ` of `𝔤` on `R`, extended complex-linearly, where `A = A^a T_a`
in any basis `T` of generators of `𝔤`: the trace of `U(1)` for the solution of
`U' = U ρ(A(γ'(t)))`, `U(0) = 1`. For a smooth connection the solution exists
and is unique, so the value is well defined.
See more: alekseev-grosse-schomerus-i p.4
See more: alekseev-grosse-schomerus-i p.5
See more: gukov-a-polynomial p.3
Convention: in the path-ordered exponential later times stand to the right; off smooth connections, where the equation may have no solution, the value is a default. -/
def wilsonLine [FiniteDimensional ℂ R] (T : Module.Basis ι ℝ 𝔤) (A : GaugeField ι M)
    (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) : ℂ :=
  LinearMap.trace ℂ R (Classical.epsilon (fun U : ℝ → R →L[ℂ] R ↦ U 0 = 1 ∧ ∀ t, HasDerivAt U
    (U t * ∑ a, A.coeff (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a • ρ (T a))
      t) 1)

variable (M) in
/-- A link in the three-manifold `M` with `r` components: smooth closed curves, each embedded
(injective on a period, with nowhere vanishing velocity), with pairwise disjoint images.
See more: gukov-a-polynomial p.3 -/
structure Link [IsManifold (𝓡 3) ∞ M] (r : ℕ) where
  /-- The components `γ_i`. -/
  component : Fin r → SmoothLoop M
  injOn (i : Fin r) : InjOn (component i).toFun (Ico 0 1)
  mfderiv_ne_zero (i : Fin r) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (component i).toFun t (1 : ℝ) ≠ 0
  disjoint : Pairwise fun i j ↦ Disjoint (range (component i).toFun) (range (component j).toFun)

/-- The integral `∫ DA exp(i I(A)) Π_i W_{R_i}(γ_i)` of a link `L` coloured by finite-dimensional
representations `ρ_i` of `𝔤`, extended complex-linearly, against a supplied measure `DA`; no
path-integral measure is constructed, so this is not the value of the source. It is the case
`⟨ρ_i, 0⟩` of `linkExpectation₂`.
See more: gukov-a-polynomial, Eq. (1.4). -/
def linkExpectation [MeasurableSpace (GaugeField ι M)] (DA : Measure (GaugeField ι M))
    (k : ℤ) (s : ℂ) {r : ℕ} (L : Link M r) (n : Fin r → ℕ)
    (ρ : ∀ i, 𝔤 →ₗ⁅ℝ⁆ ((Fin (n i) → ℂ) →L[ℂ] (Fin (n i) → ℂ))) : ℂ :=
  ∫ A, exp (I * chernSimonsAction tr V k s A) * ∏ i, wilsonLine tr.basis A (L.component i) (ρ i) ∂DA

/-- `σ = i s`, real when `s` is purely imaginary; then `s = −iσ`, `t = k + σ`, `t̄ = k − σ`.
See more: gukov-a-polynomial, §1.2, prose.
Catalogue: qt-not-real-parameter-sigma-is. -/
def sigma (s : ℂ) : ℂ := I * s

/-- The Einstein–Hilbert action (`Λ = -1`) in first-order form, the imaginary part
`(1/4π) ∫_M Im Tr(A∧dA + ⅔A∧A∧A)` for `A = w + i e`; on closed `M` this is
`(1/2π) ∫_M Tr(w∧de + w∧w∧e - ⅓e∧e∧e)`. That it agrees with the metric form for torsion-free
`w` is the source's assertion, not proved here.
See more: gukov-a-polynomial, Eq. (1.6). -/
def einsteinHilbertAction (w e : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) : ℝ :=
  (V.integral fun x u v z ↦ ((csForm tr ⟨w, e⟩ x u v z).im : ℂ)).re / (4 * π)

variable (𝔤) in
/-- A colour of a link component by a finite-dimensional representation `R = ℂ^n` of `𝔤_ℂ`
regarded as a real Lie algebra (as the Lie algebra of `G_ℂ` regarded as a real group), given by
its holomorphic and antiholomorphic parts: two representations `hol` and `antihol` of `𝔤` on the
one space `ℂ^n` whose images commute, where `A = Σ_a A^a T_a` acts by `hol(A) + antihol(Ā)`,
`hol(A) = Σ_a A^a hol(T_a)` and `antihol(Ā) = Σ_a conj(A^a) antihol(T_a)` (this splitting of a
representation of `𝔤_ℂ` taken real is the library's). A representation `ρ` of `𝔤` extended
complex-linearly
is the colour `⟨ρ, 0⟩`; the colour `⟨0, ρ⟩` is `ρ` taken at `Ā` (the twist by the conjugation
of `𝔤_ℂ` over `𝔤`); the complex conjugate representation is `⟨0, ρ̄⟩`, `ρ̄(X) = conj ρ(X)`, the
entrywise conjugate of `ρ(X)`.
Not claimed: infinite-dimensional representations of `G_ℂ`; integrability to `G_ℂ`.
Proved: every real Lie algebra map `φ` from `ℂ ⊗[ℝ] 𝔤` to the operators on `ℂ^n` is
`z ⊗ X ↦ z • hol X + conj z • antihol X` for exactly one colour
(`ChernSimons.BiColour.existsUnique_of_realRep`).
See more: gukov-a-polynomial, Eq. (1.3).
Catalogue: qt-def-expectation-value-of-a-colored-link-in-chern-simons-theory. -/
structure BiColour (n : ℕ) where
  /-- The representation through which `A` acts. -/
  hol : 𝔤 →ₗ⁅ℝ⁆ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
  /-- The representation through which `Ā` acts. -/
  antihol : 𝔤 →ₗ⁅ℝ⁆ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
  /-- The two actions commute. -/
  commute (X Y : 𝔤) : Commute (hol X) (antihol Y)

/-- The Wilson loop `W_R(γ) = Tr_R P exp ∮_γ A` for a colour `c` on `R = ℂ^n`, where `A` acts by
`hol(A) + antihol(Ā)`, `Ā = w − i e`: `Hol_γ(A) = U(1)` for the solution of
`U' = U (Σ_a A^a(γ'(t)) hol(T_a) + Ā^a(γ'(t)) antihol(T_a))`, `U(0) = 1`, as in `wilsonLine`.
The colour `⟨ρ, 0⟩` gives `wilsonLine` of `ρ`.
Not claimed: infinite-dimensional R (no trace). The order U' = U·A is this library's, as
wilsonLine explains; the page prints only P exp. Off A.IsSmooth the solution need not exist or
be unique, and the value is junk.
See more: gukov-a-polynomial, Eq. (1.3).
Catalogue: qt-def-expectation-value-of-a-colored-link-in-chern-simons-theory. -/
def wilsonLine₂ {n : ℕ} (A : GaugeField ι M) (γ : SmoothLoop M) (c : BiColour 𝔤 n) : ℂ :=
  LinearMap.trace ℂ (Fin n → ℂ) (Classical.epsilon (fun U : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) ↦
    U 0 = 1 ∧ ∀ t, HasDerivAt U (U t * ∑ a,
      (A.coeff (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a • c.hol (tr.basis a) +
        GaugeField.coeff ⟨A.re, -A.im⟩ (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a •
          c.antihol (tr.basis a))) t) 1)

/-- The integral `∫ DA exp(i I(A)) Π_i W_{R_i}(γ_i)` of the unnormalised expectation value
`Z(M; γ_i, R_i)` of the link `L` coloured by finite-dimensional representations `c_i` on
`ℂ^{n_i}` with holomorphic and antiholomorphic parts (`BiColour`), against a supplied measure
`DA`: no path-integral measure is constructed, so this is not the printed value.
Not claimed: infinite-dimensional colours, the source's representations of `G_ℂ` of particular
interest, which have no trace here.
`linkExpectation` is the case of the colours `⟨ρ_i, 0⟩`
(`ChernSimons.Sanity.linkExpectation₂_antihol_zero`). The integrand is
junk off GaugeField.IsSmooth; a non-integrable integrand gives 0; s is any complex number;
ordering as in wilsonLine.
See more: gukov-a-polynomial, Eq. (1.4).
Catalogue: qt-def-expectation-value-of-a-colored-link-in-chern-simons-theory. -/
def linkExpectation₂ [MeasurableSpace (GaugeField ι M)] (DA : Measure (GaugeField ι M))
    (k : ℤ) (s : ℂ) {r : ℕ} (L : Link M r) (n : Fin r → ℕ) (c : ∀ i, BiColour 𝔤 (n i)) : ℂ :=
  ∫ A, exp (I * chernSimonsAction tr V k s A) * ∏ i, wilsonLine₂ tr A (L.component i) (c i) ∂DA

end ChernSimons
