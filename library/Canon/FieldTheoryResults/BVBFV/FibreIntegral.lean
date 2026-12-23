/-
Fibre BV integrals between spaces of residual fields, with their Gaussian factor.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.FieldTheoryResults.BVBFV.TorsionFactor
import Canon.FieldTheory.BVBFV.ResidualPushforward

/-!
# Passing to smaller spaces of residual fields

The residual coordinates of a smaller space are embedded into those of a larger one by a matrix.
A functional is restricted to the image times a Lagrangian of the symplectic complement and
integrated over the latter by Wick's rule.  The Gaussian integral of the quadratic exponent,
with the Berezinian of the frame made of the image and of the complement, is a monomial in `ħ`.

## Main definitions

* `FieldTheoryResults.BVBFV.IsFibreIntegral`: the fibre integral of a functional over a Lagrangian subspace
  and its constant factor.
* `FieldTheoryResults.BVBFV.IsResidualReduction`: a smaller space of residual fields inside a larger one.
-/

open scoped Manifold ContDiff Classical
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable (n : ℕ) {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (aPart : Set N) {ι ρ ρ' : Type} (deg : ρ → ℕ) (deg' : ρ' → ℕ)

section

variable [Fintype ι] [Fintype ρ] {m : ℕ} (de : Fin m → ℤ) (e : Fin m → Bool × ι × ρ → ℝ)

/-- The linear map from the smaller variables and the lines of `e` to the larger variables: a
residual unit vector goes to its row of `M`, the vector of a line to `e`, composite fields are
unchanged. -/
def fibreMap (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) :
    GradedMap ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de))
      (compositeSpace n N ι ρ aPart deg) 0 where
  components
    | Sum.inl (Sum.inl x) =>
        ((Finset.univ.filter fun y =>
          coordinateDegree deg y = coordinateDegree deg' x).toList).map fun y =>
          ⟨Sum.inl y, M x y • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inl (Sum.inr a) => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n N (bif a.1 then aPart else aPartᶜ) a.2.2)⟩]
    | Sum.inr r =>
        ((Finset.univ.filter fun y => coordinateDegree deg y = de r).toList).map fun y =>
          ⟨Sum.inl y, e r y • LinearMap.id (R := ℝ) (M := ℝ)⟩
  degree_eq
    | Sum.inl (Sum.inl x), _, h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ((Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2).trans (add_zero _).symm
    | Sum.inl (Sum.inr a), _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm
    | Sum.inr r, _, h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ((Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2).trans (add_zero _).symm

end

/-- The degree of a member of a frame made of the smaller coordinates, the lines and their
conjugates. -/
def frameDegree {m : ℕ} (de : Fin m → ℤ) : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m → ℤ :=
  Sum.elim (coordinateDegree deg') (Sum.elim de fun r => -1 - de r)

/-- The absolute Berezinian of a frame: the rows of `M`, `e` and `f`, matched with the
coordinates by `σ` keeping the parity, the determinant of the even block over that of the odd. -/
def frameBerezinian [Fintype ι] [Fintype ρ'] {m : ℕ} (de : Fin m → ℤ)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) (e f : Fin m → Bool × ι × ρ → ℝ) : ℝ :=
  |(Matrix.of fun (x y : {x // Even (frameDegree deg' de x)}) =>
      Sum.elim M (Sum.elim e f) x.1 (σ y.1)).det| /
    |(Matrix.of fun (x y : {x // Odd (frameDegree deg' de x)}) =>
      Sum.elim M (Sum.elim e f) x.1 (σ y.1)).det|

/-- The Gaussian factor of a fibre integral: the normalisation at `ħ = 1` times the square root of
the Berezinian, times the power of `ħ` of the normalisation. -/
def gaussianFactor {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (B : ℝ) :
    LaurentSeries ℂ :=
  HahnSeries.single
    (((Fintype.card {r // Even (de r)} / 2 : ℕ) : ℤ) - (Fintype.card {r // Odd (de r)} / 2 : ℕ))
    (gaussianNormalisation de q 1 * (Real.sqrt B : ℂ))

variable [Fintype ι] [Fintype ρ] [Fintype ρ']

/-- The series `Ψ₀` of the smaller variables and the monomial `κ` are the **fibre BV integral** of
the series `F` of the larger variables along the matrix `M`, over the **Lagrangian subspace** `L`:
there are

* homogeneous vectors `e`, `f` orthogonal to the image of `M`, with `e` isotropic and spanning `L`
  and `(eᵣ, f_s)` paired to `δ`, which together with the image form a frame, so that the image is
  symplectic, `e` and `f` span its orthogonal and `L` is a Lagrangian subspace of that;
* a nondegenerate graded symmetric `q` of degree zero, with evenly many even lines, and a series
  `g` without terms quadratic in the lines at order zero, with the restriction of `F` to the image
  and `L` equal to `exp ((i/ħ) Q) g`,

such that `Ψ₀` is the Gaussian average of `g` and `κ` the Gaussian integral of `exp ((i/ħ) Q)`
times the square root of the Berezinian of the frame.

Convention: that `M` keeps degrees and pairs `im M` as the smaller space are laws of IsResidualReduction, not repeated (else only equal degrees restrict, a default); linear Lagrangians, Wick's rule, up to sign; `ω = ω' + ω''` by the frame; no quadratic line term in `g` at order 0; evenly many even lines. 

The integral over a Lagrangian subspace is unique when the constant of `F` does not vanish at order
zero (`QuantisationTheory.BVBFV.isFibreIntegral_unique`). For Schwartz functions on even lines the
Gaussian average is the asymptotic expansion of the integral itself
(`BVBFV.IsSeriesExpectation.isBigO_integral`). For polynomials times the Gaussian weight, on lines
of any degrees, `κ Ψ₀` is the integral over `L` itself, Berezin's over the odd lines, times the root
of the Berezinian, up to sign (`Supplements.MixedIntegral.exists_integral_of_isFibreIntegral`).
The pushforward of a series is the product `κ Ψ₀` (`FieldTheoryResults.BVBFV.isSeriesPushforward_iff`).
Stokes' theorem holds: the fibre integral of a series closed for the BV Laplacian is closed
(`FieldTheoryResults.BVBFV.IsFibreIntegral.residualLaplacian_eq_zero`).

See more: cmr-perturbative-quantum-gauge p.15
See more: cmr-perturbative-quantum-gauge p.20
See more: cmr-perturbative-quantum-gauge p.43 -/
def IsFibreIntegral (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ)
    (L : Submodule ℝ (Bool × ι × ρ → ℝ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing)
    (Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing)
    (κ : LaurentSeries ℂ) : Prop :=
  ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × ρ → ℝ)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (q : Matrix (Fin m) (Fin m) ℝ)
    (g : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing),
    Submodule.span ℝ (Set.range e) = L ∧
    (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
    (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧ coordinatePairing n deg (f r) (M x) = 0) ∧
    (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
      coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
    Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
    (∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) ∧
    Even (Fintype.card {r // Even (de r)}) ∧
    (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
    q.det ≠ 0 ∧
    g ∈ formalFunctionals ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)) StateRing ∧
    (∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0) ∧
    comap (fibreMap n aPart deg deg' de e M) F = mul (exp (seriesQuadratic de q _)) g ∧
    IsSeriesExpectation de q _ g Ψ₀ ∧
    κ = gaussianFactor de q (frameBerezinian deg' de σ M e f)

section Spaces

variable {n : ℕ} {P : PolarisedManifold n} (W W' : ResidualSpace P)

/-- The matrices `M`, one for each kind of field, exhibit the residual space `W'` as a **smaller
space of residual fields** inside `W`: they keep the form degree and the pairing, commute with the
differentials, and send every cycle to a cycle whose form is cohomologous to its form. Some `M` does
so if and only if the residual fields of `W` fibre over those of `W'` as a hedgehog, `A`-fields over
`A`-fields and `B`-fields over `B`-fields, and the BV pushforward over some Lagrangian subspace of
the fibre takes the free state to the free state
(`QuantisationTheory.BVBFV.exists_isResidualReduction_iff_isHedgehog`). The kinds of fields matter
(`QuantisationTheory.BVBFV.exists_isHedgehog_and_not_isResidualReduction`): without this condition
`W'` is only isomorphic to a smaller space, as an odd symplectic space with its action
(`QuantisationTheory.BVBFV.exists_isHedgehog_iff_exists_equiv`).

Convention: a linear odd-symplectic splitting given by the embedding of the smaller space; equal spaces are allowed, so that changes of gauge fixing and of coordinates are covered. 

For a given `M` this holds if and only if `M` makes `W'` a BV subbundle of `W`, where `W` is the odd
symplectic product of the image and an acyclic complement, and is a map of complexes that keeps the
classes of the forms for which the residual fields stand
(`QuantisationTheory.BVBFV.isResidualReduction_iff_isBVSubbundle`). Then the action splits along the
fibration (`QuantisationTheory.BVBFV.isResidualReduction_iff_isHedgehog`). Equivalently, `M` is the
section, orthogonal to the fibres, of a hedgehog fibration, and the fields of `W'` and those that
`M` gives for them in `W` agree up to gauge
(`QuantisationTheory.BVBFV.isResidualReduction_iff_agreeUpToGauge`). The hedgehog fibrations of vector
spaces are the linear ones of odd symplectic manifolds (`BVBFV.isHedgehog_iff_isHedgehogFibration`).
The classes are no condition on the two spaces, since they can always be mended
(`QuantisationTheory.BVBFV.exists_isResidualReduction_iff_isBVSubbundle`). Minus the identity does all
the rest, but keeps the classes only if there are none
(`QuantisationTheory.BVBFV.isResidualReduction_neg_iff`).

Any other hedgehog fibration under which closed fields keep their classes, with a gauge fixing over
which the free state goes to the free state, has such a zero section with the same BV pushforwards
(`QuantisationTheory.BVBFV.exists_isResidualReduction_of_isHedgehog`). For a unimodular theory whose
hidden faces do not contribute the pushforward is then an equivalence, a quasi-isomorphism of the
spaces of states with the differential `ħ² Δ + Ω`
(`QuantisationTheory.BVBFV.exists_quasiIso_of_isHedgehog`).

See more: cmr-perturbative-quantum-gauge p.28
See more: cmr-perturbative-quantum-gauge p.15 -/
def IsResidualReduction (M : Bool → W'.Res → W.Res → ℝ) : Prop :=
  (∀ b t r, W.deg r ≠ W'.deg t → M b t r = 0) ∧
  (∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0) ∧
  (∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s) ∧
  (∀ u s, ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s) ∧
  (∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
    (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
      β.1.1 x w = ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
    P.classA q β = P.classA q β') ∧
  ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedB q), (∀ t, n + 1 - W'.deg t ≠ q → a t = 0) →
    (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w = ∑ t, a t * wedgeValue [⟨n + 1 - W'.deg t, (W'.chiDual t).1 x⟩] w ∧
      β.1.1 x w =
        ∑ r, (∑ t, a t * M false t r) * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w) →
    P.classB q β = P.classB q β'

/-- The matrix on coordinates of all components given by matrices for one component. -/
def componentMatrix {ρ ρ' : Type} (ι : Type) (M : Bool → ρ' → ρ → ℝ) :
    Bool × ι × ρ' → Bool × ι × ρ → ℝ :=
  fun x y => if x.1 = y.1 ∧ x.2.1 = y.2.1 then M x.1 x.2.2 y.2.2 else 0

/-- The monomial `κ` is the **torsion factor of a space of residual fields** with `|ι|`
components: a fibre integral from it to cohomological residual fields multiplies it into the
torsion factor of the latter. Every space of residual fields has exactly one.
With one component it is the half-density whose
pushforwards to cohomological residual fields are their torsion half-density
(`Supplements.ResidualTorsion.forall_isPushforward_iff`). With several components it is the
product over the components of that half-density, its power
(`Supplements.ResidualTorsion.isTorsionFactor_iff_pow`).

See more: cmr-perturbative-quantum-gauge p.28
See more: cmr-perturbative-quantum-gauge p.38
Convention: for a larger space the half-density is the one whose Gaussian integral over the acyclic part is the torsion half-density, up to sign; it does not depend on the choices made (test isTorsionFactor_residualSpace_unique). -/
def ResidualSpace.IsTorsionFactor (ι : Type) [Fintype ι] (κ : LaurentSeries ℂ) : Prop :=
  ∃ (gf : GaugeFixing P) (c : ResidualBases gf) (M : Bool → c.gaugeData.Res → W.Res → ℝ)
    (Ψ₀ : List (compositeSpace n P.N ι c.gaugeData.Res P.aPart c.gaugeData.deg).Point → StateRing)
    (κ₀ : LaurentSeries ℂ),
    IsResidualReduction W (ResidualSpace.ofBases c) M ∧
    (∃ L, IsFibreIntegral n P.aPart W.deg c.gaugeData.deg (componentMatrix ι M) L
      (exp W.residualAction) Ψ₀ κ₀) ∧
    FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (κ * κ₀)

end Spaces

end FieldTheoryResults.BVBFV
