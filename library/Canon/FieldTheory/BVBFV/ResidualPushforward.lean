/-
The fibre BV integral from the residual fields of two pieces to those of the glued manifold.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.FieldTheory.BVBFV.GaussianPushforward
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Reducing the residual fields of a glued state

In coordinates given by dual bases, the residual fields of the glued manifold are embedded into
those of the two pieces by a compatible identification, componentwise.  A functional of the latter
and of composite boundary fields is restricted to the image times a Lagrangian of its orthogonal
and integrated over the Lagrangian by Wick's rule, order by order in the vertex variable.

## Main definitions

* `BVBFV.coordinatePairing`: the BV pairing in residual coordinates.
* `BVBFV.identificationMatrix`: an identification in coordinates.
* `BVBFV.IsResidualPushforward`: the fibre integral of a functional.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Coordinates

variable (n : ℕ) {ι ρ : Type} (deg : ρ → ℕ)

/-- The degree of a residual coordinate, `z` for `true` and `z⁺` for `false`. -/
def coordinateDegree : Bool × ι × ρ → ℤ
  | (inA, _, r) => if inA then 1 - (deg r : ℤ) else (deg r : ℤ) - 2

/-- The BV pairing of two residual vectors given by their coordinates: `(-1) ^ (1 + (d - 1) deg z)`
on a conjugate pair of coordinates `z`, `z⁺`, in both orders. On the coordinates of residual fields
in dual bases it is the BV pairing of these fields: theorem
`BVBFV.coordinatePairing_componentCoordinates`.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the pairing with which the coordinates of dual bases are conjugate; it is the one of `BVBFV.residualLaplacian`. -/
def coordinatePairing [Fintype ι] [Fintype ρ] (v w : Bool × ι × ρ → ℝ) : ℝ :=
  ∑ i : ι, ∑ r : ρ, koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg r : ℤ))) *
    (v (false, i, r) * w (true, i, r) + v (true, i, r) * w (false, i, r))

end Coordinates

section Embedding

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) (ι : Type)

open Classical in
/-- A map `Φ` of residual fields `V_M → V₁ × V₂` in coordinates, on every component: the
coefficient of the coordinate `y` of the pieces in the image of the unit vector of the coordinate
`x` of the glued manifold.
The components do not mix, and only the parts in the same kind and form degree are read, the others
being zero for a compatible identification. -/
def identificationMatrix (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g) :
    Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ
  | (true, i, ⟨p, j⟩), (true, i', Sum.inl ⟨p', j'⟩) =>
      if h : i = i' ∧ p' = p then
        (c₁.basisA p).repr
          (componentA P₁ p (Φ _ (residualA P p (c.basisA p j))).1) (Fin.cast (by rw [h.2]) j')
      else 0
  | (true, i, ⟨p, j⟩), (true, i', Sum.inr ⟨p', j'⟩) =>
      if h : i = i' ∧ p' = p then
        (c₂.basisA p).repr
          (componentA P₂ p (Φ _ (residualA P p (c.basisA p j))).2) (Fin.cast (by rw [h.2]) j')
      else 0
  | (false, i, ⟨p, j⟩), (false, i', Sum.inl ⟨p', j'⟩) =>
      if h : i = i' ∧ p' = p then
        (c₁.basisB p).repr
          (componentB P₁ (n + 1 - p) (Φ _ (residualB P (n + 1 - p) (c.basisB p j))).1)
          (Fin.cast (by rw [h.2]) j')
      else 0
  | (false, i, ⟨p, j⟩), (false, i', Sum.inr ⟨p', j'⟩) =>
      if h : i = i' ∧ p' = p then
        (c₂.basisB p).repr
          (componentB P₂ (n + 1 - p) (Φ _ (residualB P (n + 1 - p) (c.basisB p j))).2)
          (Fin.cast (by rw [h.2]) j')
      else 0
  | _, _ => 0

variable [Fintype ι] {m : ℕ} (de : Fin m → ℤ)
  (e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)

open Classical in
/-- The linear map from the variables of the glued manifold and the lines of `e` to the variables
of the pairing: a residual vector goes by `M`, the vector of a line to `e`, composite fields are
unchanged. The order of the coordinates does not matter (`BVBFV.comap_reductionMap_eq_of_perm`). -/
def reductionMap
    (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    GradedMap ((c.gaugeData.variables ι).prod (lineSpace de)) (gluedVariables c₁ c₂ G ι) 0 where
  components
    | Sum.inl (Sum.inl x) =>
        ((Finset.univ.filter fun y =>
          coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y =
            coordinateDegree c.gaugeData.deg x).toList).map fun y =>
          ⟨Sum.inl y, M x y • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inl (Sum.inr a) => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)⟩]
    | Sum.inr r =>
        ((Finset.univ.filter fun y =>
          coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y =
            de r).toList).map fun y =>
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

end Embedding

/-- The quadratic function `(i/ħ) ½ ∑ q r s t_r t_s` on the lines, with values in the coefficient
series. -/
def seriesQuadratic {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (W : GradedSpace.{0}) : List (W.prod (lineSpace de)).Point → StateRing
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =>
      constantCoefficient (Complex.I * ((show ℝ from x) * (show ℝ from y) * q r s : ℝ)) (-1)
  | _ => 0

/-- One Wick contraction with `q⁻¹`. -/
def seriesContraction {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (W : GradedSpace.{0}) (g : List (W.prod (lineSpace de)).Point → StateRing) :
    List (W.prod (lineSpace de)).Point → StateRing :=
  fun l => ∑ r, ∑ s, (q⁻¹ r s) • g (⟨Sum.inr r, (1 : ℝ)⟩ :: ⟨Sum.inr s, (1 : ℝ)⟩ :: l)

/-- The functional `Ψ₀` is the **Gaussian average** of the functional `g` of parameters and of
coordinates on lines: on every list and at each order of the vertex variable only finitely many
`j` give a non-zero `j`-fold contraction, and the coefficient is the sum of
`(iħ/2) ^ j / j!` times these.

So it is the expectation value of `BVBFV.expectationValue` at a formal `ħ`, by
`FieldTheoryResults.BVBFV.isSeriesExpectation_iff`.  In even coordinates this is the asymptotic expansion of
the integral against `exp (i q (t, t) / 2ħ)`: `BVBFV.IsSeriesExpectation.isBigO_integral`.

See more: cmr-perturbative-quantum-gauge p.20
See more: standard textbooks
Convention: meant for invertible `q`, as in every use: the inverse of a singular one counts as zero, which leaves the value of `g` without lines; an average, so without the constant factor of the Gaussian integral; as `BVBFV.gaussianExpectation`, order by order in the vertex variable, with `ħ` formal. -/
def IsSeriesExpectation {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (W : GradedSpace.{0}) (g : List (W.prod (lineSpace de)).Point → StateRing)
    (Ψ₀ : List W.Point → StateRing) : Prop :=
  ∀ (l : List W.Point) (K : ℕ),
    {j : ℕ | PowerSeries.coeff K
      ((seriesContraction de q W)^[j] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) ≠ 0}.Finite ∧
    PowerSeries.coeff K (Ψ₀ l) = ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q W)^[j] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩))

section Pushforward

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]

/-- The functional `Ψ₀` of the variables of the glued manifold is a **fibre BV integral** of the
functional `F` of the residual coordinates of both pieces and of composite fields: for a
compatible identification, with `M` its matrix, there are

* homogeneous vectors `e`, `f` orthogonal to the image of `M`, with `e` isotropic and `(eᵣ, f_s)`
  paired to `δ`, which together with the image span;
* a nondegenerate graded symmetric `q` of degree zero and a functional `g` without terms quadratic
  in the lines at order zero, with the restriction of `F` to the image and the span of `e` equal
  to `exp ((i/ħ) Q) g`,

such that `Ψ₀` is the Gaussian average of `g`.  It exists when `F` is the exponential of the
quadratic function of the seam times a functional without quadratic terms at order zero and with
finitely many lines at each order, as in gluing (`BVBFV.exists_isResidualPushforward_of_factor`).

See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.20
Convention: linear Lagrangians; as `g` has no term quadratic in the lines at order zero, `q` is the restriction of the seam form; the constant Gaussian normalisation and densities are left out, like the constant factor of the states. -/
def IsResidualPushforward (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
    IsCompatibleIdentification G b₁ b₂ b Φ ∧
    ∃ (m : ℕ) (de : Fin m → ℤ)
      (e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
      (q : Matrix (Fin m) (Fin m) ℝ)
      (g : List ((c.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing),
      let deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
      let M := identificationMatrix c₁ c₂ c ι Φ
      (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
        (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
      (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧ coordinatePairing n deg (f r) (M x) = 0) ∧
      (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
        coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
      Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
      (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
      q.det ≠ 0 ∧
      g ∈ formalFunctionals ((c.gaugeData.variables ι).prod (lineSpace de)) StateRing ∧
      (∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0) ∧
      comap (reductionMap G c₁ c₂ c ι de e M) F = mul (exp (seriesQuadratic de q _)) g ∧
      IsSeriesExpectation de q _ g Ψ₀

end Pushforward

end BVBFV
