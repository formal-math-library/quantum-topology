/-
The boundary operator of BF-like theories.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseForm
import Canon.FieldTheoryResults.BVBFV.DeRhamField
import Canon.FieldTheoryResults.BVBFV.SideForm

/-!
# The boundary operator

The operator `Ω = Ω₀ + Ω_pert` of a BF-like theory acts on functionals of the composite boundary
fields, and of residual fields, which are constants for it.  `Ω₀` is `(-1) ^ d i ħ` times the
derivation by the de Rham differential of the fields.  `Ω_pert` is a sum over the subgraphs that may
collapse to a point of the boundary.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.perturbationOperator`: `Ω_pert`.
* `FieldTheoryResults.BVBFV.ResidualSpace.boundaryOperator`: `Ω`.
* `FieldTheoryResults.BVBFV.ResidualSpace.masterOperator`: `ħ² Δ + Ω`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι : Type} {P : PolarisedManifold n} {ρ : Type} {deg : ρ → ℕ}

/-- The complex number `c` times `ħ ^ e`. -/
def hbarPower (c : ℂ) (e : ℤ) : StateRing :=
  PowerSeries.C (hbarMonomial c e)

/-- The BV Laplacian `Δ = Σ (-1) ^ {1 + (d - 1) deg z} ∂/∂z ∂/∂z⁺` of the residual fields, the sum
over the components and the residual coordinates `z` of form degree `r`, so of degree `1 - r`. -/
def coordinateLaplacian [Fintype ι] [Fintype ρ] {R : Type} [CommRing R]
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) : R :=
  ∑ i : ι, ∑ r : ρ, koszulSign R 1 (1 + n * (1 - deg r)) *
    F (⟨Sum.inl (false, i, r), (1 : ℝ)⟩ :: ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ :: l)

/-- The factor `(-i ħ) ^ loops ((-1) ^ d i ħ) ^ derivatives / (k + 1)!` of a subgraph with `k + 1`
bulk vertices in the boundary operator. -/
def CollapsingGraph.weight {V : BFLikeTheory n P.M (1 : ι → ℤ)} {inA : Bool} {k m : ℕ}
    {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I) : StateRing :=
  hbarPower (((k + 1).factorial : ℂ)⁻¹ * (-Complex.I) ^ Γ.loops *
    ((-1) ^ (n + 1) * Complex.I) ^ Γ.derivatives) (Γ.loops + Γ.derivatives)

namespace ResidualSpace

variable (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))

variable {V} in
/-- The form of a collapsing subgraph as a smooth form on its part of the boundary. -/
def sideForm {inA : Bool} {k m : ℕ} {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I) :
    SideForm n P.N (bif inA then P.aPart else P.aPartᶜ) :=
  ⟨Γ.formDegree, W.collapseForm Γ, W.collapseForm_mem_sideForms Γ⟩

open Classical in
/-- The part of `Ω_pert` with `k + 1` bulk vertices: on a list `l` the sum, over the part of the
boundary, over the composite fields of `l` on this part that the collapse takes in, and over the
subgraphs with boundary vertices for them, of the factor of the subgraph times the value of `F` with
the product of its form and the fields in the place of these fields. -/
def collapseTerm (k : ℕ) (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) : StateRing :=
  ∑ inA : Bool, ((splits StateRing l).map fun s =>
    if ∀ x ∈ s.1, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then
      ∑ Γ : CollapsingGraph V inA k fun b : Fin s.1.length => fieldWord (s.1.get b),
        Γ.weight * (s.2.2 * valueAtField P.boundaryOrientation inA Γ.word
          (s.1.foldl timesField (1, W.sideForm Γ)) F s.2.1)
    else 0).sum

/-- **The perturbation `Ω_pert` of the boundary operator**: the sum over the subgraphs that may
collapse to a point of the boundary.  A subgraph takes in the composite fields at its boundary
vertices and leaves one composite field, of the word of its leaves, whose form is the product of the
form of the subgraph with theirs.  The coefficient of the vertex variable to the power `K` gathers
`K` vertices, `k + 1` of the subgraph and the others of the functional.  On functionals of the
residual fields of `W` and the boundary fields it comes from the faces of configuration spaces on
which these vertices collapse (`FieldTheoryResults.BVBFV.ResidualSpace.perturbationOperator_eq`).  On
functionals symmetric in the letters of the composite fields it is the sum over the isomorphism
classes of subgraphs, each divided by the number of its automorphisms
(`FieldTheoryResults.BVBFV.ResidualSpace.perturbationOperator_eq_sum_isomorphismClasses`).

See more: cmr-perturbative-quantum-gauge p.63
See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.56
Convention: a formal variable counts the interaction vertices; the source prints the principal part of this operator on all composite fields; a functional is given by its values on lists of fields, its value at a composite field being its derivative by it; named vertices, so `1 / (k + 1)!` and not `1 / |Aut|`. -/
def perturbationOperator
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing := fun l =>
  PowerSeries.mk fun K => ∑ k ∈ Finset.range K,
    PowerSeries.coeff (K - (k + 1)) (W.collapseTerm V k F l)

/-- **The boundary operator** `Ω = Ω₀ + Ω_pert` of a BF-like theory: `Ω₀` is `(-1) ^ d i ħ` times
the derivation by the de Rham differential of the composite fields. It is the operator `omega`,
which comes from the faces of configuration spaces
(`FieldTheoryResults.BVBFV.ResidualSpace.omega_eq_boundaryOperator`). For a unimodular theory whose hidden
faces contribute zero, on a manifold of dimension at least two, it is the quantum BFV operator: it
has degree one and squares to zero (`FieldTheoryResults.BVBFV.ResidualSpace.isBFVOperator_boundaryOperator`).

See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.56
Convention: a field is a sum of forms `α` with coordinates of the complementary degree `r` on their left, so the de Rham differential passes these coordinates and sends `α` to `(-1) ^ r dα`. -/
def boundaryOperator (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing :=
  (fun l => hbarPower ((-1) ^ (n + 1) * Complex.I) 1 * (deRhamField P ι ρ deg).derivation F l) +
    W.perturbationOperator V F

/-- **The operator `ħ² Δ + Ω` of the modified quantum master equation** on functionals of the
residual fields of `W` and of the composite boundary fields, with the BV Laplacian `Δ` in the
coordinates of these residual fields. It is the operator `master`, in which `Ω` comes from the faces
of configuration spaces (`FieldTheoryResults.BVBFV.ResidualSpace.master_eq_masterOperator`). The Laplacian is
the canonical BV Laplacian of the odd symplectic space of residual fields, for
`H(M, ∂₁M)[1] ⊕ H(M, ∂₂M)[d - 2]` in every pair of dual bases
(`FieldTheoryResults.BVBFV.ResidualSpace.masterOperator_ofBases`, in general
`FieldTheoryResults.BVBFV.ResidualSpace.masterOperator_comap`), and for `d ≥ 2` `Ω` acts on boundary fields
alone (`Supplements.BVBFV.onBoundaryFields_boundaryOperator`).

See more: cmr-perturbative-quantum-gauge p.22
See more: cmr-perturbative-quantum-gauge p.35
Convention: functions of the residual fields stand for half-densities by means of the coordinate density, which is constant. -/
def masterOperator [Fintype ι]
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing) :
    List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing :=
  (fun l => hbarPower 1 2 * coordinateLaplacian F l) + W.boundaryOperator V F

end ResidualSpace

end FieldTheoryResults.BVBFV
