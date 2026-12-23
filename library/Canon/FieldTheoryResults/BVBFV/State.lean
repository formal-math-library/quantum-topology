/-
The states of BF-like theories on spaces of residual fields.
-/
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.FieldTheoryResults.BVBFV.TorsionMonomial
import Canon.FieldTheoryResults.BVBFV.VertexSum

/-!
# States on spaces of residual fields

A theory has a state on every space of residual fields with gauge-fixing data: the torsion
half-density times the exponential of the free action of the residual fields times the sum over
Feynman graphs.  Graphs are counted by their vertices in a formal variable, which may then be set to
one.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.HasTorsion`: the torsion half-density.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsState`: the state as a series in the vertex variable.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsSummedState`: the state with this variable set to one.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsPushforwardState`: the BV pushforward of a state.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The free action `(i/ħ) ∫_M ⟨b, da⟩` of the residual fields with the components `ι`, as a formal
function. -/
def freeAction (ι : Type) [DecidableEq ι] : List (W.fields ι).Point → StateRing
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] => PowerSeries.C (hbarMonomial
      (Complex.I * ((show ℝ from v) * (show ℝ from w) * W.actionCoefficient x y : ℝ)) (-1))
  | _ => 0

/-- It has no constant term. -/
theorem freeAction_nil (ι : Type) [DecidableEq ι] : W.freeAction ι [] = 0 := rfl

/-- The Laurent polynomial `T` in `ħ` is the **torsion half-density** of the space of residual
fields `W`, in the coordinates of `W` and for one field component.  To whatever cohomological
residual fields `W` is reduced and over whatever Lagrangian subspace of the complement, the BV
pushforward of `T exp ((i/ħ) ∫_M b da)` is the torsion half-density `T_M` in their coordinates.  It
is the torsion factor of `W` for fields with one component (`FieldTheoryResults.BVBFV.hasTorsion_iff`).  There
is exactly one (`FieldTheoryResults.BVBFV.existsUnique_hasTorsion`); for cohomological residual fields it is
`T_M` in their basis (`FieldTheoryResults.BVBFV.hasTorsion_ofBases_iff`).

See more: cmr-perturbative-quantum-gauge p.28
See more: cmr-perturbative-quantum-gauge p.38
Convention: up to sign; for cohomological residual fields it is `T_M`; for larger ones, which p. 38 does not treat, it is the constant half-density whose integral with the free action over any gauge-fixing Lagrangian subspace is `T_M`. -/
def HasTorsion (T : LaurentPolynomial ℂ) : Prop :=
  ∀ (gf : GaugeFixing P) (c : ResidualBases gf) (M : Bool → (ofBases c).Res → W.Res → ℝ)
    (L : Submodule ℝ (Bool × Unit × W.Res → ℝ))
    (Φ : List ((ofBases c).fields Unit).Point → StateRing),
    W.IsPushforward (ofBases c) M L
      (PowerSeries.C T • exponential _ (W.freeAction_nil Unit)) Φ →
    ∃ z e, IsTorsionMonomial c.basisA (HahnSeries.single e z) ∧
      Φ = PowerSeries.C (hbarMonomial z e) • one

/-- The series `Ψ` is the **state** of the theory `V` on the space of residual fields `W`: the
torsion half-density of `W`, one factor for each field component, times the exponential of the free
action `(i/ħ) ∫_M ⟨b, da⟩` of its residual fields times the sum over Feynman graphs, in which a
formal variable counts interaction vertices.  In dimension at least two this is the torsion
half-density times the exponential of the free action and the connected graphs
(`FieldTheoryResults.BVBFV.isState_iff_exp_connectedGraphSum`), where each isomorphism class of graphs is
divided by the number of its automorphisms (`Supplements.coeff_connectedGraphSum`).  There is
exactly one state (`FieldTheoryResults.BVBFV.existsUnique_isState`).

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.51
Convention: short loops left out: right for unimodular `V` or `χ(M) = 0` (p. 51), for other `V`, outside the source's domain, a default; an edge is `(-1)^d iħ η` (p. 37), `𝔹` has the sign of p. 49; `exp` of connected graphs as all graphs; half-densities in coordinates, up to sign; free action 0 in cohomology. -/
def IsState {ι : Type} [Fintype ι] [DecidableEq ι] (V : BFLikeTheory n P.M (1 : ι → ℤ))
    (Ψ : List (W.fields ι).Point → StateRing) : Prop :=
  ∃ T, W.HasTorsion T ∧ Ψ = PowerSeries.C (T ^ Fintype.card ι) •
    mul (exponential _ (W.freeAction_nil ι)) (W.graphSum V)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The functional `ψ`, with formal Laurent series in `ħ` as values, is the **state** of `V` on `W`
with the vertex variable set to one. There is exactly one if every vertex has at least three fields
(`FieldTheoryResults.BVBFV.existsUnique_isSummedState`). In dimension at least two it is then the torsion
half-density times the exponential of the free action and of the connected Feynman graphs, which add
up to formal series in `ħ` (`FieldTheoryResults.BVBFV.isSummedState_iff_exp_connectedGraphSum`).

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.51
Convention: up to sign, as the torsion half-density is; short loops are left out, right for unimodular `V` or `χ(M) = 0` (p. 51), for other `V`, outside the source's domain, a default. -/
def IsSummedState (V : BFLikeTheory n P.M (1 : ι → ℤ))
    (ψ : List (W.fields ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ Ψ, W.IsState V Ψ ∧ IsValueAtOne Ψ ψ

/-- The functional `φ` on the space of residual fields `W'` is the **BV pushforward of the state**
of `V` on `W` along the reduction `M` of `W` to `W'`, over the Lagrangian subspace `L` of the
complement, with the vertex variable set to one. If the vertices have at least three fields, it
exists along every reduction, over some `L`
(`FieldTheoryResults.BVBFV.exists_isPushforwardState_of_arity`). It is unique for given `L`
(`FieldTheoryResults.BVBFV.eq_of_isPushforwardState`). In BF theory and split Chern–Simons theory without
hidden faces it is the state on `W'` up to an exact term, if the propagators of the two spaces
differ by a smooth form (`FieldTheoryResults.BVBFV.exists_exact_pushforward`).

See more: cmr-perturbative-quantum-gauge p.28
See more: cmr-perturbative-quantum-gauge p.20
Convention: up to sign, as the torsion half-density is; short loops are left out of the state, right for unimodular `V` or `χ(M) = 0` (p. 51), for other `V`, outside the source's domain, a default. -/
def IsPushforwardState (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W' : ResidualSpace P)
    (M : Bool → W'.Res → W.Res → ℝ) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
    (φ : List (W'.fields ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ Ψ Φ, W.IsState V Ψ ∧ W.IsPushforward W' M L Ψ Φ ∧ IsValueAtOne Φ φ

end FieldTheoryResults.BVBFV.ResidualSpace
