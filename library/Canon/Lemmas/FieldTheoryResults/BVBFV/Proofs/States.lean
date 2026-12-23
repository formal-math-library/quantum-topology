/-
The states of BF-like theories exist and are unique.
-/
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.Unique
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.StateBound
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Existence and uniqueness of states

A polarised manifold has a Reidemeister torsion in all bases.  So every space of residual fields has
exactly one torsion half-density and every BF-like theory exactly one state on it.  If the vertices
have at least three fields, then finitely many graphs contribute at each power of `ħ`: the variable
that counts vertices may be set to one, also in pushforwards to smaller spaces.

## Main results

* `FieldTheoryResults.BVBFV.existsUnique_hasTorsion`: the torsion half-density.
* `FieldTheoryResults.BVBFV.existsUnique_isState`: the state.
* `FieldTheoryResults.BVBFV.existsUnique_isSummedState`: the state with the vertex variable set to one.
* `FieldTheoryResults.BVBFV.exists_isPushforwardState_of_arity`, `FieldTheoryResults.BVBFV.eq_of_isPushforwardState`:
  its pushforwards exist, and over a given Lagrangian subspace there is only one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV Supplements.ResidualTorsion

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- **Every space of residual fields has exactly one torsion half-density.** -/
theorem existsUnique_hasTorsion : ∃! T, W.HasTorsion T := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor (fun _ => exists_isRelativeTorsion_of_bases) W gf Unit
  obtain ⟨e, z, hz, rfl⟩ := exists_eq_single hκ
  refine ⟨hbarMonomial z e, hasTorsion_iff.2 ⟨z, e, rfl, hκ⟩, fun T hT => ?_⟩
  obtain ⟨z', e', rfl, hκ'⟩ := hasTorsion_iff.1 hT
  obtain ⟨rfl, rfl⟩ := (single_eq_single_iff hz).1 (isTorsionFactor_unique hκ' hκ)
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- **Every theory has exactly one state** on a space of residual fields. -/
theorem existsUnique_isState : ∃! Ψ, W.IsState V Ψ := by
  obtain ⟨T, hT, hu⟩ := existsUnique_hasTorsion W
  exact ⟨_, ⟨T, hT, rfl⟩, fun Ψ ⟨T', hT', h⟩ => by rw [h, hu T' hT']⟩

variable {V}

/-- **With the vertex variable set to one** there is exactly one state as well, if the vertices of
the theory have at least three fields. -/
theorem existsUnique_isSummedState (hV : ∀ t, 3 ≤ V.arity t) : ∃! ψ, W.IsSummedState V ψ := by
  obtain ⟨ψ, hψ⟩ := exists_isNormalisedState (fun _ => exists_isRelativeTorsion_of_bases)
    V.toInteraction hV W
  refine ⟨ψ, isSummedState_iff.2 hψ, fun φ ⟨Φ, hΦ, hφ⟩ => ?_⟩
  obtain ⟨Ψ, hΨ, hψ'⟩ := isSummedState_iff.2 hψ
  obtain rfl := (existsUnique_isState W V).unique hΦ hΨ
  exact funext fun l => HahnSeries.ext (funext fun e => (hφ l e).2.trans (hψ' l e).2.symm)

variable {W} {W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- **The state has a BV pushforward along every reduction**, over some Lagrangian subspace, if the
vertices of the theory have at least three fields. -/
theorem exists_isPushforwardState_of_arity (hV : ∀ t, 3 ≤ V.arity t)
    (hM : IsResidualReduction W W' M) : ∃ L φ, W.IsPushforwardState V W' M L φ := by
  obtain ⟨φ, hφ⟩ := QuantisationTheory.BVBFV.exists_isPushforwardState
    (fun _ => exists_isRelativeTorsion_of_bases) V.toInteraction hV hM
  obtain ⟨L, hL⟩ := isPushforwardState_iff.2 hφ
  exact ⟨L, φ, hL⟩

/-- **The BV pushforward of the state over a Lagrangian subspace is unique.** -/
theorem eq_of_isPushforwardState {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {φ φ' : List (W'.fields ι).Point → LaurentSeries ℂ} (h : W.IsPushforwardState V W' M L φ)
    (h' : W.IsPushforwardState V W' M L φ') : φ = φ' := by
  obtain ⟨Ψ, Φ, hΨ, ⟨-, hΦ⟩, hφ⟩ := h
  obtain ⟨Ψ', Φ', hΨ', ⟨-, hΦ'⟩, hφ'⟩ := h'
  obtain rfl := (existsUnique_isState W V).unique hΨ' hΨ
  have h0 : PowerSeries.coeff 0 (Ψ' []) ≠ 0 := by
    obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
    have h1 : PowerSeries.coeff 0 (W.state V.toInteraction []) = 1 := by
      have h := coeff_zero_feynmanState_residual V.toInteraction
        ([] : List (W.gaugeData.variables ι).Point) (by simp)
      rw [if_pos rfl] at h
      rw [← h]
      simp [ResidualSpace.state, mul, splits, exp, pow, _root_.BVBFV.one]
    have h2 : (hbarMonomial z e).coeff e = z := (coeff_hbarMonomial z e e).trans (if_pos rfl)
    rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, h1, mul_one]
    exact fun h => ne_zero_of_isTorsionFactor hz (by rw [← h2, h]; rfl)
  obtain rfl := Supplements.SeriesPushforward.eq_of_isSeriesPushforward h0 hΦ hΦ'
  exact funext fun l => HahnSeries.ext (funext fun e => (hφ l e).2.trans (hφ' l e).2.symm)

end FieldTheoryResults.BVBFV
