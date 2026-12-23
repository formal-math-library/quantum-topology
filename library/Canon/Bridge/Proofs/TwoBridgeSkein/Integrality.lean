/-
Integrality of the character functions of a two-bridge knot group over the trace of a meridian.
-/
import Canon.Bridge.Proofs.TwoBridgeSkein.SkeinAlgebra
import Canon.Bridge.Proofs.TwoBridgeSkein.Regularity

/-!
# The characters of a two-bridge knot group are finite over the trace of a meridian

In the skein algebra of a group with a two-bridge pair `a, b` the class of `a * b` satisfies the
relation polynomial, whose leading coefficient in `y` is a constant, so every element is integral
over the polynomials in the class of `a`.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.isIntegralElem_of_isTwoBridgePair`
* `Knot.isIntegral_of_bridgeNumber_eq_two`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace CharacterVariety.GroupSkeinAlgebra

variable {G : Type} [Group G] {l : List ℤ} {a b : G}
  (h : Canon.CharacterVariety.IsTwoBridgePair l a b)
  (hd : Odd (Canon.continuedFractionPair l).2)

include h hd

/-- Every element of the skein algebra of a group with a two-bridge pair is integral over the
polynomials in the class of the first generator. -/
theorem isIntegralElem_of_isTwoBridgePair (z : GroupSkeinAlgebra ℂ G) :
    (aeval (of ℂ a) : ℂ[X] →ₐ[ℂ] GroupSkeinAlgebra ℂ G).toRingHom.IsIntegralElem z := by
  open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces l
  open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
  have hs := (hG _ isTwistStable_isSlopeTrace hasSlopes_base).1
  obtain ⟨Φ, hΦ⟩ := Canon.CharacterVariety.exists_squareRoot hs hd
  set f := (aeval (of ℂ a) : ℂ[X] →ₐ[ℂ] GroupSkeinAlgebra ℂ G).toRingHom
  open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
  set g : ℂ[X][X] := squareExpand (abelianForm m * Φ) with hg
  have hlc : IsUnit g.leadingCoeff := by
    open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
    have hu : IsUnit (abelianForm m).leadingCoeff := by
      rw [(natDegree_abelianForm m).2]; split_ifs <;> simp
    open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
    rw [hg, map_mul, leadingCoeff_mul, (show (squareExpand Φ).Monic from hΦ.monic.map
        _).leadingCoeff, mul_one, squareExpand, coe_mapRingHom,
      leadingCoeff_map_of_leadingCoeff_ne_zero _ (hu.map _).ne_zero]
    exact hu.map _
  have hzero : aevalAeval (of ℂ a) (of ℂ (a * b)) g = 0 :=
    eq_zero_of_forall_traceHom h hd fun ρ => by
      rw [traceHom_aevalAeval]
      exact h.eval_eq_zero hΦ ρ
  have hy : f.IsIntegralElem (of ℂ (a * b)) := by
    obtain ⟨u, hu⟩ := hlc
    refine ⟨g * C ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]), monic_mul_C_of_leadingCoeff_mul_eq_one ?_, ?_⟩
    · rw [← hu, Units.mul_inv]
    · rw [eval₂_mul, ← Canon.CharacterVariety.coe_aevalAeval_eq_eval₂, hzero, zero_mul]
  obtain ⟨p, rfl⟩ := exists_aevalAeval_eq h z
  rw [Canon.CharacterVariety.coe_aevalAeval_eq_eval₂]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact hp.add f hq
  | monomial n c =>
    rw [eval₂_monomial]
    refine f.isIntegralElem_map.mul f ?_
    induction n with
    | zero => rw [pow_zero]; exact f.isIntegralElem_one
    | succ n ih => rw [pow_succ]; exact ih.mul f hy

end CharacterVariety.GroupSkeinAlgebra

namespace Knot

open scoped Manifold
open Metric CharacterVariety

/-- For a peripheral pair of a knot isotopic to one of bridge number two, a function on the
characters given by an element of the skein algebra is integral over each subalgebra that contains
the trace at the meridian. -/
theorem isIntegral_of_bridgeNumber_eq_two
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB K₀.toSphere)
    (hb : bridgeNumber K₀ = 2) {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K μ ℓ) (z : GroupSkeinAlgebra ℂ (FundamentalGroup K.complement x))
    {F : characterSet (FundamentalGroup K.complement x) → ℂ}
    (hF : ∀ ρ, F (characterMapB ρ) = GroupSkeinAlgebra.traceHom ρ z)
    (S : Subalgebra ℂ (characterSet (FundamentalGroup K.complement x) → ℂ))
    (hS : traceFunction μ ∈ S) : IsIntegral S F := by
  obtain ⟨l, a, b, hab, hd, hconj⟩ := exists_isTwoBridgePair_of_bridgeNumber_eq_two hK hb hp
  obtain ⟨c, -, ha, -, -⟩ :=
    GroupSkeinAlgebra.exists_commute_of_isConj (commute_of_isPeripheralPair hp) hconj
  obtain ⟨p, hp1, hp2⟩ := GroupSkeinAlgebra.isIntegralElem_of_isTwoBridgePair hab hd z
  refine ⟨p.map (aeval (⟨traceFunction μ, hS⟩ : S)).toRingHom, hp1.map _, funext ?_⟩
  rintro ⟨_, ρ, rfl⟩
  have h := congrArg (GroupSkeinAlgebra.traceHom (R := ℂ) ρ) hp2
  rw [map_zero, ← AlgHom.coe_toRingHom, hom_eval₂, AlgHom.coe_toRingHom, ← hF ρ] at h
  rw [eval₂_map, ← Pi.evalRingHom_apply (fun _ => ℂ) _ (eval₂ _ _ _), hom_eval₂]
  refine Eq.trans ?_ h
  congr 1
  refine Polynomial.ringHom_ext (fun r => by simp) ?_
  have hμ := congrArg (GroupSkeinAlgebra.traceHom (R := ℂ) ρ) ha
  simp only [GroupSkeinAlgebra.traceHom_of] at hμ
  simp [hμ]
  rfl

end Knot

end
