/-
The framed cobracket of a planar surface and central Jacobians: the proof.
-/
import Canon.Lemmas.GoldmanTuraev.Bridge.Necklace
import Canon.Lemmas.FurtherTheorems.GoldmanTuraev.CentralJacobian
import Canon.Lemmas.FurtherTheorems.GoldmanTuraev.Expansions
import Canon.FurtherTheorems.GoldmanTuraev.Statements

/-!
# The framed cobracket and central Jacobians: proof

The proof of `FurtherTheorems.GoldmanTuraev.framedCobracket_eq_divCobracket_iff`.
-/

noncomputable section

namespace FurtherTheorems.GoldmanTuraev

open KV GradedCompletion _root_.GoldmanTuraev

/-- **The framed cobracket and central Jacobians.**

Route: the expansion of `F` is special (`GoldmanTuraev.exists_isSpecialExpansion_tanExp`) and
carries the cobracket whenever `F`, changed by multiples of the letters, has a Duflo function
(`GoldmanTuraev.IsSpecialExpansion.carriesFramed_divCobracket`); conversely the values at the powers
of the letters give such a function
(`GoldmanTuraev.IsHomomorphicExpansion.exists_hasDufloFunction`). The Duflo function exists exactly
when the Jacobian is central
(`FurtherTheorems.GoldmanTuraev.exists_hasDufloFunction_add_smul_gen_iff`), and the tuples with the
same exponential differ by multiples of the letters
(`GoldmanTuraev.exists_eq_add_smul_gen_of_tanExp_gen_eq`). -/
theorem framedCobracket_eq_divCobracket_iff_proved (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ)
    (u : ↥(tangentialDerivations K n)) (hu : tanExp u.1 (∑ i, Ass.gen i) = bchList n) :
    ∃ f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n),
      (∀ i, tangentialExpansion hγ u (γ i) = tanExp (-u.1) (exp (Ass.gen i))) ∧
      IsInducedMap (tangentialExpansion hγ u) f ∧
      (CarriesFramedCobracket γ (tangentialExpansion hγ u) f divCobracket ↔
        ∀ a, necklaceBracket (jacobian (-u.1)) a = 0) ∧
      (CarriesFramedCobracket γ (tangentialExpansion hγ u) f divCobracket ↔
        ∃ w : ↥(tangentialDerivations K n), tanExp w.1 = tanExp u.1 ∧ HasDufloFunction w.1) ∧
      (IsKVSolution u.1 → CarriesFramedCobracket γ (tangentialExpansion hγ u) f divCobracket) := by
  let : LieRing (Ass K (Fin n)) := LieRing.ofAssociativeRing
  have hlie := mem_tangentialDerivations_iff.1 u.2
  obtain ⟨θ, hθ, hv, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hlie hu
  obtain rfl : θ = tangentialExpansion hγ u :=
    hom_ext hγ fun i => (hv i).trans (tangentialExpansion_apply hγ u i).symm
  set θ := tangentialExpansion hγ u
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  have key := carriesFramedCobracket_iff_exists_hasDufloFunction hθ hf hlie hfit
  have h2 : CarriesFramedCobracket γ θ f divCobracket ↔
      ∃ w : ↥(tangentialDerivations K n), tanExp w.1 = tanExp u.1 ∧ HasDufloFunction w.1 := by
    refine key.trans ⟨fun ⟨c, hc⟩ => ?_, fun ⟨w, hw, hD⟩ => ?_⟩
    · refine ⟨⟨_, mem_tangentialDerivations_iff.2 fun i => add_mem (hlie i)
        ((lie K (Fin n)).smul_mem (c i) (gen_mem_lie i))⟩, ?_, hc⟩
      simp only [tanExp, tupleDer_add_smul_gen]
    · have hwlie := mem_tangentialDerivations_iff.1 w.2
      choose c hc using exists_eq_add_smul_gen_of_tanExp_gen_eq (u := -u.1) (u' := -w.1)
        (fun i => (lie K (Fin n)).neg_mem (hlie i)) (fun i => (lie K (Fin n)).neg_mem (hwlie i))
        fun i => by rw [neg_neg, neg_neg, hw]
      refine ⟨-c, ?_⟩
      convert hD using 1
      funext i
      have := congrArg Neg.neg (hc i)
      simp only [Pi.neg_apply, neg_neg, neg_add] at this
      rw [this, Pi.neg_apply, neg_smul]
  refine ⟨f, tangentialExpansion_apply hγ u, hf, ?_, h2, fun h => h2.2 ⟨u, rfl, h.2.2⟩⟩
  rw [carriesFramedCobracket_iff_jacobian_central hθ hf hlie hfit]
  refine forall_congr' fun a => ?_
  have e : necklaceBracket (jacobian (-u.1)) a = -necklaceBracket a (jacobian (-u.1)) :=
    funext fun c => necklaceBracket_neg_swap _ _ c
  rw [e, neg_eq_zero]

end FurtherTheorems.GoldmanTuraev

end
