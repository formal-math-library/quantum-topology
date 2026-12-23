import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Prelude

noncomputable section

open Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}

open Spa

/-- `A → Frac(A / supp x)`, seen in `WithVal |·|_x` (the uncompleted part of `toK`). -/
def gK (x : Spa P) : A →+* WithVal x.residueValuation :=
  (WithVal.equiv _).symm.toRingHom.comp <|
    (algebraMap (A ⧸ x.supp) (FractionRing (A ⧸ x.supp))).comp (Ideal.Quotient.mk x.supp)

/-- `toK` is `gK` followed by the completion. -/
theorem toK_eq (x : Spa P) : toK x = UniformSpace.Completion.coeRingHom.comp (gK x) :=
  rfl

/-- `|gK x a| = |a(x)|`. -/
theorem v_gK (x : Spa P) (a : A) :
    Valued.v (gK x a) = @ValuativeRel.valuation A _ x.1 a := by
  have h2 : Valued.v (gK x a) = x.residueValuation
      (algebraMap (A ⧸ x.supp) (FractionRing (A ⧸ x.supp)) (Ideal.Quotient.mk x.supp a)) := rfl
  rw [h2]
  unfold Spa.residueValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

/-- `|toK x a| = |a(x)|`: the valuation of `K_x` restricts on `A` to `x`. -/
theorem vK_toK (x : Spa P) (a : A) :
    vK x (toK x a) = @ValuativeRel.valuation A _ x.1 a := by
  rw [toK_eq, RingHom.comp_apply, vK]
  exact (Valued.valuedCompletion_apply (gK x a)).trans (v_gK x a)

/-- `|toK a| ≤ |toK b| ↔ |a(x)| ≤ |b(x)|`. -/
theorem vK_toK_le_iff (x : Spa P) (a b : A) :
    vK x (toK x a) ≤ vK x (toK x b) ↔ x.1.vle a b := by
  let _ := x.1
  rw [vK_toK, vK_toK]
  exact (Valuation.vle_iff_le (ValuativeRel.valuation A)).symm

/-- H8 holds: `|s(x)| ≠ 0` and `K_x` is a field. -/
theorem H_isUnit_s_holds (x : Spa P) (p : RationalPresentation A) : H_isUnit_s x p := by
  intro hx
  refine isUnit_iff_ne_zero.2 fun h0 => hx.2 ?_
  have h := vK_toK_le_iff x p.s 0
  rw [h0, map_zero, map_zero, map_zero] at h
  exact h.1 le_rfl

/-- H7 holds: continuity of `x` at every value `γ = |b|/|c|`. -/
theorem H_toK_continuous_holds (x : Spa P) : H_toK_continuous x := by
  have := P.isHuberRing
  let _ := x.1
  have hc : Continuous (gK x) := by
    refine continuous_of_continuousAt_zero (gK x) ?_
    rw [ContinuousAt, map_zero]
    intro s hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
    obtain ⟨b, c, hbc⟩ := ValuativeRel.exists_valuation_div_valuation_eq (R := A)
      (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
    have hc0 : ValuativeRel.valuation A (c : A) ≠ 0 :=
      ValuativeRel.valuation_posSubmonoid_ne_zero c
    have hopen : IsOpen {a : A | ¬ x.1.vle b (a * c)} :=
      (x.2.1 b).preimage (continuous_id.mul continuous_const)
    have h0 : (0 : A) ∈ {a : A | ¬ x.1.vle b (a * c)} := by
      have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := fun h =>
        γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
      intro h
      rw [zero_mul] at h
      refine hγ0 ?_
      rw [← hbc, div_eq_zero_iff]
      exact Or.inl (ValuativeRel.valuation_eq_zero_iff.2 h)
    refine Filter.mem_map.2 (Filter.mem_of_superset (hopen.mem_nhds h0) fun a ha => hγ ?_)
    change Valued.v.restrict (gK x a) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, v_gK, ← hbc,
      lt_div_iff₀ (pos_iff_ne_zero.2 hc0), ← map_mul]
    exact lt_of_not_ge fun h => ha ((Valuation.vle_iff_le (ValuativeRel.valuation A)).2 h)
  rw [H_toK_continuous, toK_eq, RingHom.coe_comp]
  exact (UniformSpace.Completion.continuous_coe _).comp hc

end StalkValuation
