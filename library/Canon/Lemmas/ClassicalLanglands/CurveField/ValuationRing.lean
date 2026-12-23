/-
Valuation rings of a curve field over the constants.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuation rings and integral closures in a curve field

A proper valuation ring `W` over the constants with a nonunit `f ≠ 0` has `dim W / fW` at most the
degree of `K` over `k(f)`, so it is noetherian, hence the ring of a place.  So the elements regular
where `t` is finite are the integral closure of `k[t]`, which is free with a finite basis.

## Main results

* `CurveField.exists_place_ring_eq`, `CurveField.exists_polynomial_basis`.
-/

open Polynomial IntermediateField AlgebraicSet

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A valuation ring over the constants as a subspace. -/
def valuationSubspace (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W) :
    Submodule k K where
  carrier := W
  add_mem' := add_mem
  zero_mem' := zero_mem W
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    exact mul_mem (hW c) hf

variable [IsAlgClosed k] [IsCurveField k K]

/-- A valuation ring over the constants is finite modulo the multiples of a nonzero nonunit. -/
theorem finiteDimensional_quotient_mulLeft (W : ValuationSubring K)
    (hW : ∀ c : k, algebraMap k K c ∈ W) {f : K} (hf : f ∈ W) (hf0 : f ≠ 0) (hinv : f⁻¹ ∉ W) :
    FiniteDimensional k (valuationSubspace W hW ⧸
      ((valuationSubspace W hW).map (LinearMap.mulLeft k f)).comap
        (valuationSubspace W hW).subtype) := by
  classical
  let V := valuationSubspace W hW
  have ht : Transcendental k f := fun halg => hinv <| by
    have : Algebra.IsAlgebraic k k⟮f⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1
      ((IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮f⟯) ▸
        mem_adjoin_simple_self k f)
    exact map_inv₀ (algebraMap k K) c ▸ hW c⁻¹
  have := finiteDimensional_adjoin (k := k) ht
  set N := Module.finrank k⟮f⟯ K
  refine Module.rank_lt_aleph0_iff.1
    ((rank_le (n := N) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0 (n := N)))
  by_contra hlt
  choose w hw using fun i : s => Submodule.mkQ_surjective _ i.1
  have hdep : ¬ LinearIndependent k⟮f⟯ fun i : s => (w i : K) := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- clear denominators
  choose p q hpq using fun i : s => (mem_adjoin_simple_iff k _).1 (c i).2
  let T : s → k[X] := fun i => if aeval f (q i) = 0 then 1 else q i
  have hT : ∀ i, aeval f (T i) ≠ 0 := fun i => by
    simp only [T]; split <;> simp_all
  let P : s → k[X] := fun i =>
    if aeval f (q i) = 0 then 0 else p i * ∏ j ∈ Finset.univ.erase i, T j
  have hP : ∀ i, aeval f (P i) = (c i : K) * aeval f (∏ j, T j) := fun i => by
    rw [hpq i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    by_cases h : aeval f (q i) = 0
    · simp [P, h]
    · simp only [P, T, if_neg h, map_mul]
      field_simp
  have hsum : ∑ i : s, aeval f (P i) * (w i : K) = 0 := by
    calc ∑ i : s, aeval f (P i) * (w i : K) =
          aeval f (∏ j, T j) * ∑ i : s, (c i : K) * (w i : K) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hP]; ring
      _ = 0 := by
          rw [show ∑ i : s, (c i : K) * (w i : K) = 0 by simpa [Algebra.smul_def] using hc,
            mul_zero]
  have hP0 : P i₀ ≠ 0 := fun h => hi₀ <| Subtype.ext <| by
    have := hP i₀
    rw [h, map_zero, eq_comm, mul_eq_zero, map_prod] at this
    exact this.resolve_right (Finset.prod_ne_zero_iff.2 fun j _ => hT j)
  -- divide by the largest common power of the variable
  suffices hall : ∀ n, ∀ P : s → k[X], (∀ i, (P i).natDegree < n) →
      ∑ i : s, aeval f (P i) * (w i : K) = 0 → ∀ i, P i = 0 from
    hP0 (hall (∑ j, (P j).natDegree + 1) P (fun i => Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun j => (P j).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))) hsum i₀)
  intro n
  induction n with
  | zero => intro P hlt _ i; exact absurd (hlt i) (by omega)
  | succ n ih =>
    intro P hlt hsum
    have hP0 : ∀ i, (P i).eval 0 = 0 := by
      have hmem : (∑ i : s, (P i).eval 0 • (w i : V)) ∈
          (V.map (LinearMap.mulLeft k f)).comap V.subtype := by
        choose r hr using fun i : s => X_sub_C_dvd_sub_C_eval (p := P i) (a := (0 : k))
        have haev : ∀ u : k[X], aeval f u ∈ W := fun u => by
          induction u using Polynomial.induction_on with
          | C a => simpa using hW a
          | add u v hu hv => simpa using add_mem hu hv
          | monomial m a _ => simpa using mul_mem (hW a) (pow_mem hf (m + 1))
        have hmemW : -∑ i : s, aeval f (r i) * (w i : K) ∈ W :=
          neg_mem (sum_mem fun i _ => mul_mem (haev (r i)) (w i).2)
        refine ⟨-∑ i : s, aeval f (r i) * (w i : K), hmemW, ?_⟩
        simp only [LinearMap.mulLeft_apply, Submodule.coe_subtype, Submodule.coe_sum,
          Submodule.coe_smul, Algebra.smul_def, mul_neg, Finset.mul_sum, neg_eq_iff_add_eq_zero,
          ← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
        have := congrArg (aeval f) (hr i)
        simp only [map_sub, map_mul, aeval_X, aeval_C, map_zero, sub_zero] at this
        linear_combination (-(w i : K)) * this
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum] at hmem
      simp only [map_smul, V, hw] at hmem
      exact Fintype.linearIndependent_iff.1 hs _ hmem
    choose r hr using fun i => X_dvd_iff.2 (coeff_zero_eq_eval_zero (P i) ▸ hP0 i)
    have hsum' : ∑ i : s, aeval f (r i) * (w i : K) = 0 := by
      refine (mul_eq_zero.1 (?_ : f * _ = 0)).resolve_left hf0
      rw [Finset.mul_sum, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr i, map_mul, aeval_X, mul_assoc]
    by_cases hn : n = 0
    · intro i
      have h := hlt i
      rw [eq_C_of_natDegree_eq_zero (by omega : (P i).natDegree = 0),
        coeff_zero_eq_eval_zero, hP0, C_0]
    intro i
    rw [hr i, ih r (fun j => ?_) hsum' i, mul_zero]
    rcases eq_or_ne (r j) 0 with h | h
    · rw [h, natDegree_zero]; omega
    · have := hlt j
      rw [hr j, natDegree_X_mul h] at this
      omega

/-- **A proper valuation ring over the constants is the ring of a place.** -/
theorem exists_place_ring_eq (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (hne : W ≠ ⊤) : ∃ x : Place k K, x.ring = W := by
  classical
  let V := valuationSubspace W hW
  have hfin := fun f hf hf0 hinv =>
    finiteDimensional_quotient_mulLeft W hW (f := f) hf hf0 hinv
  have hnoeth : IsNoetherianRing W := by
    refine (isNoetherianRing_iff_ideal_fg W).2 fun I => ?_
    by_cases hI : I = ⊥
    · exact hI ▸ Submodule.fg_bot
    obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).1 hI
    by_cases hu : IsUnit f
    · rw [Ideal.eq_top_of_isUnit_mem _ hfI hu]
      exact ⟨{1}, by simp⟩
    have hinv : (f : K)⁻¹ ∉ W := fun h => hu (IsUnit.of_mul_eq_one ⟨_, h⟩
      (Subtype.ext (mul_inv_cancel₀ fun h0 => hf0 (Subtype.ext h0))))
    have hfd := hfin f f.2 (fun h0 => hf0 (Subtype.ext h0)) hinv
    set Q := (V.map (LinearMap.mulLeft k (f : K))).comap V.subtype
    let IV : Submodule k V :=
      { carrier := {v | (⟨v.1, v.2⟩ : W) ∈ I}
        add_mem' := fun ha hb => I.add_mem ha hb
        zero_mem' := I.zero_mem
        smul_mem' := fun c v hv => by
          have he : (⟨algebraMap k K c, hW c⟩ : W) * ⟨v.1, v.2⟩ = ⟨(c • v).1, (c • v).2⟩ :=
            Subtype.ext (Algebra.smul_def c (v : K)).symm
          show (⟨(c • v).1, (c • v).2⟩ : W) ∈ I
          rw [← he]
          exact I.mul_mem_left _ hv }
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (IV.map Q.mkQ)
    choose g hgI hg using fun z : S =>
      Submodule.mem_map.1 (hS ▸ Submodule.subset_span z.2 : (z : V ⧸ Q) ∈ IV.map Q.mkQ)
    refine ⟨insert f (Finset.univ.image fun z : S => (⟨(g z).1, (g z).2⟩ : W)),
      le_antisymm (Submodule.span_le.2 fun a ha => ?_) fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hfI
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ha
        exact hgI z
    · set J := Ideal.span
        ((insert f (Finset.univ.image fun z : S => (⟨(g z).1, (g z).2⟩ : W)) : Finset W) : Set W)
      let JV : Submodule k V :=
        { carrier := {v | (⟨v.1, v.2⟩ : W) ∈ J}
          add_mem' := fun ha hb => J.add_mem ha hb
          zero_mem' := J.zero_mem
          smul_mem' := fun c v hv => by
            have he : (⟨algebraMap k K c, hW c⟩ : W) * ⟨v.1, v.2⟩ = ⟨(c • v).1, (c • v).2⟩ :=
              Subtype.ext (Algebra.smul_def c (v : K)).symm
            show (⟨(c • v).1, (c • v).2⟩ : W) ∈ J
            rw [← he]
            exact J.mul_mem_left _ hv }
      have hQ : Q ≤ JV := by
        rintro v ⟨u, hu, huv⟩
        have huv' : (f : K) * u = v := huv
        have he : f * (⟨u, hu⟩ : W) = ⟨v.1, v.2⟩ := Subtype.ext huv'
        show (⟨v.1, v.2⟩ : W) ∈ J
        rw [← he]
        exact J.mul_mem_right _ (Ideal.subset_span (Finset.mem_insert_self _ _) : f ∈ J)
      have hmap : IV.map Q.mkQ ≤ JV.map Q.mkQ := by
        rw [← hS, Submodule.span_le]
        intro z hz
        have hJ : (⟨(g ⟨z, hz⟩).1, (g ⟨z, hz⟩).2⟩ : W) ∈ J := Ideal.subset_span
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩))
        exact ⟨g ⟨z, hz⟩, hJ, hg ⟨z, hz⟩⟩
      have haV : (⟨a.1, a.2⟩ : V) ∈ IV := ha
      obtain ⟨v, hv, hva⟩ := hmap ⟨_, haV, rfl⟩
      have hsub : (⟨a.1, a.2⟩ : V) - v ∈ JV :=
        hQ ((Submodule.Quotient.eq Q).1 hva.symm)
      have := add_mem hsub hv
      rwa [sub_add_cancel] at this
  have hfield : ¬ IsField W := fun h => hne <| top_unique fun z _ => by
    rcases W.mem_or_inv_mem z with hz | hz
    · exact hz
    · rcases eq_or_ne z⁻¹ 0 with h0 | h0
      · rw [inv_eq_zero.1 h0]; exact zero_mem W
      · obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (⟨z⁻¹, hz⟩ : W))
          fun h1 => h0 (congrArg Subtype.val h1)
        have : z⁻¹ * (b : K) = 1 := congrArg Subtype.val hb
        rw [show z = (b : K) from (inv_mul_eq_one₀ fun hz0 => h0 (by rw [hz0, inv_zero])).1 this]
        exact b.2
  have hiff : ValuationRing W ↔ IsDiscreteValuationRing W :=
    (IsDiscreteValuationRing.TFAE W hfield).out 1 0
  exact ⟨⟨W, hW, hiff.1 inferInstance⟩, rfl⟩

/-- An element regular at the places where `t` is finite is integral over `k[t]`, and conversely. -/
theorem mem_integralClosure_iff {t g : K} :
    g ∈ integralClosure (Algebra.adjoin k {t}) K ↔
      ∀ x : Place k K, t ∈ x.ring → g ∈ x.ring := by
  set R := (Algebra.adjoin k {t}).toSubring
  change g ∈ (integralClosure R K).toSubring ↔ _
  rw [← Subring.closure_eq R, ← iInf_valuationSubring_superset]
  simp only [Subring.mem_iInf, Subtype.forall]
  have hsub : ∀ W : ValuationSubring K, (R : Set K) ⊆ W.toSubring ↔
      (∀ c : k, algebraMap k K c ∈ W) ∧ t ∈ W := fun W =>
    ⟨fun h => ⟨fun c => h ((Algebra.adjoin k {t}).algebraMap_mem c),
      h (Algebra.self_mem_adjoin_singleton k t)⟩, fun h z hz => by
      induction hz using Algebra.adjoin_induction with
      | mem x hx => exact (Set.mem_singleton_iff.1 hx) ▸ h.2
      | algebraMap c => exact h.1 c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy⟩
  constructor
  · intro h x hx
    exact h x.ring ((hsub _).2 ⟨x.algebraMap_mem, hx⟩)
  · intro h W hW
    by_cases htop : W = ⊤
    · exact htop ▸ ValuationSubring.mem_top g
    obtain ⟨x, hx⟩ := exists_place_ring_eq W ((hsub W).1 hW).1 htop
    exact hx ▸ h x (hx.symm ▸ ((hsub W).1 hW).2)

/-- **A polynomial basis of the elements regular where `t` is finite.** -/
theorem exists_polynomial_basis [CharZero k] {t : K} (ht : Transcendental k t) :
    ∃ (n : ℕ) (v : Fin n → K), (∀ i (x : Place k K), t ∈ x.ring → v i ∈ x.ring) ∧
      (∀ p : Fin n → k[X], ∑ i, aeval t (p i) * v i = 0 → p = 0) ∧
      ∀ g : K, (∀ x : Place k K, t ∈ x.ring → g ∈ x.ring) →
        ∃ p : Fin n → k[X], g = ∑ i, aeval t (p i) * v i := by
  let e : RatFunc k ≃ₐ[k] k⟮t⟯ := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra k[X] K := (aeval t : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) K := ((algebraMap k⟮t⟯ K).comp e.toRingHom).toAlgebra
  let _ : Algebra (RatFunc k) k⟮t⟯ := e.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval t p = ((e (algebraMap k[X] (RatFunc k) p) : k⟮t⟯) : K)
    refine DFunLike.congr_fun (Polynomial.algHom_ext (f := aeval t)
      (g := ((k⟮t⟯).val.comp e.toAlgHom).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))) ?_) p
    simp [e]
  have := finiteDimensional_adjoin (k := k) ht
  have : Module.Finite (RatFunc k) k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮t⟯) e.surjective
  have : Module.Finite (RatFunc k) K := Module.Finite.trans k⟮t⟯ K
  have : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have : Algebra.IsSeparable (RatFunc k) K := inferInstance
  have : Module.IsTorsionFree k[X] K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (transcendental_iff_injective.1 ht)
  let C := integralClosure k[X] K
  have : Module.Finite k[X] C := IsIntegralClosure.finite k[X] (RatFunc k) K C
  have : Module.Free k[X] C := IsIntegralClosure.module_free k[X] (RatFunc k) K C
  let b := Module.finBasis k[X] C
  have hC : ∀ g : K, g ∈ C ↔ ∀ x : Place k K, t ∈ x.ring → g ∈ x.ring := fun g => by
    rw [← mem_integralClosure_iff]
    change IsIntegral k[X] g ↔ IsIntegral (Algebra.adjoin k {t}) g
    let f : k[X] →+* Algebra.adjoin k {t} :=
      ((aeval t : k[X] →ₐ[k] K).codRestrict _ fun p => aeval_mem_adjoin_singleton k t).toRingHom
    have hf : Function.Surjective f := fun y => by
      obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval k t).le y.2
      exact ⟨p, Subtype.ext hp⟩
    have hfc : (algebraMap (Algebra.adjoin k {t}) K).comp f = algebraMap k[X] K := rfl
    constructor
    · rintro ⟨p, hp, hpg⟩
      exact ⟨p.map f, hp.map f, by rw [eval₂_map, hfc]; exact hpg⟩
    · rintro ⟨p, hp, hpg⟩
      obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
        (f := f) (p := p) (Polynomial.mem_lifts p |>.2 (Polynomial.map_surjective f hf p)) hp
      exact ⟨q, hqm, by rw [← hfc, ← eval₂_map, hq]; exact hpg⟩
  refine ⟨_, fun i => (b i : K), fun i x hx => (hC _).1 (b i).2 x hx, fun p hp => ?_, fun g hg => ?_⟩
  · refine funext (Fintype.linearIndependent_iff.1 b.linearIndependent p (Subtype.ext ?_))
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  · refine ⟨fun i => b.repr ⟨g, (hC g).2 hg⟩ i, ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨g, (hC g).2 hg⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)

end CurveField
