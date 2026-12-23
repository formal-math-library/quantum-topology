import Canon.Lemmas.AdicSpace.IntegralElements
import Canon.Lemmas.HuberRing.Transport
import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Mathlib.RingTheory.ReesAlgebra

/-!
# Over a uniform ring continuity is automatic

A morphism of pre-adic spaces respects the valuations on the stalks, and nothing is asked about the
topologies on the rings of functions. For uniform affinoid charts the valuations determine the
topology, so that nothing is lost.

* `isTopologicallyNilpotent_iff`: an element of a Huber ring is topologically nilpotent exactly when
  its value is smaller than `1` at every point of `Spa(A, A⁺)`.
* `continuous_of_forall_exists_comap`: a ring homomorphism `B → A` to a uniform ring that induces a
  map `Spa(A, A⁺) → Spa(B, B⁺)` is continuous.
* `topologicalSpace_eq_of_range_eq`: two uniform topologies on a ring with the same adic spectrum
  are equal.

If the value of `a` is smaller than `1` at every point, then the ideal `𝔞` that the topologically
nilpotent elements generate in `A⁺[1/a]` is the unit ideal: otherwise the variable `X` is not
integral over the Rees algebra of `𝔞` in `A[1/a][X]`, and a valuation that shows this is a point of
`Spa(A, A⁺)` with `|1/a| ≤ 1`. No compactness of the spectrum is used, and no pseudo-uniformizer.
-/

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace Topology

universe u v

namespace ComplementaryLemmas

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The product of a topologically nilpotent element with a power-bounded element is topologically
nilpotent. -/
theorem isTopologicallyNilpotent_mul {a b : A} (ha : IsTopologicallyNilpotent a)
    (hb : IsPowerBounded b) : IsTopologicallyNilpotent (a * b) := by
  refine Filter.tendsto_def.2 fun U hU => ?_
  obtain ⟨V, hV, hVU⟩ := hb U hU
  filter_upwards [ha.eventually_mem hV] with n hn
  rw [Set.mem_preimage, mul_pow]
  exact hVU _ hn _ ⟨n, rfl⟩

/-- The sum of two topologically nilpotent elements of a Huber ring is topologically nilpotent. -/
theorem isTopologicallyNilpotent_add (P : HuberPair A) {a b : A} (ha : IsTopologicallyNilpotent a)
    (hb : IsTopologicallyNilpotent b) : IsTopologicallyNilpotent (a + b) := by
  refine Filter.tendsto_def.2 fun U hU => ?_
  obtain ⟨G, hG, hGU⟩ := P.isHuberRing.exists_addSubgroup_subset hU
  have hbd : ∀ {c : A}, IsTopologicallyNilpotent c → IsPowerBounded c := fun hc =>
    P.isRingOfIntegralElements.2.2 (P.mem_plus_of_isTopologicallyNilpotent hc)
  obtain ⟨V, hV, hVG⟩ := hbd hb G (hG.mem_nhds G.zero_mem)
  obtain ⟨W, hW, hWG⟩ := hbd ha G (hG.mem_nhds G.zero_mem)
  obtain ⟨m, hm⟩ := (ha.eventually_mem hV).exists_forall_of_atTop
  obtain ⟨l, hl⟩ := (hb.eventually_mem hW).exists_forall_of_atTop
  refine Filter.mem_atTop_sets.2 ⟨m + l, fun n hn => hGU ?_⟩
  change (a + b) ^ n ∈ G
  rw [add_pow]
  refine G.sum_mem fun i _ => ?_
  rw [mul_comm, ← nsmul_eq_mul]
  refine G.nsmul_mem ?_ _
  rcases le_total m i with h | h
  · exact hVG _ (hm i h) _ ⟨n - i, rfl⟩
  · rw [mul_comm]
    exact hWG _ (hl _ (by omega)) _ ⟨i, rfl⟩

/-- Let `𝔞` be an ideal of a subring `S` of `C`. If the variable of `C[X]` is integral over the
polynomials whose `k`-th coefficient lies in `𝔞ᵏ`, then `𝔞` is the unit ideal. -/
theorem eq_top_of_isIntegral_X {C : Type v} [CommRing C] {S : Subring C} {𝔞 : Ideal S}
    (h : IsIntegral ((reesAlgebra 𝔞).toSubring.map (mapRingHom S.subtype)) (X : C[X])) :
    𝔞 = ⊤ := by
  obtain ⟨p, hp, h0⟩ := h
  let N : AddSubgroup C := 𝔞.toAddSubgroup.map S.subtype.toAddMonoidHom
  have hT : ∀ r ∈ (reesAlgebra 𝔞).toSubring.map (mapRingHom S.subtype), ∀ k : ℕ, k ≠ 0 →
      r.coeff k ∈ N := by
    rintro _ ⟨f, hf, rfl⟩ k hk
    refine ⟨f.coeff k, Ideal.pow_le_self hk ((mem_reesAlgebra_iff _ _).1 hf k), ?_⟩
    rw [coe_mapRingHom, coeff_map]
    rfl
  have h1 := congrArg (fun q : C[X] => q.coeff p.natDegree) h0
  simp only [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    coeff_add, finsetSum_coeff, coeff_X_pow_self, coeff_zero] at h1
  have h2 : (1 : C) ∈ N := by
    rw [← neg_eq_of_add_eq_zero_right h1]
    refine N.neg_mem (N.sum_mem fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    rw [coeff_mul_X_pow', if_pos hi'.le]
    exact hT _ (p.coeff i).2 _ (by omega)
  obtain ⟨s, hs, hs1⟩ := h2
  have hs' : s = 1 := Subtype.val_injective hs1
  exact (Ideal.eq_top_iff_one _).2 (hs' ▸ hs)

/-- A power-bounded element with a topologically nilpotent power is topologically nilpotent. -/
theorem isTopologicallyNilpotent_of_pow {a : A} (ha : IsPowerBounded a) {k : ℕ}
    (h : IsTopologicallyNilpotent (a ^ k)) : IsTopologicallyNilpotent a := by
  refine Filter.tendsto_def.2 fun U hU => ?_
  obtain ⟨V, hV, hVU⟩ := ha U hU
  obtain ⟨n, hn⟩ := h.exists_pow_mem_of_mem_nhds hV
  refine Filter.mem_atTop_sets.2 ⟨k * n, fun m hm => ?_⟩
  have := hVU _ hn _ ⟨m - k * n, rfl⟩
  rwa [← pow_mul, ← pow_add, Nat.add_sub_cancel' hm] at this

/-- An element of a Huber ring is topologically nilpotent exactly when its value is smaller than
`1` at every point of `Spa(A, A⁺)`. -/
theorem isTopologicallyNilpotent_iff (P : HuberPair A) {a : A} :
    IsTopologicallyNilpotent a ↔ ∀ x : Spa P, ¬ x.1.vle 1 a := by
  have := P.isHuberRing
  refine ⟨fun ha x h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := ha.exists_pow_mem_of_mem_nhds ((x.2.1 1).mem_nhds x.1.not_vle_one_zero)
    refine hn ?_
    clear hn
    induction n with
    | zero => rw [pow_zero]; exact (x.1.vle_total 1 1).elim id id
    | succ n ih =>
      have h1 := x.1.mul_vle_mul_left ih a
      rw [one_mul, ← pow_succ] at h1
      exact x.1.vle_trans h h1
  have ha : a ∈ P.plus := (P.mem_plus_iff a).2 fun x => (x.1.vle_total a 1).resolve_right (h x)
  have hbd : ∀ {c : A}, c ∈ P.plus → IsPowerBounded c := fun hc => P.isRingOfIntegralElements.2.2 hc
  let C := Localization.Away a
  let b : C := IsLocalization.Away.invSelf a
  have hab : algebraMap A C a * b = 1 := IsLocalization.Away.mul_invSelf a
  let S : Subring C := Subring.closure (algebraMap A C '' P.plus ∪ {b})
  have hS : ∀ c ∈ P.plus, algebraMap A C c ∈ S := fun c hc =>
    Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩)
  have hb : b ∈ S := Subring.subset_closure (Or.inr rfl)
  let 𝔞 : Ideal S := Ideal.span {s | ∃ i : A, IsTopologicallyNilpotent i ∧ algebraMap A C i = s}
  have h1 : 𝔞 = ⊤ := by
    by_contra hne
    let T := (reesAlgebra 𝔞).toSubring.map (mapRingHom S.subtype)
    have hz : ¬ IsIntegral T (X : C[X]) := fun hz => hne (eq_top_of_isIntegral_X hz)
    let g : A →+* C[X] := (Polynomial.C).comp (algebraMap A C)
    have hT : ∀ s ∈ S, Polynomial.C s ∈ T := fun s hs =>
      ⟨Polynomial.C ⟨s, hs⟩, (reesAlgebra 𝔞).algebraMap_mem _, by
        rw [coe_mapRingHom, map_C]
        rfl⟩
    have hgT : ∀ c ∈ P.plus, g c ∈ T := fun c hc => hT _ (hS c hc)
    have hC : ∀ (i : A) (c : C[X]), IsTopologicallyNilpotent i → ∃ n : ℕ, g i ^ n * c ∈ T := by
      intro i c hi
      have hiP := P.mem_plus_of_isTopologicallyNilpotent hi
      induction c using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨n, hn⟩ := hp
        obtain ⟨m, hm⟩ := hq
        refine ⟨n + m, ?_⟩
        have h2 : g i ^ (n + m) * (p + q) =
            g i ^ m * (g i ^ n * p) + g i ^ n * (g i ^ m * q) := by ring
        rw [h2]
        exact T.add_mem (T.mul_mem (T.pow_mem (hgT i hiP) m) hn)
          (T.mul_mem (T.pow_mem (hgT i hiP) n) hm)
      | monomial k z =>
        obtain ⟨⟨e, ⟨_, m, rfl⟩⟩, he⟩ := IsLocalization.surj (Submonoid.powers a) z
        have h2 : Filter.Tendsto (fun n : ℕ => i ^ n * e) Filter.atTop (𝓝 (0 * e)) := hi.mul_const e
        rw [zero_mul] at h2
        obtain ⟨n, hn⟩ :=
          (h2.eventually (P.isRingOfIntegralElements.1.mem_nhds P.plus.zero_mem)).exists
        have hz : algebraMap A C i ^ n * z = algebraMap A C (i ^ n * e) * b ^ m := by
          rw [map_mul, map_pow, ← he, map_pow, mul_assoc, mul_assoc, ← mul_pow, hab, one_pow,
            mul_one]
        have hzS : algebraMap A C i ^ n * z ∈ S := by
          rw [hz]
          exact S.mul_mem (hS _ hn) (S.pow_mem hb m)
        let j : S := ⟨algebraMap A C i, hS i hiP⟩
        let y : S := ⟨algebraMap A C i ^ n * z, hzS⟩
        have hj : j ∈ 𝔞 := Ideal.subset_span ⟨i, hi, rfl⟩
        refine ⟨k + n, monomial k (j ^ k * y),
          reesAlgebra.monomial_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hj k)), ?_⟩
        rw [coe_mapRingHom, map_monomial]
        change monomial k (algebraMap A C i ^ k * (algebraMap A C i ^ n * z)) = _
        rw [← mul_assoc, ← pow_add, ← C_mul_monomial, map_pow]
        rfl
    obtain ⟨Γ₀, _, w, hw, hw1, -⟩ := P.exists_valuation_of_not_isIntegral g T hgT hC hz
    refine h ⟨ValuativeRel.ofValuation (w.comap g), hw, fun c hc => ?_⟩ ?_
    · change w (g c) ≤ w (g 1)
      rw [map_one, map_one]
      exact hw1 _ (hgT c hc)
    · change w (g 1) ≤ w (g a)
      have h2 : g a * Polynomial.C b = g 1 := by
        rw [RingHom.comp_apply, ← C_mul, hab, map_one, map_one]
      rw [← h2, map_mul]
      exact mul_le_of_le_one_right zero_le (hw1 _ (hT b hb))
  have hSa : ∀ s ∈ S, ∃ m : ℕ, ∃ e ∈ P.plus, algebraMap A C e = algebraMap A C a ^ m * s := by
    intro s hs
    induction hs using Subring.closure_induction with
    | mem s hs =>
      rcases hs with ⟨c, hc, rfl⟩ | rfl
      · exact ⟨0, c, hc, by rw [pow_zero, one_mul]⟩
      · exact ⟨1, 1, P.plus.one_mem, by rw [pow_one, hab, map_one]⟩
    | zero => exact ⟨0, 0, P.plus.zero_mem, by rw [map_zero, mul_zero]⟩
    | one => exact ⟨0, 1, P.plus.one_mem, by rw [map_one, pow_zero, mul_one]⟩
    | add s t _ _ hs ht =>
      obtain ⟨m, e, he, hme⟩ := hs
      obtain ⟨n, f, hf, hnf⟩ := ht
      refine ⟨m + n, a ^ n * e + a ^ m * f, P.plus.add_mem (P.plus.mul_mem (P.plus.pow_mem ha n) he)
        (P.plus.mul_mem (P.plus.pow_mem ha m) hf), ?_⟩
      rw [map_add, map_mul, map_mul, hme, hnf, map_pow, map_pow]
      ring
    | neg s _ hs =>
      obtain ⟨m, e, he, hme⟩ := hs
      exact ⟨m, -e, P.plus.neg_mem he, by rw [map_neg, hme, mul_neg]⟩
    | mul s t _ _ hs ht =>
      obtain ⟨m, e, he, hme⟩ := hs
      obtain ⟨n, f, hf, hnf⟩ := ht
      refine ⟨m + n, e * f, P.plus.mul_mem he hf, ?_⟩
      rw [map_mul, hme, hnf]
      ring
  have h𝔞 : ∀ s ∈ 𝔞, ∃ (n : ℕ) (t : A), IsTopologicallyNilpotent t ∧
      algebraMap A C t = algebraMap A C a ^ n * s := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, hi, his⟩ := hs
      exact ⟨0, i, hi, by rw [pow_zero, one_mul, his]⟩
    | zero => exact ⟨0, 0, .zero, by rw [map_zero, ZeroMemClass.coe_zero, mul_zero]⟩
    | add s t _ _ hs ht =>
      obtain ⟨m, e, he, hme⟩ := hs
      obtain ⟨n, f, hf, hnf⟩ := ht
      refine ⟨m + n, e * a ^ n + f * a ^ m, isTopologicallyNilpotent_add P
        (isTopologicallyNilpotent_mul he (hbd (P.plus.pow_mem ha n)))
        (isTopologicallyNilpotent_mul hf (hbd (P.plus.pow_mem ha m))), ?_⟩
      rw [map_add, map_mul, map_mul, hme, hnf, map_pow, map_pow, Subring.coe_add]
      ring
    | smul c s _ hs =>
      obtain ⟨m, e, he, hme⟩ := hSa c c.2
      obtain ⟨n, f, hf, hnf⟩ := hs
      refine ⟨m + n, f * e, isTopologicallyNilpotent_mul hf (hbd he), ?_⟩
      rw [map_mul, hme, hnf, smul_eq_mul, Subring.coe_mul]
      ring
  obtain ⟨n, t, ht, hnt⟩ := h𝔞 1 (h1 ▸ Submodule.mem_top)
  rw [Subring.coe_one, mul_one, ← map_pow] at hnt
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) C).1 hnt
  refine isTopologicallyNilpotent_of_pow (hbd ha) (k := m + n) ?_
  rw [pow_add]
  change a ^ m * t = a ^ m * a ^ n at hm
  rw [← hm, mul_comm]
  exact isTopologicallyNilpotent_mul ht (hbd (P.plus.pow_mem ha m))

/-- **Over a uniform ring continuity is automatic.** Let `(A, A⁺)` and `(B, B⁺)` be Huber pairs, `A`
uniform, and `ρ : B → A` a ring homomorphism such that the pullback along `ρ` of every point of
`Spa(A, A⁺)` is a point of `Spa(B, B⁺)`. Then `ρ` is continuous. -/
theorem continuous_of_forall_exists_comap {B : Type v} [CommRing B] [TopologicalSpace B]
    (hA : IsUniformHuberRing A) (P : HuberPair A) (Q : HuberPair B) (ρ : B →+* A)
    (h : ∀ x : Spa P, ∃ y : Spa Q, ∀ a b : B, y.1.vle a b ↔ x.1.vle (ρ a) (ρ b)) :
    Continuous ρ := by
  have := P.isHuberRing
  have := Q.isHuberRing
  have hplus : ∀ b ∈ Q.plus, ρ b ∈ powerBounded A := fun b hb =>
    P.isRingOfIntegralElements.2.2 ((P.mem_plus_iff _).2 fun x => by
      obtain ⟨y, hy⟩ := h x
      have h1 := (hy b 1).1 (y.2.2 b hb)
      rwa [map_one] at h1)
  have hnil : ∀ b : B, IsTopologicallyNilpotent b → IsTopologicallyNilpotent (ρ b) := fun b hb =>
    (isTopologicallyNilpotent_iff P).2 fun x hx => by
      obtain ⟨y, hy⟩ := h x
      refine (isTopologicallyNilpotent_iff Q).1 hb y ((hy 1 b).2 ?_)
      rwa [map_one]
  obtain ⟨B₀, hB₀, J, hJ, hJB⟩ := Q.isHuberRing.exists_isRingOfDefinition
  refine continuous_of_continuousAt_zero ρ fun U hU => ?_
  rw [map_zero] at hU
  obtain ⟨G, hG, hGU⟩ := P.isHuberRing.exists_addSubgroup_subset hU
  obtain ⟨V, hV, hVG⟩ := hA.isBounded_powerBounded G (hG.mem_nhds G.zero_mem)
  let H : Ideal B₀ :=
    { carrier := {t | ∀ s ∈ J, ρ ((t * s : B₀) : B) ∈ G}
      add_mem' := fun {t t'} ht ht' s hs => by
        rw [add_mul, Subring.coe_add, map_add]
        exact G.add_mem (ht s hs) (ht' s hs)
      zero_mem' := fun s _ => by
        rw [zero_mul, Subring.coe_zero, map_zero]
        exact G.zero_mem
      smul_mem' := fun c t ht s hs => by
        rw [smul_eq_mul, mul_comm c t, mul_assoc]
        exact ht _ (J.mul_mem_left c hs) }
  have hJH : J ≤ H.radical := fun j hj => by
    obtain ⟨n, hn⟩ := (hnil _ (hJB.isTopologicallyNilpotent_coe hj)).exists_pow_mem_of_mem_nhds hV
    refine ⟨n, fun s hs => ?_⟩
    rw [Subring.coe_mul, map_mul, Subring.coe_pow, map_pow]
    exact hVG _ hn _ (hplus _ (Q.mem_plus_of_isTopologicallyNilpotent
      (hJB.isTopologicallyNilpotent_coe hs)))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJH hJ
  have hmem : ∀ t ∈ J ^ (n + 1), ρ (t : B) ∈ G := by
    intro t ht
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun x hx y hy => hn hx y hy) fun x y hx hy => ?_
    rw [Subring.coe_add, map_add]
    exact G.add_mem hx hy
  have hJ0 : Subtype.val '' ((J ^ (n + 1) : Ideal B₀) : Set B₀) ∈ 𝓝 (0 : B) :=
    (hB₀.isOpenMap_subtype_val _ ((isAdic_iff.1 hJB).1 (n + 1))).mem_nhds
      ⟨0, Ideal.zero_mem _, rfl⟩
  refine Filter.mem_map.2 (Filter.mem_of_superset hJ0 ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact hGU (hmem t ht)

/-- Two uniform topologies on a ring for which the same valuations are points of the adic spectrum
are equal. -/
theorem topologicalSpace_eq_of_range_eq {R : Type u} [CommRing R] {t₁ t₂ : TopologicalSpace R}
    (h₁ : @IsUniformHuberRing R _ t₁) (h₂ : @IsUniformHuberRing R _ t₂)
    (P₁ : @HuberPair R _ t₁) (P₂ : @HuberPair R _ t₂)
    (h : Set.range (fun x : @Spa R _ t₁ P₁ => x.1) = Set.range fun x : @Spa R _ t₂ P₂ => x.1) :
    t₁ = t₂ := by
  refine le_antisymm (continuous_id_iff_le.1 ?_) (continuous_id_iff_le.1 ?_)
  · refine @continuous_of_forall_exists_comap R _ t₂ R _ t₁ h₂ P₂ P₁ (RingHom.id R) fun x => ?_
    obtain ⟨y, hy⟩ := h.ge ⟨x, rfl⟩
    exact ⟨y, fun a b => by rw [show y.1 = x.1 from hy]; rfl⟩
  · refine @continuous_of_forall_exists_comap R _ t₁ R _ t₂ h₁ P₁ P₂ (RingHom.id R) fun x => ?_
    obtain ⟨y, hy⟩ := h.le ⟨x, rfl⟩
    exact ⟨y, fun a b => by rw [show y.1 = x.1 from hy]; rfl⟩

end ComplementaryLemmas
