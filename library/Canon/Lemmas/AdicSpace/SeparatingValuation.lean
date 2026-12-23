import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-!
# Valuations that separate an element from the integral ones

Elements that are not integral over a subring are separated from it by a valuation, which is made
continuous by cutting off its small values. So for every Huber pair `(A, A⁺)` the elements of `A⁺`
are the elements `a` of `A` with `|a(x)| ≤ 1` at every point `x` of `Spa(A, A⁺)`.

* `Subring.exists_valuationSubring_of_not_isIntegral`: the separating valuation.
* `Valuation.cutOff`: a valuation with its infinitely small values replaced by `0`.
* `HuberPair.exists_valuation_of_not_isIntegral`: the continuous separating valuation.
* `HuberPair.mem_plus_iff`: the description of `A⁺`.
-/

noncomputable section

open Polynomial TopologicalSpace Topology

universe u

/-- An element `a` that is not integral over the subring `S` is mapped outside some valuation
subring of a field that contains the image of `S`. -/
theorem Subring.exists_valuationSubring_of_not_isIntegral {R : Type u} [CommRing R]
    (S : Subring R) {a : R} (ha : ¬ IsIntegral S a) :
    ∃ (K : Type u) (_ : Field K) (φ : R →+* K) (V : ValuationSubring K),
      (∀ s ∈ S, φ s ∈ V) ∧ φ a ∉ V := by
  let L := Localization.Away a
  let x : L := IsLocalization.Away.invSelf a
  have hax : algebraMap R L a * x = 1 := IsLocalization.Away.mul_invSelf a
  let _ : Invertible x := invertibleOfLeftInverse x (algebraMap R L a) hax
  let T : Subalgebra S L := Algebra.adjoin S {x}
  let ξ : T := ⟨x, Algebra.subset_adjoin rfl⟩
  have hξ : Ideal.span {ξ} ≠ ⊤ := fun h => ha <| by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨1, monic_one, Subsingleton.elim _ _⟩
    obtain ⟨p, hp, hpa⟩ :=
      Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top x (⊥ : Ideal S)
        bot_ne_top (top_unique (h.ge.trans le_sup_right))
    have hinv : ⅟x = algebraMap R L a := rfl
    rw [hinv, aeval_algebraMap_apply] at hpa
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers a) L (aeval a p)).1 hpa
    refine ⟨X ^ n * p, (monic_X_pow n).mul ?_, ?_⟩
    · simpa [Monic, sub_eq_zero] using hp
    · rw [← aeval_def, map_mul, map_pow, aeval_X]
      exact hn
  obtain ⟨m, hm, hξm⟩ := Ideal.exists_le_maximal _ hξ
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal T) ≤ m)
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := T.val.toRingHom) Subtype.val_injective q hq
  let K := FractionRing (L ⧸ Q)
  let ψ : L →+* K := (algebraMap (L ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  let ψT : T →+* K := ψ.comp T.val.toRingHom
  have hker : RingHom.ker ψT.rangeRestrict = q := by
    ext z
    rw [← hQq, RingHom.mem_ker, Ideal.mem_comap, ← Subtype.coe_inj]
    change ψ z.1 = 0 ↔ _
    rw [RingHom.comp_apply, ← map_zero (algebraMap (L ⧸ Q) K),
      (IsFractionRing.injective _ _).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hI : m.map ψT.rangeRestrict ≠ ⊤ := fun h => hm.ne_top <| by
    have := congrArg (Ideal.comap ψT.rangeRestrict) h
    rw [Ideal.comap_map_of_surjective _ ψT.rangeRestrict_surjective, Ideal.comap_top,
      ← RingHom.ker_eq_comap_bot, hker, sup_of_le_left hqm] at this
    exact this
  obtain ⟨V, hV, hVm⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨K, inferInstance, ψ.comp (algebraMap R L), V, fun s hs => ?_, fun haV => ?_⟩
  · exact hV ⟨algebraMap S T ⟨s, hs⟩, rfl⟩
  · have hlt : V.valuation (ψ x) < 1 := V.mem_nonunits_iff.1
      (hVm ⟨_, Ideal.mem_map_of_mem _ (hξm (Ideal.subset_span rfl)), rfl⟩)
    have hle : V.valuation (ψ (algebraMap R L a)) ≤ 1 := (V.valuation_le_one_iff _).2 haV
    have := mul_lt_one_of_nonneg_of_lt_one_right hle zero_le hlt
    rw [← map_mul, ← map_mul, hax, map_one, map_one] at this
    exact lt_irrefl _ this

namespace Valuation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]

open Classical in
/-- A valuation `v` cut off at the powers of `δ`: the values smaller than every power of `δ` are
replaced by `0`. When the values of `v` are bounded by the inverse powers of `δ`, this is a
valuation. -/
def cutOff (v : Valuation R Γ₀) (δ : Γ₀) (h : ∀ c, ∃ n : ℕ, δ ^ n * v c ≤ 1) :
    Valuation R Γ₀ where
  toFun c := if ∃ n : ℕ, δ ^ n ≤ v c then v c else 0
  map_zero' := by simp
  map_one' := if_pos ⟨0, by simp⟩ |>.trans (map_one v)
  map_mul' a b := by
    have key : ∀ a b : R, (∃ n : ℕ, δ ^ n ≤ v (a * b)) → ∃ n : ℕ, δ ^ n ≤ v a := by
      rintro a b ⟨n, hn⟩
      obtain ⟨m, hm⟩ := h b
      refine ⟨m + n, ?_⟩
      calc δ ^ (m + n) = δ ^ m * δ ^ n := pow_add _ _ _
        _ ≤ δ ^ m * v (a * b) := mul_le_mul_right hn _
        _ = v a * (δ ^ m * v b) := by rw [map_mul, mul_left_comm]
        _ ≤ v a * 1 := mul_le_mul_right hm _
        _ = v a := mul_one _
    by_cases ha : ∃ n : ℕ, δ ^ n ≤ v a
    · by_cases hb : ∃ n : ℕ, δ ^ n ≤ v b
      · have hab : ∃ n : ℕ, δ ^ n ≤ v (a * b) := by
          obtain ⟨n, hn⟩ := ha
          obtain ⟨m, hm⟩ := hb
          refine ⟨n + m, ?_⟩
          rw [pow_add, map_mul]
          exact mul_le_mul' hn hm
        rw [if_pos ha, if_pos hb, if_pos hab, map_mul]
      · rw [if_neg hb, mul_zero, if_neg]
        exact fun hab => hb (key b a (by rwa [mul_comm]))
    · rw [if_neg ha, zero_mul, if_neg]
      exact fun hab => ha (key a b hab)
  map_add_le_max' a b := by
    by_cases hab : ∃ n : ℕ, δ ^ n ≤ v (a + b)
    · rw [if_pos hab]
      obtain ⟨n, hn⟩ := hab
      have hmax := v.map_add a b
      rcases le_total (v a) (v b) with hle | hle
      · rw [max_eq_right hle] at hmax
        rw [if_pos (⟨n, hn.trans hmax⟩ : ∃ n : ℕ, δ ^ n ≤ v b)]
        exact hmax.trans (le_max_right _ _)
      · rw [max_eq_left hle] at hmax
        rw [if_pos (⟨n, hn.trans hmax⟩ : ∃ n : ℕ, δ ^ n ≤ v a)]
        exact hmax.trans (le_max_left _ _)
    · rw [if_neg hab]
      exact zero_le

variable {v : Valuation R Γ₀} {δ : Γ₀} {h : ∀ c, ∃ n : ℕ, δ ^ n * v c ≤ 1}

/-- A value that is at least a power of `δ` is kept. -/
theorem cutOff_of_le {c : R} {n : ℕ} (hc : δ ^ n ≤ v c) : v.cutOff δ h c = v c :=
  if_pos ⟨n, hc⟩

/-- Cutting off makes no value larger. -/
theorem cutOff_le (c : R) : v.cutOff δ h c ≤ v c := by
  classical
  change (if ∃ n : ℕ, δ ^ n ≤ v c then v c else 0) ≤ v c
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- A value that is not `0` after cutting off is at least a power of `δ`. -/
theorem exists_le_of_cutOff_ne_zero {c : R} (hc : v.cutOff δ h c ≠ 0) : ∃ n : ℕ, δ ^ n ≤ v c := by
  classical
  by_contra hn
  exact hc (if_neg hn)

end Valuation

/-- The elements of an ideal of definition of a subring are topologically nilpotent in the
ring. -/
theorem IsAdic.isTopologicallyNilpotent_coe {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {A₀ : Subring A} {I : Ideal A₀} (hI : IsAdic I) {i : A₀} (hi : i ∈ I) :
    IsTopologicallyNilpotent (i : A) := by
  have h0 : IsTopologicallyNilpotent i := by
    refine Filter.tendsto_def.2 fun s hs => ?_
    obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 s hs
    exact Filter.mem_atTop_sets.2 ⟨n, fun m hm =>
      hn (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hi m))⟩
  exact (continuous_subtype_val.tendsto (0 : A₀)).comp h0

namespace HuberPair

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The topologically nilpotent elements lie in `A⁺`. -/
theorem mem_plus_of_isTopologicallyNilpotent (P : HuberPair A) {a : A}
    (ha : IsTopologicallyNilpotent a) : a ∈ P.plus := by
  have h0 : (P.plus : Set A) ∈ 𝓝 (0 : A) := P.isRingOfIntegralElements.1.mem_nhds P.plus.zero_mem
  obtain ⟨n, hn⟩ := (ha.eventually h0).exists_forall_of_atTop
  exact Subring.isIntegrallyClosedIn_iff.1 P.isRingOfIntegralElements.2.1
    (IsIntegral.of_pow (Nat.succ_pos n) (isIntegral_algebraMap (R := P.plus) (A := A)
      (x := ⟨a ^ (n + 1), hn _ (Nat.le_succ n)⟩)))

/-- Let `C` be a ring over `A` and `S` a subring of `C` that contains the image of `A⁺`, such that
every element of `C` comes to lie in `S` when multiplied by a high power of a topologically
nilpotent element of `A`. An element `z` of `C` that is not integral over `S` has a value larger
than `1` for a valuation of `C` that is at most `1` on `S` and whose restriction to `A` is a point
of `Spa(A, A⁺)`. -/
theorem exists_valuation_of_not_isIntegral (P : HuberPair A) {C : Type u} [CommRing C]
    (g : A →+* C) (S : Subring C) (hS : ∀ a ∈ P.plus, g a ∈ S)
    (hC : ∀ (i : A) (c : C), IsTopologicallyNilpotent i → ∃ n : ℕ, g i ^ n * c ∈ S)
    {z : C} (hz : ¬ IsIntegral S z) :
    ∃ (Γ₀ : Type u) (_ : LinearOrderedCommGroupWithZero Γ₀) (w : Valuation C Γ₀),
      (ValuativeRel.ofValuation (w.comap g)).IsContinuous ∧ (∀ c ∈ S, w c ≤ 1) ∧ 1 < w z := by
  obtain ⟨K, _, φ, V, hV, hzV⟩ := S.exists_valuationSubring_of_not_isIntegral hz
  let v : Valuation C V.ValueGroup := V.valuation.comap φ
  have hv1 : ∀ c ∈ S, v c ≤ 1 := fun c hc => (V.valuation_le_one_iff _).2 (hV c hc)
  have hvz : 1 < v z := not_le.1 fun h => hzV ((V.valuation_le_one_iff _).1 h)
  have hnil : ∀ i : A, IsTopologicallyNilpotent i → v (g i) < 1 := by
    intro i hi
    obtain ⟨n, hn⟩ := hC i z hi
    have h1 := hv1 _ hn
    rw [map_mul, map_pow] at h1
    by_contra h2
    have h3 : 1 ≤ v (g i) ^ n := one_le_pow₀ (not_lt.1 h2)
    exact absurd (h1.trans' (mul_le_mul_left h3 _)) (by rw [one_mul]; exact not_le.2 hvz)
  classical
  have := P.isHuberRing
  obtain ⟨A₀, hA₀, I, ⟨G, hG⟩, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
  obtain ⟨hIo, hIn⟩ := isAdic_iff.1 hI
  have hIt : ∀ i ∈ I, IsTopologicallyNilpotent (i : A) := fun i hi =>
    hI.isTopologicallyNilpotent_coe hi
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (insert 0 G) (fun i => v (g (i : A)))
    (Finset.insert_nonempty _ _)
  have hi₀I : i₀ ∈ I := by
    rcases Finset.mem_insert.1 hi₀ with rfl | h
    · exact I.zero_mem
    · exact hG ▸ Ideal.subset_span h
  set δ := v (g (i₀ : A)) with hδ
  have hδ1 : δ < 1 := hnil _ (hIt i₀ hi₀I)
  have hbd : ∀ c, ∃ n : ℕ, δ ^ n * v c ≤ 1 := fun c => by
    obtain ⟨n, hn⟩ := hC i₀ c (hIt i₀ hi₀I)
    refine ⟨n, ?_⟩
    have := hv1 _ hn
    rwa [map_mul, map_pow] at this
  have hpow : ∀ n : ℕ, ∀ i ∈ I ^ (n + 1), v (g (i : A)) ≤ δ ^ n := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [zero_add, pow_one] at hi
      rw [pow_zero]
      exact hv1 _ (hS _ (P.mem_plus_of_isTopologicallyNilpotent (hIt i hi)))
    | succ n ih =>
      have h1 : ∀ a ∈ I, ∀ b ∈ I ^ (n + 1), v (g ((a * b : A₀) : A)) ≤ δ ^ (n + 1) := by
        intro a ha
        rw [← hG] at ha
        induction ha using Submodule.span_induction with
        | mem a ha =>
          intro b hb
          rw [Subring.coe_mul, map_mul, map_mul, pow_succ']
          exact mul_le_mul' (hmax a (Finset.mem_insert_of_mem ha)) (ih b hb)
        | zero =>
          intro b _
          rw [zero_mul, Subring.coe_zero, map_zero, map_zero]
          exact zero_le
        | add a a' _ _ h h' =>
          intro b hb
          rw [add_mul, Subring.coe_add, map_add]
          exact (v.map_add _ _).trans (max_le (h b hb) (h' b hb))
        | smul c a _ h =>
          intro b hb
          rw [smul_eq_mul, mul_comm c a, mul_assoc]
          exact h _ (Ideal.mul_mem_left _ c hb)
      intro i hi
      rw [pow_succ'] at hi
      refine Submodule.mul_induction_on hi h1 fun a b ha hb => ?_
      rw [Subring.coe_add, map_add]
      exact (v.map_add _ _).trans (max_le ha hb)
  refine ⟨V.ValueGroup, inferInstance, v.cutOff δ hbd, fun b => isOpen_iff_mem_nhds.2 ?_,
    fun c hc => (Valuation.cutOff_le c).trans (hv1 c hc), ?_⟩
  · intro a ha
    have hab : v.cutOff δ hbd (g a) < v.cutOff δ hbd (g b) := not_le.1 ha
    have hb0 : 0 < v (g b) := (zero_le.trans_lt hab).trans_le (Valuation.cutOff_le _)
    obtain ⟨n, hn⟩ := Valuation.exists_le_of_cutOff_ne_zero (zero_le.trans_lt hab).ne'
    have hU : ((↑) '' ((I ^ (n + 2) : Ideal A₀) : Set A₀) : Set A) ∈ 𝓝 (0 : A) :=
      (hA₀.isOpenMap_subtype_val _ (hIo _)).mem_nhds ⟨0, Ideal.zero_mem _, rfl⟩
    have hsub : Filter.Tendsto (fun y : A => y - a) (𝓝 a) (𝓝 0) := by
      have := (continuous_sub_right a).tendsto a
      rwa [sub_self] at this
    filter_upwards [hsub hU] with y hy
    obtain ⟨i, hi, hiy⟩ := hy
    replace hiy : (i : A) = y - a := hiy
    have hi1 : v (g (i : A)) < v (g b) := by
      refine (hpow (n + 1) i hi).trans_lt ?_
      rw [pow_succ]
      exact (mul_le_mul_left hn δ).trans_lt (mul_lt_of_lt_one_right hb0 hδ1)
    refine not_le.2 ?_
    change v.cutOff δ hbd (g y) < v.cutOff δ hbd (g b)
    rw [← sub_add_cancel y a, ← hiy, map_add]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hab)
    rw [Valuation.cutOff_of_le hn]
    exact (Valuation.cutOff_le _).trans_lt hi1
  · rw [Valuation.cutOff_of_le (n := 0) (by rw [pow_zero]; exact hvz.le)]
    exact hvz

/-- An element of `A` lies in `A⁺` exactly when `|a(x)| ≤ 1` at every point of `Spa(A, A⁺)`. -/
theorem mem_plus_iff (P : HuberPair A) (a : A) : a ∈ P.plus ↔ ∀ x : Spa P, x.1.vle a 1 := by
  refine ⟨fun ha x => x.2.2 a ha, fun h => ?_⟩
  have := P.isHuberRing
  by_contra ha
  have hC : ∀ i c : A, IsTopologicallyNilpotent i →
      ∃ n : ℕ, RingHom.id A i ^ n * c ∈ P.plus := by
    intro i c hi
    have h1 : Filter.Tendsto (fun n : ℕ => i ^ n * c) Filter.atTop (𝓝 (0 * c)) := hi.mul_const c
    rw [zero_mul] at h1
    exact (h1.eventually (P.isRingOfIntegralElements.1.mem_nhds P.plus.zero_mem)).exists
  obtain ⟨Γ₀, _, w, hw, hw1, hwa⟩ := P.exists_valuation_of_not_isIntegral (RingHom.id A) P.plus
    (fun _ hb => hb) hC fun hint =>
      ha (Subring.isIntegrallyClosedIn_iff.1 P.isRingOfIntegralElements.2.1 hint)
  have h1 : w a ≤ w 1 := h ⟨ValuativeRel.ofValuation (w.comap (RingHom.id A)), hw, fun b hb => by
    change w b ≤ w 1
    rw [map_one]
    exact hw1 b hb⟩
  rw [map_one] at h1
  exact absurd h1 (not_le.2 hwa)

end HuberPair

end
