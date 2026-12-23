import Canon.GarsideBaxter.CharacterLimit
import Canon.Lemmas.GarsideBaxter.Borel.SimpleObjects
import Canon.Lemmas.GarsideBaxter.Examples.CharacterTop
import Canon.Lemmas.GarsideBaxter.Examples.EvalPair
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.Prefundamental.Character
import Canon.Lemmas.GarsideBaxter.Prefundamental.Family
import Canon.Lemmas.GarsideBaxter.Prefundamental.TopWeight
import Canon.Lemmas.GarsideBaxter.Baxter.SlTwoRelation

/-!
# Tests for limits of normalised characters

* A limit is unique, and so is the weight to normalise by, which in category `O` is greatest
  exactly when it is the only maximal one.
* Copies of `[μ k]` are counted with multiplicity; with a second weight running off to `-∞` the
  limit is `1`, the early terms and uniformity in the weight playing no part; when the second
  weight takes a value for ever and leaves it for ever there is no limit.
* The weight to normalise by is forced: neither a weight the module lacks nor one that is not
  maximal will do, and a module with two ℓ-weights of maximal weight has no normalised character.
* Neither a weight that only bounds the others nor one of two incomparable maximal ones will do;
  the condition is at every index, and on objects of category `O` alone.
* The normalised characters of the Kirillov–Reshetikhin modules of `sl(2)` tend to the character
  of `L^+_b`, and such modules exist.
-/

namespace GarsideBaxter.CharacterLimitSanity

open QuantumGroup QuantumGroup.QuantumAffine SlTwoModels
open scoped ModuleCat

/-- A limit is unique. -/
theorem unique {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {V : ℕ → ModuleCat.{0} (borel C q)} {top : ℕ → I → ℂˣ} {χ χ' : (I → ℂˣ) → ℤ}
    (h : Borel.IsLimitOfNormalizedCharacters C q V top χ)
    (h' : Borel.IsLimitOfNormalizedCharacters C q V top χ') : χ = χ' :=
  funext fun ω => by
    obtain ⟨K, hK⟩ := h.2 ω
    obtain ⟨K', hK'⟩ := h'.2 ω
    exact (hK _ (le_max_left K K')).symm.trans (hK' _ (le_max_right K K'))

section general

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- In category `O` a weight is the greatest exactly when it is the only maximal one. -/
theorem greatest_iff_unique_maximal (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {V : ModuleCat.{0} (borel C q)} (hV : QuantumAffine.Borel.IsCategoryO C q V) (top : I → ℂˣ)
    (htop : QuantumAffine.Borel.weightSpace C q V top ≠ ⊥) :
    (∀ ω, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ → ω ∈ Borel.weightsBelow C q top) ↔
      ∀ ω, (QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ ∧
        ∀ ν, QuantumAffine.Borel.weightSpace C q V ν ≠ ⊥ → ω ∈ Borel.weightsBelow C q ν → ν = ω) ↔
        ω = top := by
  have hmem : ∀ ω μ : I → ℂˣ, ω ∈ Borel.weightsBelow C q μ ↔ Borel.Below C q ω μ := fun ω μ => by
    simp only [Borel.weightsBelow, Borel.Below, Set.mem_ofPred_eq, Borel.rootWeight_natCast,
      Finset.prod_inv_distrib]
    exact exists_congr fun n => ⟨fun h => by rw [h, inv_mul_cancel_right],
      fun h => by rw [h, mul_inv_cancel_right]⟩
  simp only [hmem]
  constructor
  · intro h ω
    constructor
    · rintro ⟨hω, hmax⟩
      exact (hmax top htop (h ω hω)).symm
    · rintro rfl
      exact ⟨htop, fun ν hν hle => (h ν hν).antisymm hC hq hle⟩
  · intro h ω hω
    induction hn : (Borel.finite_setOf_below hC hq hV ω).toFinset.card
      using Nat.strong_induction_on generalizing ω with
    | _ n ih =>
      by_cases hm : ∀ ν, QuantumAffine.Borel.weightSpace C q V ν ≠ ⊥ →
          Borel.Below C q ω ν → ν = ω
      · rw [(h ω).1 ⟨hω, hm⟩]
        exact Borel.Below.refl _
      push Not at hm
      obtain ⟨ν, hν, hle, hne⟩ := hm
      refine hle.trans (ih _ (hn ▸ Finset.card_lt_card ?_) ν hν rfl)
      refine Finset.ssubset_iff_subset_ne.2 ⟨Set.Finite.toFinset_subset_toFinset.2
        fun μ hμ => ⟨hle.trans hμ.1, hμ.2⟩, fun e => hne ?_⟩
      have := (Set.Finite.mem_toFinset (Borel.finite_setOf_below hC hq hV ω)).2
        ⟨Borel.Below.refl ω, hω⟩
      rw [← e, Set.Finite.mem_toFinset] at this
      exact (hle.antisymm hC hq this.1).symm

/-- The weights to normalise by are determined by the modules. -/
theorem top_unique (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
    {V : ℕ → ModuleCat.{0} (borel C q)} {top top' : ℕ → I → ℂˣ} {χ χ' : (I → ℂˣ) → ℤ}
    (h : Borel.IsLimitOfNormalizedCharacters C q V top χ)
    (h' : Borel.IsLimitOfNormalizedCharacters C q V top' χ') : top = top' := by
  have hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q := fun i m =>
    Borel.phi_mem_borel hC hind hq i m
  have wt : ∀ {t : ℕ → I → ℂˣ} {χ}, Borel.IsLimitOfNormalizedCharacters C q V t χ →
      ∀ k, QuantumAffine.Borel.weightSpace C q (V k) (t k) ≠ ⊥ := fun {t χ} h k hbot => by
    obtain ⟨hO, ⟨Ψ, ⟨hΨ, hc⟩, -⟩, -⟩ := h.1 k
    exact hΨ (eq_bot_iff.2 (le_trans ((QChar.lWeightSpace_eq_phiSpace hφ hO Ψ).le.trans
      (QChar.phiSpace_le_weightSpace hφ hO.1 hc)) hbot.le))
  funext k
  have hmem : ∀ ω μ : I → ℂˣ, ω ∈ Borel.weightsBelow C q μ → Borel.Below C q ω μ :=
    fun ω μ ⟨n, hn⟩ => ⟨n, by
      rw [hn, Borel.rootWeight_natCast, Finset.prod_inv_distrib, inv_mul_cancel_right]⟩
  exact (hmem _ _ ((h'.1 k).2.2 _ (wt h k))).antisymm hC hq (hmem _ _ ((h.1 k).2.2 _ (wt h' k)))

end general

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q)

open Classical in
/-- Multiplicities are counted: `m + 1` copies of `[μ k]`, normalised at `μ k`, tend to `m + 1` at
the trivial weight and `0` elsewhere. -/
theorem copies (μ : ℕ → ℂˣ) (m : ℕ) :
    Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun k => charSum hq fun _ : Fin (m + 1) => μ k) (fun k _ => μ k)
      (fun ω => if ω 0 = 1 then ((m + 1 : ℕ) : ℤ) else 0) :=
  ⟨fun k => charSum_top hq _ (μ k) (fun _ => ⟨0, by simp⟩) ⟨0, rfl⟩, fun ω => ⟨0, fun k _ => by
    simp [copies_character (SlTwo.qPow_sub_inv_ne_zero hq) (μ k) (m + 1), mul_eq_left]⟩⟩

open Classical in
/-- Not uniformly in the weight: with a second weight running off to `-∞` the limit is `1`. -/
theorem escape :
    Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q (fun k => charSum hq (pair q k))
      (fun _ => 1) (fun ω => if ω 0 = 1 then 1 else 0) := by
  refine ⟨fun k => pair_top hq k, fun ω => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ k ≥ K,
      ω 0 ≠ qPow CartanDatum.slTwo q 0 ^ (-2 * ((k + 1 : ℕ) : ℤ)) := by
    by_cases h : ∃ n : ℕ, ω 0 = qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ))
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, fun k hk e => by have := power_injective hq (hn.symm.trans e); omega⟩
    · exact ⟨0, fun k _ e => h ⟨_, e⟩⟩
  refine ⟨K, fun k hk => ?_⟩
  beta_reduce
  rw [one_mul]
  have hc := diag_character (SlTwo.qPow_sub_inv_ne_zero hq) (pair q k) (pair_injective hq k)
  split_ifs with h
  · rw [show ω = fun _ => pair q k 0 from funext fun i => by rw [Fin.eq_zero i]; simp [pair, h]]
    exact hc.1 0
  · refine hc.2 ω fun p => ?_
    fin_cases p
    · simpa [pair] using h
    · simpa [pair] using hK k hk

/-- Without a common eventual value there is no limit: here the second weight takes a value for
ever and leaves it for ever. -/
theorem no_limit (n : ℕ → ℕ) {a : ℕ} (hmet : ∀ K, ∃ k ≥ K, n k = a)
    (hleft : ∀ K, ∃ k ≥ K, n k ≠ a) (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun k => charSum hq (pair q (n k))) (fun _ => 1) χ := fun h => by
  have hc := fun k : ℕ =>
    diag_character (SlTwo.qPow_sub_inv_ne_zero hq) (pair q (n k)) (pair_injective hq (n k))
  obtain ⟨K, hK⟩ := h.2 fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * ((a + 1 : ℕ) : ℤ))
  obtain ⟨k, hk, rfl⟩ := hmet K
  obtain ⟨l, hl, hla⟩ := hleft K
  have hz := hK l hl
  have ho := hK k hk
  rw [one_mul] at hz ho
  have h1 : Borel.character CartanDatum.slTwo q (charSum hq (pair q (n k)))
      (fun _ => qPow CartanDatum.slTwo q 0 ^ (-2 * ((n k + 1 : ℕ) : ℤ))) = 1 := by
    simpa [pair] using (hc k).1 1
  rw [h1] at ho
  rw [(hc l).2 _ fun p e => ?_, ← ho] at hz
  · exact zero_ne_one hz
  · have := power_injective hq e
    fin_cases p <;> simp at this
    exact hla this.symm

/-- The normalising weight is forced: `[q²]` has no normalised character at `1`, where it has no
weight, and neither has the module of the weights `1`, `q⁻²` at `q⁻²`, which is not the maximal
one. -/
theorem wrong_top (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
        (fun _ => charSum hq fun _ : Fin 1 => q ^ 2) (fun _ => 1) χ ∧
      ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
        (fun _ => charSum hq (pair q 0)) (fun _ _ => pair q 0 1) χ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hO, ⟨Ψ, ⟨hΨ, hc⟩, -⟩, -⟩ := h.1 0
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hΨ
    rw [QChar.lWeightSpace_eq_phiSpace (phi_mem hq) hO] at hu
    have hw := QChar.phiSpace_le_weightSpace (phi_mem hq) hO.1 (ω := 1) hc hu
    obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq)
      fun _ : Fin 1 => q ^ 2)).surjective u
    obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 fun e : f = 0 => hu0 (by rw [e, map_zero])
    exact hq (isOfFinOrder_iff_pow_eq_one.2
      ⟨2, two_pos, eq_of_mem_weightSpace _ _ hw hp⟩)
  · obtain ⟨-, -, hb⟩ := h.1 0
    obtain ⟨n, hn⟩ := hb (fun _ => pair q 0 0) ((Submodule.ne_bot_iff _).2
      ⟨_, single_mem_weightSpace _ (pair q 0) 0 1,
        (LinearEquiv.map_eq_zero_iff _).not.2 (by simp)⟩)
    have e := congrFun hn 0
    simp only [QuantumAffine.Borel.weightCharacter, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
      Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag, pair, SlTwoModels.qPow_slTwo] at e
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add] at e
    have := injective_zpow_iff_not_isOfFinOrder.2 hq e
    simp at this
    omega

/-- Two ℓ-weights of the top weight: the sum of the evaluation modules at `a` and `b ≠ a` has no
normalised character at `q`. -/
theorem two_top {a b : ℂˣ} (hab : a ≠ b) (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun _ => ModuleCat.of _ (evalBorelModule hq a × evalBorelModule hq b)) (fun _ _ => q) χ := by
  intro h
  obtain ⟨hO, ⟨Ψ, -, huniq⟩, -⟩ := h.1 0
  have htop : ∀ (c : ℂˣ) (ι : evalBorelModule hq c →ₗ[borel CartanDatum.slTwo q]
      evalBorelModule hq a × evalBorelModule hq b), Function.Injective ι →
      evalTopSeries q c = Ψ := fun c ι hι => by
    refine huniq _ ⟨?_, fun i => evalTopSeries_constantCoeff c i⟩
    rw [QChar.lWeightSpace_eq_phiSpace (phi_mem hq) hO]
    refine (Submodule.ne_bot_iff _).2 ⟨ι (evalVector hq c ![1, 0]),
      (Submodule.mem_iInf _).2 fun x => ?_, fun e => ?_⟩
    · rw [QChar.phiPlus_eq (phi_mem hq) x]
      refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_)
      change (_ : borel CartanDatum.slTwo q) • ι _ = _
      rw [← map_smul, ← LinearMap.map_smul_of_tower]
      refine congrArg ι ?_
      rw [QChar.phiBorel, RepModule.smul_toCat, evalHom_phi, ← map_smul]
      refine congrArg _ (funext fun p => ?_)
      fin_cases p <;> simp [evalTopSeries]
    · simpa using congrFun ((evalVector hq c).map_eq_zero_iff.1 (hι (e.trans (map_zero ι).symm))) 0
  have e := (htop a (LinearMap.inl _ _ _) LinearMap.inl_injective).trans
    (htop b (LinearMap.inr _ _ _) LinearMap.inr_injective).symm
  have e1 := congrArg (PowerSeries.coeff 1) (congrFun e 0)
  have hv := SlTwo.qPow_sub_inv_ne_zero hq
  rw [SlTwoModels.qPow_slTwo] at hv
  simp [evalTopSeries, evalCoeff] at e1
  exact hab (Units.ext (e1.resolve_right (by simpa [Units.val_inv_eq_inv_val] using hv)))

/-- The normalising weight is that of an ℓ-weight, not just a bound: `[q⁻²]` has no normalised
character at `1`. -/
theorem not_bound (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun _ => charSum hq fun _ : Fin 1 => pair q 0 1) (fun _ => 1) χ := fun h => by
  obtain ⟨hO, ⟨Ψ, ⟨hΨ, hc⟩, -⟩, -⟩ := h.1 0
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hΨ
  rw [QChar.lWeightSpace_eq_phiSpace (phi_mem hq) hO] at hu
  have hw := QChar.phiSpace_le_weightSpace (phi_mem hq) hO.1 (ω := 1) hc hu
  obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq)
    fun _ : Fin 1 => pair q 0 1)).surjective u
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 fun e : f = 0 => hu0 (by rw [e, map_zero])
  exact (pair_injective hq 0).ne (show (1 : Fin 2) ≠ 0 by decide)
    ((eq_of_mem_weightSpace _ _ hw hp).trans (by simp [pair]))

/-- The normalised character is asked for at each index: here it is lacking at `k₀` alone. -/
theorem every_index (k₀ : ℕ) (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun _ => charSum hq fun _ : Fin 1 => q ^ 2) (fun k _ => if k = k₀ then 1 else q ^ 2) χ :=
  fun h => by
  obtain ⟨-, -, hb⟩ := h.1 k₀
  obtain ⟨n, hn⟩ := hb (fun _ => q ^ 2) ((Submodule.ne_bot_iff _).2
    ⟨_, single_mem_weightSpace _ (fun _ : Fin 1 => q ^ 2) 0 1,
      (LinearEquiv.map_eq_zero_iff _).not.2 (by simp)⟩)
  have e := congrFun hn 0
  simp only [QuantumAffine.Borel.weightCharacter, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
    Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag, SlTwoModels.qPow_slTwo, if_pos, one_mul] at e
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg] at e
  have := injective_zpow_iff_not_isOfFinOrder.2 hq e
  simp at this
  omega

/-- Every weight is below the normalising one: the incomparable weights `1` and `q` leave no
normalised character at `1`. -/
theorem two_maximal (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun _ => charSum hq ![1, q]) (fun _ => 1) χ := fun h => by
  obtain ⟨-, -, hb⟩ := h.1 0
  obtain ⟨n, hn⟩ := hb (fun _ => q) ((Submodule.ne_bot_iff _).2
    ⟨_, single_mem_weightSpace _ (![1, q] : Fin 2 → ℂˣ) 1 1,
      (LinearEquiv.map_eq_zero_iff _).not.2 (by simp)⟩)
  have e := congrFun hn 0
  simp only [QuantumAffine.Borel.weightCharacter, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
    Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag, SlTwoModels.qPow_slTwo, Pi.one_apply,
    one_mul] at e
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg] at e
  have := injective_zpow_iff_not_isOfFinOrder.2 hq ((zpow_one q).trans e)
  omega

/-- The modules are objects of `O`: `[1]` plus infinitely many copies of `[q⁻²]` has an
infinite-dimensional weight space and no normalised character. -/
theorem not_categoryO (χ : (Fin 1 → ℂˣ) → ℤ) :
    ¬Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun _ => charSum hq fun n : ℕ => if n = 0 then 1 else pair q 0 1) (fun _ => 1) χ :=
  fun h => by
  have hfin := (h.1 0).1.2.1 fun _ => pair q 0 1
  let μ : ℕ → ℂˣ := fun n => if n = 0 then 1 else pair q 0 1
  let e := RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ)
  have hmem : ∀ n : ℕ, e (Finsupp.single (n + 1) 1) ∈
      QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (charSum hq μ)
        fun _ => pair q 0 1 := fun n => by
    have := single_mem_weightSpace (SlTwo.qPow_sub_inv_ne_zero hq) μ (n + 1) 1
    have he : μ (n + 1) = pair q 0 1 := if_neg n.succ_ne_zero
    rw [he] at this
    exact this
  have hinj : LinearIndependent ℂ fun n : ℕ => e (Finsupp.single (n + 1) 1) :=
    ((Finsupp.linearIndependent_single_one ℂ ℕ).comp (· + 1)
      (fun a b h => Nat.add_right_cancel h)).map' e.toLinearMap (LinearEquiv.ker e)
  have hli : LinearIndependent ℂ fun n =>
      (⟨_, hmem n⟩ : QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (charSum hq μ)
        fun _ => pair q 0 1) :=
    hinj.of_comp (Submodule.subtype _)
  have : Module.Finite ℂ (QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (charSum hq μ)
      fun _ => pair q 0 1) := hfin
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

include hq in
/-- The normalised characters of the Kirillov–Reshetikhin modules of `sl(2)` tend to the character
of `L^+_b`. -/
theorem kirillovReshetikhin_slTwo (b c : ℂˣ)
    (W : ℕ → TypeOneModule CartanDatum.slTwo q)
    (hW : ∀ k, IsKirillovReshetikhin CartanDatum.slTwo q (W k) 0 k c)
    (L : ModuleCat.{0} (borel CartanDatum.slTwo q))
    (hL : QuantumAffine.Borel.IsSimpleOfLWeight CartanDatum.slTwo q L
      (QuantumAffine.Borel.prefundamentalLWeight 0 b 1)) :
    Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
      (fun k => QuantumAffine.Borel.restrict CartanDatum.slTwo q (W k))
      (fun k => QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q (Pi.single 0 (k : ℤ)))
      (Borel.character CartanDatum.slTwo q L) := by
  have hfin : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  refine ⟨fun k => ?_, fun ω => ?_⟩
  · obtain ⟨-, hbelow, huniq⟩ :=
      Prefundamental.topWeight_kirillovReshetikhin hfin Baxter.isIndecomposable_slTwo hq (hW k)
    exact ⟨Baxter.isCategoryO_restrict (W k), huniq, hbelow⟩
  have hmul : ∀ y z : Fin 1 → ℤ, QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q (y + z) =
      QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q y *
        QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q z :=
    fun y z => funext fun i => zpow_add _ (y i) (z i)
  by_cases h : ∃ y, ω = QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q y
  · obtain ⟨y, rfl⟩ := h
    obtain ⟨K, hK⟩ := Prefundamental.exists_forall_finrank_eq_plus
      hfin Baxter.isIndecomposable_slTwo hq hL y
    refine ⟨K, fun k hk => ?_⟩
    rw [← hmul, Borel.character, Borel.character, Prefundamental.finrank_weightSpace_restrict,
      hK k hk c (W k) (hW k)]
  · refine ⟨0, fun k _ => ?_⟩
    have h0 : ∀ (M : ModuleCat.{0} (borel CartanDatum.slTwo q)) (ν : Fin 1 → ℂˣ),
        QuantumAffine.Borel.weightSpace CartanDatum.slTwo q M ν = ⊥ →
        Borel.character CartanDatum.slTwo q M ν = 0 := fun M ν e => by
      rw [Borel.character, e, finrank_bot]
      rfl
    rw [h0 _ _ ?_, h0 _ _ ?_]
    · by_contra hne
      obtain ⟨n, hn⟩ := Prefundamental.exists_eq_rootWeight hfin Baxter.isIndecomposable_slTwo hq
        hL.2 (fun j => Prefundamental.constantCoeff_prefundamentalLWeight 0 j b 1) hne
      exact h ⟨_, hn⟩
    · by_contra hne
      obtain ⟨y, hy⟩ := Baxter.exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot _ hne
      refine h ⟨y + -Pi.single 0 (k : ℤ), ?_⟩
      rw [hmul, ← hy, mul_comm, ← mul_assoc, ← hmul, neg_add_cancel]
      exact (show QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q 0 = 1 from
        funext fun i => zpow_zero _).symm ▸ (one_mul ω).symm

include hq in
/-- Such sequences exist. -/
theorem exists_kirillovReshetikhin_slTwo (b c : ℂˣ) :
    ∃ (W : ℕ → TypeOneModule CartanDatum.slTwo q) (L : ModuleCat.{0} (borel CartanDatum.slTwo q)),
      (∀ k, IsKirillovReshetikhin CartanDatum.slTwo q (W k) 0 k c) ∧
      QuantumAffine.Borel.IsSimpleOfLWeight CartanDatum.slTwo q L
        (QuantumAffine.Borel.prefundamentalLWeight 0 b 1) ∧
      Borel.IsLimitOfNormalizedCharacters CartanDatum.slTwo q
        (fun k => QuantumAffine.Borel.restrict CartanDatum.slTwo q (W k))
        (fun k => QuantumAffine.Borel.weightCharacter CartanDatum.slTwo q (Pi.single 0 (k : ℤ)))
        (Borel.character CartanDatum.slTwo q L) := by
  have hfin : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hpow : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn he =>
    hn (injective_pow_iff_not_isOfFinOrder.mpr hq (he.trans (pow_zero q).symm))
  choose W hW using fun k => exists_typeOneModule_isKirillovReshetikhin (C := CartanDatum.slTwo)
    hfin hpow 0 k c
  obtain ⟨L, hL, -⟩ := Prefundamental.exists_prefundamental hfin Baxter.isIndecomposable_slTwo hq
    (0 : Fin 1) b 1
  exact ⟨W, L, hW, hL, kirillovReshetikhin_slTwo hq b c W hW L hL⟩

end GarsideBaxter.CharacterLimitSanity
