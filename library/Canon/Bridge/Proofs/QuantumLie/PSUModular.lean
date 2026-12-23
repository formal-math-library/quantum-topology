/-
The labels of `PSU(n)` at a level prime to `n` are modular.
-/
import Canon.Bridge.Proofs.QuantumLie.RootLatticeColours
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ModelSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.ClaspValue
import Canon.WRT.PSUInvariant

/-!
# Modularity of `PSU(n)` at a level prime to `n`

The Hopf link with two colours is the character of the first at the second shifted by `ρ` times
the dimension of the second, and the characters of the root lattice in the alcove separate its
weights when `k + n` is prime to `n`.

## Main statements

* `WRT.IsPSUValue.mem_rootWeights_iff`
* `QuantumGroup.CartanDatum.typeA_mem_levelWeights_iff`
* `WRT.IsPSUValue.isModular`
-/

noncomputable section

open QuantumGroup QuantumInvariant

namespace QuantumGroup.CartanDatum

/-- Type `A_m` with `m ≥ 1` is indecomposable. -/
theorem isIndecomposable_typeA : ∀ {m : ℕ}, 1 ≤ m → (typeA m).IsIndecomposable
  | _ + 1, _ => isIndecomposable_of_cartan_eq_A rfl

/-- The level of a weight of type `A` is the sum of its coordinates. -/
theorem corootPairing_highestRoot_typeA {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℤ) :
    (typeA m).corootPairing (typeA m).highestRoot x = ∑ i, x i := by
  obtain ⟨i, hi⟩ := (typeA m).exists_rootNorm_eq_of_mem_roots (typeA_isGreatest_roots hm).1
  have hd : (typeA m).d i = 1 := rfl
  rw [typeA_highestRoot, corootPairing, hi, hd]
  simp [form, typeA, ofSymm]

/-- The weights of level at most `k` of type `A` have non-negative coordinates of sum at most
`k`. -/
theorem typeA_mem_levelWeights_iff {m k : ℕ} (hm : 1 ≤ m) {x : Fin m → ℤ} :
    x ∈ (typeA m).levelWeights k ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ k := by
  rw [mem_levelWeights_iff, corootPairing_highestRoot_typeA hm]
  exact ⟨fun h => h.2.2, fun h => ⟨isFiniteType_typeA m,
    isIndecomposable_typeA hm, h⟩⟩

end QuantumGroup.CartanDatum

namespace WRT.IsPSUValue

open Canon (LusztigSpecialisation)
open Canon.LusztigSpecialisation
open Canon.CartanDatum (suLevelRoot)

/-- The root lattice of `sl_n` is the image of the lattice of the roots. -/
theorem mem_rootWeights_iff {m : ℕ} {x : Fin m → ℤ} :
    x ∈ rootWeights (m + 1) ↔ ∃ β, (CartanDatum.typeA m).toWeight β = x := by
  classical
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨_, rfl⟩
    | zero => exact ⟨0, CartanDatum.toWeight_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨β, rfl⟩ := ha
      obtain ⟨γ, rfl⟩ := hb
      exact ⟨β + γ, CartanDatum.toWeight_add _ β γ⟩
    | neg a _ ha =>
      obtain ⟨β, rfl⟩ := ha
      exact ⟨-β, CartanDatum.toWeight_neg _ β⟩
  · rintro ⟨β, rfl⟩
    rw [CartanDatum.toWeight]
    refine sum_mem fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    rw [← CartanDatum.toWeight_single]
    exact AddSubgroup.subset_closure (Set.mem_range_self i)

variable {m k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (Lie.ratParam ^ (CartanDatum.typeA m).index)
      (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin m → ℤ} {w₀ : List (Fin m)}

/-- At a level `k` with `k + n` prime to `n` the labels of `PSU(n)` are modular. -/
theorem isModular [NeZero m] (hk : Nat.Coprime (k + (m + 1)) (m + 1))
    (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA m) k ρ col w₀) :
    Lie.IsLevelValue.IsModular (CartanDatum.typeA m) k (rootWeights (m + 1)) ρ col
      (braiding (CartanDatum.typeA m) Lie.ratParam ρ ρ w₀) := by
  classical
  obtain ⟨hρ, hw₀, hlev⟩ := hmod
  have hm : 1 ≤ m := NeZero.one_le
  have hfin : (CartanDatum.typeA m).IsFiniteType := CartanDatum.isFiniteType_typeA m
  have hC : (CartanDatum.typeA m).IsSimple := ⟨hfin,
    CartanDatum.isIndecomposable_typeA hm, ⟨⟨0, hm⟩, rfl⟩⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply _ hw₀
  set D := Canon.CartanDatum.typeA m with hDdef
  have hD : D.IsNormalisedSimple := Canon.CartanDatum.TypeA.isNormalisedSimple
  set ℓ := k + (m + 1) with hℓdef
  have hN : D.connectionIndex = m + 1 := by
    have h := (CartanDatum.typeA m).natCast_connectionIndex_toOther hfin
    rw [CartanDatum.index_typeA, CartanDatum.toOther_typeA] at h
    exact_mod_cast h
  -- the weight of the other part of the library with the image `μ`
  let g : (Fin m → ℤ) → Fin m → ℕ := fun μ i => (μ (σ.symm i)).toNat
  have hneg : ∀ b : Fin m → ℕ, (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) = fun i => (b (σ i) : ℤ) :=
    fun b => funext fun i => by rw [Pi.neg_apply, hσ, neg_neg]
  have hgμ : ∀ μ, (∀ i, 0 ≤ μ i) → (-(CartanDatum.typeA m).weightWord w₀ fun i => (g μ i : ℤ)) = μ := fun μ hμ => by
    rw [hneg]
    funext i
    simp [g, Int.toNat_of_nonneg (hμ _)]
  have hroot : ∀ b : Fin m → ℕ,
      (fun i => (b i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom ↔
        (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) ∈ rootWeights (m + 1) := by
    intro b
    have h1 := (CartanDatum.typeA m).mem_range_rootHom_toOther_iff fun i => (b i : ℤ)
    rw [CartanDatum.toOther_typeA] at h1
    refine h1.trans (Iff.trans ?_ mem_rootWeights_iff.symm)
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨-(CartanDatum.typeA m).wordProd w₀ (Finsupp.equivFunOnFinite.symm β), ?_⟩
      rw [CartanDatum.toWeight_neg, CartanDatum.toWeight_wordProd,
        Finsupp.coe_equivFunOnFinite_symm, hβ]
    · rintro ⟨β, hβ⟩
      refine ⟨(CartanDatum.typeA m).wordProd w₀.reverse (Finsupp.equivFunOnFinite.symm (-β)), ?_⟩
      rw [CartanDatum.toWeight_wordProd, Finsupp.coe_equivFunOnFinite_symm,
        CartanDatum.toWeight_neg, hβ, neg_neg, (CartanDatum.typeA m).weightWord_reverse_weightWord]
  have halc : ∀ b : Fin m → ℕ, (fun i => (b i : ℤ)) ∈ D.fundamentalAlcove ℓ ↔
      (-(CartanDatum.typeA m).weightWord w₀ fun i => (b i : ℤ)) ∈ (CartanDatum.typeA m).levelWeights k := by
    intro b
    rw [Canon.CartanDatum.TypeA.mem_fundamentalAlcove_iff_sum_le,
      CartanDatum.typeA_mem_levelWeights_iff hm, hneg, σ.sum_comp fun i => (b i : ℤ)]
    exact ⟨fun h => ⟨fun i => Int.natCast_nonneg _, by exact_mod_cast h⟩,
      fun h => by exact_mod_cast h.2⟩
  -- the root of the level and the dimensions
  set ζ := suLevelRoot (m + 1) k with hζdef
  have hkl : D.kirbyLevelRoot ℓ = ζ := Canon.CartanDatum.kirbyLevelRoot_typeA
  set q := D.quantumParameter ζ with hqdef
  set s := D.rMatrixRoot ζ with hsdef
  have hℓ0 : 0 < ℓ := by omega
  have hprim : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)) := by
    rw [hsdef, ← hkl, hD.1.1.rMatrixRoot_kirbyLevelRoot]
    exact D.isPrimitiveRoot_levelRoot hℓ0
  have hparam : Lie.IsLevelValue.param (CartanDatum.typeA m) k = (ζ : ℂ) := CartanDatum.exp_level_typeA hC k
  let χ : (Fin m → ℕ) → (Fin m → ℤ) → ℂ := fun b x =>
    weightedCharacterSum D q (WeylModule D q b) s x
  have hweyl : ∀ b x, χ b x * D.alternatingCharacter s x D.weylVector =
      D.alternatingCharacter s x ((fun i => (b i : ℤ)) + D.weylVector) :=
    fun b x => weightedCharacterSum_mul_alternatingCharacter hD.1.1 b s x
  have hdim : ∀ b, D.weylQuantumDimension q b = χ b D.weylVector := fun b => by
    have := finite_weylModule_of_isFiniteType (ζ := q) hD.1.1 b
    exact trace_pivotalElement_eq_weightedCharacterSum hD.1.1 (hD.1.1.rMatrixRoot_pow ζ)
      (isTypeOne_weylModule D q b)
  intro μ hμ hμL hμ0
  have hμpos := ((CartanDatum.typeA_mem_levelWeights_iff hm).1 hμ).1
  set a := g μ
  have haμ : (-(CartanDatum.typeA m).weightWord w₀ fun i => (a i : ℤ)) = μ := hgμ μ hμpos
  have ha : a ≠ 0 := fun e => hμ0 (by
    rw [← haμ, hneg, e]
    funext i
    simp)
  have h0 : (0 : Fin m → ℤ) ∈ D.fundamentalAlcove ℓ := by
    have h := (Canon.CartanDatum.TypeA.mem_fundamentalAlcove_iff_sum_le k fun _ : Fin m => 0).2
      (by simp)
    exact h
  obtain ⟨b, hbA, hbQ, hne⟩ := hD.exists_alternatingCharacter_ne (i₀ := ⟨0, hm⟩) rfl
    (by rw [hD.1.lacingNumber_eq_one fun _ => rfl]; exact one_dvd ℓ) hℓ0
    (hN.symm ▸ hk) hprim h0 ((halc a).2 (haμ.symm ▸ hμ)) ((hroot a).2 (haμ.symm ▸ hμL)) ha
  refine ⟨_, (halc b).1 hbA, (hroot b).1 hbQ, fun e => hne ?_, fun heq => hne ?_⟩
  · have hb : b = 0 := funext fun i => by
      have h := congrFun e (σ.symm i)
      rw [hneg] at h
      simpa using h
    have hz : (fun i => (((0 : Fin m → ℕ) i : ℕ) : ℤ)) + D.weylVector = D.weylVector := by
      funext i
      simp
    rw [hb, hz, mul_comm]
  set w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)] with hw
  let G : ReshetikhinTuraev.Component w → Fin m → ℕ :=
    fun j => if j = ReshetikhinTuraev.Component.mk w 0 then b else a
  have hd : ∃ i, (CartanDatum.typeA m).d i = 1 := ⟨⟨0, hm⟩, rfl⟩
  have hcol : ∀ c : Fin m → ℕ, (-(CartanDatum.typeA m).weightWord w₀ fun i => (c i : ℤ)) ∈ (CartanDatum.typeA m).levelWeights k →
      (-(CartanDatum.typeA m).weightWord w₀ fun i => (c i : ℤ)) ∈ Set.range col := fun c hc => hlev hc
  have hGlev : ∀ j, (-(CartanDatum.typeA m).weightWord w₀ fun i => (G j i : ℤ)) ∈ Set.range col := fun j => by
    refine hcol _ ?_
    simp only [G]
    split_ifs
    · exact (halc b).1 hbA
    · exact haμ.symm ▸ hμ
  obtain ⟨-, hx⟩ := isColouredInvariant_eval_braidValue hρ hw₀ hd w ζ G hGlev
  rw [CartanDatum.toOther_typeA] at hx
  set β : Canon.BraidGroup 2 := Canon.BraidGroup.σ (n := 2) 0 ^ (2 * ((1 : ℤˣ) : ℤ))
  have hβ : Canon.BraidGroup.ofWord w = β := by
    rw [hw]
    simp only [Canon.BraidGroup.ofWord_cons, Canon.BraidGroup.ofWord_nil, Bool.cond_true, mul_one]
    rw [show β = Canon.BraidGroup.σ (n := 2) 0 ^ (1 + 1 : ℤ) from rfl, zpow_add, zpow_one]
  obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule
    (fun p : Fin 2 => G (ReshetikhinTuraev.Component.mk w p)) hD.1.1 (hD.1.1.rMatrixRoot_pow ζ)
    (Canon.BraidGroup.ofWord w) id fun p => by rw [hβ]; simp [β, pow_two, Equiv.swap_mul_self]
  have hxy := IsColouredInvariant.eq_of_rename hD.1.1 (ReshetikhinTuraev.Component.mk w) hy hx
  rw [hβ] at hy
  have hval := hy.eq_weightedCharacterSum_of_clasp hD.1.1 1
  have hG0 : G (ReshetikhinTuraev.Component.mk w 0) = b := if_pos rfl
  have hG1 : G (ReshetikhinTuraev.Component.mk w 1) = a := if_neg Braid.component_mk_sq_ne
  rw [hG0, hG1, hxy, Units.val_one, one_smul] at hval
  have hqd : ∀ c : Fin m → ℕ, (-(CartanDatum.typeA m).weightWord w₀ fun i => (c i : ℤ)) ∈ (CartanDatum.typeA m).levelWeights k →
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
          (Lie.IsStrongKirbyLevel.quantumDim (CartanDatum.typeA m) Lie.ratParam ρ col
            (-(CartanDatum.typeA m).weightWord w₀ fun i => (c i : ℤ))) = D.weylQuantumDimension q c := fun c hc => by
    have h := (eval_quantumDim hρ hw₀ hd ζ c (hcol c hc)).2
    rwa [CartanDatum.toOther_typeA] at h
  have hane : D.weylQuantumDimension q a ≠ 0 := by
    have h := Canon.CartanDatum.suQuantumDimension_ne_zero (m := m) (k := k) (a := a) (by
      rw [← Canon.CartanDatum.alcoveWeights_typeA, hD.mem_alcoveWeights_iff,
        Canon.CartanDatum.shiftedLevel_typeA]
      exact (halc a).2 (haμ.symm ▸ hμ))
    exact h
  have key : χ b ((fun i => (a i : ℤ)) + D.weylVector) * D.weylQuantumDimension q a =
      D.weylQuantumDimension q b * D.weylQuantumDimension q a := by
    rw [hparam, hqd b ((halc b).1 hbA), ← haμ, hqd a (haμ.symm ▸ hμ)] at heq
    rw [← heq]
    refine hval.symm.trans ?_
    congr 2
    funext j ν
    simp only [G, Pi.single_apply]
    split_ifs <;> first | rfl | simp_all
  have hχ := mul_right_cancel₀ hane key
  rw [hdim b] at hχ
  rw [hD.1.1.alternatingCharacter_comm ((fun i => (b i : ℤ)) + D.weylVector),
    hD.1.1.alternatingCharacter_comm ((fun i => (b i : ℤ)) + D.weylVector) D.weylVector,
    ← hweyl b, ← hweyl b D.weylVector, hχ,
    hD.1.1.alternatingCharacter_comm ((fun i => (a i : ℤ)) + D.weylVector) D.weylVector]
  ring

end WRT.IsPSUValue

end
