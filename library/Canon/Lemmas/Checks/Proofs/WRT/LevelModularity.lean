/-
The weights of a level of a simply connected group are modular labels.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelColour
import Canon.Bridge.Proofs.QuantumLie.PSUModular

/-!
# Modularity at every level of a simply connected group

The Hopf link with two colours is the character of the first at the second shifted by `ρ` times
the dimension of the second.  For the weights of a level these numbers make an invertible matrix,
so no weight but zero is transparent.

## Main results

* `Checks.LevelModularity.eval_hopf`
* `Checks.LevelModularity.isModular`
-/

noncomputable section

open QuantumGroup QuantumInvariant WRT.Lie
open Canon (LusztigSpecialisation)
open Canon.LusztigSpecialisation

namespace Checks.LevelModularity

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The Hopf link coloured by two weights of a level is the character of the first at the second,
shifted by `ρ`, times the dimension of the second. -/
theorem eval_hopf (hC : C.IsSimple) (hmod : IsLevelValue.IsModule C k ρ col w₀) (a b : I → ℕ)
    (ha : a ∈ C.toOther.alcoveWeights k) (hb : b ∈ C.toOther.alcoveWeights k) :
    RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
        (IsLinkValue.braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀)
          ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) fun j =>
            Pi.single (if j = ReshetikhinTuraev.Component.mk _ 0 then
              -C.weightWord w₀ fun i => (b i : ℤ) else -C.weightWord w₀ fun i => (a i : ℤ)) 1) =
      weightedCharacterSum C.toOther (C.toOther.quantumParameter (C.toOther.shiftedLevelRoot k))
          (WeylModule C.toOther (C.toOther.quantumParameter (C.toOther.shiftedLevelRoot k)) b)
          (C.toOther.rMatrixRoot (C.toOther.shiftedLevelRoot k))
          ((fun i => (a i : ℤ)) + C.toOther.weylVector) *
        C.toOther.weylQuantumDimension
          (C.toOther.quantumParameter (C.toOther.shiftedLevelRoot k)) a := by
  classical
  obtain ⟨hρ, hw₀, hlev⟩ := hmod
  have hD := C.isNormalisedSimple_toOther hC
  set D := C.toOther
  set ζ := D.shiftedLevelRoot k
  set w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)] with hw
  let G : ReshetikhinTuraev.Component w → I → ℕ :=
    fun j => if j = ReshetikhinTuraev.Component.mk w 0 then b else a
  have hcol : ∀ c ∈ D.alcoveWeights k, (-C.weightWord w₀ fun i => (c i : ℤ)) ∈ Set.range col :=
    fun c hc => hlev ((Export.neg_weightWord_mem_levelWeights_iff hC hw₀ k c).2 hc)
  have hGlev : ∀ j, (-C.weightWord w₀ fun i => (G j i : ℤ)) ∈ Set.range col := fun j => by
    refine hcol _ ?_
    simp only [G]
    split_ifs
    exacts [hb, ha]
  obtain ⟨-, hx⟩ := isColouredInvariant_eval_braidValue hρ hw₀ hC.2.2 w ζ G hGlev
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
  rw [Export.param_eq_shiftedLevelRoot hC, ← hval]
  congr 2
  funext j ν
  simp only [G, Pi.single_apply]
  split_ifs <;> first | rfl | simp_all

/-- **At every level the labels of the simply connected group are modular**: no weight of the level
but zero is transparent. -/
theorem isModular (hC : C.IsSimple) (hmod : IsLevelValue.IsModule C k ρ col w₀) :
    IsLevelValue.IsModular C k ⊤ ρ col (braiding C ratParam ρ ρ w₀) := by
  classical
  obtain ⟨hρ, hw₀, hlev⟩ := id hmod
  have hD := C.isNormalisedSimple_toOther hC
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  intro μ hμ _ hμ0
  by_contra! hcon
  obtain ⟨a, rfl⟩ := Export.exists_weight_eq hρ hw₀ (hlev hμ)
  have hmem := Export.neg_weightWord_mem_levelWeights_iff hC hw₀ k
  have haA := (hmem a).1 hμ
  have hneg0 : (-C.weightWord w₀ fun i => ((0 : I → ℕ) i : ℤ)) = 0 := funext fun i => by simp [hσ]
  have ha0 : a ≠ 0 := fun e => hμ0 (by rw [e, hneg0])
  -- the matrix of the Hopf links
  obtain ⟨i₀, hi₀⟩ := hC.2.2
  set D := C.toOther
  set ℓ := D.shiftedLevel k
  set ζ := D.shiftedLevelRoot k with hζ
  set q := D.quantumParameter ζ
  set s := D.rMatrixRoot ζ with hs
  let χ : (I → ℕ) → (I → ℤ) → ℂ := fun b x => weightedCharacterSum D q (WeylModule D q b) s x
  have hA := hD.mem_alcoveWeights_iff k
  have hℓd : D.lacingNumber ∣ ℓ := Dvd.intro _ rfl
  have hle : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hℓ0 : 0 < ℓ :=
    lt_of_lt_of_le (Nat.mul_pos hD.1.1.lacingNumber_mem.1 (Nat.succ_pos _)) hle
  have hprim : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)) := by
    rw [hs, hζ, show D.shiftedLevelRoot k = D.kirbyLevelRoot ℓ from rfl,
      hD.1.1.rMatrixRoot_kirbyLevelRoot]
    exact D.isPrimitiveRoot_levelRoot hℓ0
  have h0 := hD.1.zero_mem_fundamentalAlcove hℓd hle
  have hdim : ∀ b, D.weylQuantumDimension q b = χ b D.weylVector := fun b => by
    have := finite_weylModule_of_isFiniteType (ζ := q) hD.1.1 b
    exact trace_pivotalElement_eq_weightedCharacterSum hD.1.1 (hD.1.1.rMatrixRoot_pow ζ)
      (isTypeOne_weylModule D q b)
  have hM := hD.isUnit_weightedCharacterSum_alcove (ζ := q) (i₀ := i₀) hi₀ hℓd hℓ0 hprim
    (A := (D.alcoveWeights k : Set (I → ℕ))) hA h0
  have hz : (fun i => ((0 : I → ℕ) i : ℤ)) = (0 : I → ℤ) := funext fun _ => Nat.cast_zero
  have h0A : (0 : I → ℕ) ∈ D.alcoveWeights k := (hA 0).2 (by rw [hz]; exact h0)
  have hweyl : ∀ b x, χ b x * D.alternatingCharacter s x D.weylVector =
      D.alternatingCharacter s x ((fun i => (b i : ℤ)) + D.weylVector) :=
    fun b x => weightedCharacterSum_mul_alternatingCharacter hD.1.1 b s x
  have hρρ := hD.alternatingCharacter_weylVector_ne_zero hi₀ hℓd hℓ0 hprim
    (A := (D.alcoveWeights k : Set (I → ℕ))) hA h0
  have hone : ∀ x, D.alternatingCharacter s x D.weylVector ≠ 0 → χ 0 x = 1 := fun x hx =>
    mul_right_cancel₀ hx (by rw [hweyl, hz, zero_add, one_mul])
  -- no weight `b` tells the weight `a` from the weight `0`
  have hrow : ∀ b ∈ D.alcoveWeights k, χ b ((fun i => (a i : ℤ)) + D.weylVector) *
      χ a D.weylVector = χ b D.weylVector * χ a D.weylVector := by
    intro b hb
    by_cases hb0 : b = 0
    · by_cases hda : χ a D.weylVector = 0
      · rw [hda, mul_zero, mul_zero]
      · subst hb0
        rw [hone _ hρρ, hone]
        rw [hD.1.1.alternatingCharacter_comm, ← hweyl]
        exact mul_ne_zero hda hρρ
    · have h := hcon _ ((hmem b).2 hb) (AddSubgroup.mem_top _) fun e => hb0 (funext fun i => by
        have := congrFun e (σ.symm i)
        simpa [hσ] using this)
      have hqd : ∀ c ∈ D.alcoveWeights k, RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
          (IsStrongKirbyLevel.quantumDim C ratParam ρ col
            (-C.weightWord w₀ fun i => (c i : ℤ))) = χ c D.weylVector := fun c hc => by
        rw [Export.param_eq_shiftedLevelRoot hC,
          (eval_quantumDim hρ hw₀ hC.2.2 ζ c (hlev ((hmem c).2 hc))).2]
        exact hdim c
      rw [eval_hopf hC hmod a b haA hb] at h
      exact (congrArg (χ b _ * ·) (hdim a).symm).trans (h.trans (by rw [hqd b hb, hqd a haA]))
  -- two rows of the matrix are proportional
  have hinj := Matrix.vecMul_injective_of_isUnit hM
  let a' : (D.alcoveWeights k : Set (I → ℕ)) := ⟨a, haA⟩
  let z : (D.alcoveWeights k : Set (I → ℕ)) := ⟨0, h0A⟩
  have hne : a' ≠ z := fun e => ha0 (congrArg Subtype.val e)
  have hv := hinj (a₁ := Pi.single a' 1) (a₂ := Pi.single z (χ a D.weylVector)) (by
    funext b
    change Matrix.vecMul (Pi.single a' 1) _ b = Matrix.vecMul (Pi.single z (χ a D.weylVector)) _ b
    rw [Matrix.single_vecMul, Matrix.single_vecMul, one_smul]
    change χ b.1 ((fun i => (a i : ℤ)) + D.weylVector) * χ a D.weylVector =
      χ a D.weylVector * (χ b.1 ((fun i => ((0 : I → ℕ) i : ℤ)) + D.weylVector) * χ 0 D.weylVector)
    rw [hrow _ b.2, hz, zero_add, hone _ hρρ, mul_one, mul_comm])
  have := congrFun hv a'
  simp [hne] at this

end Checks.LevelModularity

end
