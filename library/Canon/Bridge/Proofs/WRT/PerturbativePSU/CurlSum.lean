/-
The values of the unknots framed `±1` in the colour of the root lattice.
-/
import Canon.Bridge.Proofs.WRT.PerturbativePSU.LevelValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.CurlSum

/-!
# The curls in the root lattice colour

When `r = k + n` is prime to `n`, the shifts by `r` times the multiples of a unit vector permute
the classes of the weights modulo the roots and multiply the twisted squares of the dimensions by
constants.  So the sum over all weights of a level is a multiple of that over the root lattice,
and the latter does not vanish.

## Main results

* `Canon.CartanDatum.TypeA.proj_mem_range_rootHom_iff`
* `Canon.CartanDatum.sum_root_twist_mul_dimension_sq_ne_zero`
* `WRT.exists_curlValue_psuColour_ne_zero`
-/

noncomputable section

open Finset

namespace Canon

namespace CartanDatum

variable {m : ℕ}

/-- An integer vector gives a weight of the root lattice when its sum is divisible by `m + 1`. -/
theorem TypeA.proj_mem_range_rootHom_iff (x : Fin (m + 1) → ℤ) :
    TypeA.proj x ∈ LinearMap.range (typeA m).weightLattice.rootHom ↔
      ((m + 1 : ℕ) : ℤ) ∣ ∑ i, x i := by
  set R := LinearMap.range (typeA m).weightLattice.rootHom
  have hroot : ∀ j : Fin m,
      (typeA m).weightLattice.root j = TypeA.proj (TypeA.root j) := fun j => by
    funext i
    show CartanMatrix.A m i j = TypeA.proj (TypeA.root j) i
    simp only [TypeA.root, TypeA.proj_apply, Pi.sub_apply, Pi.single_apply, CartanMatrix.A,
      Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  constructor
  · rintro ⟨z, hz⟩
    have hz' : TypeA.proj x = TypeA.proj (∑ j, z j • TypeA.root j) := by
      rw [← hz, map_sum, RootDatum.rootHom, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype z (fun j (c : ℤ) => c • (typeA m).weightLattice.root j)
          fun j => zero_smul ℤ _]
      exact sum_congr rfl fun j _ => by rw [map_smul, hroot]
    have h := TypeA.proj_eq_iff.1 hz'
    refine ⟨x (Fin.last m) - (∑ j, z j • TypeA.root j) (Fin.last m), ?_⟩
    have h0 : ∑ i, (∑ j, z j • TypeA.root j) i = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      simp [← mul_sum, TypeA.root, Pi.single_apply, sum_sub_distrib]
    calc ∑ i, x i = ∑ i, (x i - (∑ j, z j • TypeA.root j) i) := by
          rw [sum_sub_distrib, h0, sub_zero]
      _ = _ := by
          rw [sum_congr rfl fun i _ => h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rintro ⟨c, hc⟩
    -- the unit vectors have one class
    have hgen : ∀ p : Fin (m + 1),
        TypeA.proj (Pi.single p 1) - TypeA.proj (Pi.single 0 1) ∈ R := fun p => by
      induction p using Fin.induction with
      | zero => rw [sub_self]; exact R.zero_mem
      | succ j ih =>
        have hj : TypeA.proj (TypeA.root j) ∈ R :=
          ⟨Finsupp.single j 1, by rw [RootDatum.rootHom_single, one_smul, hroot]⟩
        rw [TypeA.root, map_sub] at hj
        convert R.sub_mem ih hj using 1
        abel
    have hx : TypeA.proj x = ∑ p, (x p - c) •
        (TypeA.proj (Pi.single p 1) - TypeA.proj (Pi.single 0 1)) := by
      have h0 : ∑ p, (x p - c) = 0 := by
        rw [sum_sub_distrib, hc]
        simp
      simp only [smul_sub]
      rw [sum_sub_distrib, ← sum_smul, h0, zero_smul, sub_zero]
      simp only [← map_smul, ← map_sum]
      refine TypeA.proj_eq_iff.2 fun i => ?_
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact R.sum_mem fun p _ => R.smul_mem _ (hgen p)

variable [NeZero m] {k : ℕ}

open Classical in
/-- At a level `k` with `k + n` prime to `n` the twisted squares of the dimensions of the weights
in the root lattice do not add up to zero. -/
theorem sum_root_twist_mul_dimension_sq_ne_zero (hkn : (k + (m + 1)).Coprime (m + 1)) (ε : ℤˣ) :
    ∑ a ∈ levelWeights (m + 1) k with
        (fun i => (a i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom,
      suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2 ≠ 0 := by
  set r := k + (m + 1) with hr
  have hr0 : 0 < r := by omega
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
  set δ := staircaseWeight (m + 1) with hδ
  set D₀ := levelPairing r δ δ with hD₀
  have hD₀' : D₀ ≠ 0 := levelPairing_staircase_self_ne_zero
  set G : (Fin (m + 1) → ℤ) → ℂ := fun l =>
    expPiI (((ε : ℤ) : ℚ) * (tracelessForm l l - tracelessForm δ δ) / r) * levelPairing r l δ ^ 2
    with hG
  set S := ∑ i, δ i with hS
  -- `χ` cuts out the class of the staircase
  let χ : (Fin (m + 1) → ℤ) → ℂ := fun l =>
    if ((∑ i, l i - S : ℤ) : ZMod (m + 1)) = 0 then 1 else 0
  have hn : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  have hnZ : ((m : ZMod (m + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (m + 1)
  have hdiag : ∀ l (c : ℤ), G (l + fun _ => c) = G l := fun l c => by
    simp only [hG, tracelessForm_add_left, tracelessForm_add_right, tracelessForm_const,
      tracelessForm_comm l fun _ => c, levelPairing_add_const, add_zero]
  have hroot : ∀ l b : Fin (m + 1) → ℤ, ∑ i, b i = 0 → G (l + (r : ℤ) • b) = G l := fun l b hb => by
    obtain ⟨q, hq⟩ := exists_tracelessForm_self_eq_two_mul hb
    simp only [hG, levelPairing_add_smul hr0 l δ hb]
    congr 1
    refine expPiI_eq_of_sub ((ε : ℤ) * (∑ i, l i * b i + r * q)) ?_
    simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
      tracelessForm_smul_right, tracelessForm_comm b l, tracelessForm_of_sum_eq_zero l hb, hq]
    push_cast
    field_simp
    ring
  have hwall : ∀ l (i j : Fin (m + 1)), i ≠ j → (r : ℤ) ∣ l i - l j → G l = 0 :=
    fun l i j hij h => by
      simp only [hG, hδ, levelPairing_staircase_eq_weilKernel,
        weilKernel_eq_zero 0 0 one_pos hr0 hij h]
      ring
  have hχdiag : ∀ l (c : ℤ), χ (l + fun _ => c) = χ l := fun l c => by
    have : ∑ i, (l + fun _ => c : Fin (m + 1) → ℤ) i = ∑ i, l i + ((m + 1 : ℕ) : ℤ) * c := by
      simp [sum_add_distrib]
    simp only [χ, this]
    push_cast
    rw [hnZ, zero_mul, add_zero]
  have hχroot : ∀ l b : Fin (m + 1) → ℤ, ∑ i, b i = 0 → χ (l + (r : ℤ) • b) = χ l :=
    fun l b hb => by
      have : ∑ i, (l + (r : ℤ) • b) i = ∑ i, l i := by
        simp [sum_add_distrib, ← mul_sum, hb]
      simp only [χ, this]
  -- the two sums over the box
  have hweight : ∀ a ∈ levelWeights (m + 1) k, ∑ σ : Equiv.Perm (Fin (m + 1)),
      G (levelVector a ∘ σ) = (Nat.factorial (m + 1) : ℂ) *
        (D₀ ^ 2 * (suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2)) :=
    fun a _ => by
      have hσ : ∀ σ : Equiv.Perm (Fin (m + 1)), G (levelVector a ∘ σ) =
          D₀ ^ 2 * (suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2) :=
        fun σ => by
          rw [suQuantumDimension_eq, suTwistValue_eq, ← AddChar.map_zsmul_eq_zpow]
          simp only [hG]
          rw [levelPairing_comm, levelPairing_comp_perm, levelPairing_comm r δ,
            tracelessForm_comp_perm, mul_pow, show ((σ.sign : ℂ)) ^ 2 = 1 by
              rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e],
            zsmul_eq_mul, one_mul, mul_div_assoc, div_pow]
          simp only [← hr, ← hδ, ← hD₀]
          field_simp
      simp [sum_congr rfl fun σ _ => hσ σ, Fintype.card_perm]
  have hclass : ∀ a : Fin m → ℕ, (∀ σ : Equiv.Perm (Fin (m + 1)), χ (levelVector a ∘ σ) =
      if (fun i => (a i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom then 1 else 0) := by
    intro a σ
    simp only [χ, Function.comp_apply]
    rw [Equiv.sum_comp σ (levelVector a)]
    have hproj : TypeA.proj (levelVector a - δ) = fun i => (a i : ℤ) := by
      rw [map_sub, proj_levelVector_eq_add, hδ, proj_staircaseWeight, add_sub_cancel_right]
    refine if_congr ?_ rfl rfl
    rw [← hproj, TypeA.proj_mem_range_rootHom_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [sum_sub_distrib, hS]
  -- the shifts by `r` times a unit vector
  let κ : Fin (m + 1) → ℂ := fun d =>
    expPiI (((ε : ℤ) : ℚ) * (-(2 * (d : ℚ) * S) + r * (d : ℚ) ^ 2 * m) / (m + 1 : ℕ)) *
      expPiI (2 * (d : ℚ) * S / (m + 1 : ℕ)) ^ 2
  have hshift : ∀ l (d : Fin (m + 1)), χ l * G (l + (r : ℤ) • Pi.single 0 ((d : ℕ) : ℤ)) =
      κ d * (χ l * G l) := by
    intro l d
    by_cases hl : ((∑ i, l i - S : ℤ) : ZMod (m + 1)) = 0
    swap
    · simp only [χ, if_neg hl, zero_mul, mul_zero]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hl
    have hc' : ((∑ i, l i : ℤ) : ℚ) = S + (m + 1 : ℕ) * c := by
      rw [eq_add_of_sub_eq' hc]
      push_cast
      ring
    set e : Fin (m + 1) → ℤ := Pi.single 0 ((d : ℕ) : ℤ) with he
    have hsum : ∑ i, e i = (d : ℕ) := by rw [he, Finset.sum_pi_single']; simp
    have hle : tracelessForm l e = ((l 0 * (d : ℕ) : ℤ) : ℚ) -
        (S + (m + 1 : ℕ) * c) * d / (m + 1 : ℕ) := by
      simp only [tracelessForm, hsum, hc']
      rw [Fintype.sum_eq_single (0 : Fin (m + 1)) fun i hi => by simp [e, hi]]
      simp [e]
    have hee : tracelessForm e e = (d : ℚ) ^ 2 * m / (m + 1 : ℕ) := by
      simp only [tracelessForm, hsum]
      rw [Fintype.sum_eq_single (0 : Fin (m + 1)) fun i hi => by simp [e, hi]]
      simp only [e, Pi.single_eq_same]
      push_cast at hn ⊢
      field_simp
      ring
    have hpair : levelPairing r (l + (r : ℤ) • e) δ =
        expPiI (2 * (d : ℚ) * S / (m + 1 : ℕ)) * levelPairing r l δ := by
      rw [levelPairing, levelPairing, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [← mul_left_comm, ← AddChar.map_add_eq_mul]
      refine congrArg _ (expPiI_eq_of_sub (-((d : ℕ) * δ (σ 0))) ?_)
      rw [tracelessForm_add_left, tracelessForm_smul_left, tracelessForm_comm e]
      simp only [tracelessForm, hsum, Function.comp_apply, Equiv.sum_comp σ δ, ← hS]
      rw [Fintype.sum_eq_single (f := fun i => δ (σ i) * e i) (0 : Fin (m + 1))
        fun i hi => by simp [e, hi]]
      simp only [e, Pi.single_eq_same]
      push_cast at hn ⊢
      field_simp
      ring
    simp only [hG, hpair, χ, κ, if_pos hl, one_mul]
    rw [mul_pow, show ∀ A B K L : ℂ, A * B * (K * L) = A * K * B * L from
      fun _ _ _ _ => by ring, ← AddChar.map_add_eq_mul, ← mul_assoc]
    congr 2
    refine expPiI_eq_of_sub ((ε : ℤ) * ((d : ℕ) * (l 0 - c))) ?_
    simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
      tracelessForm_smul_right, tracelessForm_comm e l, hle, hee]
    push_cast at hn ⊢
    field_simp
    ring
  have hper : ∀ (l : Fin (m + 1) → ℤ) (a b : ℤ), ((m + 1 : ℕ) : ℤ) ∣ a - b →
      G (l + (r : ℤ) • Pi.single 0 a) = G (l + (r : ℤ) • Pi.single 0 b) := by
    intro l a b ⟨c, hc⟩
    rw [show l + (r : ℤ) • (Pi.single 0 a : Fin (m + 1) → ℤ) =
      (l + (r : ℤ) • Pi.single 0 b + fun _ => (r : ℤ) * c) +
        (r : ℤ) • (Pi.single 0 (a - b) - fun _ => c) from funext fun i => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> ring, hroot _ _ (by simp [sum_sub_distrib, hc]), hdiag]
  -- one box sum is a multiple of the other
  have hbox : ∑ l : Fin (m + 1) → Fin ((m + 1) * r), G (fun i => (l i : ℤ)) =
      (∑ d, κ d) * ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
        χ (fun i => (l i : ℤ)) * G (fun i => (l i : ℤ)) := by
    rw [sum_box_eq_sum_residues hdiag hroot,
      sum_box_eq_sum_residues (G := fun l => χ l * G l)
        (fun l c => by rw [hχdiag, hdiag]) (fun l b hb => by rw [hχroot l b hb, hroot l b hb]),
      mul_left_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    set B : Fin (m + 1) → ℤ := fun i => (b i : ℤ)
    have hone : ∑ j : Fin (m + 1), χ (B + (r : ℤ) • Pi.single 0 ((j : ℕ) : ℤ)) = 1 := by
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime r (m + 1)).2 hkn
      set j₀ : ZMod (m + 1) := ↑u⁻¹ * ((S - ∑ i, B i : ℤ) : ZMod (m + 1))
      have hiff : ∀ j : Fin (m + 1),
          ((∑ i, (B + (r : ℤ) • Pi.single 0 ((j : ℕ) : ℤ) : Fin (m + 1) → ℤ) i - S : ℤ) :
            ZMod (m + 1)) = 0 ↔ j = ⟨j₀.val, ZMod.val_lt j₀⟩ := by
        intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          Finset.sum_pi_single', mem_univ, if_true]
        push_cast
        rw [← hu, Fin.ext_iff]
        constructor
        · intro h
          have : ((j : ℕ) : ZMod (m + 1)) = j₀ := by
            simp only [j₀]
            push_cast
            rw [Units.eq_inv_mul_iff_mul_eq]
            linear_combination h
          simp only [← this, ZMod.val_cast_of_lt j.isLt]
        · intro h
          have : ((j : ℕ) : ZMod (m + 1)) = j₀ := by rw [h, ZMod.natCast_zmod_val]
          simp only [j₀] at this
          push_cast at this
          rw [Units.eq_inv_mul_iff_mul_eq] at this
          linear_combination this
      rw [Fintype.sum_eq_single (⟨j₀.val, ZMod.val_lt j₀⟩ : Fin (m + 1))]
      · simp only [χ]
        rw [if_pos ((hiff _).2 rfl)]
      · intro j hj
        simp only [χ]
        rw [if_neg fun h => hj ((hiff j).1 h)]
    rw [mul_sum]
    calc ∑ j : Fin (m + 1), G (B + (r : ℤ) • Pi.single 0 ((j : ℕ) : ℤ))
        = ∑ j : Fin (m + 1), χ (B + (r : ℤ) • Pi.single 0 ((j : ℕ) : ℤ)) *
            ∑ i : Fin (m + 1), G (B + (r : ℤ) • Pi.single 0 ((i : ℕ) : ℤ)) := by
          rw [← sum_mul, hone, one_mul]
      _ = _ := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_mul, mul_sum]
          refine (Fintype.sum_equiv (Equiv.addLeft j) _ _ fun d => ?_).symm
          rw [← hshift]
          congr 1
          rw [add_assoc, ← smul_add, ← Pi.single_add]
          refine hper _ _ _ ?_
          rw [Equiv.coe_addLeft, Fin.val_add, Int.natCast_mod]
          push_cast
          exact Int.dvd_self_sub_emod
  intro h0
  refine CartanDatum.sum_twist_mul_dimension_sq_ne_zero (m := m) (k := k) ε ?_
  rw [sum_box_eq_sum_levelWeights hr hdiag hroot hwall,
    sum_box_eq_sum_levelWeights hr (G := fun l => χ l * G l)
      (fun l c => by rw [hχdiag, hdiag]) (fun l b hb => by rw [hχroot l b hb, hroot l b hb])
      (fun l i j hij h => by rw [hwall l i j hij h, mul_zero]),
    sum_congr rfl hweight,
    show ∑ a ∈ levelWeights (m + 1) k, ∑ σ : Equiv.Perm (Fin (m + 1)),
        χ (levelVector a ∘ σ) * G (levelVector a ∘ σ) =
      ∑ a ∈ levelWeights (m + 1) k with
          (fun i => (a i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom,
        (Nat.factorial (m + 1) : ℂ) *
          (D₀ ^ 2 * (suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2))
      from by
        rw [sum_filter]
        refine sum_congr rfl fun a ha => ?_
        refine ((sum_congr rfl fun σ _ => congrArg (· * _) (hclass a σ)).trans
          (mul_sum _ _ _).symm).trans ?_
        rw [hweight a ha]
        split_ifs <;> simp,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, h0, mul_zero, mul_zero, mul_zero,
    mul_zero] at hbox
  have hK : ((m + 1 : ℕ) : ℂ) ^ m * (r : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 m.succ_ne_zero))
      (Nat.cast_ne_zero.2 hr0.ne')
  exact ((mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hbox).resolve_left hK)).resolve_left
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))).resolve_left (pow_ne_zero _ hD₀'))

end CartanDatum

end Canon

namespace WRT

open Canon Canon.CartanDatum

/-- At a `p` above `n` and prime to it the unknots framed `±1` have non-zero values in the root
lattice colour. -/
theorem exists_curlValue_psuColour_ne_zero {m p : ℕ} [NeZero m] (hmp : m + 1 < p)
    (hp : p.Coprime (m + 1)) (ε : ℤˣ) :
    ∃ x : ℂ, x ≠ 0 ∧ (Canon.CartanDatum.typeA m).IsColourValue
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) (fun _ : Unit => psuColour m p) x := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, p = k + (m + 1) := ⟨p - (m + 1), by omega⟩
  have halc : ∀ w : Fin m → ℕ, w ∈ Canon.CartanDatum.levelWeights (m + 1) k ↔
      (fun i => (w i : ℤ)) ∈ (Canon.CartanDatum.typeA m).fundamentalAlcove (k + (m + 1)) := by
    intro w
    rw [TypeA.mem_fundamentalAlcove_iff_sum_le]
    exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
      mem_range.2 (Nat.lt_succ_of_le
        ((single_le_sum (fun j _ => Nat.zero_le (w j)) (mem_univ i)).trans h)), h⟩⟩
  let S := (Canon.CartanDatum.levelWeights (m + 1) k).filter fun a : Fin m → ℕ =>
    (fun i => (a i : ℤ)) ∈ LinearMap.range (Canon.CartanDatum.typeA m).weightLattice.rootHom
  have h := (TypeA.isFiniteType (m := m)).isColourValue_curl
    ((Canon.CartanDatum.typeA m).kirbyLevelRoot (k + (m + 1))) ε (psuColour m (k + (m + 1)))
    (S := S) fun w hw => by
      rw [Finsupp.mem_support_iff, psuColour_apply hmp, ite_ne_right_iff] at hw
      exact mem_filter.2 ⟨(halc w).2 hw.1.1, hw.1.2⟩
  refine ⟨_, fun h0 => sum_root_twist_mul_dimension_sq_ne_zero hp ε
    (Eq.trans (sum_congr rfl fun w hw => ?_) h0), h⟩
  rw [psuColour_apply hmp, if_pos ⟨(halc w).1 (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩,
    kirbyLevelRoot_typeA, sq, mul_left_comm]
  rfl

end WRT

end
