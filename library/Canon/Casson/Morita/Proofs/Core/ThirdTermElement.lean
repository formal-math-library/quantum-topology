/-
An element of the third term on which the core does not vanish.
-/
import Canon.Casson.Morita.Proofs.Core.Values
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdTerm

/-!
# The core on the third term

The elements that act trivially on the classes and are killed by `k` form a normal subgroup on
which a function of the core is an invariant homomorphism.  It contains the twists of the blocks,
and so an element of the third term with a value other than zero, while the value vanishes on the
third lower central term of the kernel of the action on the classes.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_thirdTerm_apply_ne_zero`: such an element.
* `FiniteTypeFoundations.MoritaCore.IsCoreFun.apply_lowerCentralSeries_two`: the vanishing.
* `FiniteTypeFoundations.MoritaCore.zpow_mem_lowerCentralSeries_two`: no power of such an element
  lies in that term.
-/

open Matrix
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

variable (g) in
/-- The elements that act trivially on the classes and are killed by `k`. -/
def trivialSubgroup : Subgroup (wordStabilizer g) where
  carrier := {a | classMatrix (a : Aut g) = 1 ∧ crossed (a : Aut g) = 0}
  one_mem' := ⟨classMatrix_one, crossed_one⟩
  mul_mem' := fun {a b} ha hb => ⟨by
      rw [Subgroup.coe_mul, classMatrix_mul, ha.1, hb.1, Matrix.mul_one], by
      rw [crossed_mul, ha.1, ha.2, hb.2, Matrix.one_mulVec, add_zero]⟩
  inv_mem' := fun {a} ha => by
    have h1 : classMatrix ((a⁻¹ : wordStabilizer g) : Aut g) = 1 := by
      have h := classMatrix_mul (a : Aut g) (a⁻¹ : wordStabilizer g)
      rw [← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, classMatrix_one, ha.1,
        Matrix.one_mul] at h
      exact h.symm
    refine ⟨h1, ?_⟩
    have h := crossed_mul a a⁻¹
    rw [mul_inv_cancel, Subgroup.coe_one, crossed_one, ha.1, ha.2, Matrix.one_mulVec,
      zero_add] at h
    exact h.symm

/-- Membership in that subgroup. -/
theorem mem_trivialSubgroup {a : wordStabilizer g} :
    a ∈ trivialSubgroup g ↔ classMatrix (a : Aut g) = 1 ∧ crossed (a : Aut g) = 0 := Iff.rfl

instance : (trivialSubgroup g).Normal :=
  ⟨fun _ ha q => IsCoreFun.crossed_conj_of_trivial ha.1 ha.2 q⟩

variable (g) in
/-- The twists of the blocks. -/
def blockTwists : Set (wordStabilizer g) :=
  {a | ∃ (p h : ℕ) (hph : p + h ≤ g), a = blockTwist p h hph}

/-- The normal subgroup of the twists of the blocks acts trivially and is killed by `k`. -/
theorem normalClosure_blockTwists_le :
    Subgroup.normalClosure (blockTwists g) ≤ trivialSubgroup g :=
  Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨p, h, hph, rfl⟩
    exact crossed_blockTwistAut

namespace IsCoreFun

variable {r : ℚ} {d : wordStabilizer g → ℚ}

/-- The function of the core on the subgroup, as a homomorphism. -/
def trivialHom (hd : IsCoreFun r d) : trivialSubgroup g →* Multiplicative ℚ :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (d a)) fun a b => by
    rw [Subgroup.coe_mul, hd.apply_mul_of_trivial_right b.2.1 b.2.2, ofAdd_add]

/-- The value at a power. -/
theorem apply_zpow (hd : IsCoreFun r d) {a : wordStabilizer g} (ha : a ∈ trivialSubgroup g)
    (n : ℤ) : d (a ^ n) = n * d a := by
  have h := map_zpow hd.trivialHom ⟨a, ha⟩ n
  simpa [trivialHom, ← ofAdd_zsmul] using congrArg Multiplicative.toAdd h

/-- The elements of the subgroup of value zero. -/
def zeroSubgroup (hd : IsCoreFun r d) : Subgroup (wordStabilizer g) :=
  hd.trivialHom.ker.map (trivialSubgroup g).subtype

/-- Membership in that subgroup. -/
theorem mem_zeroSubgroup (hd : IsCoreFun r d) {a : wordStabilizer g} :
    a ∈ hd.zeroSubgroup ↔ a ∈ trivialSubgroup g ∧ d a = 0 := by
  rw [zeroSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨b, hb⟩, h0, rfl⟩
    exact ⟨hb, by simpa [trivialHom, MonoidHom.mem_ker] using h0⟩
  · exact fun ⟨ha, h0⟩ => ⟨⟨a, ha⟩, by simp [trivialHom, MonoidHom.mem_ker, h0], rfl⟩

/-- That subgroup is normal. -/
theorem zeroSubgroup_normal (hd : IsCoreFun r d) : hd.zeroSubgroup.Normal :=
  ⟨fun a ha q => by
    rw [mem_zeroSubgroup] at ha ⊢
    exact ⟨crossed_conj_of_trivial ha.1.1 ha.1.2 q,
      by rw [hd.apply_conj_of_trivial ha.1.1 ha.1.2, ha.2]⟩⟩

/-- **The function of the core vanishes on the third lower central term of the kernel of the
action on the classes.** -/
theorem apply_lowerCentralSeries_two (hd : IsCoreFun r d) {T : Subgroup (wordStabilizer g)}
    (hT : ∀ a ∈ T, classMatrix (a : Aut g) = 1) {a : wordStabilizer g}
    (ha : a ∈ T.lowerCentralSeries 2) : a ∈ hd.zeroSubgroup := by
  have h1 : T.lowerCentralSeries 1 ≤ trivialSubgroup g := by
    refine Subgroup.commutator_le.2 fun x hx y hy => ?_
    have hm : ∀ {u : wordStabilizer g}, u ∈ T → classMatrix ((u⁻¹ : wordStabilizer g) : Aut g) = 1 :=
      fun hu => hT _ (inv_mem hu)
    refine ⟨hT _ (mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)), ?_⟩
    have hinv : ∀ {u : wordStabilizer g}, u ∈ T →
        crossed ((u⁻¹ : wordStabilizer g) : Aut g) = -crossed (u : Aut g) := fun {u} hu => by
      have h := crossed_mul u u⁻¹
      rw [mul_inv_cancel, Subgroup.coe_one, crossed_one, hT u hu, Matrix.one_mulVec] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    rw [commutatorElement_def, crossed_mul, crossed_mul, crossed_mul,
      hT _ (mul_mem (mul_mem hx hy) (inv_mem hx)), hT _ (mul_mem hx hy), hT x hx, hinv hx, hinv hy,
      Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
    abel
  refine (Subgroup.commutator_le.2 fun c hc x _ => ?_ :
    ⁅T.lowerCentralSeries 1, T⁆ ≤ hd.zeroSubgroup) ha
  obtain ⟨hc1, hc2⟩ := h1 hc
  have hx := crossed_conj_of_trivial (inv_mem (h1 hc)).1 (inv_mem (h1 hc)).2 x
  rw [commutatorElement_def, show c * x * c⁻¹ * x⁻¹ = c * (x * c⁻¹ * x⁻¹) by group,
    mem_zeroSubgroup]
  refine ⟨mul_mem (h1 hc) hx, ?_⟩
  rw [hd.apply_mul_of_trivial_right hx.1 hx.2,
    hd.apply_conj_of_trivial (inv_mem (h1 hc)).1 (inv_mem (h1 hc)).2, hd.apply_inv, add_neg_cancel]

end IsCoreFun

/-- **An element of the third term on which the function of the core does not vanish.** -/
theorem exists_thirdTerm_apply_ne_zero (hg : 2 ≤ g) :
    ∃ a : wordStabilizer g, a ∈ Subgroup.normalClosure (blockTwists g) ∧
      (∀ x, (a : Aut g) x * x⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3) ∧
      ∀ d : wordStabilizer g → ℚ, IsCoreFun 3 d →
        (∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1)) → d a ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨b, hb, h⟩ := exists_thirdTerm n
  have hle : singleTwists (2 + n) ⊆ blockTwists (2 + n) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, _, _, rfl⟩
  have hb' := Subgroup.normalClosure_mono hle hb
  have ht2 : blockTwist 0 2 (by omega) ∈ Subgroup.normalClosure (blockTwists (2 + n)) :=
    Subgroup.subset_normalClosure ⟨0, 2, by omega, rfl⟩
  refine ⟨(blockTwist 0 2 (by omega) ^ (12 : ℤ) * b) ^ 3,
    Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ ht2 _) hb') _, h,
    fun d hd hval => ?_⟩
  have h0 : b ∈ hd.zeroSubgroup := by
    have := hd.zeroSubgroup_normal
    refine Subgroup.normalClosure_le_normal ?_ hb
    rintro _ ⟨i, rfl⟩
    exact hd.mem_zeroSubgroup.2 ⟨crossed_blockTwistAut, by rw [hval]; simp⟩
  obtain ⟨hbm, hbd⟩ := hd.mem_zeroSubgroup.1 h0
  have ht : blockTwist 0 2 (by omega) ∈ trivialSubgroup (2 + n) := crossed_blockTwistAut
  rw [← zpow_natCast, hd.apply_zpow (mul_mem (zpow_mem ht _) hbm),
    hd.apply_mul_of_trivial_right hbm.1 hbm.2, hd.apply_zpow ht, hbd, hval]
  norm_num

/-- No power of an element with a value other than zero lies in the third lower central term of
the kernel of the action. -/
theorem zpow_mem_lowerCentralSeries_two {r : ℚ} {d : wordStabilizer g → ℚ} (hd : IsCoreFun r d)
    {T : Subgroup (wordStabilizer g)} (hT : ∀ a ∈ T, classMatrix (a : Aut g) = 1)
    {a : wordStabilizer g} (ha : a ∈ trivialSubgroup g) (hne : d a ≠ 0) {m : ℤ}
    (hm : a ^ m ∈ T.lowerCentralSeries 2) : m = 0 := by
  have h := (hd.mem_zeroSubgroup.1 (hd.apply_lowerCentralSeries_two hT hm)).2
  rw [hd.apply_zpow ha] at h
  exact_mod_cast (mul_eq_zero.1 h).resolve_right hne

end FiniteTypeFoundations.MoritaCore
