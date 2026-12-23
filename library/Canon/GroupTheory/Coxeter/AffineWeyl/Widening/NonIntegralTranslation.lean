import Canon.GroupTheory.Coxeter.AffineWeyl


noncomputable section

open RootPairing

namespace BernsteinElementWidening

def awRootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 1 else -1, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

def awCorootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 2 else -2, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

theorem awRootEmb_apply (b : Bool) : awRootEmb b = bif b then 1 else -1 := rfl

theorem awCorootEmb_apply (b : Bool) : awCorootEmb b = bif b then 2 else -2 := rfl

theorem aw_mul_bijective : Function.Bijective (LinearMap.mul ℚ ℚ) := by
  refine ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1, fun f ↦ ⟨f 1, ?_⟩⟩
  ext; simp

def awPairing : RootPairing Bool ℚ ℚ ℚ :=
  { toLinearMap := LinearMap.mul ℚ ℚ
    isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ aw_mul_bijective
    root := awRootEmb
    coroot := awCorootEmb
    root_coroot_two := fun i ↦ by cases i <;> norm_num [awRootEmb_apply, awCorootEmb_apply]
    reflectionPerm := fun _ ↦ Equiv.swap true false
    reflectionPerm_root := fun i j ↦ by
      cases i <;> cases j <;>
        norm_num [awRootEmb_apply, awCorootEmb_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
    reflectionPerm_coroot := fun i j ↦ by
      cases i <;> cases j <;>
        norm_num [awRootEmb_apply, awCorootEmb_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right] }

theorem awPairing_root (b : Bool) : awPairing.root b = bif b then 1 else -1 := rfl

theorem awPairing_coroot (b : Bool) : awPairing.coroot b = bif b then 2 else -2 := rfl

theorem awPairing_toLinearMap (x y : ℚ) : awPairing.toLinearMap x y = x * y := rfl

theorem awPairing_coroot' (b : Bool) (x : ℚ) :
    awPairing.coroot' b x = x * (bif b then 2 else -2) := rfl

theorem awPairing_affineReflection (b : Bool) (m : ℤ) (x : ℚ) :
    awPairing.affineReflection b m x = (bif b then (m : ℚ) else -m) - x := by
  cases b <;>
    simp [RootPairing.reflection_apply, awPairing_root, awPairing_coroot,
      awPairing_toLinearMap] <;> ring

theorem awPairing_affineReflection_eq_true (m : ℤ) :
    awPairing.affineReflection false (-m) = awPairing.affineReflection true m := by
  ext x
  simp only [awPairing_affineReflection, Int.cast_neg, neg_neg, cond_false, cond_true]

def awBaseStd : awPairing.Base :=
  { support := {true}
    linearIndepOn_root := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff, awPairing_root]
      norm_num
    linearIndepOn_coroot := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
      show (2 : ℚ) ≠ 0
      norm_num
    root_mem_or_neg_mem := fun i ↦ by
      cases i
      · right; exact AddSubmonoid.subset_closure ⟨true, by simp, by simp [awPairing_root]⟩
      · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    coroot_mem_or_neg_mem := fun i ↦ by
      cases i
      · right; exact AddSubmonoid.subset_closure ⟨true, by simp, by
          show (2 : ℚ) = -(-2); norm_num⟩
      · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩ }

def awBaseOpp : awPairing.Base :=
  { support := {false}
    linearIndepOn_root := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff, awPairing_root]
      norm_num
    linearIndepOn_coroot := by
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
      show (-2 : ℚ) ≠ 0
      norm_num
    root_mem_or_neg_mem := fun i ↦ by
      cases i
      · left; exact AddSubmonoid.subset_closure ⟨false, by simp, rfl⟩
      · right; exact AddSubmonoid.subset_closure ⟨false, by simp, by simp [awPairing_root]⟩
    coroot_mem_or_neg_mem := fun i ↦ by
      cases i
      · left; exact AddSubmonoid.subset_closure ⟨false, by simp, rfl⟩
      · right; exact AddSubmonoid.subset_closure ⟨false, by simp, by
          show (-2 : ℚ) = -2; rfl⟩ }

theorem awBaseStd_isPos_iff (i : Bool) : awBaseStd.IsPos i ↔ i = true := by
  have ht : awBaseStd.IsPos true :=
    RootPairing.Base.isPos_of_mem_support (b := awBaseStd) (by simp [awBaseStd])
  cases i
  · simp only [Bool.false_eq_true, iff_false]
    exact (RootPairing.Base.IsPos.neg_iff_not awBaseStd false).mp ht
  · simpa using ht

theorem awBaseOpp_isPos_iff (i : Bool) : awBaseOpp.IsPos i ↔ i = false := by
  have hf : awBaseOpp.IsPos false :=
    RootPairing.Base.isPos_of_mem_support (b := awBaseOpp) (by simp [awBaseOpp])
  cases i
  · simpa using hf
  · simp only [Bool.true_eq_false, iff_false]
    exact (RootPairing.Base.IsPos.neg_iff_not awBaseOpp true).mp hf

def awS (m : ℤ) : awPairing.affineWeylGroup :=
  ⟨awPairing.affineReflection true m, Subgroup.subset_closure ⟨(true, m), rfl⟩⟩

theorem awS_apply (m : ℤ) (x : ℚ) :
    ((awS m : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = m - x := by
  show awPairing.affineReflection true m x = _
  rw [awPairing_affineReflection]; rfl

theorem awS_mul_self (m : ℤ) : awS m * awS m = 1 := by
  refine Subtype.ext (AffineEquiv.ext fun x ↦ ?_)
  simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, awS_apply,
    OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
  ring

def awToAffine : CoxeterMatrix.infiniteDihedral.Group →* awPairing.affineWeylGroup :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift ⟨fun i ↦ awS (i : ℕ), by
    intro i i'
    by_cases h : i = i'
    · subst h; simp [CoxeterMatrix.infiniteDihedral, awS_mul_self]
    · simp [CoxeterMatrix.infiniteDihedral, h]⟩

abbrev awSimple (i : Fin 2) : CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i

theorem awToAffine_simple (i : Fin 2) : awToAffine (awSimple i) = awS (i : ℕ) :=
  CoxeterSystem.lift_apply_simple _ _ i

abbrev awT : CoxeterMatrix.infiniteDihedral.Group := awSimple 1 * awSimple 0

theorem awToAffine_awT_zpow (k : ℤ) (x : ℚ) :
    ((awToAffine (awT ^ k) : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k + x := by
  have ht : ((awToAffine awT : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) =
      AffineEquiv.constVAdd ℚ ℚ (1 : ℚ) := by
    ext x
    simp only [map_mul, awToAffine_simple, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply, awS_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one]
    ring
  rw [map_zpow, Subgroup.coe_zpow, ht, ← AffineEquiv.constVAdd_zsmul]
  simp

theorem awToAffine_awT_zpow_mul (k : ℤ) (x : ℚ) :
    ((awToAffine (awT ^ k * awSimple 0) : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k - x := by
  rw [map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, awToAffine_awT_zpow,
    awToAffine_simple, awS_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Int.cast_zero]
  ring

theorem awSimple_zero_mul_awT_zpow (k : ℤ) : awSimple 0 * awT ^ k = awT ^ (-k) * awSimple 0 := by
  have hs : ∀ i, awSimple i * awSimple i = 1 := fun i ↦ by simp
  have h1 : awSimple 0 * awT * (awSimple 0)⁻¹ = awT⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (hs 0), mul_inv_rev, inv_eq_of_mul_eq_one_right (hs 0),
      inv_eq_of_mul_eq_one_right (hs 1), mul_assoc, mul_assoc, hs 0, mul_one]
  have h0 : (awSimple 0)⁻¹ = awSimple 0 := inv_eq_of_mul_eq_one_right (hs 0)
  have h2 := conj_zpow (a := awSimple 0) (b := awT) (i := k)
  rw [h1, inv_zpow', h0] at h2
  rw [h2, mul_assoc (awSimple 0 * awT ^ k), hs 0, mul_one]

theorem aw_exists_normalForm (w : CoxeterMatrix.infiniteDihedral.Group) :
    ∃ k : ℤ, w = awT ^ k ∨ w = awT ^ k * awSimple 0 := by
  induction w using CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    have hs : ∀ i, awSimple i * awSimple i = 1 := fun i ↦ by simp
    have h1 : awSimple 1 = awT * awSimple 0 := by rw [mul_assoc, hs 0, mul_one]
    obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases i
    · exact ⟨-k, Or.inr (awSimple_zero_mul_awT_zpow k)⟩
    · refine ⟨1 - k, Or.inr ?_⟩
      show awSimple 1 * awT ^ k = _
      rw [h1, mul_assoc, awSimple_zero_mul_awT_zpow, ← mul_assoc, ← zpow_one_add, sub_eq_add_neg]
    · refine ⟨-k, Or.inl ?_⟩
      show awSimple 0 * (awT ^ k * awSimple 0) = _
      rw [← mul_assoc, awSimple_zero_mul_awT_zpow, mul_assoc, hs 0, mul_one]
    · refine ⟨1 - k, Or.inl ?_⟩
      show awSimple 1 * (awT ^ k * awSimple 0) = _
      rw [h1, mul_assoc awT, ← mul_assoc (awSimple 0) (awT ^ k), awSimple_zero_mul_awT_zpow,
        mul_assoc (awT ^ (-k)), hs 0, mul_one, ← zpow_one_add, sub_eq_add_neg]

theorem awToAffine_injective : Function.Injective awToAffine := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  have hw' : ∀ x : ℚ, ((awToAffine w : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = x := by
    intro x; rw [hw]; rfl
  obtain ⟨k, rfl | rfl⟩ := aw_exists_normalForm w
  · have := hw' 0
    rw [awToAffine_awT_zpow, add_zero, Int.cast_eq_zero] at this
    rw [this, zpow_zero]
  · have h0 := hw' 0
    have h1 := hw' 1
    rw [awToAffine_awT_zpow_mul] at h0 h1
    linarith

theorem awToAffine_surjective : Function.Surjective awToAffine := by
  have hle :
      awPairing.affineWeylGroup ≤ awToAffine.range.map awPairing.affineWeylGroup.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨b, m⟩, rfl⟩
    refine ⟨awToAffine (awT ^ (bif b then m else -m) * awSimple 0), ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [Subgroup.coe_subtype, awToAffine_awT_zpow_mul, awPairing_affineReflection]
    cases b <;> simp
  intro w
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle w.2
  exact ⟨g, Subtype.ext hg⟩

def awCoxeterSystem : CoxeterSystem CoxeterMatrix.infiniteDihedral awPairing.affineWeylGroup :=
  ⟨(MulEquiv.ofBijective awToAffine ⟨awToAffine_injective, awToAffine_surjective⟩).symm⟩

theorem awCoxeterSystem_simple (i : Fin 2) :
    ((awCoxeterSystem.simple i : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) =
      awPairing.affineReflection true (i : ℕ) := by
  show ((awToAffine (awSimple i) : awPairing.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) = _
  rw [awToAffine_simple]; rfl

theorem aw_two_mul_eq_int {i : Bool} {m : ℤ} {y : ℚ} (h : awPairing.coroot' i y = m) :
    ∃ k : ℤ, awPairing.coroot' true y = k := by
  rw [awPairing_coroot'] at h
  cases i
  · refine ⟨-m, ?_⟩
    rw [awPairing_coroot']
    simp only [cond_false] at h
    simp only [cond_true, Int.cast_neg]
    linarith
  · exact ⟨m, h⟩

theorem isAlcoveWallSystem_awBaseStd : awPairing.IsAlcoveWallSystem awCoxeterSystem awBaseStd := by
  intro r
  constructor
  · rintro ⟨s, rfl⟩
    rw [awCoxeterSystem_simple]
    fin_cases s
    · refine ⟨true, 0, 0, by simp, by simp, fun j _ ↦ by simp, fun j n hn ↦ ?_⟩
      have hn0 : n = 0 := by exact_mod_cast (by simpa using hn.symm : (n : ℚ) = 0)
      subst hn0
      cases j
      · simpa using awPairing_affineReflection_eq_true 0
      · rfl
    · refine ⟨true, 1, 1 / 2, by simp, ?_, fun j hj ↦ ?_, fun j n hn ↦ ?_⟩
      · rw [awPairing_coroot']; norm_num
      · obtain rfl := (awBaseStd_isPos_iff j).mp hj
        rw [awPairing_coroot']; norm_num
      · rw [awPairing_coroot'] at hn
        cases j
        · have hn1 : n = -1 := by
            have : (n : ℚ) = -1 := by norm_num at hn; linarith
            exact_mod_cast this
          subst hn1
          simpa using awPairing_affineReflection_eq_true 1
        · have hn1 : n = 1 := by
            have : (n : ℚ) = 1 := by norm_num at hn; linarith
            exact_mod_cast this
          subst hn1
          rfl
  · rintro ⟨i, m, y, rfl, hy, hcl, hgen⟩
    obtain ⟨k, hk⟩ := aw_two_mul_eq_int hy
    obtain ⟨h0, h1⟩ := hcl true ((awBaseStd_isPos_iff true).mpr rfl)
    rw [hk] at h0 h1
    have hk0 : 0 ≤ k := by exact_mod_cast h0
    have hk1 : k ≤ 1 := by exact_mod_cast h1
    rw [← hgen true k hk]
    interval_cases k
    · exact ⟨0, by rw [awCoxeterSystem_simple]; rfl⟩
    · exact ⟨1, by rw [awCoxeterSystem_simple]; rfl⟩

theorem not_isAlcoveWallSystem_awBaseOpp :
    ¬ awPairing.IsAlcoveWallSystem awCoxeterSystem awBaseOpp := by
  intro h
  obtain ⟨i, m, y, hr, hy, hcl, hgen⟩ :=
    (h (awPairing.affineReflection true 1)).mp ⟨1, awCoxeterSystem_simple 1⟩
  obtain ⟨k, hk⟩ := aw_two_mul_eq_int hy
  have hk1 := congrArg (fun f : ℚ ≃ᵃ[ℚ] ℚ ↦ f 0) (hgen true k hk)
  simp only [awPairing_affineReflection, cond_true, sub_zero] at hk1
  have hk1' : k = 1 := by exact_mod_cast hk1
  obtain ⟨h0, -⟩ := hcl false ((awBaseOpp_isPos_iff false).mpr rfl)
  rw [awPairing_coroot'] at h0 hk
  rw [hk1'] at hk
  simp only [cond_false, cond_true, Int.cast_one] at h0 hk
  linarith

def braidToWeyl (L : AddSubgroup ℚ) :
    awPairing.affineBraidGroup L awCoxeterSystem →* awPairing.extendedAffineWeylGroup L :=
  PresentedGroup.toGroup (f := id) (by
    rintro r ⟨v, w, -, rfl⟩
    simp)

theorem braidToWeyl_of (L : AddSubgroup ℚ) (w : awPairing.extendedAffineWeylGroup L) :
    braidToWeyl L (LengthBraidGroup.of w) = w :=
  PresentedGroup.toGroup.of _

theorem braidToWeyl_bernsteinLift (L : AddSubgroup ℚ) (b : awPairing.Base) (l : L)
    (hl : (l : ℚ) ∈ awPairing.flip.dominantChamber {i | b.IsPos i}) :
    ((braidToWeyl L (awPairing.bernsteinLift L awCoxeterSystem b l) :
      awPairing.extendedAffineWeylGroup L) : ℚ ≃ᵃ[ℚ] ℚ) = AffineEquiv.constVAdd ℚ ℚ (l : ℚ) := by
  unfold bernsteinLift
  split_ifs with h
  · obtain ⟨-, -, hsub⟩ := h.choose_spec
    have hl' : (l : ℚ) = (h.choose.1 : ℚ) - h.choose.2 := by
      rw [← AddSubgroup.coe_sub]
      exact congrArg Subtype.val hsub
    simp only [map_mul, map_inv, translationLift, braidToWeyl_of, Subgroup.coe_mul,
      Subgroup.coe_inv]
    rw [hl', sub_eq_add_neg, AffineEquiv.constVAdd_add, ← AffineEquiv.constVAdd_symm,
      ← AffineEquiv.inv_def, ← AffineEquiv.mul_def]
  · exact (h ⟨(l, 0), hl, fun i _ ↦ by simp, by simp⟩).elim

def third : (⊤ : AddSubgroup ℚ) := ⟨1 / 3, AddSubgroup.mem_top _⟩

theorem third_mem_dominantChamber :
    ((third : (⊤ : AddSubgroup ℚ)) : ℚ) ∈
      awPairing.flip.dominantChamber {i | awBaseStd.IsPos i} := by
  intro i hi
  obtain rfl := (awBaseStd_isPos_iff i).mp hi
  show (0 : ℚ) ≤ 1 / 3 * 2
  norm_num

theorem braidToWeyl_bernsteinElement_third :
    ((braidToWeyl ⊤ (awPairing.bernsteinElement ⊤ awCoxeterSystem awBaseStd
      isAlcoveWallSystem_awBaseStd third) : awPairing.extendedAffineWeylGroup ⊤) :
      ℚ ≃ᵃ[ℚ] ℚ) = AffineEquiv.constVAdd ℚ ℚ (1 / 3 : ℚ) :=
  braidToWeyl_bernsteinLift ⊤ awBaseStd third third_mem_dominantChamber

theorem bernsteinElement_third_ne_one :
    awPairing.bernsteinElement ⊤ awCoxeterSystem awBaseStd isAlcoveWallSystem_awBaseStd third ≠
      1 := by
  intro h
  have h1 := braidToWeyl_bernsteinElement_third
  rw [h, map_one] at h1
  have h2 := congrArg (fun f : ℚ ≃ᵃ[ℚ] ℚ ↦ f 0) h1
  norm_num at h2

theorem third_not_mem_weightLattice : (1 / 3 : ℚ) ∉ awPairing.weightLattice := by
  intro h
  obtain ⟨n, hn⟩ := (Submodule.mem_iInf _).mp h.2 true
  have hn' : (n : ℚ) * 3 = 2 := by
    have : (n : ℚ) = 1 / 3 * 2 := hn
    rw [this]; norm_num
  have : n * 3 = 2 := by exact_mod_cast hn'
  omega

theorem top_ne_weightLattice : (⊤ : AddSubgroup ℚ) ≠ awPairing.weightLattice.toAddSubgroup := by
  intro h
  have h3 : (1 / 3 : ℚ) ∈ (⊤ : AddSubgroup ℚ) := AddSubgroup.mem_top _
  rw [h] at h3
  exact third_not_mem_weightLattice h3

theorem half_mem_weightLattice : (1 / 2 : ℚ) ∈ awPairing.weightLattice := by
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun i ↦ ?_⟩
  · show (1 / 2 : ℚ) ∈ awPairing.rootSpan ℚ
    have h : (1 / 2 : ℚ) = (1 / 2 : ℚ) • awPairing.root true := by
      rw [awPairing_root]; norm_num
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)
  · cases i
    · exact ⟨-1, by show ((-1 : ℤ) : ℚ) = 1 / 2 * -2; norm_num⟩
    · exact ⟨1, by show ((1 : ℤ) : ℚ) = 1 / 2 * 2; norm_num⟩

theorem braidToWeyl_bernsteinElement_half :
    ((braidToWeyl awPairing.weightLattice.toAddSubgroup
      (awPairing.bernsteinElement awPairing.weightLattice.toAddSubgroup awCoxeterSystem awBaseStd
        isAlcoveWallSystem_awBaseStd ⟨1 / 2, half_mem_weightLattice⟩) :
      awPairing.extendedAffineWeylGroup awPairing.weightLattice.toAddSubgroup) :
      ℚ ≃ᵃ[ℚ] ℚ) = AffineEquiv.constVAdd ℚ ℚ (1 / 2 : ℚ) :=
  braidToWeyl_bernsteinLift _ awBaseStd ⟨1 / 2, half_mem_weightLattice⟩ (by
    intro i hi
    obtain rfl := (awBaseStd_isPos_iff i).mp hi
    show (0 : ℚ) ≤ 1 / 2 * 2
    norm_num)

def negThird : (⊤ : AddSubgroup ℚ) := ⟨-(1 / 3), AddSubgroup.mem_top _⟩

theorem braidToWeyl_bernsteinLift_negThird :
    ((braidToWeyl ⊤ (awPairing.bernsteinLift ⊤ awCoxeterSystem awBaseOpp negThird) :
      awPairing.extendedAffineWeylGroup ⊤) : ℚ ≃ᵃ[ℚ] ℚ) =
      AffineEquiv.constVAdd ℚ ℚ (-(1 / 3) : ℚ) :=
  braidToWeyl_bernsteinLift ⊤ awBaseOpp negThird (by
    intro i hi
    obtain rfl := (awBaseOpp_isPos_iff i).mp hi
    show (0 : ℚ) ≤ -(1 / 3) * -2
    norm_num)

end BernsteinElementWidening
