import Canon.Lemmas.ComparisonTheorems.QuantumAffine.NodeZeroBracket
import Canon.Lemmas.QuantumAffine.Borel.Affine

/-!
# The map from the quantum group of the affine datum to the quantum affine algebra

Let `C` be an indecomposable Cartan datum of finite type and `q` not a root of unity.  The
Drinfeld–Jimbo generators of the quantum affine algebra along a path to the highest root define a
map from the quantum group of the affine datum.

## Main definitions

* `ComparisonTheorems.QuantumAffine.IsJimboHom`: the maps with these values.

## Main statements

* `ComparisonTheorems.QuantumAffine.exists_isJimboHom`: such a map exists.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The algebra maps from the quantum group of the affine datum to the quantum affine algebra with
the Drinfeld–Jimbo generators along the path `(l, j)` as values. -/
structure IsJimboHom (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (l : List I) (j : I)
    (φ : Uq ℂ q (RootDatum.rootLattice (CartanDatum.affineExtension hC hind)) →ₐ[ℂ]
      QuantumAffine C q) : Prop where
  /-- The path leads to the highest root. -/
  path : IsHighestRootPath C l j
  /-- The monomials. -/
  map_K : ∀ μ, φ (Uq.K ℂ q _ μ) = ((cUnit C q ^ (2 * μ none) : (QuantumAffine C q)ˣ) : _) *
    (kWeight C q (C.finiteWeight μ) : QuantumAffine C q)
  /-- The raising generators of `I`. -/
  map_E : ∀ i, φ (Uq.E ℂ q _ (some i)) = x C q 1 i 0
  /-- The lowering generators of `I`. -/
  map_F : ∀ i, φ (Uq.F ℂ q _ (some i)) = x C q (-1) i 0
  /-- The raising generator of the node `none`. -/
  map_E_none : φ (Uq.E ℂ q _ none) = eZero C q l j
  /-- The lowering generator of the node `none`. -/
  map_F_none : ∃ a : ℂ, a ≠ 0 ∧ φ (Uq.F ℂ q _ none) = a • fZero C q l j

/-- The monomials past a root vector along a path. -/
theorem kWeight_mul_foldr (s : ℤˣ) (j : I) (r : ℤ) (ν : I → ℤ) (l : List I) :
    (kWeight C q ν : QuantumAffine C q) * l.foldr (wOperator C q s) (x C q s j r) =
      ((q ^ ((s : ℤ) * C.form (pathSum l j) (C.toWeight ν)) : ℂˣ) : ℂ) •
        (l.foldr (wOperator C q s) (x C q s j r) * (kWeight C q ν : QuantumAffine C q)) := by
  have hx (i : I) (r : ℤ) : (kWeight C q ν : QuantumAffine C q) * x C q s i r =
      ((q ^ ((s : ℤ) * C.form (Pi.single i 1) (C.toWeight ν)) : ℂˣ) : ℂ) •
        (x C q s i r * (kWeight C q ν : QuantumAffine C q)) := by
    rw [kWeight_mul_current, C.form_single_left, qPow, ← zpow_natCast q, ← zpow_mul, mul_left_comm]
  induction l with
  | nil =>
    have h : pathSum [] j = Pi.single j 1 := funext fun x => by simp [pathSum, Pi.single_apply]
    rw [h]
    exact hx j r
  | cons i l ih =>
    have h : pathSum (i :: l) j = Pi.single i 1 + pathSum l j := funext fun x => by
      simp only [pathSum, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
      rcases eq_or_ne x i with rfl | h
      · simp; ring
      · simp [h, Ne.symm h]
    have hk (t : ℤˣ) : Commute (kWeight C q ν : QuantumAffine C q) (k C q t i) := by
      rw [k_eq_kWeight, Commute, SemiconjBy, ← Units.val_mul, ← kWeight_add, add_comm, kWeight_add,
        Units.val_mul]
    set y := l.foldr (wOperator C q s) (x C q s j r)
    rw [List.foldr_cons, wOperator, h, C.form_add_left, mul_add, zpow_add, Units.val_mul, mul_sub,
      sub_mul, smul_sub]
    congr 1
    · rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc]
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, (hk s).eq, mul_assoc _ _ y, ih, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, mul_assoc (k C q s i), mul_assoc y, (hk (-s)).eq]
      simp only [mul_assoc, hx, mul_smul_comm, smul_smul]
      rw [mul_comm]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hpath

/-- The monomials past `e₀` and `f₀`. -/
theorem kWeight_mul_zero (ν : I → ℤ) :
    (kWeight C q ν : QuantumAffine C q) * eZero C q l j =
        ((q ^ (-∑ i, ν i * ((C.d i : ℤ) * C.toWeight C.highestRoot i)) : ℂˣ) : ℂ) •
          (eZero C q l j * (kWeight C q ν : QuantumAffine C q)) ∧
      (kWeight C q ν : QuantumAffine C q) * fZero C q l j =
        ((q ^ (∑ i, ν i * ((C.d i : ℤ) * C.toWeight C.highestRoot i)) : ℂˣ) : ℂ) •
          (fZero C q l j * (kWeight C q ν : QuantumAffine C q)) := by
  have hform : ∑ i, ν i * ((C.d i : ℤ) * C.toWeight C.highestRoot i) =
      C.form (pathSum l j) (C.toWeight ν) := by
    rw [C.form_toWeight_comm, hpath.2]
    rfl
  have hk (s : ℤˣ) : Commute (kWeight C q ν : QuantumAffine C q) (kTheta C q l j s) := by
    rw [kTheta]
    show _ * (kWeight C q _ : QuantumAffine C q) = (kWeight C q _ : QuantumAffine C q) * _
    rw [← Units.val_mul, ← kWeight_add, add_comm, kWeight_add, Units.val_mul]
  rw [hform]
  constructor
  · have h := kWeight_mul_foldr (C := C) (q := q) (-1) j 1 ν l
    rw [Units.val_neg, Units.val_one, neg_one_mul] at h
    rw [eZero, ← mul_assoc, h, smul_mul_assoc, mul_assoc, (hk _).eq, mul_assoc]
  · have h := kWeight_mul_foldr (C := C) (q := q) 1 j (-1) ν l
    rw [Units.val_one, one_mul] at h
    rw [fZero, ← mul_assoc, (hk _).eq, mul_assoc, h, mul_smul_comm, mul_assoc]

omit hpath in
include hC hind hq in
/-- **The Drinfeld–Jimbo relations give a map from the affine quantum group.** -/
theorem exists_isJimboHom : ∃ l j φ, IsJimboHom (q := q) hC hind l j φ := by
  classical
  obtain ⟨l, j, lam, hlam, hpath, hcom⟩ :=
    exists_eZero_commutator hC hind (not_isOfFinOrder_qPow (C := C) hq)
  rw [cHalfPow_eq, cHalfPow_eq] at hcom
  obtain ⟨hd, -⟩ := CartanDatum.rootNorm_highestRoot_eq hC hind
  set w : ℂ := (((q ^ C.affineScale none : ℂˣ) : ℂ) - ((q ^ C.affineScale none)⁻¹ : ℂˣ))⁻¹
  have hw : w ≠ 0 := by
    refine inv_ne_zero ?_
    rw [Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_not_isOfFinOrder
      (fun h => hq (h.of_pow (CartanDatum.rootNorm_highestRoot_eq hC hind).2.ne'))
  let fE : Option I → QuantumAffine C q
    | none => eZero C q l j
    | some i => x C q 1 i 0
  let fF : Option I → QuantumAffine C q
    | none => (w / lam) • fZero C q l j
    | some i => x C q (-1) i 0
  let fK : (Option I →₀ ℤ) → QuantumAffine C q :=
    fun μ => ((cUnit C q ^ (2 * μ none) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
      (kWeight C q (C.finiteWeight μ) : QuantumAffine C q)
  have hK : ∀ μ (y : QuantumAffine C q) (c : ℂ),
      (kWeight C q (C.finiteWeight μ) : QuantumAffine C q) * y =
        c • (y * (kWeight C q (C.finiteWeight μ) : QuantumAffine C q)) →
      fK μ * y = c • (y * fK μ) := fun μ y c h => by
    rw [mul_assoc, h, mul_smul_comm, (commute_cUnit_zpow _ _).left_comm]
  have hX : ∀ μ (s : ℤˣ) i, fK μ * x C q s i 0 =
      ((q ^ ((s : ℤ) *
        (RootDatum.rootLattice (CartanDatum.affineExtension hC hind)).pairing (some i) μ) : ℂˣ) :
          ℂ) • (x C q s i 0 * fK μ) := fun μ s i => hK _ _ _ (by
    rw [kWeight_mul_current, (CartanDatum.rootLattice_affineExtension_pairing hC hind μ).1, qPow,
      ← zpow_natCast q, ← zpow_mul, mul_left_comm])
  have hser : ∀ i : I, ∀ n : ℕ, C.toWeight C.highestRoot i = n →
      (CartanDatum.affineExtension hC hind).serreExp (some i) none = n + 1 := fun i n h => by
    simp [CartanDatum.serreExp, CartanDatum.affineExtension, CartanDatum.affineEntry, h]
    omega
  have hser' : ∀ i : I, ∃ m : ℕ, (CartanDatum.affineExtension hC hind).serreExp none (some i) =
      m + 1 ∧ (C.d i : ℤ) * C.toWeight C.highestRoot i = m * C.affineScale none := fun i => by
    have hn := (CartanDatum.affineExtension hC hind).cartan_nonpos none (some i) (by simp)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn)
    refine ⟨m, ?_, ?_⟩
    · simp only [CartanDatum.serreExp]
      omega
    · simp only [CartanDatum.affineExtension, Matrix.of_apply, CartanDatum.affineEntry, neg_neg]
        at hm
      rw [← CartanDatum.affineScale_mul_corootPairing hC hind, hm, mul_comm]
  refine ⟨l, j, Uq.lift fE fF fK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ⟨hpath, fun μ => Uq.lift_K .., fun i =>
    Uq.lift_E .., fun i => Uq.lift_F .., Uq.lift_E ..,
    ⟨w / lam, div_ne_zero hw hlam, Uq.lift_F ..⟩⟩⟩
  · simp [fK, kWeight_zero]
  · intro μ ν
    simp only [fK, map_add, kWeight_add, Finsupp.add_apply, mul_add, zpow_add, Units.val_mul]
    exact (commute_cUnit_zpow _ _).symm.mul_mul_mul_comm _ _
  · rintro μ (_ | i)
    · rw [(CartanDatum.rootLattice_affineExtension_pairing hC hind μ).2]
      exact hK _ _ _ (kWeight_mul_zero hpath _).1
    · simpa using hX μ 1 i
  · rintro μ (_ | i)
    · rw [(CartanDatum.rootLattice_affineExtension_pairing hC hind μ).2, neg_neg, mul_smul_comm,
        hK _ _ _ (kWeight_mul_zero hpath _).2, smul_mul_assoc, smul_comm]
    · simpa using hX μ (-1) i
  · rintro (_ | i)
    · have hfw : C.finiteWeight ((RootDatum.rootLattice
          (CartanDatum.affineExtension hC hind)).root none) = -C.highestRoot := by
        simpa [RootDatum.rootLattice] using CartanDatum.finiteWeight_single_none (C := C)
      have hn : (RootDatum.rootLattice (CartanDatum.affineExtension hC hind)).root none none = 1 :=
        by simp [RootDatum.rootLattice]
      simp only [fE, fF, fK, map_neg, hfw, neg_neg, mul_smul_comm, smul_mul_assoc, ← smul_sub, hcom,
        kTheta_one, kTheta_neg_one, hpath.2, smul_smul, Finsupp.neg_apply, hn, mul_one, mul_neg]
      congr 1
      rw [div_mul_cancel₀ _ hlam]
      rfl
    · have hfw : C.finiteWeight ((RootDatum.rootLattice
          (CartanDatum.affineExtension hC hind)).root (some i)) = Pi.single i 1 := by
        simpa [RootDatum.rootLattice] using CartanDatum.finiteWeight_single_some (C := C) i
      have hn : (RootDatum.rootLattice (CartanDatum.affineExtension hC hind)).root (some i) none =
        0 := by simp [RootDatum.rootLattice]
      simp only [fE, fF, fK, map_neg, hfw, ← Pi.single_neg, kWeight_single, zpow_one, zpow_neg_one,
        Finsupp.neg_apply, hn, neg_zero, mul_zero, zpow_zero, Units.val_one, one_mul,
        x_zero_commutator]
      rfl
  · rintro (_ | i) (_ | a) h
    · exact absurd rfl h
    · exact (x_neg_mul_eZero hC hind hq hpath a).symm
    · simp only [fE, fF, mul_smul_comm, smul_mul_assoc, x_pos_mul_fZero hC hind hq hpath i]
    · exact x_mul_x_of_ne (fun h' => h (by rw [h'])) _ _
  · rintro (_ | i) (_ | a) h
    · exact absurd rfl h
    · obtain ⟨m, hm, hm'⟩ := hser' a
      rw [hm]
      exact qSerre_eZero_x hC hind hq hpath a hd hm'
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (CartanDatum.toWeight_highestRoot_nonneg' hC hind i)
      rw [hser i n hn]
      exact qSerre_x_eZero hC hind hq hpath i hn
    · exact qSerre_x_zero 1 (fun h' => h (by rw [h']))
  · rintro (_ | i) (_ | a) h
    · exact absurd rfl h
    · obtain ⟨m, hm, hm'⟩ := hser' a
      rw [hm]
      show qSerre ℂ _ _ ((w / lam) • _) _ = 0
      rw [← one_smul ℂ (fF (some a)), qSerre_smul_smul_eq]
      exact smul_eq_zero_of_right _ (qSerre_fZero_x hC hind hq hpath a hd hm')
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (CartanDatum.toWeight_highestRoot_nonneg' hC hind i)
      rw [hser i n hn]
      show qSerre ℂ _ _ _ ((w / lam) • _) = 0
      rw [← one_smul ℂ (fF (some i)), qSerre_smul_smul_eq]
      exact smul_eq_zero_of_right _ (qSerre_x_fZero hC hind hq hpath i hn)
    · exact qSerre_x_zero (-1) (fun h' => h (by rw [h']))

end ComparisonTheorems.QuantumAffine
