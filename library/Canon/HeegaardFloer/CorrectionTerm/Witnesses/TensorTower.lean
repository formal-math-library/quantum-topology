/-
The bottom of the tower of a tensor product.
-/
import Canon.Lemmas.FloerTheory.MirrorSigns.RationalBottom
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The bottom of the tower of a tensor product

The complex of a connected sum is the tensor product of the complexes of the summands: its
generators are the pairs, and along each arrow one of the two moves, the second with the sign of
the parity of the first.  The folded complex of the pairs is the tensor product of the folded
complexes, so when over a field both have one class the pairs have one class too.  Hence the bottoms
of two towers add up, over a field and over the integers, where they are those over the rationals.

## Main definitions

* `FloerAnalysis.TensorTower.pairCounts`: the counts between pairs.

## Main results

* `FloerAnalysis.TensorTower.isGradedBy_pairCounts`: the degrees add up.
* `FloerAnalysis.TensorTower.isLevelTowerBottom_pairCounts`,
  `FloerAnalysis.TensorTower.isLevelTowerBottom_pairCounts_int`: the bottoms add up.
-/

open scoped Polynomial LaurentPolynomial TensorProduct
open HeegaardFloer FloerAnalysis.GradedTower

noncomputable section

namespace FloerAnalysis.TensorTower

/-! ### Complexes with one class -/

section Complex

variable {K V V' : Type*} [Field K] [AddCommGroup V] [AddCommGroup V'] [Module K V] [Module K V']
  {d : Module.End K V} {d' : Module.End K V'} {z : V} {z' : V'}

/-- A functional that separates a vector from a subspace. -/
theorem exists_dual {S : Submodule K V} (hz : z ∉ S) :
    ∃ φ : V →ₗ[K] K, (∀ v ∈ S, φ v = 0) ∧ φ z = 1 := by
  obtain ⟨φ, h₁, h₂⟩ := S.exists_le_ker_of_notMem hz
  exact ⟨(φ z)⁻¹ • φ, fun v hv => by simp [LinearMap.mem_ker.1 (h₂ hv)], by simp [h₁]⟩

/-- A complex with one class `z` contracts to it. -/
theorem exists_contraction (hsq : ∀ v, d (d v) = 0) (hzn : z ∉ LinearMap.range d)
    (hone : ∀ w, d w = 0 → ∃ r : K, w - r • z ∈ LinearMap.range d) :
    ∃ (φ : V →ₗ[K] K) (h : Module.End K V), (∀ v, φ (d v) = 0) ∧
      ∀ v, v = φ v • z + (d (h v) + h (d v)) := by
  obtain ⟨φ, h₁, h₂⟩ := exists_dual hzn
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict
    (LinearMap.range_rangeRestrict d)
  have hdg : ∀ v, d (g v) = v := fun v => congrArg Subtype.val (DFunLike.congr_fun hg v)
  let c : Module.End K V := LinearMap.id - g ∘ₗ d.rangeRestrict
  have hc : ∀ v, c v = v - g (d.rangeRestrict v) := fun v => rfl
  have hcd : ∀ v, c (d v) = d v := fun v => by
    rw [hc, show d.rangeRestrict (d v) = 0 from Subtype.ext (hsq v), map_zero, sub_zero]
  have hP : ∀ v, (c - (φ ∘ₗ c).smulRight z) v ∈ LinearMap.range d := fun v => by
    obtain ⟨r, u, hu⟩ := hone (c v) (by rw [hc, map_sub, hdg]; exact sub_self _)
    have hr : φ (c v) = r := by
      have := h₁ _ ⟨u, rfl⟩
      rw [hu, map_sub, map_smul, h₂, smul_eq_mul, mul_one] at this
      exact sub_eq_zero.1 this
    exact ⟨u, hu.trans (by simp [hr])⟩
  refine ⟨φ ∘ₗ c, g ∘ₗ (c - (φ ∘ₗ c).smulRight z).codRestrict _ hP, fun v => ?_, fun v => ?_⟩
  · rw [LinearMap.comp_apply, hcd]
    exact h₁ _ ⟨v, rfl⟩
  · have e : (c - (φ ∘ₗ c).smulRight z).codRestrict _ hP (d v) = d.rangeRestrict v :=
      Subtype.ext (by simp [hcd, h₁ _ ⟨v, rfl⟩])
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, e, hdg]
    simp only [LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply]
    rw [hc]
    abel

/-- The contraction may be taken odd: `q` projects to the part of one parity, that of `z`, and the
differential changes the parity. -/
theorem exists_odd_contraction (hsq : ∀ v, d (d v) = 0) (hzn : z ∉ LinearMap.range d)
    (hone : ∀ w, d w = 0 → ∃ r : K, w - r • z ∈ LinearMap.range d) {q : Module.End K V}
    (hqq : ∀ v, q (q v) = q v) (hqd : ∀ v, q (d v) = d (v - q v)) (hqz : q z = z) :
    ∃ (φ : V →ₗ[K] K) (h : Module.End K V), (∀ v, φ (d v) = 0) ∧ (∀ v, φ (q v) = φ v) ∧
      (∀ v, q (h v) = h (v - q v)) ∧ ∀ v, v = φ v • z + (d (h v) + h (d v)) := by
  obtain ⟨φ, h, hφ, hh⟩ := exists_contraction hsq hzn hone
  have hdq : ∀ v, d (q v) = d v - q (d v) := fun v => by rw [hqd, map_sub, sub_sub_cancel]
  refine ⟨φ ∘ₗ q, (LinearMap.id - q) ∘ₗ h ∘ₗ q + q ∘ₗ h ∘ₗ (LinearMap.id - q), fun v => ?_,
    fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [LinearMap.comp_apply, hqd, hφ]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hqq]
  · simp [hqq]
  · have h₁ : q v = φ (q v) • z + (q (d (h (q v))) + q (h (d (q v)))) := by
      simpa [hqq, hqz] using congrArg q (hh (q v))
    have h₂ : 0 = φ (v - q v) • z + (q (d (h (v - q v))) + q (h (d (v - q v)))) := by
      simpa only [map_add, map_smul, map_sub, hqq, hqz, sub_self] using congrArg q (hh (v - q v))
    refine (show v = q v + ((v - q v) - 0) by abel).trans
      ((congrArg₂ (· + ·) h₁ (congrArg₂ (· - ·) (hh (v - q v)) h₂)).trans ?_)
    change _ = φ (q v) • z + (d ((h (q v) - q (h (q v))) + q (h (v - q v))) +
      ((h (q (d v)) - q (h (q (d v)))) + q (h (d v - q (d v)))))
    rw [map_add d, ← hqd (h (q v)), hdq (h _), ← hdq v, hqd v]
    abel

/-- **The tensor product of complexes with one class has one class**: `e` is the sign of the
parity, up to the sign `σ` of that of `z`. -/
theorem exists_eq_smul_tmul_add (hsq : ∀ v, d (d v) = 0) (hz : d z = 0)
    (hzn : z ∉ LinearMap.range d)
    (hone : ∀ w, d w = 0 → ∃ r : K, w - r • z ∈ LinearMap.range d)
    (hone' : ∀ w, d' w = 0 → ∃ r : K, w - r • z' ∈ LinearMap.range d') {q e : Module.End K V}
    (hqq : ∀ v, q (q v) = q v) (hqd : ∀ v, q (d v) = d (v - q v)) (hqz : q z = z) {σ : K}
    (hσ : σ * σ = 1) (he : ∀ v, e v = σ • (q v - (v - q v))) {t : V ⊗[K] V'}
    (ht : (d.rTensor V' + TensorProduct.map e d') t = 0) :
    ∃ (r : K) (s : V ⊗[K] V'),
      t = r • (z ⊗ₜ[K] z') + (d.rTensor V' + TensorProduct.map e d') s := by
  obtain ⟨φ, h, hφ, hφq, hqh, hh⟩ := exists_odd_contraction hsq hzn hone hqq hqd hqz
  set D := d.rTensor V' + TensorProduct.map e d'
  let Φ : V ⊗[K] V' →ₗ[K] V' := TensorProduct.lid K V' ∘ₗ φ.rTensor V'
  have h₁ : ∀ t, t = z ⊗ₜ[K] Φ t + (D (h.rTensor V' t) + h.rTensor V' (D t)) := fun t => by
    induction t with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add]
      nth_rw 1 [ha, hb]
      abel
    | tmul v v' =>
      have h2 : e (h v) ⊗ₜ[K] d' v' + h (e v) ⊗ₜ[K] d' v' = 0 := by
        rw [← TensorProduct.add_tmul, he, he, map_smul, ← smul_add, hqh,
          show h (v - q v) - (h v - h (v - q v)) + h (q v - (v - q v)) = 0 by
            simp only [map_sub]; abel, smul_zero, TensorProduct.zero_tmul]
      simp only [Φ, D, LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_add,
        TensorProduct.tmul_smul]
      nth_rw 1 [hh v]
      rw [TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.smul_tmul']
      rw [← add_zero (d (h v) ⊗ₜ[K] v' + h (d v) ⊗ₜ[K] v'), ← h2]
      abel
  have h₂ : ∀ t, σ • d' (Φ t) = Φ (D t) := fun t => by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul v v' => simp [Φ, D, hφ, he, hφq, smul_smul]
  obtain ⟨r, u, hu⟩ := hone' (Φ t) (by
    have := h₂ t
    rw [ht, map_zero] at this
    rw [← one_smul K (d' _), ← hσ, mul_smul, this, smul_zero])
  refine ⟨r, σ • z ⊗ₜ[K] u + h.rTensor V' t, ?_⟩
  nth_rw 1 [h₁ t]
  rw [ht, map_zero, add_zero, map_add, ← add_assoc]
  congr 1
  simp [D, hz, hu, he, hqz, smul_smul, hσ, TensorProduct.tmul_sub, TensorProduct.smul_tmul']

end Complex

/-! ### Counts between pairs -/

section Pairs

variable {R G G' : Type*} [CommRing R] {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {M : G → ℤ}
  {M' : G' → ℤ}

/-- The sign of the parity of the degree. -/
def sign (R : Type*) [CommRing R] (M : G → ℤ) : Module.End R (G →₀ R) :=
  Finsupp.linearCombination R fun x => (M x).negOnePow • Finsupp.single x (1 : R)

theorem sign_apply (v : G →₀ R) (x : G) : sign R M v x = (M x).negOnePow • v x := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, smul_add]
  | single y r =>
    rw [sign, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, smul_comm, smul_eq_mul, mul_one]
    · simp

variable [DecidableEq G] [DecidableEq G']

/-- The counts between pairs: along an arrow one member moves and the other stays, and the second
moves with the sign of the parity of the first. -/
def pairCounts (M : G → ℤ) (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) :
    G × G' → G × G' → ℤ → R := fun x y n =>
  (if x.2 = y.2 then c x.1 y.1 n else 0) +
    if x.1 = y.1 then (M x.1).negOnePow • c' x.2 y.2 n else 0

/-- The degree of a pair is the sum of the degrees. -/
theorem isGradedBy_pairCounts (H : IsGradedBy c M) (H' : IsGradedBy c' M') :
    IsGradedBy (pairCounts M c c') fun x => M x.1 + M' x.2 where
  eq_zero_of_neg x y n hn := by
    simp [pairCounts, H.eq_zero_of_neg _ _ n hn, H'.eq_zero_of_neg _ _ n hn]
  degree_eq x y n hn := by
    by_cases h : x.2 = y.2 ∧ c x.1 y.1 n ≠ 0
    · have := H.degree_eq _ _ _ h.2
      rw [h.1]
      omega
    · have h' : x.1 = y.1 ∧ c' x.2 y.2 n ≠ 0 := by
        by_contra h'
        refine hn ?_
        rw [pairCounts, ite_eq_right_iff.2 fun e => not_not.1 fun hc => h ⟨e, hc⟩,
          ite_eq_right_iff.2 fun e => by rw [not_not.1 fun hc => h' ⟨e, hc⟩, smul_zero], add_zero]
      have := H'.degree_eq _ _ _ h'.2
      rw [h'.1]
      omega

variable [Finite G] [Finite G'] (H : IsGradedBy c M) (H' : IsGradedBy c' M')
include H H'

/-- The folded complex of the pairs is the tensor product of the folded complexes. -/
theorem foldedDifferential_pairCounts (t : (G →₀ R) ⊗[R] (G' →₀ R)) :
    foldedDifferential (pairCounts M c c') (finsuppTensorFinsupp' R G G' t) =
      finsuppTensorFinsupp' R G G' (((foldedDifferential c).rTensor (G' →₀ R) +
        TensorProduct.map (sign R M) (foldedDifferential c')) t) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v v' =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | single x r =>
      induction v' using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
      | single x' r' =>
        ext ⟨y, y'⟩
        rw [finsuppTensorFinsupp'_single_tmul_single, foldedDifferential_single_apply]
        simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_add,
          Finsupp.add_apply, finsuppTensorFinsupp'_apply_apply, foldedDifferential_single_apply,
          sign_apply, pairCounts]
        have e₁ : ∑ᶠ n, (if x' = y' then c x y n else 0) =
            if x' = y' then ∑ᶠ n, c x y n else 0 := by
          split_ifs <;> simp
        have e₂ : ∑ᶠ n, (if x = y then (M x).negOnePow • c' x' y' n else 0) =
            if x = y then (M x).negOnePow • ∑ᶠ n, c' x' y' n else 0 := by
          split_ifs
          · exact (smul_finsum' _ (H'.finite x' y')).symm
          · simp
        rw [finsum_add_distrib ((H.finite x y).subset fun n hn => (ite_ne_right_iff.1 hn).2)
          ((H'.finite x' y').subset fun n hn => fun h => (ite_ne_right_iff.1 hn).2
            (by rw [h, smul_zero])), e₁, e₂, Finsupp.single_apply, Finsupp.single_apply]
        simp only [Units.smul_def, zsmul_eq_mul]
        split_ifs with h₁ h₂ h₂
        · subst h₂; ring
        · ring
        · subst h₂; ring
        · ring

end Pairs

section Bottom

variable {K G : Type*} [Field K] [Finite G] {c : G → G → ℤ → K} {M : G → ℤ}

/-- The one class of a tower with the bottom `b + a` has a representative with generators of the
parity of `b` and of degree at least `b`. -/
theorem exists_generator_of_bottom (H : IsGradedBy c M)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (hone : ∃ w₀, ∀ w, foldedDifferential c w = 0 →
      ∃ r : K, w - r • w₀ ∈ LinearMap.range (foldedDifferential c)) {a : ℚ} {b : ℤ}
    (hb : IsLevelTowerBottom c M a (b + a)) :
    ∃ z ∈ Finsupp.supported K K {x | 2 ∣ b - M x ∧ b ≤ M x}, foldedDifferential c z = 0 ∧
      z ∉ LinearMap.range (foldedDifferential c) ∧ ∀ w, foldedDifferential c w = 0 →
        ∃ r : K, w - r • z ∈ LinearMap.range (foldedDifferential c) := by
  obtain ⟨⟨k, hk, hbk⟩, hmin⟩ := (isLevelTowerBottom_iff H a _).1 hb
  obtain rfl : b = k := by exact_mod_cast add_right_cancel hbk
  obtain ⟨z, hz, hz0, hzn⟩ := (isLeast_supported_class H hsq hone
    ⟨hk, fun k hk => by exact_mod_cast (add_le_add_iff_right a).1 (hmin ⟨k, hk, rfl⟩)⟩).1
  obtain ⟨w₀, hone⟩ := hone
  refine ⟨z, Finsupp.supported_mono (fun x (hx : 2 ∣ -b - -M x ∧ -M x ≤ -b) =>
    show 2 ∣ b - M x ∧ b ≤ M x by omega) hz, hz0, hzn, fun w hw => ?_⟩
  obtain ⟨r, hr⟩ := hone z hz0
  obtain ⟨s, hs⟩ := hone w hw
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hzn (by simpa using hr)
  refine ⟨s / r, ?_⟩
  rw [show w - (s / r) • z = (w - s • w₀) - (s / r) • (z - r • w₀) by
    rw [smul_sub, smul_smul, div_mul_cancel₀ s hr0]; abel]
  exact sub_mem hs (Submodule.smul_mem _ _ hr)

/-- The part of one parity of a chain. -/
theorem exists_parity_projection (H : IsGradedBy c M) (b : ℤ) :
    ∃ q : Module.End K (G →₀ K), (∀ v, q (q v) = q v) ∧
      (∀ v, q (foldedDifferential c v) = foldedDifferential c (v - q v)) ∧
      (∀ v ∈ Finsupp.supported K K {x | 2 ∣ b - M x}, q v = v) ∧
      ∀ v, sign K M v = ((b.negOnePow : ℤ) : K) • (q v - (v - q v)) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : Module.End K (G →₀ K), ∀ v, q v = v.filter fun x => (2 : ℤ) ∣ b - M x :=
    ⟨(Finsupp.supported K K {x | (2 : ℤ) ∣ b - M x}).subtype ∘ₗ Finsupp.restrictDom K K _,
      fun v => Finsupp.restrictDom_apply _ _⟩
  refine ⟨q, fun v => ?_, fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · rw [hq, hq]
    exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx => by
      by_contra h
      exact hx (Finsupp.filter_apply_neg _ _ h)
  · rw [hq, hq, ← add_sub_cancel_right b 1, ← folded_filter H]
    congr 1
    ext x
    rw [Finsupp.sub_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases h : (2 : ℤ) ∣ b - M x
    · rw [if_neg (by omega), if_pos (by omega), sub_self]
    · rw [if_pos (by omega), if_neg (by omega), sub_zero]
  · rw [hq]
    exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx => hv (Finsupp.mem_support_iff.2 hx)
  · ext x
    rw [hq, sign_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.sub_apply,
      Finsupp.filter_apply, Units.smul_def, zsmul_eq_mul, smul_eq_mul]
    by_cases h : (2 : ℤ) ∣ b - M x
    · rw [if_pos h, sub_self, sub_zero, (Int.negOnePow_eq_iff (M x) b).2 (by
        obtain ⟨k, hk⟩ := h
        exact ⟨-k, by omega⟩)]
    · have hx : (M x).negOnePow = -b.negOnePow :=
        ((Int.negOnePow_eq_iff (M x) (b + 1)).2 (by
          obtain ⟨k, hk⟩ : (2 : ℤ) ∣ b + 1 - M x := by omega
          exact ⟨-k, by omega⟩)).trans (Int.negOnePow_succ b)
      rw [if_neg h, sub_zero, zero_sub, mul_neg, ← neg_mul, hx, Units.val_neg, Int.cast_neg]

variable {G' : Type*} [Finite G'] [DecidableEq G] [DecidableEq G'] {c' : G' → G' → ℤ → K}
  {M' : G' → ℤ}

/-- The bottoms add up when the folded complexes of both factors have one class. -/
theorem isLevelTowerBottom_pairCounts_of_folded (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (hsq' : ∀ v, foldedDifferential c' (foldedDifferential c' v) = 0)
    (hone : ∃ w₀, ∀ w, foldedDifferential c w = 0 →
      ∃ r : K, w - r • w₀ ∈ LinearMap.range (foldedDifferential c))
    (hone' : ∃ w₀, ∀ w, foldedDifferential c' w = 0 →
      ∃ r : K, w - r • w₀ ∈ LinearMap.range (foldedDifferential c')) {a a' d d' : ℚ}
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') :
    IsLevelTowerBottom (pairCounts M c c') (fun x => M x.1 + M' x.2) (a + a') (d + d') := by
  obtain ⟨b, ⟨w, hw, hwn⟩, rfl⟩ := ((isLevelTowerBottom_iff H a d).1 hd).1
  obtain ⟨b', ⟨w', hw', hwn'⟩, rfl⟩ := ((isLevelTowerBottom_iff H' a' d').1 hd').1
  rw [isLevelTowerBottom_iff (isGradedBy_pairCounts H H')]
  constructor
  · obtain ⟨φ, hφ, hφw⟩ := exists_dual hwn
    obtain ⟨φ', hφ', hφw'⟩ := exists_dual hwn'
    refine ⟨b + b', ⟨finsuppTensorFinsupp' K G G' (w ⊗ₜ w'), ?_, fun h => ?_⟩, by push_cast; ring⟩
    · rw [foldedDifferential_pairCounts H H']
      simp [hw, hw']
    · let Λ := LinearMap.mul' K K ∘ₗ TensorProduct.map φ φ' ∘ₗ
        (finsuppTensorFinsupp' K G G').symm.toLinearMap
      have hΛ : Λ (finsuppTensorFinsupp' K G G' (w ⊗ₜ w')) = 0 := by
        refine (sup_le ?_ ?_ : _ ≤ LinearMap.ker Λ) h
        · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
          rintro _ ⟨⟨x, x'⟩, hx, rfl⟩
          have : φ (Finsupp.single x 1) * φ' (Finsupp.single x' 1) = 0 := by
            by_contra h0
            have h₁ := not_not.1 fun hS => left_ne_zero_of_mul h0 (hφ _
              (Submodule.mem_sup_left (Finsupp.single_mem_supported K 1 hS)))
            have h₂ := not_not.1 fun hS => right_ne_zero_of_mul h0 (hφ' _
              (Submodule.mem_sup_left (Finsupp.single_mem_supported K 1 hS)))
            refine hx (show (2 : ℤ) ∣ b + b' - (M x + M' x') ∧ M x + M' x' ≤ b + b' from ?_)
            simp only [Set.mem_ofPred_eq] at h₁ h₂
            omega
          simpa [Λ, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul] using this
        · rintro _ ⟨v, rfl⟩
          obtain ⟨t, rfl⟩ := (finsuppTensorFinsupp' K G G').surjective v
          rw [foldedDifferential_pairCounts H H', LinearMap.mem_ker]
          induction t with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb, add_zero]
          | tmul v v' =>
            simp [Λ, hφ _ (Submodule.mem_sup_right ⟨v, rfl⟩),
              hφ' _ (Submodule.mem_sup_right ⟨v', rfl⟩)]
      simp [Λ, hφw, hφw'] at hΛ
  · rintro q ⟨k, ⟨v, hv, hn⟩, rfl⟩
    obtain ⟨z, hz, hz0, hzn, hone⟩ := exists_generator_of_bottom H hsq hone hd
    obtain ⟨z', hz', hz0', -, hone'⟩ := exists_generator_of_bottom H' hsq' hone' hd'
    obtain ⟨q, hqq, hqd, hqz, hσ⟩ := exists_parity_projection H b
    by_contra hlt
    refine hn ?_
    obtain ⟨t, rfl⟩ := (finsuppTensorFinsupp' K G G').surjective v
    rw [foldedDifferential_pairCounts H H', map_eq_zero_iff _ (LinearEquiv.injective _)] at hv
    obtain ⟨r, s, rfl⟩ := exists_eq_smul_tmul_add hsq hz0 hzn hone hone' hqq hqd
      (hqz z fun x hx => (hz hx).1) (by rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one])
      hσ hv
    rw [map_add, ← foldedDifferential_pairCounts H H', map_smul]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ((Finsupp.mem_supported' K _).2
      fun ⟨x, x'⟩ hx => ?_)) ⟨_, rfl⟩
    rw [finsuppTensorFinsupp'_apply_apply]
    by_contra h0
    have h₁ : b ≤ M x := (hz (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h0))).2
    have h₂ : b' ≤ M' x' := (hz' (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h0))).2
    have h₃ : M x + M' x' ≤ k := (not_not.1 hx).2
    have h₄ : (b : ℚ) + b' ≤ k := by exact_mod_cast (add_le_add h₁ h₂).trans h₃
    linarith

/-- **The bottoms add up** when the infinity complexes of both factors are one tower. -/
theorem isLevelTowerBottom_pairCounts (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelDifferential c' Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹])
    (e' : levelHomology c' Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹]) {a a' d d' : ℚ}
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') :
    IsLevelTowerBottom (pairCounts M c c') (fun x => M x.1 + M' x.2) (a + a') (d + d') :=
  isLevelTowerBottom_pairCounts_of_folded H H' (folded_folded H hsq) (folded_folded H' hsq')
    (exists_folded_generator H e) (exists_folded_generator H' e') hd hd'

end Bottom

section Integral

open FloerTheory.MirrorSigns

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {M : G → ℤ} {M' : G' → ℤ}

/-- A folded complex over the integers that squares to zero does so over the rationals. -/
theorem folded_folded_rationalCount
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) (w : G →₀ ℚ) :
    foldedDifferential (rationalCount c) (foldedDifferential (rationalCount c) w) = 0 := by
  obtain ⟨m, hm, v, hv⟩ := exists_rationalChain_eq_smul w
  have h := congrArg (rationalChain G) (hsq v)
  rw [rationalChain_foldedDifferential, rationalChain_foldedDifferential, hv, map_smul, map_smul,
    map_zero] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hm)

/-- A folded complex with one class over the integers has one over the rationals. -/
theorem exists_folded_generator_rationalCount
    (hone : ∃ w₀, ∀ w, foldedDifferential c w = 0 →
      ∃ r : ℤ, w - r • w₀ ∈ LinearMap.range (foldedDifferential c)) :
    ∃ w₀, ∀ w, foldedDifferential (rationalCount c) w = 0 →
      ∃ r : ℚ, w - r • w₀ ∈ LinearMap.range (foldedDifferential (rationalCount c)) := by
  obtain ⟨w₀, hw₀⟩ := hone
  refine ⟨rationalChain G w₀, fun w hw => ?_⟩
  obtain ⟨m, hm, v, hv⟩ := exists_rationalChain_eq_smul w
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  obtain ⟨r, z, hz⟩ := hw₀ v (Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero
    Int.cast_injective ((rationalChain_foldedDifferential v).trans
      (by rw [hv, map_smul, hw, smul_zero]; rfl)))
  refine ⟨r / m, (m : ℚ)⁻¹ • rationalChain G z, ?_⟩
  rw [map_smul, ← rationalChain_foldedDifferential, hz, map_sub, rationalChain_smul, hv, smul_sub,
    smul_smul, smul_smul, inv_mul_cancel₀ hm', one_smul, div_eq_inv_mul]

/-- **The bottoms add up over the integers.** -/
theorem isLevelTowerBottom_pairCounts_int [DecidableEq G] [DecidableEq G'] (H : IsGradedBy c M)
    (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelDifferential c' Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])
    (e' : levelHomology c' Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) {a a' d d' : ℚ}
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') :
    IsLevelTowerBottom (pairCounts M c c') (fun x => M x.1 + M' x.2) (a + a') (d + d') := by
  have hc : rationalCount (pairCounts M c c') =
      pairCounts M (rationalCount c) (rationalCount c') := by
    funext x y n
    simp only [pairCounts, rationalCount, Units.smul_def, zsmul_eq_mul]
    push_cast
    rfl
  rw [← isLevelTowerBottom_rational_iff (isGradedBy_pairCounts H H'), hc]
  exact isLevelTowerBottom_pairCounts_of_folded (isGradedBy_rationalCount H)
    (isGradedBy_rationalCount H') (folded_folded_rationalCount (folded_folded H hsq))
    (folded_folded_rationalCount (folded_folded H' hsq'))
    (exists_folded_generator_rationalCount (exists_folded_generator H e))
    (exists_folded_generator_rationalCount (exists_folded_generator H' e'))
    ((isLevelTowerBottom_rational_iff H a d).2 hd)
    ((isLevelTowerBottom_rational_iff H' a' d').2 hd')

end Integral

end FloerAnalysis.TensorTower

end
