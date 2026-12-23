/-
A complex whose leading part is contractible is contractible.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Contractions of a differential from one of its leading part

Let a free module over a ring `R` on finitely many generators have a differential `δ`, and let the
generators have levels.  If the part `δ₀` of `δ` that raises the level by exactly one has
coefficients in a field and is exact, and the rest of `δ` raises the level by less than one, then
`δ` has a contraction, so every cycle is a boundary.

## Main results

* `ComparisonTheorems.LinkGrading.exists_contraction_of_isNilpotent`: contractions in a ring.
* `ComparisonTheorems.LinkGrading.exists_contraction_of_ker_le_range`: an exact differential of a vector
  space has a contraction.
* `ComparisonTheorems.LinkGrading.ker_le_range_of_leadingPart`: the criterion.
-/

namespace ComparisonTheorems.LinkGrading

/-- An element `D` of square zero has a contraction if `D * H + H * D` differs from one by a
nilpotent element. -/
theorem exists_contraction_of_isNilpotent {A : Type*} [Ring A] {D H : A} (hD : D * D = 0)
    (hN : IsNilpotent (D * H + H * D - 1)) : ∃ K, D * K + K * D = 1 := by
  obtain ⟨v, hv⟩ : IsUnit (D * H + H * D) := by
    have h := hN.isUnit_one_add
    rwa [add_sub_cancel] at h
  have hcomm : Commute D (v : A) := by
    rw [hv]
    change D * (D * H + H * D) = (D * H + H * D) * D
    rw [mul_add, add_mul, ← mul_assoc, hD, zero_mul, zero_add, mul_assoc H, hD, mul_zero, add_zero,
      mul_assoc]
  refine ⟨(v⁻¹ : Aˣ) * H, ?_⟩
  rw [← mul_assoc, hcomm.units_inv_right.eq, mul_assoc, mul_assoc, ← mul_add, ← hv]
  exact v.inv_mul

/-- An exact differential of a vector space has a contraction. -/
theorem exists_contraction_of_ker_le_range {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {δ : V →ₗ[k] V} (hδ : δ ∘ₗ δ = 0) (h : LinearMap.ker δ ≤ LinearMap.range δ) :
    ∃ s : V →ₗ[k] V, δ ∘ₗ s + s ∘ₗ δ = LinearMap.id := by
  obtain ⟨g, hg⟩ := δ.rangeRestrict.exists_rightInverse_of_surjective δ.range_rangeRestrict
  have hg' : ∀ v, δ (g v) = v := fun v => congrArg Subtype.val (LinearMap.congr_fun hg v)
  have hδ' : ∀ v, δ (δ v) = 0 := fun v => LinearMap.congr_fun hδ v
  let p : V →ₗ[k] V := LinearMap.id - g ∘ₗ δ.rangeRestrict
  have hp : ∀ v, p v ∈ LinearMap.range δ := fun v => h (by
    rw [LinearMap.mem_ker]
    change δ (v - g (δ.rangeRestrict v)) = 0
    rw [map_sub, hg']
    exact sub_self _)
  refine ⟨g ∘ₗ p.codRestrict _ hp, LinearMap.ext fun v => ?_⟩
  change δ (g _) + g _ = v
  rw [hg']
  change v - g (δ.rangeRestrict v) + g _ = v
  have h1 : p.codRestrict _ hp (δ v) = δ.rangeRestrict v := Subtype.ext (by
    change δ v - g (δ.rangeRestrict (δ v)) = δ v
    rw [show δ.rangeRestrict (δ v) = 0 from Subtype.ext (hδ' v), map_zero, sub_zero])
  rw [h1, sub_add_cancel]

variable {k R Γ : Type*} [Field k] [CommRing R] [Algebra k R] [Finite Γ]

/-- A linear map that lowers the level of every generator is nilpotent. -/
theorem isNilpotent_of_lowers (φ : Γ → ℚ) (N : (Γ →₀ R) →ₗ[R] (Γ →₀ R))
    (hN : ∀ x y, N (Finsupp.single x 1) y ≠ 0 → φ y < φ x) : IsNilpotent N := by
  classical
  have := Fintype.ofFinite Γ
  let ρ : Γ → ℕ := fun x => (Finset.univ.filter fun z => φ z < φ x).card
  have hρ : ∀ x y, φ y < φ x → ρ y < ρ x := fun x y h => Finset.card_lt_card
    ⟨fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ z, (Finset.mem_filter.1 hz).2.trans h⟩,
      fun h' => lt_irrefl _
        (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩))).2⟩
  have hlow : ∀ m, Finsupp.supported R R {x | ρ x < m + 1} ≤
      (Finsupp.supported R R {x | ρ x < m}).comap N := fun m => by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine (Finsupp.mem_supported R _).2 fun y hy => ?_
    have h1 := hρ x y (hN x y (Finsupp.mem_support_iff.1 hy))
    have h2 : ρ x < m + 1 := hx
    exact Set.mem_ofPred_eq ▸ (by omega)
  have hpow : ∀ m, Finsupp.supported R R {x | ρ x < m} ≤ LinearMap.ker (N ^ m) := by
    intro m
    induction m with
    | zero =>
      have h0 : {x | ρ x < 0} = (∅ : Set Γ) := Set.eq_empty_of_forall_notMem fun x hx =>
        Nat.not_lt_zero _ hx
      rw [h0, Finsupp.supported_empty]
      exact bot_le
    | succ m ih =>
      intro v hv
      rw [LinearMap.mem_ker, pow_succ]
      exact ih (hlow m hv)
  refine ⟨Fintype.card Γ + 1, LinearMap.ext fun v => hpow _ ((Finsupp.mem_supported R _).2
    fun x _ => ?_)⟩
  exact Nat.lt_succ_of_le (Finset.card_le_univ _)

/-- The entries of a linear map between free modules determine its values. -/
theorem apply_eq_sum_single {R Γ : Type*} [CommRing R] [Fintype Γ]
    (T : (Γ →₀ R) →ₗ[R] (Γ →₀ R)) (v : Γ →₀ R) (y : Γ) :
    T v y = ∑ z, v z * T (Finsupp.single z 1) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_one (v z), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_one]

/-- An exact differential of a free vector space which raises the level of every generator by one
has a contraction which lowers the level by one. -/
theorem exists_contraction_of_raises (φ : Γ → ℚ) {δ₀ : (Γ →₀ k) →ₗ[k] (Γ →₀ k)}
    (hδ₀ : δ₀ ∘ₗ δ₀ = 0) (hex : LinearMap.ker δ₀ ≤ LinearMap.range δ₀)
    (hφ₀ : ∀ x y, δ₀ (Finsupp.single x 1) y ≠ 0 → φ y = φ x + 1) :
    ∃ s : (Γ →₀ k) →ₗ[k] (Γ →₀ k), δ₀ ∘ₗ s + s ∘ₗ δ₀ = LinearMap.id ∧
      ∀ x y, s (Finsupp.single x 1) y ≠ 0 → φ y + 1 = φ x := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨h, hh⟩ := exists_contraction_of_ker_le_range hδ₀ hex
  let s : (Γ →₀ k) →ₗ[k] (Γ →₀ k) := Finsupp.linearCombination k fun x =>
    (h (Finsupp.single x 1)).filter fun y => φ y + 1 = φ x
  have hs : ∀ x y, s (Finsupp.single x 1) y =
      if φ y + 1 = φ x then h (Finsupp.single x 1) y else 0 := fun x y => by
    rw [show s (Finsupp.single x 1) = (h (Finsupp.single x 1)).filter fun y => φ y + 1 = φ x from
      (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _), Finsupp.filter_apply]
  refine ⟨s, Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_),
    fun x y hxy => ?_⟩
  · have h1 := DFunLike.congr_fun (LinearMap.congr_fun hh (Finsupp.single x 1)) y
    change δ₀ (h _) y + h (δ₀ _) y = Finsupp.single x 1 y at h1
    change δ₀ (s (Finsupp.single x 1)) y + s (δ₀ (Finsupp.single x 1)) y = Finsupp.single x 1 y
    rw [apply_eq_sum_single δ₀, apply_eq_sum_single h] at h1
    rw [apply_eq_sum_single δ₀, apply_eq_sum_single s]
    by_cases hyx : φ y = φ x
    · rw [← h1]
      congr 1
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : δ₀ (Finsupp.single z 1) y = 0
        · rw [hz, mul_zero, mul_zero]
        · rw [hs, if_pos (by rw [← hyx, hφ₀ z y hz])]
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : δ₀ (Finsupp.single x 1) z = 0
        · rw [hz, zero_mul, zero_mul]
        · rw [hs, if_pos (by rw [hyx, hφ₀ x z hz])]
    · rw [Finsupp.single_eq_of_ne (fun e => hyx (by rw [e])), Finset.sum_eq_zero fun z _ => ?_,
        Finset.sum_eq_zero fun z _ => ?_, add_zero]
      · by_contra h0
        have h2 := hφ₀ x z (left_ne_zero_of_mul h0)
        have h3 := right_ne_zero_of_mul h0
        rw [hs] at h3
        have h4 := (ite_ne_right_iff.1 h3).1
        exact hyx (by linarith)
      · by_contra h0
        have h2 := hφ₀ z y (right_ne_zero_of_mul h0)
        have h3 := left_ne_zero_of_mul h0
        rw [hs] at h3
        have h4 := (ite_ne_right_iff.1 h3).1
        exact hyx (by linarith)
  · rw [hs] at hxy
    exact (ite_ne_right_iff.1 hxy).1

/-- **A differential with an exact leading part is exact.**  On a free module on finitely many
generators with levels, let the part of the differential that raises the level by one have
coefficients in a field and be an exact differential, and let the rest raise the level by less.
Then every cycle is a boundary. -/
theorem ker_le_range_of_leadingPart (φ : Γ → ℚ) {δ : (Γ →₀ R) →ₗ[R] (Γ →₀ R)}
    (hδ : δ ∘ₗ δ = 0) {δ₀ : (Γ →₀ k) →ₗ[k] (Γ →₀ k)} (hδ₀ : δ₀ ∘ₗ δ₀ = 0)
    (hex : LinearMap.ker δ₀ ≤ LinearMap.range δ₀)
    (hφ₀ : ∀ x y, δ₀ (Finsupp.single x 1) y ≠ 0 → φ y = φ x + 1)
    (hφ : ∀ x y, δ (Finsupp.single x 1) y ≠ algebraMap k R (δ₀ (Finsupp.single x 1) y) →
      φ y < φ x + 1) : LinearMap.ker δ ≤ LinearMap.range δ := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨s, hs, hφs⟩ := exists_contraction_of_raises φ hδ₀ hex hφ₀
  let H : (Γ →₀ R) →ₗ[R] (Γ →₀ R) := Finsupp.linearCombination R fun x =>
    (s (Finsupp.single x 1)).mapRange (algebraMap k R) (map_zero _)
  have hH : ∀ x y, H (Finsupp.single x 1) y = algebraMap k R (s (Finsupp.single x 1) y) :=
    fun x y => by
      rw [show H (Finsupp.single x 1) = _ from
        (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _), Finsupp.mapRange_apply]
  have hN : IsNilpotent (δ * H + H * δ - 1 : Module.End R (Γ →₀ R)) := by
    refine isNilpotent_of_lowers φ _ fun x y hxy => ?_
    have h1 := congrArg (algebraMap k R)
      (DFunLike.congr_fun (LinearMap.congr_fun hs (Finsupp.single x 1)) y)
    change algebraMap k R (δ₀ (s (Finsupp.single x 1)) y + s (δ₀ (Finsupp.single x 1)) y) =
      algebraMap k R (Finsupp.single x 1 y) at h1
    change δ (H (Finsupp.single x 1)) y + H (δ (Finsupp.single x 1)) y -
      Finsupp.single x (1 : R) y ≠ 0 at hxy
    have h2 : algebraMap k R (Finsupp.single x 1 y) = Finsupp.single x (1 : R) y := by
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [← h2, ← h1, apply_eq_sum_single δ₀, apply_eq_sum_single s, apply_eq_sum_single δ,
      apply_eq_sum_single H, map_add, map_sum, map_sum, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at hxy
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    rw [hH, hH, map_mul, map_mul, ← mul_sub, ← sub_mul] at hz
    by_contra hlt
    have t1 : algebraMap k R (s (Finsupp.single x 1) z) *
        (δ (Finsupp.single z 1) y - algebraMap k R (δ₀ (Finsupp.single z 1) y)) = 0 := by
      by_contra h0
      have h3 := hφs x z fun h => left_ne_zero_of_mul h0 (by rw [h, map_zero])
      have h4 := hφ z y (sub_ne_zero.1 (right_ne_zero_of_mul h0))
      linarith
    have t2 : (δ (Finsupp.single x 1) z - algebraMap k R (δ₀ (Finsupp.single x 1) z)) *
        algebraMap k R (s (Finsupp.single z 1) y) = 0 := by
      by_contra h0
      have h3 := hφs z y fun h => right_ne_zero_of_mul h0 (by rw [h, map_zero])
      have h4 := hφ x z (sub_ne_zero.1 (left_ne_zero_of_mul h0))
      linarith
    exact hz (by rw [t1, t2, add_zero])
  obtain ⟨K, hK⟩ := exists_contraction_of_isNilpotent (D := (δ : Module.End R (Γ →₀ R))) hδ hN
  intro c hc
  refine ⟨K c, ?_⟩
  have h := LinearMap.congr_fun hK c
  change δ (K c) + K (δ c) = c at h
  rwa [LinearMap.mem_ker.1 hc, map_zero, add_zero] at h

end ComparisonTheorems.LinkGrading
