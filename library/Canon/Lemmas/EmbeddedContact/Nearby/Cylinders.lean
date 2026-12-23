/-
Holomorphic currents that contain cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ActionInequality
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnds

/-!
# Cylinders in holomorphic currents

The orbit sets at the ends of a holomorphic current are linear in the current. The action decreases
from the positive to the negative ends, and a component that loses no action is the cylinder over a
closed orbit. So if one component loses as much action as the whole current, the other components
are cylinders.

## Main results

* `EmbeddedContact.IsCurrent.eq_smul_add`: the ends of a multiple of a curve with cylinders.
* `EmbeddedContact.IsTamedCurrent.eq_cylinderCurrent`: currents that lose no action.
* `EmbeddedContact.IsTamedCurrent.exists_component`: currents with a component that loses action.
-/

open Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {P N p m q : Set M →₀ ℕ}
  {𝒞 : Set (ℝ × M) →₀ ℕ} {C : Set M}

theorem cylinderCurrent_injective {M : Type*} :
    Function.Injective (cylinderCurrent : (Set M →₀ ℕ) → Set (ℝ × M) →₀ ℕ) :=
  Finsupp.mapDomain_injective fun C C' h => by simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h

/-- **A component and cylinders**: the current and the orbit sets at its ends. -/
theorem exists_eq_single_add_of_forall_ne {M : Type*} {𝒞 : Set (ℝ × M) →₀ ℕ} {k₀ : ↥𝒞.support}
    (h0 : 𝒞 (k₀ : Set (ℝ × M)) = 1) {C : ↥𝒞.support → Set M} {P N : ↥𝒞.support → Set M →₀ ℕ}
    (h : ∀ k ≠ k₀,
      (k : Set (ℝ × M)) = univ ×ˢ C k ∧ P k = .single (C k) 1 ∧ N k = .single (C k) 1) :
    ∃ q : Set M →₀ ℕ, (∀ D ∈ q.support, ∃ k ≠ k₀, D = C k) ∧
      𝒞 = .single (k₀ : Set (ℝ × M)) 1 + cylinderCurrent q ∧
      ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • P k = P k₀ + q ∧
      ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • N k = N k₀ + q := by
  classical
  let q : Set M →₀ ℕ := ∑ k ∈ Finset.univ.erase k₀, .single (C k) (𝒞 (k : Set (ℝ × M)))
  have h1 {Q : ↥𝒞.support → Set M →₀ ℕ} (hQ : ∀ k ≠ k₀, Q k = .single (C k) 1) :
      ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • Q k = Q k₀ + q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), h0, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hQ k (Finset.ne_of_mem_erase hk), Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨q, fun D hD => ?_, ?_, h1 fun k hk => (h k hk).2.1, h1 fun k hk => (h k hk).2.2⟩
  · obtain ⟨k, hk, hD⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hD)
    exact ⟨k, Finset.ne_of_mem_erase hk,
      Finset.mem_singleton.1 (Finsupp.support_single_subset hD)⟩
  · have h2 : cylinderCurrent q =
        ∑ k ∈ Finset.univ.erase k₀, .single (k : Set (ℝ × M)) (𝒞 (k : Set (ℝ × M))) := by
      simp only [cylinderCurrent, q, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
      exact Finset.sum_congr rfl fun k hk => by rw [← (h k (Finset.ne_of_mem_erase hk)).1]
    have h3 : Finsupp.single (k₀ : Set (ℝ × M)) 1 =
        Finsupp.single (k₀ : Set (ℝ × M)) (𝒞 (k₀ : Set (ℝ × M))) := congrArg _ h0.symm
    rw [h2, h3, Finset.add_sum_erase _ (fun k : ↥𝒞.support => Finsupp.single (k : Set (ℝ × M))
      (𝒞 (k : Set (ℝ × M)))) (Finset.mem_univ k₀)]
    exact (Finsupp.sum_single 𝒞).symm.trans
      (Finset.sum_coe_sort 𝒞.support fun S => Finsupp.single S (𝒞 S)).symm

/-- **Parts of a current** that consists of a set and cylinders. -/
theorem exists_eq_single_add {M : Type*} {𝒟 : Set (ℝ × M) →₀ ℕ} {S₀ : Set (ℝ × M)} {k : ℕ}
    {q : Set M →₀ ℕ} (hq : ∀ C ∈ q.support, univ ×ˢ C ≠ S₀)
    (h : 𝒟.support ⊆ (.single S₀ k + cylinderCurrent q : Set (ℝ × M) →₀ ℕ).support) :
    ∃ q' : Set M →₀ ℕ, q'.support ⊆ q.support ∧ 𝒟 = .single S₀ (𝒟 S₀) + cylinderCurrent q' := by
  classical
  let q' : Set M →₀ ℕ := .onFinset q.support (fun C => if C ∈ q.support then 𝒟 (univ ×ˢ C) else 0)
    fun C hC => by_contra fun h => hC (if_neg h)
  have h1 : q'.support ⊆ q.support := Finsupp.support_onFinset_subset
  have h2 {S : Set (ℝ × M)} (hS : ∀ C ∈ q.support, univ ×ˢ C ≠ S) : cylinderCurrent q' S = 0 := by
    by_contra h2
    obtain ⟨C, hC, h3⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 h2))
    exact hS C (h1 hC) h3
  refine ⟨q', h1, Finsupp.ext fun S => ?_⟩
  rw [Finsupp.add_apply]
  by_cases hS : S = S₀
  · rw [hS, Finsupp.single_eq_same, h2 hq, add_zero]
  rw [Finsupp.single_eq_of_ne hS, zero_add]
  by_cases hS' : ∃ C ∈ q.support, univ ×ˢ C = S
  · obtain ⟨C, hC, rfl⟩ := hS'
    have h3 : cylinderCurrent q' (univ ×ˢ C) = q' C :=
      Finsupp.mapDomain_apply (fun C C' h => by simpa using congrArg (Prod.mk (0 : ℝ) ⁻¹' ·) h) _ _
    rw [h3]
    exact (if_pos hC).symm
  · push Not at hS'
    rw [h2 hS']
    by_contra h3
    have h4 := Finsupp.mem_support_iff.1 (h (Finsupp.mem_support_iff.2 h3))
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hS, zero_add] at h4
    obtain ⟨C, hC, h5⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 h4))
    exact hS' C hC h5

/-- **The ends of a current** are linear in the current. -/
theorem exists_forall_eq_sum (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) :
    ∃ E : Set (ℝ × M) → (Set M →₀ ℕ) × (Set M →₀ ℕ),
      (∀ (u : Parametrisation M) (P N : Set M →₀ ℕ), u.IsCurve α J → u.HasEnds α P N →
        E u.image = (P, N)) ∧ ∀ (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ), IsCurrent α J p m 𝒞 →
          (p, m) = 𝒞.sum fun S k => k • E S := by
  have h1 (S : Set (ℝ × M)) : ∃ x : (Set M →₀ ℕ) × (Set M →₀ ℕ), ∀ (u : Parametrisation M)
      (P N : Set M →₀ ℕ), u.IsCurve α J → u.HasEnds α P N → u.image = S → (P, N) = x := by
    by_cases h : ∃ (u : Parametrisation M) (P N : Set M →₀ ℕ),
        u.IsCurve α J ∧ u.HasEnds α P N ∧ u.image = S
    · obtain ⟨u, P, N, hu, hPN, rfl⟩ := h
      refine ⟨(P, N), fun u' P' N' hu' hPN' h => ?_⟩
      obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ hu' hu h
      obtain ⟨rfl, rfl⟩ := Parametrisation.HasEnds.unique (hφ.hasEnds hPN') hPN
      rfl
    · exact ⟨0, fun u P N hu hPN hS => absurd ⟨u, P, N, hu, hPN, hS⟩ h⟩
  choose E hE using h1
  refine ⟨E, fun u P N hu hPN => (hE _ u P N hu hPN rfl).symm, fun p m 𝒞 h => ?_⟩
  obtain ⟨u, hu, hi, P, N, hPN, rfl, rfl⟩ := h
  have h2 (k : ↥𝒞.support) : E (k : Set (ℝ × M)) = (P k, N k) :=
    (hE _ _ _ _ (hu k) (hPN k) (hi k)).symm
  have h3 : 𝒞.sum (fun S k => k • E S) =
      ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • E (k : Set (ℝ × M)) :=
    (Finset.sum_coe_sort 𝒞.support fun S => 𝒞 S • E S).symm
  simp only [h3, h2]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

/-- **The ends** of a curve with some multiplicity and of cylinders. -/
theorem IsCurrent.eq_smul_add (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (hPN : u.HasEnds α P N) (hq : IsOrbitSet α q) {k : ℕ}
    (h : IsCurrent α J p m (.single u.image k + cylinderCurrent q)) :
    p = k • P + q ∧ m = k • N + q := by
  obtain ⟨E, hE, h1⟩ := exists_forall_eq_sum (M := M) hα hJ
  have h2 := h1 p m _ h
  have h3 (C : Set M) (hC : C ∈ q.support) : E (univ ×ˢ C) = (.single C 1, .single C 1) := by
    obtain ⟨γ, T, hγ, rfl⟩ := hq C hC
    obtain ⟨h3, h4, h5⟩ := isCurve_orbitCylinder hα hJ hγ
    exact h4 ▸ hE _ _ _ h3 h5
  have h4 : (cylinderCurrent q).sum (fun S k => k • E S) = (q, q) := by
    rw [cylinderCurrent, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]), Finsupp.sum,
      Finset.sum_congr rfl fun C hC => by rw [h3 C hC]]
    have h5 : ∑ C ∈ q.support, q C • Finsupp.single C 1 = q := by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.sum_single q
    exact Prod.ext (by simpa [Prod.fst_sum] using h5) (by simpa [Prod.snd_sum] using h5)
  rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.sum_single_index (by simp),
    hE u P N hu hPN, h4] at h2
  exact Prod.mk.inj h2

variable [CompactSpace M]

/-- **The action** decreases along a current. -/
theorem IsTamedCurrent.action_le (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (h : IsTamedCurrent α X p m 𝒞) : action α m ≤ action α p := by
  obtain ⟨u, P, N, hu, rfl, rfl⟩ := h
  simp only [action_sum, action_nsmul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    ((hu k).1.action_le_of_hasEnds hα hX (hu k).2.2).1 (Nat.cast_nonneg _)

/-- **Currents that lose no action** consist of cylinders over closed orbits. -/
theorem IsTamedCurrent.eq_cylinderCurrent (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (h : IsTamedCurrent α X p m 𝒞) (hpm : action α m = action α p) : 𝒞 = cylinderCurrent p := by
  obtain ⟨u, P, N, hu, rfl, rfl⟩ := h
  simp only [action_sum, action_nsmul] at hpm
  have h1 := fun k => (hu k).1.action_le_of_hasEnds hα hX (hu k).2.2
  rw [Finset.sum_eq_sum_iff_of_le fun k _ => mul_le_mul_of_nonneg_left (h1 k).1
    (Nat.cast_nonneg _)] at hpm
  have h2 (k : ↥𝒞.support) : cylinderCurrent (P k) = .single (k : Set (ℝ × M)) 1 := by
    obtain ⟨C, hC, h2⟩ := (h1 k).2 (mul_left_cancel₀ (Nat.cast_ne_zero.2
      (Finsupp.mem_support_iff.1 k.2)) (hpm k (Finset.mem_univ k)))
    rw [((hu k).2.2.unique ((hu k).1.hasEnds_of_image_eq hα hX hC h2)).1, cylinderCurrent,
      Finsupp.mapDomain_single, ← h2, (hu k).2.1]
  have h3 : cylinderCurrent (∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • P k) =
      ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • cylinderCurrent (P k) := by
    simp only [cylinderCurrent, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul]
  simp only [h3, h2, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (Finsupp.sum_single 𝒞).symm.trans
    (Finset.sum_coe_sort 𝒞.support fun S => Finsupp.single S (𝒞 S)).symm

/-- **A component that loses action**: if it loses as much as the whole current, all others are
cylinders over closed orbits. -/
theorem IsTamedCurrent.exists_component (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (h : IsTamedCurrent α X p m 𝒞) (hpm : p ≠ m) :
    ∃ (v : Parametrisation M) (P N : Set M →₀ ℕ), v.IsTamedCurve α X ∧ v.HasEnds α P N ∧
      v.image ∈ 𝒞.support ∧ action α N < action α P ∧ action α P ≤ action α p ∧
      (action α p - action α m ≤ action α P - action α N →
        ∃ q, 𝒞 = .single v.image 1 + cylinderCurrent q ∧ p = P + q ∧ m = N + q) := by
  classical
  obtain ⟨u, P, N, hu, rfl, rfl⟩ := h
  have h1 := fun k => (hu k).1.action_le_of_hasEnds hα hX (hu k).2.2
  obtain ⟨k₀, hk₀⟩ : ∃ k, P k ≠ N k := by
    by_contra! h2
    exact hpm (by simp only [h2])
  have h2 : action α (N k₀) < action α (P k₀) := (h1 k₀).1.lt_of_ne fun h2 => by
    obtain ⟨C, hC, h3⟩ := (h1 k₀).2 h2
    obtain ⟨h4, h5⟩ := (hu k₀).2.2.unique ((hu k₀).1.hasEnds_of_image_eq hα hX hC h3)
    exact hk₀ (h4.trans h5.symm)
  have h𝒞 (k : ↥𝒞.support) : 1 ≤ 𝒞 (k : Set (ℝ × M)) :=
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 k.2)
  refine ⟨u k₀, P k₀, N k₀, (hu k₀).1, (hu k₀).2.2, (hu k₀).2.1 ▸ k₀.2, h2, ?_, fun h3 => ?_⟩
  · rw [action_sum]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k : ↥𝒞.support =>
      action α (𝒞 (k : Set (ℝ × M)) • P k)) (fun k _ => action_nonneg) (Finset.mem_univ k₀))
    rw [action_nsmul]
    exact le_mul_of_one_le_left action_nonneg (Nat.one_le_cast.2 (h𝒞 k₀))
  -- the other components lose nothing
  simp only [action_sum, action_nsmul, ← Finset.sum_sub_distrib, ← mul_sub] at h3
  have h4 (k : ↥𝒞.support) (_ : k ∈ Finset.univ.erase k₀) :
      0 ≤ 𝒞 (k : Set (ℝ × M)) * (action α (P k) - action α (N k)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (h1 k).1)
  have h5 : (1 : ℝ) ≤ 𝒞 (k₀ : Set (ℝ × M)) := Nat.one_le_cast.2 (h𝒞 k₀)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at h3
  have h6 := Finset.sum_nonneg h4
  have h7 : (𝒞 (k₀ : Set (ℝ × M)) : ℝ) = 1 := by nlinarith
  rw [h7, one_mul, add_le_iff_nonpos_right] at h3
  have h8 (k : ↥𝒞.support) (hk : k ≠ k₀) : ∃ C : Set M, (k : Set (ℝ × M)) = univ ×ˢ C ∧
      P k = .single C 1 ∧ N k = .single C 1 := by
    have h9 := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg h4).1 (h3.antisymm h6) k
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩))).resolve_left
        (Nat.cast_ne_zero.2 (Finsupp.mem_support_iff.1 k.2))
    obtain ⟨C, hC, h10⟩ := (h1 k).2 (sub_eq_zero.1 h9).symm
    exact ⟨C, (hu k).2.1 ▸ h10, (hu k).2.2.unique ((hu k).1.hasEnds_of_image_eq hα hX hC h10)⟩
  choose! C hC using h8
  obtain ⟨q, -, h9, h10, h11⟩ := exists_eq_single_add_of_forall_ne (Nat.cast_eq_one.1 h7) hC
  exact ⟨q, (hu k₀).2.1 ▸ h9, h10, h11⟩

end EmbeddedContact
