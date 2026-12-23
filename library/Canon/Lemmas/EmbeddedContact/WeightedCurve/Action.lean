/-
The action of orbit sets.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FiniteOrbits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic
import Mathlib.Data.Finset.Finsupp

/-!
# The action of orbit sets

The action of an orbit set is the sum of the periods of its orbits. A nondegenerate contact form has
finitely many orbit sets of bounded action.

## Main results

* `EmbeddedContact.action_single`: the action of a cover is a multiple of the period.
* `EmbeddedContact.finite_setOf_action_le`: finitely many orbit sets have bounded action.
* `EmbeddedContact.isOrbitSet_and_action_eq`: the action depends on the short orbits alone.
* `EmbeddedContact.IsTamedCurrent.isOrbitSet`: the ends of a current are orbit sets.
-/

open scoped Manifold ContDiff
open Set Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {q q' : Set M →₀ ℕ}

/-- The action as a sum over the support. -/
theorem action_eq_sum (q : Set M →₀ ℕ) : action α q =
    q.sum fun C k => k * sInf {T | ∃ γ, IsReebOrbit α γ T ∧ range γ = C} := rfl

@[simp]
theorem action_zero : action α 0 = 0 := by simp [action]

@[simp]
theorem action_add : action α (q + q') = action α q + action α q' := by
  simp only [action_eq_sum]
  exact Finsupp.sum_add_index' (by simp) fun C k l => by push_cast; ring

/-- The action is additive. -/
theorem action_sum {ι : Type*} (s : Finset ι) (f : ι → Set M →₀ ℕ) :
    action α (∑ i ∈ s, f i) = ∑ i ∈ s, action α (f i) :=
  map_sum (AddMonoidHom.mk' (action α) fun _ _ => action_add) f s

@[simp]
theorem action_nsmul (k : ℕ) : action α (k • q) = k * action α q := by
  rw [← nsmul_eq_mul]
  exact map_nsmul (AddMonoidHom.mk' (action α) fun _ _ => action_add) k q

/-- Periods are not negative. -/
theorem sInf_period_nonneg (C : Set M) :
    0 ≤ sInf {T | ∃ γ, IsReebOrbit α γ T ∧ range γ = C} :=
  Real.sInf_nonneg fun _ ⟨_, h, _⟩ => h.1.le

theorem action_nonneg : 0 ≤ action α q :=
  Finset.sum_nonneg fun C _ => mul_nonneg (Nat.cast_nonneg _) (sInf_period_nonneg C)

/-- The period of an orbit is at most the action of the orbit set. -/
theorem sInf_period_le_action {C : Set M} (hC : C ∈ q.support) :
    sInf {T | ∃ γ, IsReebOrbit α γ T ∧ range γ = C} ≤ action α q := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun C => (q C : ℝ) *
    sInf {T | ∃ γ, IsReebOrbit α γ T ∧ range γ = C})
      (fun C _ => mul_nonneg (Nat.cast_nonneg _) (sInf_period_nonneg C)) hC)
  exact le_mul_of_one_le_left (sInf_period_nonneg C)
    (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hC)))

/-- Each orbit has one period. -/
theorem sInf_period_eq [T2Space M] (hα : IsContactForm o α) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) : sInf {T | ∃ γ', IsReebOrbit α γ' T ∧ range γ' = range γ} = T := by
  have h : {T | ∃ γ', IsReebOrbit α γ' T ∧ range γ' = range γ} = {T} :=
    subset_antisymm (fun T' ⟨γ', h, h'⟩ => (exists_shift hα hγ h h').1)
      (singleton_subset_iff.2 ⟨γ, hγ, rfl⟩)
  rw [h, csInf_singleton]

/-- The action of a cover of an orbit. -/
theorem action_single [T2Space M] (hα : IsContactForm o α) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) (k : ℕ) : action α (Finsupp.single (range γ) k) = k * T := by
  rw [action_eq_sum, Finsupp.sum_single_index (by simp), sInf_period_eq hα hγ]

/-- **Short orbits**: if two forms have the same closed orbits of period less than `L`, they have
the same orbit sets of action less than `L`, with the same actions. -/
theorem isOrbitSet_and_action_eq {L : ℝ}
    (h : ∀ γ T, T < L → (IsReebOrbit α' γ T ↔ IsReebOrbit α γ T)) (hq : IsOrbitSet α q)
    (hL : action α q < L) : IsOrbitSet α' q ∧ action α' q = action α q := by
  have h1 (C : Set M) (hC : C ∈ q.support) : ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧ T < L := by
    obtain ⟨γ, T, hγ, rfl⟩ := hq C hC
    obtain ⟨T', ⟨γ', h', hr⟩, hT⟩ := exists_lt_of_csInf_lt
      (s := {T | ∃ γ', IsReebOrbit α γ' T ∧ range γ' = range γ}) ⟨T, γ, hγ, rfl⟩
      ((sInf_period_le_action hC).trans_lt hL)
    exact ⟨γ', T', h', hr, hT⟩
  refine ⟨fun C hC => ?_, Finset.sum_congr rfl fun C hC => ?_⟩
  · obtain ⟨γ, T, hγ, rfl, hT⟩ := h1 C hC
    exact ⟨γ, T, (h γ T hT).2 hγ, rfl⟩
  · obtain ⟨γ, T, hγ, rfl, hT⟩ := h1 C hC
    congr 1
    have h2 {A B : Set ℝ} (hA : ∀ t ∈ A, 0 < t) (hAB : ∀ t, t < L → (t ∈ A ↔ t ∈ B)) {t : ℝ}
        (ht : t ∈ B) (htL : t < L) : sInf A ≤ sInf B := by
      refine le_csInf ⟨t, ht⟩ fun s hs => ?_
      rcases lt_or_ge s L with h3 | h3
      · exact csInf_le ⟨0, fun t ht => (hA t ht).le⟩ ((hAB s h3).2 hs)
      · exact (csInf_le ⟨0, fun t ht => (hA t ht).le⟩ ((hAB t htL).2 ht)).trans (htL.le.trans h3)
    have h3 (t : ℝ) (ht : t < L) : t ∈ {T | ∃ γ', IsReebOrbit α' γ' T ∧ range γ' = range γ} ↔
        t ∈ {T | ∃ γ', IsReebOrbit α γ' T ∧ range γ' = range γ} :=
      exists_congr fun γ' => and_congr_left' (h γ' t ht)
    exact le_antisymm (h2 (fun t ⟨_, h, _⟩ => h.1) h3 ⟨γ, hγ, rfl⟩ hT)
      (h2 (fun t ⟨_, h, _⟩ => h.1) (fun t ht => (h3 t ht).symm) ((h3 T hT).2 ⟨γ, hγ, rfl⟩) hT)

/-- **Finitely many orbit sets** have action at most `L`, if the closed orbits of period below
`L' > L` are nondegenerate. -/
theorem IsNondegenerateBelow.finite_setOf_action_le [T2Space M] [CompactSpace M]
    (hα : IsContactForm o α) {L L' : ℝ} (hn : IsNondegenerateBelow α L') (hL' : L < L') :
    {q | IsOrbitSet α q ∧ action α q ≤ L}.Finite := by
  classical
  have hF := hn.finite_setOf_isReebOrbit hα (add_div_two_lt_right.2 hL')
  let F := hF.toFinset
  let p (C : Set M) : ℝ := sInf {T | ∃ γ, IsReebOrbit α γ T ∧ range γ = C}
  have hp (C : Set M) (hC : C ∈ F) : 0 < p C := by
    obtain ⟨γ, T, hγ, -, rfl⟩ := hF.mem_toFinset.1 hC
    exact hγ.1.trans_eq (sInf_period_eq hα hγ).symm
  refine (Finset.finite_toSet (F.finsupp fun C => Finset.range (⌊L / p C⌋₊ + 1))).subset ?_
  rintro q ⟨hq, hL⟩
  have hs : q.support ⊆ F := fun C hC => by
    obtain ⟨γ, T, hγ, rfl⟩ := hq C hC
    refine hF.mem_toFinset.2 ⟨γ, T, hγ, ?_, rfl⟩
    linarith [sInf_period_eq hα hγ ▸ sInf_period_le_action (α := α) hC]
  refine Finset.mem_coe.2 (Finset.mem_finsupp_iff.2 ⟨hs, fun C hC =>
    Finset.mem_range_succ_iff.2 ?_⟩)
  refine Nat.le_floor ((le_div_iff₀ (hp C hC)).2 (le_trans ?_ hL))
  by_cases h : C ∈ q.support
  · exact Finset.single_le_sum (f := fun C => (q C : ℝ) * p C)
      (fun C _ => mul_nonneg (Nat.cast_nonneg _) (sInf_period_nonneg C)) h
  · rw [Finsupp.notMem_support_iff.1 h, Nat.cast_zero, zero_mul]
    exact action_nonneg

/-- **Finitely many orbit sets** of a nondegenerate form have bounded action. -/
theorem finite_setOf_action_le [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (L : ℝ) : {q | IsOrbitSet α q ∧ action α q ≤ L}.Finite :=
  (isNondegenerateBelow_of_isNondegenerateReeb hn (L + 1)).finite_setOf_action_le hα (lt_add_one L)

/-- The ends of a curve are orbit sets. -/
theorem Parametrisation.HasEnds.isOrbitSet {u : Parametrisation M} (h : u.HasEnds α q q') :
    IsOrbitSet α q ∧ IsOrbitSet α q' := by
  classical
  obtain ⟨σ, C, k, he, rfl, rfl⟩ := h
  have h1 (s : Finset u.Domain) (hs : s ⊆ u.punctures) :
      IsOrbitSet α (∑ z ∈ s, Finsupp.single (C z) (k z)) := fun D hD => by
    obtain ⟨z, hz, hD⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hD)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hD)
    obtain ⟨-, γ, T, -, hγ, hC, -⟩ := he z (hs hz)
    exact ⟨γ, T, hγ, hC⟩
  exact ⟨h1 _ (Finset.filter_subset _ _), h1 _ (Finset.filter_subset _ _)⟩

/-- The ends of a current are orbit sets. -/
theorem IsTamedCurrent.isOrbitSet {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsTamedCurrent α X q q' 𝒞) :
    IsOrbitSet α q ∧ IsOrbitSet α q' := by
  classical
  obtain ⟨u, P, N, hu, rfl, rfl⟩ := h
  have h1 {Q : ↥𝒞.support → Set M →₀ ℕ} (hQ : ∀ k, IsOrbitSet α (Q k)) :
      IsOrbitSet α (∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • Q k) := fun D hD => by
    obtain ⟨k, -, hD⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hD)
    exact hQ k D (Finsupp.support_smul hD)
  exact ⟨h1 fun k => (hu k).2.2.isOrbitSet.1, h1 fun k => (hu k).2.2.isOrbitSet.2⟩

end EmbeddedContact
