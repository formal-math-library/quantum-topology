/-
The simple ends of holomorphic currents are half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HalfCylinders
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ValueCount

/-!
# Simple ends

If a holomorphic current runs once round a nondegenerate closed orbit, then at great heights it is
one half-cylinder near the orbit. This may be a cylinder over the orbit, or an end of another curve.

## Main results

* `EmbeddedContact.Ends.IsSheeted.exists_halfCylinder`: functions with one value.
* `EmbeddedContact.IsTamedCurrent.exists_halfCylinder`: the simple ends of currents.
-/

open Filter Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

namespace Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

theorem pulledBack_one (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : pulledBack 1 K = K := by
  funext p
  refine ContinuousLinearMap.ext fun v => ?_
  simp [pulledBack_apply, stretch_apply]

/-- **A function with one value** is a half-cylinder. -/
theorem IsSheeted.exists_halfCylinder (hK : IsFibredTube K) (hn : IsNondegenerateTube 1 K) {s₀ : ℝ}
    {y : ℝ × ℝ → Fin 1 → ℂ} {y' : ℝ × ℝ → Fin 1 → ℝ × ℝ →L[ℝ] ℂ} (h : IsSheeted K s₀ y y') :
    ∃ (S : ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ), IsHalfCylinder K S u ∧
      Tendsto (fun z => (u z).1) (comap Prod.fst atTop) atTop ∧
      (∀ z : ℝ × ℝ, S < z.1 → (u z).2.2 = y ((u z).1, (u z).2.1) 0) ∧
      ∀ s, ∀ᶠ x in comap Prod.fst atTop, ∃ z : ℝ × ℝ, s < z.1 ∧ u z = (x.1, x.2, y x 0) := by
  obtain ⟨l, d, u, S, h1, -, h2⟩ := h.exists_halfCylinders hK hn
  have h3 (i j : Fin 1) : i = j := Subsingleton.elim i j
  obtain ⟨-, -, σ, -⟩ := (h2 0).exists
  have hd : d (σ.symm 0).1 = 1 := by
    refine le_antisymm ?_ (h1 _).1
    by_contra! h4
    have h5 := σ.injective (h3 (σ ⟨_, ⟨0, zero_lt_one.trans h4⟩⟩) (σ ⟨_, ⟨1, h4⟩⟩))
    simp at h5
  obtain ⟨-, h4, h5, h6⟩ := h1 (σ.symm 0).1
  have h7 (v : ℝ × ℝ × ℂ) : stretch (d (σ.symm 0).1) v = v := by simp [stretch_apply, hd]
  rw [hd, Nat.cast_one, pulledBack_one] at h4
  simp only [h7] at h6
  refine ⟨S, _, h4, h5, fun z hz => ?_, fun s => (h2 s).mono fun x ⟨_, σ', h8⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := (h6 z hz).2.2
    rw [← hi, h3 i 0]
  · obtain ⟨z, hz, h9⟩ := h8 ⟨(σ.symm 0).1, ⟨0, (h1 _).1⟩⟩
    refine ⟨z, hz, (h7 _).symm.trans (h9.trans ?_)⟩
    rw [h3 (σ' _) 0]
    simp

end Ends

open Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {σ : ℤˣ}
  {C U : Set M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {p : ℤˣ → Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

/-- **The simple ends of currents** are half-cylinders. -/
theorem IsTamedCurrent.exists_halfCylinder (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (h : IsTamedCurrent α X (p 1) (p (-1)) 𝒞) (hC : p σ C = 1) (hΦ : IsFibredChart α X σ C K Φ)
    (hn : IsNondegenerateTube 1 K) (hΦU : ∀ q : ℝ × ℝ × ℂ, ‖q.2.2‖ < 1 → (Φ q).2 ∈ U)
    (hU : ∀ C' ∈ (p 1 + p (-1)).support, C' ≠ C → Disjoint (closure U) C') :
    ∃ (S : ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ), IsHalfCylinder K S u ∧
      (∀ᶠ z in comap Prod.fst atTop, ‖(u z).2.2‖ < 1 ∧ currentWeight 𝒞 (Φ (u z)) = 1) ∧
      ∀ s, ∀ᶠ x : ℝ × ℝ in comap Prod.fst atTop, ∀ v : ℂ, ‖v‖ < 1 →
        currentWeight 𝒞 (Φ (x.1, x.2, v)) ≠ 0 → ∃ z : ℝ × ℝ, s < z.1 ∧ u z = (x.1, x.2, v) := by
  classical
  obtain ⟨w, P, N, h1, hP, hN⟩ := h
  let q (k : 𝒞.support) (τ : ℤˣ) : Set M →₀ ℕ := if τ = 1 then P k else N k
  have hq (τ : ℤˣ) : p τ = ∑ k : 𝒞.support, 𝒞 (k : Set (ℝ × M)) • q k τ := by
    rcases Int.units_eq_one_or τ with rfl | rfl
    · simpa [q] using hP
    · simpa [q] using hN
  -- one component has one end at the orbit, and the others have none
  have h2 : ∑ k : 𝒞.support, 𝒞 (k : Set (ℝ × M)) * q k σ C = 1 := by
    rw [← hC, hq σ, Finsupp.finsetSum_apply]
    rfl
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2.trans_ne one_ne_zero)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at h2
  have h3 (k : 𝒞.support) (hk : k ≠ k₀) : q k σ C = 0 := by
    have h4 : ∑ k ∈ Finset.univ.erase k₀, 𝒞 (k : Set (ℝ × M)) * q k σ C = 0 := by omega
    have h5 := Finset.sum_eq_zero_iff.1 h4 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    exact (mul_eq_zero.1 h5).resolve_left (Finsupp.mem_support_iff.1 k.2)
  have h4 : 𝒞 (k₀ : Set (ℝ × M)) * q k₀ σ C = 1 := by omega
  have h5 : 𝒞 (k₀ : Set (ℝ × M)) = 1 := Nat.eq_one_of_mul_eq_one_right h4
  have h6 : q k₀ σ C = 1 := Nat.eq_one_of_mul_eq_one_left h4
  -- the sheets of the components
  have h7 (k : 𝒞.support) (τ : ℤˣ) (C' : Set M) : q k τ C' ≤ p τ C' := by
    rw [hq τ, Finsupp.finsetSum_apply]
    refine (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 k.2))).trans ?_
    exact Finset.single_le_sum (f := fun k : 𝒞.support => 𝒞 (k : Set (ℝ × M)) * q k τ C')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have h8 (k : 𝒞.support) := Parametrisation.exists_isSheeted_eq (p := q k) hα he hX (h1 k).1
    (by simpa [q] using (h1 k).2.2) hΦ hΦU fun C' hC' => hU C' (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hC' ⊢
      have h8 := h7 k 1 C'
      have h9 := h7 k (-1) C'
      omega)
  have h9 (k : 𝒞.support) (hk : k ≠ k₀) : ∃ s₀ : ℝ, ∀ x : ℝ × ℝ, s₀ < x.1 → ∀ v : ℂ, ‖v‖ < 1 →
      Φ (x.1, x.2, v) ∉ (k : Set (ℝ × M)) := by
    obtain ⟨s₀, y, -, -, hy⟩ := h8 k
    refine ⟨s₀, fun x hx v hv h => ?_⟩
    obtain ⟨i, -⟩ := (hy x hx).le ⟨hv, (h1 k).2.1.symm ▸ h⟩
    exact (Fin.cast (h3 k hk) i).elim0
  choose! s hs using h9
  have h10 := h8 k₀
  rw [h6] at h10
  obtain ⟨s₀, y, y', h11, hy⟩ := h10
  rw [(h1 k₀).2.1] at hy
  obtain ⟨S, u, hu, hu1, hu2, hu3⟩ := h11.exists_halfCylinder hΦ.toIsFibredTube hn
  -- far out only the one component is near the orbit
  have h12 : ∀ᶠ r : ℝ in atTop, s₀ < r ∧ ∀ k, s k < r :=
    (eventually_gt_atTop s₀).and (eventually_all.2 fun k => eventually_gt_atTop (s k))
  have h13 {x : ℝ × ℝ} (hx : ∀ k, s k < x.1) {v : ℂ} (hv : ‖v‖ < 1) {k : Set (ℝ × M)}
      (hk : k ∈ 𝒞.support) (h : Φ (x.1, x.2, v) ∈ k) : k = k₀ := by
    by_contra h14
    exact hs ⟨k, hk⟩ (fun h15 => h14 (congrArg Subtype.val h15)) x (hx _) v hv h
  refine ⟨S, u, hu, ?_, fun r => ?_⟩
  · filter_upwards [eventually_lt_fst S, hu1.eventually h12] with z hz hz1
    have h14 : (u z).2.2 ∈ range (y ((u z).1, (u z).2.1)) := ⟨0, (hu2 z hz).symm⟩
    obtain ⟨h15, h16⟩ := (hy ((u z).1, (u z).2.1) hz1.1).ge h14
    refine ⟨h15, ?_⟩
    rw [currentWeight, Finset.sum_eq_single (k₀ : Set (ℝ × M)), h5]
    · intro k hk hk'
      obtain ⟨h17, h18⟩ := Finset.mem_filter.1 hk
      exact absurd (h13 (x := ((u z).1, (u z).2.1)) hz1.2 h15 h17 h18) hk'
    · exact fun h => absurd (Finset.mem_filter.2 ⟨k₀.2, h16⟩) h
  · filter_upwards [hu3 r, tendsto_comap.eventually h12] with x hx hx1 v hv h14
    obtain ⟨k, hk, h15⟩ := currentWeight_ne_zero_iff.1 h14
    obtain rfl := h13 hx1.2 hv hk h15
    obtain ⟨i, hi⟩ := (hy x hx1.1).le ⟨hv, h15⟩
    rwa [← hi, Subsingleton.elim i 0]

end EmbeddedContact
