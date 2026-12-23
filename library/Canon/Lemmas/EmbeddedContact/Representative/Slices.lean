/-
The braids of a surface in `[-1, 1] × M` near its boundary.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.BraidNumbers
import Canon.Lemmas.EmbeddedContact.Representative.Linking

/-!
# Braids near a boundary circle

The levels of a surface near a boundary circle form a closed braid about an orbit, which can be
parametrised in several ways.  All of them have the same strands, so that linking numbers can be
computed in the coordinates of a cover.

## Main results

* `EmbeddedContact.IsSlice.prod_eq`: the strands of a braid do not depend on its parametrisation.
* `EmbeddedContact.hasLinkingNumber_of_isSlice`: linking numbers in the coordinates of the covers.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : Parametrisation M} {p : S.Domain} {σ : ℤˣ} {m : ℕ} {x₀ X h ρ : ℝ} {R : ℂ → S.Domain}
  {g₀ : ℂ → ℂ} {g : ℝ → ℂ} {Ψ : ℝ × ℂ → M} {N : Set S.Domain} {N₀ : Set M} {κ η : M → ℂ}
  {γ : ℝ → M}

/-- A closed braid has the same strands at each angle, in whatever way it is parametrised. -/
theorem IsSlice.prod_eq (hs : IsSlice Ψ S N h m g) (hc : IsTubeChart γ Ψ ρ N₀ κ η)
    (hR : IsEndCover p m x₀ R) (hX : x₀ < X) (hN : ∀ y : ℝ, R (X + y * Complex.I) ∈ N)
    (hmap : ∀ y : ℝ, S.map (R (X + y * Complex.I)) =
      (h, Ψ ((σ : ℤ) * y, g₀ (X + y * Complex.I))))
    (hg : ∀ θ, ‖g θ‖ < ρ) (hg₀ : ∀ y : ℝ, ‖g₀ (X + y * Complex.I)‖ < ρ) (F : ℂ → ℂ) (θ : ℝ) :
    ∏ i ∈ Finset.range m, F (g (θ + i)) =
      ∏ i : Fin m, F (g₀ (X + ((σ : ℤ) * θ + i) * Complex.I)) := by
  obtain ⟨-, z, -, hz, -, hrange, hzg⟩ := hs
  have hm : (0 : ℤ) < m := by exact_mod_cast hR.pos
  have h1 (i : Fin m) : ∃ j : Fin m, R (X + ((σ : ℤ) * θ + i) * Complex.I) = z (θ + j) ∧
      g₀ (X + ((σ : ℤ) * θ + i) * Complex.I) = g (θ + j) := by
    have h2 := hmap ((σ : ℤ) * θ + i)
    obtain ⟨t, ht⟩ : R (X + (((σ : ℤ) * θ + i : ℝ) : ℂ) * Complex.I) ∈ range z := by
      rw [hrange]
      exact ⟨hN _, by rw [h2]⟩
    have h3 := hc.map_eq ((σ : ℤ) * ((σ : ℤ) * θ + i)) (hg₀ ((σ : ℤ) * θ + i))
    rw [show Ψ _ = _ from congrArg Prod.snd h2.symm, ← ht, hzg, (hc.map_eq t (hg t)).1,
      (hc.map_eq t (hg t)).2, Complex.exp_eq_exp_iff_exists_int] at h3
    obtain ⟨⟨n, hn⟩, hgt⟩ := h3
    have hn' : t = θ + ((σ * i + n : ℤ) : ℝ) := by
      have h4 : (t : ℂ) = (σ : ℤ) * ((σ : ℤ) * θ + i) + n := by
        have h5 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        apply mul_left_cancel₀ h5
        push_cast at hn
        linear_combination hn
      have h5 : t = (σ : ℤ) * ((σ : ℤ) * θ + i) + n := by exact_mod_cast h4
      have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
      rw [h5]
      push_cast
      linear_combination θ * hσ
    set k : ℤ := σ * i + n
    have hk : t = θ + (k % m : ℤ) + (k / m : ℤ) * m := by
      rw [hn', add_assoc]
      congr 1
      exact_mod_cast (Int.emod_add_ediv_mul k m).symm
    have hzt : z t = z (θ + (k % m : ℤ)) := by
      rw [hk]
      exact (hz.int_mul (k / m)) _
    have hk0 := Int.emod_nonneg k hm.ne'
    have hk1 := Int.emod_lt_of_pos k hm
    have h6 : (((k % m).toNat : ℕ) : ℝ) = (k % m : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hk0
    refine ⟨⟨(k % m).toNat, by omega⟩, ?_, ?_⟩
    · simp only [h6]
      rw [← hzt, ht]
      push_cast
      rfl
    · simp only [h6]
      have h7 := congrArg (fun w => η (S.map w).2) hzt
      simp only [hzg, (hc.map_eq _ (hg _)).2] at h7
      rw [← h7, hgt]
      push_cast
      rfl
  choose j hj hjg using h1
  have hinj : Function.Injective j := fun a b hab => by
    have h2 := (hj a).trans ((congrArg (fun k : Fin m => z (θ + k)) hab).trans (hj b).symm)
    rw [hR.eq_iff (by simpa) (by simpa)] at h2
    obtain ⟨n, hn⟩ := h2
    have h3 : (b : ℂ) = a + n * m := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination hn
    have h4 : (b : ℤ) = a + n * m := by exact_mod_cast h3
    have h5 : (b : ℤ) % m = a % m := by rw [h4, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.2)] at h5
    exact (Fin.ext (by exact_mod_cast h5)).symm
  rw [Finset.prod_range]
  refine (Fintype.prod_bijective j (Finite.injective_iff_bijective.1 hinj) _ _ fun i => ?_).symm
  rw [hjg]

/-- The linking number of two braids near boundary circles, in the coordinates of the covers. -/
theorem hasLinkingNumber_of_isSlice {S' : Parametrisation M} {p' : S'.Domain} {m' : ℕ} {x₁ : ℝ}
    {R' : ℂ → S'.Domain} {g₀' : ℂ → ℂ} {N' : Set S'.Domain} {ξ : ℝ → ℝ} {l : ℤ}
    (hc : IsTubeChart γ Ψ ρ N₀ κ η) (hξ : Tendsto ξ atTop (𝓝[>] 0))
    (hR : IsEndCover p m x₀ R) (hg : Tendsto g₀ (comap Complex.re atTop) (𝓝 0))
    (hmap : ∀ b : ℂ, x₀ < b.re → S.map (R b) = ((σ : ℤ) * (1 - ξ b.re), Ψ ((σ : ℤ) * b.im, g₀ b)))
    (hR' : IsEndCover p' m' x₁ R') (hg' : Tendsto g₀' (comap Complex.re atTop) (𝓝 0))
    (hmap' : ∀ b : ℂ, x₁ < b.re →
      S'.map (R' b) = ((σ : ℤ) * (1 - ξ b.re), Ψ ((σ : ℤ) * b.im, g₀' b)))
    (hN : N ∈ 𝓝[≠] p) (hN' : N' ∈ 𝓝[≠] p')
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ g g' : ℝ → ℂ, (∀ θ, ‖g θ‖ < ρ ∧ ‖g' θ‖ < ρ) ∧
      IsSlice Ψ S N (((σ : ℤ) : ℝ) * (1 - x)) m g ∧
      IsSlice Ψ S' N' (((σ : ℤ) : ℝ) * (1 - x)) m' g' ∧ Ends.HasWinding (fun θ =>
        ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m', (g (θ + i) - g' (θ + j))) 1 l) :
    HasLinkingNumber σ m m' g₀ g₀' l := by
  have key {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] {p : D} {m : ℕ} {x₀ : ℝ} {R : ℂ → D}
      {g₀ : ℂ → ℂ} {N : Set D} (hR : IsEndCover p m x₀ R)
      (hg : Tendsto g₀ (comap Complex.re atTop) (𝓝 0)) (hN : N ∈ 𝓝[≠] p) :
      ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, R (X + y * Complex.I) ∈ N ∧ ‖g₀ (X + y * Complex.I)‖ < ρ := by
    have h1 := (hR.tendsto.eventually (mem_nhdsWithin_iff_eventually.1 hN)).and
      (hg.norm.eventually_lt_const (by simpa using hc.pos))
    filter_upwards [eventually_comap.1 h1, eventually_gt_atTop x₀] with X hX hX₀ y
    obtain ⟨h2, h3⟩ := hX (X + y * Complex.I) (by simp)
    exact ⟨h2 (hR.ne (by simpa)), h3⟩
  filter_upwards [hξ.eventually h, key hR hg hN, key hR' hg' hN', eventually_gt_atTop x₀,
    eventually_gt_atTop x₁] with X hX h1 h1' hX₀ hX₁
  obtain ⟨g, g', hgg, hs, hs', hw⟩ := hX
  convert hw using 2 with θ
  rw [hs.prod_eq (σ := σ) hc hR hX₀ (fun y => (h1 y).1)
    (fun y => (hmap (X + y * Complex.I) (by simpa)).trans (by simp))
    (fun θ => (hgg θ).1) (fun y => (h1 y).2)
    (fun w => ∏ j ∈ Finset.range m', (w - g' (θ + j))) θ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hs'.prod_eq (σ := σ) hc hR' hX₁ (fun y => (h1' y).1)
    (fun y => (hmap' (X + y * Complex.I) (by simpa)).trans (by simp))
    (fun θ => (hgg θ).2) (fun y => (h1' y).2) (fun w => _ - w) θ]

end EmbeddedContact
