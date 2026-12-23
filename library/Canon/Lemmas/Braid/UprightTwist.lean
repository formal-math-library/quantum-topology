import Canon.Lemmas.Braid.Excursion
import Canon.Lemmas.Knot.FramedKink
import Canon.Lemmas.Knot.FramedTwist

/-!
# Twists of the vertical field of a braided link

A link that is braided about the vertical axis carries the vertical field. Twisting this field
around the components gives a framed link that is again, up to isotopy of framed links, a braided
link with the vertical field: each full twist along a component is traded for a kink, a stretch
of the component that winds once more around the axis (`Braid.IsKinkWindow.exists_kink`), after
the component has been given a stretch along a helix near the axis
(`Braid.IsBraided.exists_kinkWindow`).

## Main results

* `Braid.IsBraided.exists_upright_isotopic_twist`: a twisted vertical field is the vertical field
  of another braided link.
-/

open scoped Manifold

namespace Braid

open Knot

variable {m : ℕ}

/-- The twist numbers with one twist less on the component `c`, in the direction of the sign of
`k c`, have a smaller total size. -/
theorem sum_natAbs_sub_single {k : Fin m → ℤ} {c : Fin m} (hc : k c ≠ 0) :
    ∑ i, (k i - Pi.single (M := fun _ => ℤ) c (if 0 < k c then 1 else -1) i).natAbs + 1 =
      ∑ i, (k i).natAbs := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase (f := fun i => (k i).natAbs) _ (Finset.mem_univ c)]
  have h1 : ∀ i ∈ Finset.univ.erase c,
      (k i - Pi.single (M := fun _ => ℤ) c (if 0 < k c then 1 else -1) i).natAbs =
        (k i).natAbs := by
    intro i hi
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), sub_zero]
  rw [Finset.sum_congr rfl h1, Pi.single_eq_same]
  have h2 : (k c - (if 0 < k c then 1 else -1)).natAbs + 1 = (k c).natAbs := by
    split_ifs with h <;> omega
  omega

/-- **A twisted vertical field is the vertical field of another braided link.** Let `K` be a
link that is braided about the vertical axis. The framed link obtained from `K` with the vertical
field by adding `k i` full twists along the component `i` is isotopic, as a framed link, to some
braided link with the vertical field. -/
theorem IsBraided.exists_upright_isotopic_twist
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided K) (k : Fin m → ℤ) :
    ∃ (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (h' : IsBraided K'), (upright K' h').IsotopicB ((upright K h).twist k) := by
  suffices key : ∀ (s : ℕ)
      (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (h : IsBraided K)
      (k : Fin m → ℤ), ∑ i, (k i).natAbs = s →
      ∃ (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (h' : IsBraided K'), (upright K' h').IsotopicB ((upright K h).twist k) from
    key _ K h k rfl
  intro s
  induction s with
  | zero =>
    intro K h k hk
    have hk0 : k = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff.1 hk) i (Finset.mem_univ i)
      simpa using this
    subst hk0
    exact ⟨K, h, (upright K h).isotopic_twist_zero⟩
  | succ s ih =>
    intro K h k hk
    obtain ⟨c, hc⟩ : ∃ c, k c ≠ 0 := by
      by_contra hcon
      rw [not_exists] at hcon
      have : ∑ i, (k i).natAbs = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have := not_not.1 (hcon i)
          simp [this]
      omega
    -- a stretch of the component `c` along a helix, rising or descending with the sign of `k c`
    have hε : ((if 0 < k c then 1 else -1 : ℝ)) = 1 ∨ ((if 0 < k c then 1 else -1 : ℝ)) = -1 := by
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨K₁, h₁, d, ρ₀, ζ₀, κ, t₀, t₁, hiso₁, hκ, hw⟩ := h.exists_kinkWindow c hε
    obtain ⟨K₂, h₂, hiso₂⟩ := hw.exists_kink h₁
    have hsign : (if 0 < κ then (1 : ℤ) else -1) = if 0 < k c then 1 else -1 := by
      by_cases hkc : 0 < k c
      · rw [if_pos hkc] at hκ ⊢
        rw [if_pos (by linarith)]
      · rw [if_neg hkc] at hκ ⊢
        rw [if_neg (by linarith)]
    rw [hsign] at hiso₂
    obtain ⟨K₃, h₃, hiso₃⟩ := ih K₂ h₂
      (k - Pi.single (M := fun _ => ℤ) c (if 0 < k c then 1 else -1)) (by
        have := sum_natAbs_sub_single hc
        simp only [Pi.sub_apply]
        omega)
    refine ⟨K₃, h₃, hiso₃.trans ((hiso₂.twist _).trans ?_)⟩
    rw [FramedLink.twist_twist, add_sub_cancel]
    exact (hiso₁.twist k).symm

end Braid
