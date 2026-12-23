/-
The amplitude of an open-closed surface whose open strings have states in a Clifford algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Norm
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Sewn

/-!
# The amplitude of a surface

The amplitude of an open-closed surface is the kernel on which the multiplications by `ξ` at both
ends of every boundary-sector curve agree. It is normed, or zero if some boundary-sector curve is a
circle. So it is determined up to its sign, and the composite of the amplitudes of two surfaces is
an amplitude of the sewn surface.

## Main definitions and results

* `ComplementaryLemmas.Clifford.IsAmplitude`: the amplitudes of a surface.
* `ComplementaryLemmas.Clifford.exists_isAmplitude`: existence.
* `ComplementaryLemmas.Clifford.IsAmplitude.eq_or_eq_neg`: uniqueness up to the sign.
* `ComplementaryLemmas.Clifford.amplitude`: a choice of the sign.
* `ComplementaryLemmas.Clifford.IsAmplitude.glue`: sewing.
-/

open Set Function

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

variable {L : Type*} {m n p : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
  {c : Fin p → Option (L × L)}

/-- The kernel `K` is an amplitude of the surface `S`: for every boundary-sector curve the
multiplications by `ξ` at its two ends agree on `K`, and `K` is normed, or zero if some
boundary-sector curve is a circle. -/
structure IsAmplitude (S : OpenClosedBorderedSurface.{0} L) (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) (K : Kernel (Open a) (Open b)) : Prop where
  leave_eq : ∀ s t, Runs S inc out s t → leave s K = enter t K
  eq_zero : HasLoop S → K = 0
  norm_eq : ¬ HasLoop S → norm K = 2 ^ Fintype.card (Open a)

variable {S S₁ S₂ : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}

/-- Every surface has an amplitude, and its parity is the sign of the run of the boundary. -/
theorem exists_isAmplitude (h : IsEnumeration S a b inc out) :
    ∃ K : Kernel (Open a) (Open b), IsAmplitude S inc out K := by
  obtain ⟨π, hπ, -⟩ := exists_run h
  obtain ⟨K, hK, hn, -, -⟩ := exists_kernel π
  by_cases hS : HasLoop S
  · exact ⟨0, fun _ _ _ => by rw [map_zero, map_zero], fun _ => rfl, fun h => absurd hS h⟩
  · exact ⟨K, fun s t hst => by rw [hK, (hπ s t).1 hst], fun h => absurd h hS, fun _ => hn⟩

theorem norm_smul (r : ℂ) (K : Kernel (Open a) (Open b)) : norm (r • K) = r * r * norm K := by
  rw [norm, norm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- If no boundary-sector curve is a circle, the amplitude is not zero. -/
theorem IsAmplitude.ne_zero {K : Kernel (Open a) (Open b)} (hK : IsAmplitude S inc out K)
    (hS : ¬ HasLoop S) : K ≠ 0 := by
  rintro rfl
  have h1 := hK.norm_eq hS
  rw [norm, Finset.sum_eq_zero fun _ _ => mul_zero _] at h1
  exact pow_ne_zero _ two_ne_zero h1.symm

/-- The amplitude of a surface is determined up to its sign. -/
theorem IsAmplitude.eq_or_eq_neg (h : IsEnumeration S a b inc out) {K K' : Kernel (Open a) (Open b)}
    (hK : IsAmplitude S inc out K) (hK' : IsAmplitude S inc out K') : K = K' ∨ K = -K' := by
  by_cases hS : HasLoop S
  · exact Or.inl ((hK.eq_zero hS).trans (hK'.eq_zero hS).symm)
  obtain ⟨π, hπ, -⟩ := exists_run h
  obtain ⟨K₀, -, hn, -, hu⟩ := exists_kernel π
  obtain ⟨r, rfl⟩ := hu K fun s => hK.leave_eq s _ ((hπ s _).2 rfl)
  obtain ⟨r', rfl⟩ := hu K' fun s => hK'.leave_eq s _ ((hπ s _).2 rfl)
  have h1 := hK.norm_eq hS
  have h2 := hK'.norm_eq hS
  have h3 : norm K₀ = 2 ^ Fintype.card (Open a) := hn
  have h4 : (2 : ℂ) ^ Fintype.card (Open a) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [norm_smul, h3] at h1 h2
  have h5 : r * r = r' * r' := mul_right_cancel₀ h4 (h1.trans h2.symm)
  rcases mul_self_eq_mul_self_iff.1 h5 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_smul r' K₀)

/-- The opposite of an amplitude is an amplitude. -/
theorem IsAmplitude.neg {K : Kernel (Open a) (Open b)} (hK : IsAmplitude S inc out K) :
    IsAmplitude S inc out (-K) := by
  refine ⟨fun s t hst => by rw [map_neg, map_neg, hK.leave_eq s t hst],
    fun hS => by rw [hK.eq_zero hS, neg_zero], fun hS => ?_⟩
  rw [← neg_one_smul ℂ K, norm_smul, hK.norm_eq hS, neg_one_mul, neg_neg, one_mul]

/-- Every surface has an amplitude whose value at the even states is not negative. -/
theorem exists_isAmplitude_nonneg (h : IsEnumeration S a b inc out) :
    ∃ K : Kernel (Open a) (Open b), IsAmplitude S inc out K ∧ 0 ≤ (K 0).re := by
  obtain ⟨K, hK⟩ := exists_isAmplitude h
  rcases le_total 0 (K 0).re with h0 | h0
  · exact ⟨K, hK, h0⟩
  · exact ⟨-K, hK.neg, by rwa [Pi.neg_apply, Complex.neg_re, Left.nonneg_neg_iff]⟩

/-- The amplitude of a surface, with a sign that depends on the amplitudes alone. -/
def amplitude (h : IsEnumeration S a b inc out) : Kernel (Open a) (Open b) :=
  (exists_isAmplitude_nonneg h).choose

theorem isAmplitude_amplitude (h : IsEnumeration S a b inc out) :
    IsAmplitude S inc out (amplitude h) := (exists_isAmplitude_nonneg h).choose_spec.1

/-- **Sewing.** The composite of the amplitudes of two surfaces is an amplitude of the sewn
surface. -/
theorem IsAmplitude.glue {inc₁ : Fin m → Fin S₁.n} {out₁ : Fin n → Fin S₁.n}
    {inc₂ : Fin n → Fin S₂.n} {out₂ : Fin p → Fin S₂.n} {inc : Fin m → Fin S.n}
    {out : Fin p → Fin S.n} (h₁ : IsEnumeration S₁ a b inc₁ out₁)
    (h₂ : IsEnumeration S₂ b c inc₂ out₂) (h : IsEnumeration S a c inc out)
    (hs : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) {K₁ : Kernel (Open a) (Open b)}
    {K₂ : Kernel (Open b) (Open c)} (hK₁ : IsAmplitude S₁ inc₁ out₁ K₁)
    (hK₂ : IsAmplitude S₂ inc₂ out₂ K₂) : IsAmplitude S inc out (Clifford.glue K₁ K₂) := by
  obtain ⟨j₁, j₂, H⟩ := exists_sewn h₁ h₂ hs
  obtain ⟨π₁, hπ₁, -⟩ := exists_run h₁
  obtain ⟨π₂, hπ₂, -⟩ := exists_run h₂
  obtain ⟨π, hπ, -⟩ := exists_run h
  have e₁ : ∀ s, leave s K₁ = enter (π₁ s) K₁ := fun s => hK₁.leave_eq s _ ((hπ₁ s _).2 rfl)
  have e₂ : ∀ s, leave s K₂ = enter (π₂ s) K₂ := fun s => hK₂.leave_eq s _ ((hπ₂ s _).2 rfl)
  refine ⟨fun s t hst => ?_, fun hS => ?_, fun hS => ?_⟩
  · have hst' := (hπ s t).1 hst
    obtain ⟨k, hk, hsk, -⟩ := hst
    obtain ⟨t', y, hy, hyt, he⟩ := exists_leave_glue e₁ e₂ s
      (P := fun y => (Sewn.spot a b c inc₁ out₁ inc₂ out₂ j₁ j₂ y ∩ (S.piece k).carrier).Nonempty)
      (by rwa [H.leaveEnd_outer]) fun y hy hyo =>
        (H.follow_spot h₁ h₂ hπ₁ hπ₂ hk hy).elim (fun ⟨t, ht, _⟩ => absurd ⟨t, ht.symm⟩ hyo)
          fun h => h.2
    rcases H.follow_spot h₁ h₂ hπ₁ hπ₂ hk hy with ⟨t'', ht, hk'⟩ | ⟨ht, -⟩
    · obtain rfl : t' = t'' := outer_injective (hyt.symm.trans ht)
      rwa [← hst', (hπ s t').1 ⟨k, hk, hsk, hk'⟩]
    · exact absurd ⟨t', hyt.symm⟩ ht
  · by_cases hS₁ : HasLoop S₁
    · rw [hK₁.eq_zero hS₁]
      exact funext fun _ => Finset.sum_eq_zero fun _ _ => zero_mul _
    by_cases hS₂ : HasLoop S₂
    · rw [hK₂.eq_zero hS₂]
      exact funext fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _
    obtain ⟨y, hy⟩ := H.exists_orbit h₁ h₂ h hπ₁ hπ₂ hS₁ hS₂ hS
    exact glue_eq_zero e₁ e₂ hy
  · have hS₁ : ¬ HasLoop S₁ := fun h3 =>
      hS (h3.of_map H.continuous₁ H.injective₁ H.label₁)
    have hS₂ : ¬ HasLoop S₂ := fun h3 =>
      hS (h3.of_map H.continuous₂ H.injective₂ H.label₂)
    have h3 := norm_glue e₁ e₂ fun y => by
      by_contra! hy
      exact hS (H.hasLoop h₁ h₂ hπ₁ hπ₂ hy)
    rw [hK₁.norm_eq hS₁, hK₂.norm_eq hS₂, mul_comm] at h3
    exact mul_right_cancel₀ (pow_ne_zero _ two_ne_zero) h3

end ComplementaryLemmas.Clifford
