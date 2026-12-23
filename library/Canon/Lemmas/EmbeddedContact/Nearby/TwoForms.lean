/-
Ends of surfaces in a symplectisation for two contact forms.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action

/-!
# Two contact forms

A surface in `ℝ × M` may have ends at closed orbits of two contact forms.  Then it has the same ends
for both forms.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.unique_of_isContactForm`: an end for two forms.
* `EmbeddedContact.Parametrisation.HasEnds.of_isFramedSurface`: the orbit sets at the ends.
* `EmbeddedContact.Parametrisation.HasEnds.of_isReebOrbit_iff`: the same for forms with the same
  short orbits.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o o' : Manifold.Orientation (𝓡 3) M} [T2Space M] {u : Parametrisation M} {z : u.Domain}
  {σ σ' : ℤˣ} {C C' : Set M} {k k' : ℕ}

/-- **An end for two contact forms** is at one orbit, with one multiplicity. -/
theorem Parametrisation.IsEnd.unique_of_isContactForm (hα : IsContactForm o α)
    (hα' : IsContactForm o' α') (h : u.IsEnd α z σ C k) (h' : u.IsEnd α' z σ' C' k') :
    σ = σ' ∧ C = C' ∧ k = k' := by
  have hσ : σ = σ' := by
    by_contra hσ
    have h₁ : σ' = -σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or σ' with rfl | rfl <;> simp_all
    have := neBot_nhdsNE z
    obtain ⟨y, hy, hy'⟩ := (((h.tendsToEnd hα).height 0).and ((h'.tendsToEnd hα').height 0)).exists
    have h₂ := hy 0 ⟨le_rfl, zero_le_one⟩
    have h₃ := hy' 0 ⟨le_rfl, zero_le_one⟩
    rw [h₁, Units.val_neg, Int.cast_neg, neg_mul] at h₃
    linarith
  subst hσ
  obtain ⟨hk, γ, T, c, hγ, rfl, -, hW⟩ := h
  obtain ⟨hk', γ', T', c', hγ', rfl, -, hW'⟩ := h'
  have he (t : ℝ) : γ (c + k * T * t) = γ' (c' + k' * T' * t) :=
    Parametrisation.eq_of_eventually_mem (fun W hw => (hW W hw).mono fun r hr => hr t)
      (fun W hw => (hW' W hw).mono fun r hr => hr t)
  have key {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ γ' : ℝ → M} {T T' c c' : ℝ}
      {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k') (hγ : IsReebOrbit α γ T) (hγ' : IsReebOrbit α' γ' T')
      (he : ∀ t, γ (c + k * T * t) = γ' (c' + k' * T' * t)) : range γ ⊆ range γ' ∧ k' ≤ k := by
    have h₁ : (k * T : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') hγ.1.ne'
    refine ⟨?_, not_lt.1 fun hlt => ?_⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨_, (he ((x - c) / (k * T))).symm.trans ?_⟩
      rw [mul_div_cancel₀ _ h₁, add_sub_cancel]
    · have h₂ : (0 : ℝ) < k' := Nat.cast_pos.2 hk'
      have h₃ : γ (k / k' * T) = γ 0 := by
        have h₄ := he (-c / (k * T) + 1 / k')
        have h₅ : c' + k' * T' * (-c / (k * T) + 1 / k') = c' + k' * T' * (-c / (k * T)) + T' := by
          rw [mul_add, add_assoc, mul_assoc (k' : ℝ) T' (1 / k'), mul_comm T', ← mul_assoc (k' : ℝ),
            mul_one_div_cancel h₂.ne', one_mul]
        rw [h₅, hγ'.2.2.1, ← he, mul_add, mul_div_cancel₀ _ h₁] at h₄
        convert h₄ using 2 <;> ring
      refine (mul_pos (div_pos (Nat.cast_pos.2 hk) h₂) hγ.1).ne' (hγ.2.2.2 ⟨?_, ?_⟩
        ⟨le_rfl, hγ.1⟩ h₃)
      · exact (mul_pos (div_pos (Nat.cast_pos.2 hk) h₂) hγ.1).le
      · exact mul_lt_of_lt_one_left hγ.1 ((div_lt_one h₂).2 (Nat.cast_lt.2 hlt))
  have h₁ := key hk hk' hγ hγ' he
  have h₂ := key hk' hk hγ' hγ fun t => (he t).symm
  exact ⟨rfl, h₁.1.antisymm h₂.1, h₂.2.antisymm h₁.2⟩

/-- A surface that is framed for the form `α` has the ends for `α` that it has for `α'`. -/
theorem Parametrisation.HasEnds.of_isFramedSurface (hα : IsContactForm o α)
    (hα' : IsContactForm o' α') {ψ : (x : M) → TangentSpace (𝓡 3) x} (hu : IsFramedSurface α ψ u)
    {P N : Set M →₀ ℕ} (h : u.HasEnds α' P N) : u.HasEnds α P N := by
  obtain ⟨σ, C, k, h, hP, hN⟩ := h
  refine ⟨σ, C, k, fun z hz => ?_, hP, hN⟩
  obtain ⟨σ', C', k', h', -⟩ := hu.2.2.2.2 z hz
  have h₁ := h'.unique_of_isContactForm hα hα' (h z hz)
  exact h₁.1 ▸ h₁.2.1 ▸ h₁.2.2 ▸ h'

/-- If two forms have the same closed orbits of period less than `L`, then a surface has the same
ends for both, at orbit sets of smaller action. -/
theorem Parametrisation.HasEnds.of_isReebOrbit_iff (hα : IsContactForm o α)
    (hα' : IsContactForm o' α') {L : ℝ}
    (hL : ∀ γ T, T < L → (IsReebOrbit α' γ T ↔ IsReebOrbit α γ T)) {P N : Set M →₀ ℕ}
    (hP : IsOrbitSet α P ∧ action α P < L) (hN : IsOrbitSet α N ∧ action α N < L)
    (h : u.HasEnds α' P N) : u.HasEnds α P N := by
  obtain ⟨σ, C, k, h, hP', hN'⟩ := h
  refine ⟨σ, C, k, fun z hz => ?_, hP', hN'⟩
  obtain ⟨hk, γ', T', c, hγ', hC', h'⟩ := h z hz
  have h₁ {Q : Set M →₀ ℕ} (hQ : IsOrbitSet α Q ∧ action α Q < L) (hC : C z ∈ Q.support) :
      T' < L := by
    obtain ⟨γ, T, hγ, hγC⟩ := hQ.1 _ hC
    have hT : T < L := by
      refine lt_of_le_of_lt ?_ hQ.2
      rw [← sInf_period_eq hα hγ, hγC]
      exact sInf_period_le_action hC
    rwa [(exists_shift hα' ((hL γ T hT).2 hγ) hγ' (hC'.trans hγC.symm)).1]
  have h₂ := mem_support_union (σ := σ) (C := C) hz hk
  rw [← hP', ← hN'] at h₂
  exact ⟨hk, γ', T', c, (hL γ' T' ((Finset.mem_union.1 h₂).elim (h₁ hP) (h₁ hN))).1 hγ', hC', h'⟩

omit [T2Space M] in
/-- A curve for a structure tamed by another form is framed, if it has ends at closed orbits. -/
theorem Parametrisation.IsTamedCurve.isFramedSurface
    {X : M → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {P N : Set M →₀ ℕ} (hu : u.IsTamedCurve α' X)
    (h : u.HasEnds α P N)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψC : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C) : IsFramedSurface α ψ u := by
  obtain ⟨h₁, h₂, -, h₃, h₄, -⟩ := hu
  obtain ⟨σ, C, k, h, -⟩ := h
  refine ⟨h₃, h₁, h₂, h₄, fun z hz => ⟨σ z, C z, k z, h z hz, hψC _ ?_,
    fun y _ => hψ.continuous.continuousAt⟩⟩
  obtain ⟨-, γ, T, -, hγ, hC, -⟩ := h z hz
  exact ⟨γ, T, hγ, hC⟩

end EmbeddedContact
