/-
Templates for two successive moves of an almost complex structure, and templates near a curve.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.MixedStructure
import Canon.Lemmas.BareCurves.NearlyHolomorphic
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields

/-!
# Composed and trimmed templates

Two successive moves of an almost complex structure by templates are one move, by these templates
and their products.  The templates may be changed away from a curve.

## Main results

* `BareCurves.IsWindowed.exists_composed`: templates for two successive moves.
* `BareCurves.IsWindowed.exists_trimmed`: templates near a curve.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Conjugation by two maps of a space of finite dimension. -/
theorem conjugateStructure_conjugateStructure_eq (A B C : E →L[ℝ] E) :
    conjugateStructure (conjugateStructure A C) B = conjugateStructure A (C + B * (1 + C)) := by
  by_cases h : IsUnit (1 + B) ∧ IsUnit (1 + C)
  · exact conjugateStructure_conjugateStructure h.1 h.2
  · have := FiniteDimensional.complete ℝ E
    have h1 : ¬ IsUnit (1 + (C + B * (1 + C))) := fun h1 => h <| by
      rw [show 1 + (C + B * (1 + C)) = (1 + B) * (1 + C) by noncomm_ring] at h1
      have h2 : Bijective (⇑(1 + B) ∘ ⇑(1 + C)) := ContinuousLinearMap.isUnit_iff_bijective.1 h1
      have h3 : Surjective ((1 + B : E →L[ℝ] E) : E →ₗ[ℝ] E) := h2.2.of_comp
      have h4 : Injective ((1 + C : E →L[ℝ] E) : E →ₗ[ℝ] E) := h2.1.of_comp
      exact ⟨ContinuousLinearMap.isUnit_iff_bijective.2
        ⟨LinearMap.injective_iff_surjective.2 h3, h3⟩, ContinuousLinearMap.isUnit_iff_bijective.2
          ⟨h4, LinearMap.injective_iff_surjective.1 h4⟩⟩
    simp only [conjugateStructure, Ring.inverse_non_unit _ h1, mul_zero]
    obtain h | h := not_and_or.1 h <;> simp [Ring.inverse_non_unit _ h]

variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Templates for two successive moves** of an almost complex structure. -/
theorem IsWindowed.exists_composed {L O : Set X} {N N' : ℕ} {R : Fin N → EndoField E X}
    {R' : Fin N' → EndoField E X} (hR : IsWindowed L O R fun _ => univ)
    (hR' : IsWindowed L O R' fun _ => univ) :
    ∃ (n : ℕ) (T : Fin n → EndoField E X) (f : (Fin N → ℝ) × (Fin N' → ℝ) → Fin n → ℝ),
      IsWindowed L O T (fun _ => univ) ∧ ContDiff ℝ ∞ f ∧
      (∀ a x, ∑ j, f a j • structureAt (T j) x = ∑ j, a.1 j • structureAt (R j) x +
        (∑ j, a.2 j • structureAt (R' j) x) * (1 + ∑ j, a.1 j • structureAt (R j) x)) ∧
      ∀ J a, movedField T J (f a) = movedField R' (movedField R J a.1) a.2 := by
  let ι := Fin N ⊕ Fin N' ⊕ Fin N' × Fin N
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let T : ι → EndoField E X :=
    Sum.elim R (Sum.elim R' fun q x => (R' q.1 x).comp (R q.2 x))
  let f (a : (Fin N → ℝ) × (Fin N' → ℝ)) : ι → ℝ :=
    Sum.elim a.1 (Sum.elim a.2 fun q => a.2 q.1 * a.1 q.2)
  have hsum (a x) : ∑ j, f a (e j) • structureAt (T (e j)) x = ∑ j, a.1 j • structureAt (R j) x +
      (∑ j, a.2 j • structureAt (R' j) x) * (1 + ∑ j, a.1 j • structureAt (R j) x) := by
    rw [e.sum_comp fun l => f a l • structureAt (T l) x, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, mul_add, mul_one, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
    rfl
  obtain ⟨C, hC, hCL, hRC⟩ := hR.isTemplate.exists_support
  obtain ⟨C', hC', hCL', hRC'⟩ := hR'.isTemplate.exists_support
  have h0 {q : Fin N' × Fin N} {x} (h : R q.2 x = 0) : T (.inr (.inr q)) x = 0 :=
    (congrArg (R' q.1 x).comp h).trans (ContinuousLinearMap.comp_zero _)
  refine ⟨_, T ∘ e, fun a => f a ∘ e, ⟨⟨fun j x => ?_, C ∪ C', hC.union hC', hCL.union_left hCL',
    fun j x hx => ?_⟩, fun _ => isOpen_univ, fun j => ?_⟩, contDiff_pi.2 fun j => ?_, hsum,
    fun J a => funext fun x => (congrArg (conjugateStructure _) (hsum a x)).trans
      (conjugateStructure_conjugateStructure_eq _ _ _).symm⟩
  · rw [comp_apply]
    obtain j | j | q := e j
    · exact hR.isTemplate.isSmoothEndoAt j x
    · exact hR'.isTemplate.isSmoothEndoAt j x
    · exact StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun A B => A.comp B)
        (fun T a b => by ext v; simp) (fun T => by fun_prop) (hR'.isTemplate.isSmoothEndoAt q.1 x)
          (hR.isTemplate.isSmoothEndoAt q.2 x)
  · rw [comp_apply]
    rw [mem_union, not_or] at hx
    obtain j | j | q := e j
    exacts [hRC j x hx.1, hRC' j x hx.2, h0 (hRC _ x hx.1)]
  · rw [comp_apply]
    obtain j | j | q := e j
    · exact hR.exists_support j
    · exact hR'.exists_support j
    · obtain ⟨C, hC, hCO, hRC⟩ := hR.exists_support q.2
      exact ⟨C, hC, hCO, fun x hx => h0 (hRC x hx)⟩
  · simp only [comp_apply]
    obtain j | j | q := e j <;> simp only [f, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- **Trimmed templates**: near the image of `u` they stay, and elsewhere a given combination gets
as small as it is there. -/
theorem IsWindowed.exists_trimmed [T2Space X] [SecondCountableTopology X]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {L O : Set X} {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    (hR : IsWindowed L O R W) {S : Type} [TopologicalSpace S] [CompactSpace S] {u : S → X}
    (hu : Continuous u) {c : Fin N → ℝ} {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (h : ∀ p, IsWithin σ J δ (u p) (∑ j, c j • R j (u p)) 0) :
    ∃ R' : Fin N → EndoField E X, IsWindowed L O R' (fun _ => univ) ∧
      (∀ᶠ x in 𝓝ˢ (range u), ∀ j, R' j x = R j x) ∧
      ∀ x, IsWithin σ J ε x (∑ j, c j • R' j x) 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  let A : EndoField E X := fun x => J x + ∑ j, c j • R j x
  have hA {x} {ε : ℝ} : IsWithin σ J ε x (A x) (J x) ↔ IsWithin σ J ε x (∑ j, c j • R j x) 0 := by
    simp only [IsWithin, A, add_sub_cancel_left, sub_zero]
  have h1 : ∀ᶠ x in 𝓝ˢ (range u), IsWithin σ J ε x (∑ j, c j • R j x) 0 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨p, rfl⟩
    have h2 : IsSmoothEndoAt A (u p) := (hJ.contMDiff (u p)).add_section
      (ContMDiffAt.sum_section fun j _ =>
        (hR.isTemplate.isSmoothEndoAt j (u p)).smul contMDiffAt_const)
    have h3 := eventually_isWithin_of_lt hJ hσ (A := fun _ : ℝ => A) (q₀ := (0, u p))
      (ContMDiffAt.comp (g := fun x => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x
        (A x)) (f := Prod.snd) ((0 : ℝ), u p) h2 contMDiffAt_snd) hδ hδε (hA.2 (h p))
    exact ((Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually h3).mono fun x hx => hA.1 hx
  obtain ⟨U, hU, huU, hUε⟩ := mem_nhdsSet_iff_exists.1 h1
  obtain ⟨C, hC, huC, hCU⟩ := exists_compact_between (isCompact_range hu) hU huU
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E)
    (isCompact_range hu).isClosed huC
  obtain ⟨K, hK, hKL, hRK⟩ := hR.isTemplate.exists_support
  have h0 {j x} (h : R j x = 0) : θ x • R j x = 0 := by rw [h, smul_zero]
  refine ⟨fun j x => θ x • R j x, ⟨⟨fun j x =>
    (hR.isTemplate.isSmoothEndoAt j x).smul (θ.contMDiff x), K, hK, hKL, fun j x hx =>
      h0 (hRK j x hx)⟩, fun _ => isOpen_univ, fun j => ?_⟩, ?_, fun x => ?_⟩
  · obtain ⟨K, hK, hKO, hRK⟩ := hR.exists_support j
    exact ⟨K, hK, fun x hx => ⟨trivial, (hKO hx).2⟩, fun x hx => h0 (hRK x hx)⟩
  · filter_upwards [hθ1] with x hx j
    rw [hx, one_smul]
  · have h2 : ∑ j, c j • θ x • R j x = θ x • ∑ j, c j • R j x := by
      simp only [Finset.smul_sum, smul_comm (θ x)]
    rw [h2]
    by_cases hx : x ∈ U
    · refine (isWithin_zero_iff_structureNorm hσ (hδ.trans hδε.le)).2 fun v => ?_
      have h3 := (isWithin_zero_iff_structureNorm hσ (hδ.trans hδε.le)).1 (hUε hx) v
      refine le_trans ?_ h3
      refine (map_smul_eq_mul (structureNorm hσ x) _ _).trans_le ?_
      rw [Real.norm_of_nonneg (hθ x).1]
      exact mul_le_of_le_one_left (apply_nonneg _ _) (hθ x).2
    · rw [hθ0 x fun h => hx (hCU h), zero_smul]
      exact isWithin_self hσ _ _ _

end BareCurves
