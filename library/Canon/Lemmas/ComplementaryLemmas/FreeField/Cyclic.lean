import Canon.Lemmas.ComplementaryLemmas.FreeField.Field

/-!
# The vacuum of the free scalar field is cyclic

The states that products of field operators make from the vacuum span a dense subspace.
-/

open MeasureTheory Complex
open scoped SchwartzMap InnerProductSpace FourierTransform

noncomputable section

namespace ComplementaryLemmas.FreeField

open FockSpace (Fock domain vacuum)

variable {n : ℕ} {m : ℝ}

/-- Every complex Schwartz function of the momentum is a complex combination of the wave functions
of two real test functions. -/
theorem exists_wave_add_eq (h : 𝓢(Fin n → ℝ, ℂ)) :
    ∃ f g : 𝓢(Fin n → ℝ, ℝ), wave f + I • wave g = h := by
  set u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (momentumEquiv n).symm h) with hu
  set G : 𝓢(Fin n → ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (EuclideanSpace.equiv (Fin n) ℝ).symm u
  refine ⟨G.postcompCLM reCLM, G.postcompCLM imCLM, ?_⟩
  have h₁ : SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin n) ℝ)
        ((G.postcompCLM reCLM).postcompCLM ofRealCLM) +
      I • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin n) ℝ)
        ((G.postcompCLM imCLM).postcompCLM ofRealCLM) = u := by
    refine SchwartzMap.ext fun v => ?_
    have h₂ : G (EuclideanSpace.equiv (Fin n) ℝ v) = u v :=
      congrArg u ((EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply v)
    rw [← h₂]
    change ((G (EuclideanSpace.equiv (Fin n) ℝ v)).re : ℂ) +
      I * ((G (EuclideanSpace.equiv (Fin n) ℝ v)).im : ℂ) = _
    rw [mul_comm I, re_add_im]
  have h₂ := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) => 𝓕 u) h₁
  simp only [FourierTransform.fourier_add, FourierTransform.fourier_smul, hu,
    FourierTransform.fourier_fourierInv_eq] at h₂
  refine SchwartzMap.ext fun p => ?_
  have h₃ := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) => u (momentumEquiv n p)) h₂
  refine h₃.trans ?_
  exact congrArg h ((momentumEquiv n).symm_apply_apply p)

/-- The one-particle states that test functions create span a dense subspace. -/
theorem dense_span_create :
    Dense (Submodule.span ℂ (Set.range (create n m)) : Set (OneParticle n m)) := by
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := shellMeasure n m)
    (p := 2) (by simp)).mono ?_
  rintro _ ⟨h, rfl⟩
  obtain ⟨f, g, rfl⟩ := exists_wave_add_eq h
  have h₁ : SchwartzMap.toLpCLM ℝ ℂ 2 (shellMeasure n m) (wave f + I • wave g) =
      create n m f + I • create n m g := by
    rw [map_add]
    rfl
  rw [h₁]
  exact add_mem (Submodule.subset_span ⟨f, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))

/-- The state that products of creation operators of test functions make from the vacuum. -/
def createList (n : ℕ) (m : ℝ) (l : List 𝓢(Fin n → ℝ, ℝ)) : Fock (OneParticle n m) :=
  l.foldr (fun f => FockSpace.create (create n m f)) (vacuum _)

/-- The state that products of field operators make from the vacuum. -/
def fieldList (n : ℕ) (m : ℝ) (l : List 𝓢(Fin n → ℝ, ℝ)) : Fock (OneParticle n m) :=
  l.foldr (fun f => field n m f) (vacuum _)

/-- The states made by creation operators lie in the domain. -/
theorem createList_mem_domain (l : List 𝓢(Fin n → ℝ, ℝ)) :
    createList n m l ∈ domain (OneParticle n m) := by
  cases l with
  | nil => exact FockSpace.vacuum_mem_domain
  | cons f l => exact FockSpace.create_mem_domain _ _

/-- Annihilating a particle in a state made by creation operators leaves a combination of states
made by fewer creation operators. -/
theorem annihilate_createList_mem (v : OneParticle n m) (l : List 𝓢(Fin n → ℝ, ℝ)) :
    FockSpace.annihilate v (createList n m l) ∈
      Submodule.span ℂ (createList n m '' {k | k.length < l.length}) := by
  induction l with
  | nil => exact (FockSpace.annihilate_vacuum v).symm ▸ zero_mem _
  | cons f l ih =>
    change FockSpace.annihilate v (FockSpace.create (create n m f) (createList n m l)) ∈ _
    rw [FockSpace.annihilate_create _ _ (createList_mem_domain l)]
    refine add_mem ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩))
    have h := Submodule.mem_map_of_mem (f := FockSpace.create (create n m f)) ih
    rw [Submodule.map_span, ← Set.image_comp] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨f :: k, Nat.succ_lt_succ hk, rfl⟩

/-- The states made by creation operators are combinations of states made by field operators. -/
theorem createList_mem (l : List 𝓢(Fin n → ℝ, ℝ)) :
    createList n m l ∈ Submodule.span ℂ (Set.range (fieldList n m)) := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    cases l with
    | nil => exact Submodule.subset_span ⟨[], rfl⟩
    | cons f l =>
      have hl : l.length < N := h ▸ Nat.lt_succ_self _
      have h₁ : createList n m (f :: l) = field n m f (createList n m l) -
          FockSpace.annihilate (create n m f) (createList n m l) :=
        (add_sub_cancel_right _ _).symm
      rw [h₁]
      refine sub_mem ?_ (Submodule.span_le.2 ?_ (annihilate_createList_mem (create n m f) l))
      · have h₂ := Submodule.mem_map_of_mem (f := field n m f) (ih _ hl l rfl)
        rw [Submodule.map_span, ← Set.range_comp] at h₂
        refine Submodule.span_mono ?_ h₂
        rintro _ ⟨k, rfl⟩
        exact ⟨f :: k, rfl⟩
      · rintro _ ⟨k, hk, rfl⟩
        exact ih _ (lt_trans hk hl) k rfl

/-- Powers of one-particle states that test functions span are combinations of states made by
creation operators. -/
theorem power_mem {v : OneParticle n m} (hv : v ∈ Submodule.span ℂ (Set.range (create n m)))
    (k : ℕ) : FockSpace.power k v ∈ Submodule.span ℂ (Set.range (createList n m)) := by
  induction k with
  | zero => exact FockSpace.power_zero v ▸ Submodule.subset_span ⟨[], rfl⟩
  | succ k ih =>
    rw [← FockSpace.create_power_self]
    set φ := FockSpace.power k v
    clear_value φ
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f, rfl⟩ := hv
      have h₂ := Submodule.mem_map_of_mem (f := FockSpace.create (create n m f)) ih
      rw [Submodule.map_span, ← Set.range_comp] at h₂
      refine Submodule.span_mono ?_ h₂
      rintro _ ⟨k, rfl⟩
      exact ⟨f :: k, rfl⟩
    | zero => simp
    | add v w _ _ hv hw => simpa only [map_add, LinearMap.add_apply] using add_mem hv hw
    | smul c v _ hv => simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ c hv

/-- **The vacuum is cyclic**: the states that products of field operators make from the vacuum span
a dense subspace. -/
theorem dense_span_fieldList :
    Dense (Submodule.span ℂ (Set.range (fieldList n m)) : Set (Fock (OneParticle n m))) := by
  refine dense_closure.1 (FockSpace.dense_domain.mono ?_)
  refine Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (fieldList n m))).topologicalClosure).2 ?_
  rintro _ ⟨⟨k, v⟩, rfl⟩
  refine map_mem_closure (FockSpace.continuous_power k) (dense_span_create v) fun w hw => ?_
  refine Submodule.span_le.2 ?_ (power_mem hw k)
  rintro _ ⟨l, rfl⟩
  exact createList_mem l

end ComplementaryLemmas.FreeField
