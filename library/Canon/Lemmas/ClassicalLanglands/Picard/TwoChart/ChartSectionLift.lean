import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionOpen
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Chart sections lift along nil thickenings

A map with finite cokernel between projective modules is bijective as soon as it is so modulo a
nil ideal, whether or not the modules are finite. Consequently a bundle whose reduction along a
surjection with nil kernel has a chart section has one itself.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

section Nil

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (hS : Function.Surjective (algebraMap R S))
  (hnil : RingHom.ker (algebraMap R S) ≤ nilradical R)
  {D E : Type u} [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- A base change of a base change is the base change. -/
theorem baseChange_comp_cancelBaseChange (K : Type u) [CommRing K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] (f : D →ₗ[R] E) :
    f.baseChange K ∘ (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K D) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K E ∘
        (f.baseChange S).baseChange K := by
  funext z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp_all
  | tmul c w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp_all [TensorProduct.tmul_add]
    | tmul s d => simp

include hS hnil

/-- An ideal meeting the complement of every prime of a nil thickening in the way seen over its
residue fields is the unit ideal. -/
theorem eq_top_of_residueField (I : Ideal R)
    (h : ∀ (K : Type u) [Field K] [Algebra R K] [Algebra S K] [IsScalarTower R S K],
      ∃ r ∈ I, algebraMap R K r ≠ 0) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hI
  have hker : RingHom.ker (algebraMap R S) ≤ m := hnil.trans (nilradical_le_prime m)
  have := Ideal.map_isPrime_of_surjective hS (I := m) hker
  let q := m.map (algebraMap R S)
  let := ((algebraMap S q.ResidueField).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S q.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨r, hr, hr0⟩ := h q.ResidueField
  refine hr0 ?_
  change algebraMap S q.ResidueField (algebraMap R S r) = 0
  rw [Ideal.algebraMap_residueField_eq_zero]
  exact Ideal.mem_map_of_mem _ (hIm hr)

/-- A map with finite cokernel which is surjective modulo a nil ideal is surjective. -/
theorem surjective_of_baseChange_nil (f : D →ₗ[R] E) [Module.Finite R (E ⧸ LinearMap.range f)]
    (h : Function.Surjective (f.baseChange S)) : Function.Surjective f := by
  have htop := eq_top_of_residueField hS hnil (Module.annihilator R (E ⧸ LinearMap.range f))
    fun K _ _ _ _ ↦ by
      have hK : Function.Surjective (f.baseChange K) := by
        refine Function.Surjective.of_comp (g := TensorProduct.AlgebraTensorModule.cancelBaseChange
          R S K K D) ?_
        rw [baseChange_comp_cancelBaseChange]
        exact (LinearEquiv.surjective _).comp (LinearMap.lTensor_surjective K h)
      obtain ⟨r, hr, hmem⟩ := exists_ne_zero_smul_mem_range K f hK
      refine ⟨r, Module.mem_annihilator.2 fun z ↦ ?_, hr⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).2 (hmem x)
  intro x
  have h1 := Module.mem_annihilator.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
    (Submodule.Quotient.mk x)
  rw [one_smul, Submodule.Quotient.mk_eq_zero] at h1
  exact h1

/-- A map of projective modules with finite cokernel which is bijective modulo a nil ideal is
bijective. -/
theorem bijective_of_baseChange_nil [Module.Projective R D] [Module.Projective R E]
    (f : D →ₗ[R] E) [Module.Finite R (E ⧸ LinearMap.range f)]
    (h : Function.Bijective (f.baseChange S)) : Function.Bijective f := by
  have hsurj := surjective_of_baseChange_nil hS hnil f h.2
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, hsurj⟩
  have htop := eq_top_of_residueField hS hnil (Ideal.torsionOf R D x) fun K _ _ _ _ ↦ by
    have hK : Function.Injective (f.baseChange K) := by
      refine Function.Injective.of_comp_right (f := f.baseChange K) ?_
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K D).surjective
      rw [baseChange_comp_cancelBaseChange]
      exact (LinearEquiv.injective _).comp ((LinearEquiv.ofBijective _ h).baseChange S K).injective
    obtain ⟨r, hr, hr0⟩ := exists_ne_zero_smul_eq_zero_of_injective K hsurj hK hx
    exact ⟨r, (Ideal.mem_torsionOf_iff x r).2 hr0, hr⟩
  simpa using (Ideal.mem_torsionOf_iff x (1 : R)).1 (htop ▸ Submodule.mem_top)

end Nil

namespace TwoChartCurve.Bundle

attribute [local instance] chartAlgebra smulCommClass_chart

variable {k : Type u} [Field k] {C : TwoChartCurve k} {ι : Type u} [Fintype ι] {b : ι → C.A}
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] {L : C.Bundle R}

/-- A bundle whose reduction along a surjection with nil kernel has a chart section has one. -/
theorem exists_isChartSection_of_baseChange_nil (hS : Function.Surjective (algebraMap R S))
    (hnil : RingHom.ker (algebraMap R S) ≤ nilradical R)
    (h : ∃ c, (L.baseChange S).IsChartSection c b) : ∃ c, L.IsChartSection c b := by
  obtain ⟨c₀, hc₀⟩ := h
  have := L.finite_coker
  have hsurj : Function.Surjective L.cech := surjective_of_baseChange_nil hS hnil L.cech
    ((L.surjective_cech_baseChange_iff S).1 hc₀.surjective)
  obtain ⟨_, _⟩ := finite_projective_ker_cech hsurj
  obtain ⟨e, he⟩ := exists_ker_baseChange S hsurj
  obtain ⟨⟨c, hc⟩, hx⟩ := TensorProduct.mk_surjective R (LinearMap.ker L.cech) S hS
    (e.symm ⟨c₀, hc₀.cech_eq_zero⟩)
  have hc₀' : L.baseChangeSection S c = c₀ := by
    rw [baseChangeSection, ← he 1 ⟨c, hc⟩, show (1 : S) ⊗ₜ[R] (⟨c, hc⟩ : LinearMap.ker L.cech) =
      e.symm ⟨c₀, hc₀.cech_eq_zero⟩ from hx, e.apply_symm_apply]
  subst hc₀'
  let g := LinearMap.toSpanSingleton R (LinearMap.ker L.cech) ⟨c, hc⟩
  have heg : ∀ z, (e (g.baseChange S z)).1 =
      TensorProduct.AlgebraTensorModule.rid R S S z • L.baseChangeSection S c := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, Submodule.coe_add, hz, hz', map_add, add_smul]
    | tmul s r =>
      rw [LinearMap.baseChange_tmul, he, TensorProduct.AlgebraTensorModule.rid_tmul,
        baseChangeSection, ← map_smul]
      congr 1
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
      rfl
  have hg : Function.Bijective g := bijective_of_baseChange_nil hS hnil g
    ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ by
      have h0 := heg z
      rw [hz, map_zero] at h0
      exact (LinearEquiv.map_eq_zero_iff _).1 (hc₀.injective _ h0.symm),
    fun y ↦ by
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hc₀.ker_le (e y).2)
      refine ⟨(TensorProduct.AlgebraTensorModule.rid R S S).symm s, e.injective (Subtype.ext ?_)⟩
      rw [heg, LinearEquiv.apply_symm_apply, hs]⟩
  have hgen : L.IsGeneratingSection c := ⟨hc, hsurj,
    fun r hr ↦ hg.1 (by rw [map_zero]; exact Subtype.ext hr),
    fun y hy ↦ Submodule.mem_span_singleton.2 ((hg.2 ⟨y, hy⟩).imp fun _ hr ↦
      congrArg Subtype.val hr)⟩
  have := finite_quotient_of_coord_mem C.finite₀ C.transcendental₀
    (LinearMap.range (evalMap (k := k) (R := R) c.1 C.t)) fun a ↦ ⟨(0, a), by simp [evalMap]⟩
  have := finite_quotient_of_coord_mem C.finite₁ C.transcendental₁
    (LinearMap.range (evalMap (k := k) (R := R) c.2 C.s)) fun a ↦ ⟨(0, a), by simp [evalMap]⟩
  have h₀ : Function.Surjective (evalMap (k := k) (R := R) c.1 C.t) :=
    surjective_of_baseChange_nil hS hnil _ ((surjective_evalMap_baseChange_iff S _ _).1
      ((surjective_evalMap_iff _ _).2 (baseChangeSection_fst L S c ▸ hc₀.sup₀)))
  have h₁ : Function.Surjective (evalMap (k := k) (R := R) c.2 C.s) :=
    surjective_of_baseChange_nil hS hnil _ ((surjective_evalMap_baseChange_iff S _ _).1
      ((surjective_evalMap_iff _ _).2 (baseChangeSection_snd L S c ▸ hc₀.sup₁)))
  have := finite_quotient_combinationEval (b := b) hc h₀ h₁
  have : Module.Projective R (Module.Dual (R ⊗[k] C.A) L.M) := projective_trans (B := R ⊗[k] C.A)
  exact ⟨c, hgen, (surjective_evalMap_iff _ _).1 h₀, (surjective_evalMap_iff _ _).1 h₁,
    bijective_of_baseChange_nil hS hnil _ ((bijective_combinationEval_baseChange_iff S b _).1
      (baseChange_ι₀_section L S c ▸ hc₀.bijective))⟩

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
