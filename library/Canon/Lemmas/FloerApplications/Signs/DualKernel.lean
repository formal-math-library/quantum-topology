/-
Continuous families of operators completed by two forms.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dual vectors of the kernel

An operator completed by two forms to a bijection is onto with a kernel of finite dimension.  In a
continuous family this persists, and the vectors of the kernel dual to the two forms are then
continuous in the parameter.

## Main results

* `FarFloer.Signs.surjective_and_finiteDimensional_ker`: the operator.
* `FarFloer.Signs.exists_dual_vectors`: the dual vectors.
-/

open Filter Topology

namespace FarFloer.Signs

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- An operator which two forms complete to a bijection is onto with finite kernel. -/
theorem surjective_and_finiteDimensional_ker {D : A →L[ℝ] Z} {la lb : A → ℝ}
    (h : Function.Bijective fun w => (D w, ![la w, lb w])) {wa wb : A}
    (hspan : ∀ w, D w = 0 → w = la w • wa + lb w • wb) :
    Function.Surjective D ∧ FiniteDimensional ℝ D.ker := by
  refine ⟨fun z => (h.2 (z, 0)).imp fun w hw => congrArg Prod.fst hw, ?_⟩
  have := FiniteDimensional.span_of_finite ℝ (Set.toFinite {wa, wb})
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ {wa, wb}) fun w hw => ?_
  rw [hspan w (LinearMap.mem_ker.1 hw)]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Where a continuous family of operators is completed by two continuous families of forms to a
bijection it is so nearby, with continuous dual vectors that span the kernel. -/
theorem exists_dual_vectors [CompleteSpace A] [CompleteSpace Z] {P : Type*} [TopologicalSpace P]
    {D : P → A →L[ℝ] Z} {la lb : P → A →L[ℝ] ℝ} {a : P} (hD : ContinuousAt D a)
    (hla : ContinuousAt la a) (hlb : ContinuousAt lb a)
    (h : Function.Bijective fun w => (D a w, ![la a w, lb a w])) :
    ∃ wa wb : P → A, ContinuousAt wa a ∧ ContinuousAt wb a ∧ ∀ᶠ η in 𝓝 a,
      Function.Bijective (fun w => (D η w, ![la η w, lb η w])) ∧
        (D η (wa η) = 0 ∧ la η (wa η) = 1 ∧ lb η (wa η) = 0) ∧
        (D η (wb η) = 0 ∧ la η (wb η) = 0 ∧ lb η (wb η) = 1) ∧
        ∀ w, D η w = 0 → w = la η w • wa η + lb η w • wb η := by
  have hsplit : Function.Bijective (fun z : Z × (Fin 2 → ℝ) => (z.1, (z.2 0, z.2 1))) :=
    ⟨fun z z' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (funext fun i => by fin_cases i; exacts [h.2.1, h.2.2]),
      fun z => ⟨(z.1, ![z.2.1, z.2.2]), rfl⟩⟩
  set E := fun η => (D η).prod ((la η).prod (lb η))
  have hb : Function.Bijective (E a) := hsplit.comp h
  set e := ContinuousLinearEquiv.ofBijective (E a) (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)
  have he : (e : A →L[ℝ] Z × ℝ × ℝ) = E a := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hE : ContinuousAt E a :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (f := fun η =>
      (D η, (la η).prod (lb η))) (hD.prodMk
        ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
        (f := fun η => (la η, lb η)) (hla.prodMk hlb)))
  have hinv : ContinuousAt (fun η => (E η).inverse) a :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt) hE
  refine ⟨fun η => (E η).inverse (0, 1, 0), fun η => (E η).inverse (0, 0, 1),
    hinv.clm_apply continuousAt_const, hinv.clm_apply continuousAt_const, ?_⟩
  filter_upwards [hE.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩)]
    with η ⟨e', he'⟩
  have hr : ∀ z, E η ((E η).inverse z) = z := fun z => by
    rw [← he', ContinuousLinearMap.inverse_equiv]
    exact e'.apply_symm_apply z
  have hfst := fun z => congrArg Prod.fst (hr z)
  have hsnd := fun z => congrArg (fun q => q.2.1) (hr z)
  have htrd := fun z => congrArg (fun q => q.2.2) (hr z)
  refine ⟨(Function.Bijective.of_comp_iff' hsplit _).1
    (show Function.Bijective (E η) from he' ▸ e'.bijective), ⟨hfst _, hsnd _, htrd _⟩,
    ⟨hfst _, hsnd _, htrd _⟩, fun w hw => (he' ▸ e'.injective : Function.Injective (E η)) ?_⟩
  rw [map_add, map_smul, map_smul, hr, hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [E] using hw
  · simp [E]
  · simp [E]

/-- An operator onto with kernel of dimension two is completed to a bijection by two forms that
are triangular on two of its kernel vectors. -/
theorem bijective_of_triangular {D : A →L[ℝ] Z} (hD : Function.Surjective D)
    (hdim : Module.finrank ℝ D.ker = 2) (la lb : A →L[ℝ] ℝ) {k w : A} (hk : D k = 0)
    (hw : D w = 0) (hla : la k ≠ 0) (hlaw : la w = 0) (hlb : lb w ≠ 0) :
    Function.Bijective fun v => (D v, ![la v, lb v]) := by
  have hfin : FiniteDimensional ℝ D.ker := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  set L : D.ker →ₗ[ℝ] ℝ × ℝ := ((la.prod lb : A →L[ℝ] ℝ × ℝ) : A →ₗ[ℝ] ℝ × ℝ).comp D.ker.subtype
  have hsurj : Function.Surjective L := fun z => by
    refine ⟨(z.1 / la k) • (⟨k, LinearMap.mem_ker.2 hk⟩ : D.ker) +
      ((z.2 - z.1 / la k * lb k) / lb w) • (⟨w, LinearMap.mem_ker.2 hw⟩ : D.ker), ?_⟩
    ext
    · simp [L, hlaw, div_mul_cancel₀ _ hla]
    · simp [L, div_mul_cancel₀ _ hlb]
  have hinj : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hdim]; simp)).2 hsurj
  refine ⟨fun v v' h => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have ha : la (v - v') = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (by simpa using congrFun h2 0)
    have hb : lb (v - v') = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (by simpa using congrFun h2 1)
    have := @hinj ⟨v - v', LinearMap.mem_ker.2 (show D (v - v') = 0 by
      rw [map_sub, h1, sub_self])⟩ 0
      (by ext <;> simp [L, ha, hb])
    exact sub_eq_zero.1 (congrArg Subtype.val this)
  · obtain ⟨v, hv⟩ := hD z.1
    obtain ⟨κ, hκ⟩ := hsurj (z.2 0 - la v, z.2 1 - lb v)
    refine ⟨v + κ, Prod.ext ?_ (funext fun i => ?_)⟩
    · simp [hv]
    · fin_cases i
      · simpa [L] using congrArg (fun q => la v + q.1) hκ
      · simpa [L] using congrArg (fun q => lb v + q.2) hκ

end FarFloer.Signs
