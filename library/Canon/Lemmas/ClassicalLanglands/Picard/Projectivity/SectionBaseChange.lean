import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.PointEvaluation
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.SplitEvaluation

/-!
# Sections of a family of bundles without first cohomology, and their values at points

When the Čech map of a family over `R` is onto, the sections are finite projective and they and
their values at rational points commute with every change of base. Hence so do the ratios of the
determinants of the split evaluations.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_sectionsBaseChange`.
* `sectionRatio`, `sectionRatio_baseChange`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L : C.Bundle R)

/-- The sections of a family without first cohomology are finite projective. -/
theorem finite_projective_sections (hd : Function.Surjective L.cech) :
    Module.Finite R (LinearMap.ker L.cech) ∧ Module.Projective R (LinearMap.ker L.cech) := by
  let ψ : (Fin 0 → R) →ₗ[R] L.M := 0
  have hψ : Function.Surjective (L.cech.coprod ψ) := fun y ↦
    ⟨((hd y).choose, 0), by simp [ψ, (hd y).choose_spec]⟩
  obtain ⟨hf, hp⟩ := L.finite_projective_ker ψ hψ
  have hψ0 : ∀ x, ψ x = 0 := fun _ ↦ rfl
  let e : LinearMap.ker (L.cech.coprod ψ) ≃ₗ[R] LinearMap.ker L.cech :=
    LinearEquiv.ofLinearMap
      (((LinearMap.fst R _ _) ∘ₗ (LinearMap.ker (L.cech.coprod ψ)).subtype).codRestrict _
        fun p ↦ by
          have := LinearMap.mem_ker.1 p.2
          rw [LinearMap.coprod_apply, hψ0, add_zero] at this
          exact this)
      (((LinearMap.inl R _ _) ∘ₗ (LinearMap.ker L.cech).subtype).codRestrict _ fun p ↦ by
        show L.cech p.1 + ψ 0 = 0
        rw [map_zero, add_zero]
        exact p.2)
      (LinearMap.ext fun _ ↦ rfl)
      (LinearMap.ext fun p ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- The sections and their values at the points commute with change of base. -/
theorem exists_sectionsBaseChange (hd : Function.Surjective L.cech) :
    ∃ p : R' ⊗[R] LinearMap.ker L.cech ≃ₗ[R'] LinearMap.ker (L.baseChange R').cech,
      ∀ e : C.A →ₐ[k] k, ∃ q : R' ⊗[R] L.fibreAt e ≃ₗ[R'] (L.baseChange R').fibreAt e,
        ∀ z, (L.baseChange R').evalSection e (p z) = q ((L.evalSection e).baseChange R' z) := by
  obtain ⟨p, hp⟩ := exists_ker_baseChange R' hd
  refine ⟨p, fun e ↦ ?_⟩
  obtain ⟨q, hq⟩ := L.exists_fibreAtBaseChange e R'
  refine ⟨q, fun z ↦ ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s c =>
    rw [evalSection_apply, hp, baseChangeProd_tmul, baseChange_ι₀, LinearMap.baseChange_tmul,
      ← hq, LinearMap.baseChange_tmul]
    rfl

variable [DecidableEq (C.A →ₐ[k] k)] (P : Finset (C.A →ₐ[k] k))

/-- The values of two sections on a set of points and on the rest of `P`. -/
noncomputable abbrev splitSections (s : Finset P) :
    LinearMap.ker L.cech × LinearMap.ker L.cech →ₗ[R] ∀ c : P, L.fibreAt c.1 :=
  splitEval (fun c : P ↦ L.evalSection c.1) s

/-- The ratio of the determinants of two split evaluations. -/
noncomputable def sectionRatio (hd : Function.Surjective L.cech) (t : Finset P)
    (ht : Function.Bijective (L.splitSections P t)) (s : Finset P) : R :=
  haveI := (L.finite_projective_sections hd).1
  haveI := (L.finite_projective_sections hd).2
  detRatio (L.splitSections P t) ht (L.splitSections P s)

/-- The split evaluation after a change of base is the extension of scalars. -/
theorem exists_splitSections_baseChange (hd : Function.Surjective L.cech) :
    ∃ (p : R' ⊗[R] (LinearMap.ker L.cech × LinearMap.ker L.cech) ≃ₗ[R']
        LinearMap.ker (L.baseChange R').cech × LinearMap.ker (L.baseChange R').cech)
      (q : R' ⊗[R] (∀ c : P, L.fibreAt c.1) ≃ₗ[R'] ∀ c : P, (L.baseChange R').fibreAt c.1),
      ∀ s z, (L.baseChange R').splitSections P s (p z) =
        q ((L.splitSections P s).baseChange R' z) := by
  obtain ⟨p, hp⟩ := L.exists_sectionsBaseChange R' hd
  choose q hq using fun c : P ↦ hp c.1
  refine ⟨(TensorProduct.prodRight R R' R' _ _).trans (p.prodCongr p),
    (TensorProduct.piRight R R' R' _).trans (LinearEquiv.piCongrRight q), fun s z ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, splitEval_comm _ p q hq,
    splitEval_baseChange_comm]

/-- A bijective split evaluation stays bijective after change of base. -/
theorem bijective_splitSections_baseChange (hd : Function.Surjective L.cech) {t : Finset P}
    (ht : Function.Bijective (L.splitSections P t)) :
    Function.Bijective ((L.baseChange R').splitSections P t) := by
  have := (L.finite_projective_sections hd).1
  have := (L.finite_projective_sections hd).2
  obtain ⟨p, q, h⟩ := L.exists_splitSections_baseChange R' P hd
  refine (p.bijective.of_comp_iff _).1 ?_
  rw [show ⇑((L.baseChange R').splitSections P t) ∘ ⇑p = _ from funext (h t)]
  exact q.bijective.comp (bijective_baseChange R' ht)

/-- The ratios commute with change of base. -/
theorem sectionRatio_baseChange (hd : Function.Surjective L.cech) {t : Finset P}
    (ht : Function.Bijective (L.splitSections P t)) (s : Finset P) :
    (L.baseChange R').sectionRatio P (surjective_cech_baseChange R' hd) t
        (L.bijective_splitSections_baseChange R' P hd ht) s =
      algebraMap R R' (L.sectionRatio P hd t ht s) := by
  have := (L.finite_projective_sections hd).1
  have := (L.finite_projective_sections hd).2
  have := ((L.baseChange R').finite_projective_sections (surjective_cech_baseChange R' hd)).1
  have := ((L.baseChange R').finite_projective_sections (surjective_cech_baseChange R' hd)).2
  obtain ⟨p, q, h⟩ := L.exists_splitSections_baseChange R' P hd
  rw [sectionRatio, sectionRatio, ← detRatio_baseChange R' ht]
  exact detRatio_congr p q _ _ (h t) (h s)

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
