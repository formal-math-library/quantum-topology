import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.CechBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The line of a bundle at a rational point and the values of sections

At a point `e : C.A →ₐ[k] k` of the overlap the fibre of a family of bundles over `R` is the
quotient of the sections on the overlap by the relations `a • m = e a • m`. It is finite projective
and commutes with change of base; sections have values in it.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.fibreAt`, `evalSection`.

## Main results

* `exists_fibreAtBaseChange`: the formation of the fibre commutes with change of base.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L : C.Bundle R) (e : C.A →ₐ[k] k)

/-- The sections on the overlap that vanish at the point. -/
def vanishingAt : Submodule R L.M :=
  Submodule.span R (Set.range fun p : C.A × L.M ↦
    ((1 : R) ⊗ₜ[k] p.1 : R ⊗[k] C.A) • p.2 - algebraMap k R (e p.1) • p.2)

/-- The fibre at the point. -/
abbrev fibreAt : Type u :=
  L.M ⧸ L.vanishingAt e

/-- The value of a section at the point. -/
noncomputable def evalSection : LinearMap.ker L.cech →ₗ[R] L.fibreAt e :=
  (L.vanishingAt e).mkQ ∘ₗ L.ι₀ ∘ₗ LinearMap.fst R L.M₀ L.M₁ ∘ₗ (LinearMap.ker L.cech).subtype

theorem evalSection_apply (p : LinearMap.ker L.cech) :
    L.evalSection e p = Submodule.Quotient.mk (L.ι₀ p.1.1) :=
  rfl

/-- In the fibre a function acts by its value. -/
theorem smul_sub_smul_mem_vanishingAt (x : R ⊗[k] C.A) (m : L.M) :
    x • m - Algebra.TensorProduct.lift (Algebra.ofId R R) ((Algebra.ofId k R).comp e)
      (fun _ _ ↦ Commute.all _ _) x • m ∈ L.vanishingAt e := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [add_smul, map_add, add_smul, add_sub_add_comm]
    exact add_mem hx hy
  | tmul r a =>
    rw [show (r ⊗ₜ[k] a : R ⊗[k] C.A) = r • ((1 : R) ⊗ₜ[k] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_assoc, map_smul, smul_assoc,
      ← smul_sub]
    refine Submodule.smul_mem _ r (Submodule.subset_span ⟨(a, m), ?_⟩)
    simp [Algebra.ofId_apply]

instance finite_fibreAt : Module.Finite R (L.fibreAt e) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R ⊗[k] C.A) (M := L.M)
  refine ⟨⟨S.image (Submodule.Quotient.mk (p := L.vanishingAt e)), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  rintro q -
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
  have hm : m ∈ Submodule.span (R ⊗[k] C.A) (S : Set L.M) := hS ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hm => exact Submodule.subset_span ⟨m, hm, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add m m' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul x m _ h =>
    rw [Submodule.mkQ_apply, (Submodule.Quotient.eq _).2 (L.smul_sub_smul_mem_vanishingAt e x m),
      Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ h

instance projective_fibreAt : Module.Projective R (L.fibreAt e) := by
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1 (inferInstance : Module.Projective (R ⊗[k] C.A) L.M)
  set v : R ⊗[k] C.A →ₐ[R] R := Algebra.TensorProduct.lift (Algebra.ofId R R)
    ((Algebra.ofId k R).comp e) (fun _ _ ↦ Commute.all _ _)
  let T : L.M →ₗ[R] L.M →₀ R := Finsupp.mapRange.linearMap v.toLinearMap ∘ₗ σ.restrictScalars R
  have hT : ∀ (x : R ⊗[k] C.A) m, T (x • m) = v x • T m := fun x m ↦ by
    ext i
    simp [T]
  have hle : L.vanishingAt e ≤ LinearMap.ker T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, m⟩, rfl⟩
    simp [hT, v, Algebra.ofId_apply]
  refine Module.Projective.of_split ((L.vanishingAt e).liftQ T hle)
    (Finsupp.linearCombination R fun m ↦ (L.vanishingAt e).mkQ m) ?_
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.id_apply]
  have key : ∀ f : L.M →₀ R ⊗[k] C.A,
      Finsupp.linearCombination R (fun m ↦ (L.vanishingAt e).mkQ m)
        (Finsupp.mapRange.linearMap v.toLinearMap f) =
      (L.vanishingAt e).mkQ (Finsupp.linearCombination (R ⊗[k] C.A) (id : L.M → L.M) f) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | single i x =>
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.linearCombination_single, id_eq, Submodule.mkQ_apply, AlgHom.toLinearMap_apply]
      rw [← Submodule.Quotient.mk_smul, eq_comm]
      exact (Submodule.Quotient.eq _).2 (L.smul_sub_smul_mem_vanishingAt e x i)
  refine (key (σ m)).trans ?_
  rw [show Finsupp.linearCombination (R ⊗[k] C.A) (id : L.M → L.M) (σ m) = m from
    LinearMap.congr_fun hσ m]
  rfl

section BaseChange

variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

attribute [local instance] chartAlgebra smulCommClass_chart

/-- The comparison of the pullback on the overlap respects the functions of the curve. -/
theorem baseChangeEquiv_one_tmul_smul (a : C.A) (m : L.M) :
    L.baseChangeEquiv R' (1 ⊗ₜ (((1 : R) ⊗ₜ[k] a : R ⊗[k] C.A) • m)) =
      ((1 : R') ⊗ₜ[k] a : R' ⊗[k] C.A) • L.baseChangeEquiv R' (1 ⊗ₜ m) := by
  refine (chartEquiv_tmul R' 1 _).trans (Eq.trans ?_
    (congrArg (((1 : R') ⊗ₜ[k] a : R' ⊗[k] C.A) • ·) (chartEquiv_tmul R' 1 m)).symm)
  rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
    ← TensorProduct.smul_tmul]
  congr 1
  change algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (1 ⊗ₜ a) * _ = _
  simp [RingHom.algebraMap_toAlgebra]

/-- The formation of the fibre at a point commutes with change of base. -/
theorem exists_fibreAtBaseChange :
    ∃ q : R' ⊗[R] L.fibreAt e ≃ₗ[R'] (L.baseChange R').fibreAt e,
      ∀ z, q ((L.vanishingAt e).mkQ.baseChange R' z) =
        Submodule.Quotient.mk (L.baseChangeEquiv R' z) := by
  set ν := L.baseChangeEquiv R'
  have hν := L.baseChangeEquiv_one_tmul_smul R'
  set π := (L.vanishingAt e).mkQ.baseChange R' ∘ₗ ν.symm.toLinearMap
  have hgen : ∀ (a : C.A) (m : L.M), ν (1 ⊗ₜ (((1 : R) ⊗ₜ[k] a : R ⊗[k] C.A) • m -
      algebraMap k R (e a) • m)) = ((1 : R') ⊗ₜ[k] a : R' ⊗[k] C.A) • ν (1 ⊗ₜ m) -
        algebraMap k R' (e a) • ν (1 ⊗ₜ m) := fun a m ↦ by
    rw [TensorProduct.tmul_sub, map_sub, hν, TensorProduct.tmul_smul,
      ← algebraMap_smul R' (algebraMap k R (e a)) ((1 : R') ⊗ₜ[R] m), map_smul,
      ← IsScalarTower.algebraMap_apply]
  have hker : LinearMap.ker π = (L.baseChange R').vanishingAt e := by
    refine le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨z, rfl⟩ := ν.surjective y
      have hz : (L.vanishingAt e).mkQ.lTensor R' z = 0 := by
        rw [← LinearMap.baseChange_eq_ltensor]
        simpa [π] using LinearMap.mem_ker.1 hy
      obtain ⟨w, rfl⟩ := (lTensor_exact R' (LinearMap.exact_subtype_mkQ (L.vanishingAt e))
        (Submodule.mkQ_surjective _) z).1 hz
      clear hy hz
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' =>
        rw [map_add, map_add]
        exact add_mem hw hw'
      | tmul s x =>
        obtain ⟨x, hx⟩ := x
        rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
        rw [show s ⊗ₜ[R] x = s • ((1 : R') ⊗ₜ[R] x) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
        refine Submodule.smul_mem _ s ?_
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨⟨a, m⟩, rfl⟩ := hx
          rw [hgen]
          exact Submodule.subset_span ⟨(a, _), rfl⟩
        | zero => simp
        | add x x' _ _ h h' => rw [TensorProduct.tmul_add, map_add]; exact add_mem h h'
        | smul r x _ h =>
          rw [TensorProduct.tmul_smul, ← algebraMap_smul R' r ((1 : R') ⊗ₜ[R] x), map_smul]
          exact Submodule.smul_mem _ _ h
    · rintro _ ⟨⟨a, y⟩, rfl⟩
      obtain ⟨z, rfl⟩ := ν.surjective y
      dsimp only
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, smul_add, add_sub_add_comm]; exact add_mem hz hz'
      | tmul s m =>
        rw [show s ⊗ₜ[R] m = s • ((1 : R') ⊗ₜ[R] m) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_comm _ s,
          smul_comm _ s, ← smul_sub, ← hgen]
        refine Submodule.smul_mem _ s (LinearMap.mem_ker.2 ?_)
        simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          LinearMap.baseChange_tmul, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero (L.vanishingAt e)).2
            (Submodule.subset_span ⟨(a, m), rfl⟩),
          TensorProduct.tmul_zero]
  have hsurj : Function.Surjective π :=
    (LinearMap.lTensor_surjective R' (Submodule.mkQ_surjective (L.vanishingAt e))).comp
      ν.symm.surjective
  refine ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (π.quotKerEquivOfSurjective hsurj)).symm, fun z ↦ ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  simp [π]

end BaseChange

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
