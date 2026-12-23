import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.TraceIdeal
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The bundle of a section of a two-chart curve

An `R`-point `e` of the second chart is a divisor of degree one over `R`, and may run through the
zeros of the coordinate. Over the first chart and the overlap it is cut out by the point where
`e s` is invertible. Its three ideals form a line bundle; for the tautological point this is the
ideal of the diagonal.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.ofSection`.
* `ClassicalLanglands.Picard.TwoChartCurve.evalSection_res₁`: the two evaluations agree.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The overlap is the second chart with the coordinate inverted. -/
theorem isLocalization₁ :
    letI := C.i₁.toRingHom.toAlgebra
    IsLocalization.Away C.s C.A := by
  let _ := C.i₁.toRingHom.toAlgebra
  have hs : IsUnit (C.i₁ C.s) := IsUnit.of_mul_eq_one (C.i₀ C.t) (by
    rw [mul_comm]; exact C.mul_eq_one)
  refine IsLocalization.Away.mk _ hs (fun a ↦ ?_) fun a b h ↦ ⟨0, by simpa using C.injective₁ h⟩
  obtain ⟨n, b, hb⟩ := C.exists_pow₁ a
  exact ⟨n, b, (mul_comm _ _).trans hb.symm⟩

variable {R : Type u} [CommRing R] [Algebra k R] (e : C.A₁ →ₐ[k] R)

/-- The part of a point of the second chart lying on the overlap. -/
noncomputable def sectionOverlap : C.A →ₐ[k] Localization.Away (e C.s) :=
  letI := C.i₁.toRingHom.toAlgebra
  haveI := C.isLocalization₁
  haveI : IsScalarTower k C.A₁ C.A := .of_algebraMap_eq fun c ↦ (C.i₁.commutes c).symm
  IsLocalization.liftAlgHom (M := Submonoid.powers C.s)
    (f := (IsScalarTower.toAlgHom k R (Localization.Away (e C.s))).comp e) fun y ↦ by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn]
      simp only [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (e C.s)).pow n

theorem sectionOverlap_i₁ (a : C.A₁) :
    C.sectionOverlap e (C.i₁ a) = algebraMap R _ (e a) := by
  let _ := C.i₁.toRingHom.toAlgebra
  have := C.isLocalization₁
  have : IsScalarTower k C.A₁ C.A := .of_algebraMap_eq fun c ↦ (C.i₁.commutes c).symm
  exact IsLocalization.lift_eq _ a

/-- Evaluation at a point of the second chart of functions on that chart. -/
noncomputable def evalSection₁ : R ⊗[k] C.A₁ →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) e fun _ _ ↦ Commute.all _ _

/-- Evaluation of functions on the overlap, where the point lies there. -/
noncomputable def evalSection : R ⊗[k] C.A →ₐ[R] Localization.Away (e C.s) :=
  Algebra.TensorProduct.lift (Algebra.ofId R _) (C.sectionOverlap e) fun _ _ ↦ Commute.all _ _

theorem evalSection_res₁ (x : R ⊗[k] C.A₁) :
    C.evalSection e (C.res₁ R x) = algebraMap R _ (C.evalSection₁ e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul r a => simp [evalSection, evalSection₁, sectionOverlap_i₁, Algebra.ofId_apply]

theorem sectionOverlap_i₀_mul :
    C.sectionOverlap e (C.i₀ C.t) * algebraMap R _ (e C.s) = 1 := by
  rw [← sectionOverlap_i₁, ← map_mul, C.mul_eq_one, map_one]

/-- The functions on the first chart vanishing at the point. -/
noncomputable def sectionIdeal₀ : Ideal (R ⊗[k] C.A₀) :=
  RingHom.ker ((C.evalSection e).comp (C.res₀ R))

/-- The functions on the second chart vanishing at the point. -/
noncomputable def sectionIdeal₁ : Ideal (R ⊗[k] C.A₁) :=
  RingHom.ker (C.evalSection₁ e)

/-- The functions on the overlap vanishing at the point. -/
noncomputable def sectionIdeal : Ideal (R ⊗[k] C.A) :=
  RingHom.ker (C.evalSection e)

variable [IsAlgClosed k]

/-- The ideal of a point on its chart is invertible. -/
theorem invertible_sectionIdeal₁ : Module.Invertible (R ⊗[k] C.A₁) (C.sectionIdeal₁ e) := by
  have := C.finiteType₁
  let b : PUnit.{u + 1} → C.A₁ := fun _ ↦ 1
  have hb : ∀ c : PUnit.{u + 1} → R,
      C.evalSection₁ e (∑ i, c i ⊗ₜ b i) = c PUnit.unit := fun c ↦ by
    simp [b, evalSection₁]
  let I : FreeQuotient k b R := ⟨C.sectionIdeal₁ e, by
    refine ⟨fun c d h ↦ ?_, fun x ↦ ?_⟩
    · rw [combination_apply, combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
        sectionIdeal₁, RingHom.mem_ker, map_sub, hb, hb, sub_eq_zero] at h
      exact funext fun _ ↦ h
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨fun _ ↦ C.evalSection₁ e x, ?_⟩
      rw [combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, sectionIdeal₁, RingHom.mem_ker,
        map_sub, hb, sub_self]⟩
  have h : ((FreeQuotient.tableEquiv b).symm I).ideal = C.sectionIdeal₁ e :=
    FreeQuotient.ideal_table I
  exact h ▸ CoordTable.invertible_ideal C.not_finite₁ _

/-- Restriction of the ideal of a point from the first chart to the overlap. -/
noncomputable def sectionIdealRes₀ : C.sectionIdeal₀ e →ₗ[R] C.sectionIdeal e where
  toFun x := ⟨C.res₀ R x, x.2⟩
  map_add' _ _ := Subtype.ext (map_add (C.res₀ R) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (C.res₀ R) _ _)

/-- Restriction of the ideal of a point from the second chart to the overlap. -/
noncomputable def sectionIdealRes₁ : C.sectionIdeal₁ e →ₗ[R] C.sectionIdeal e where
  toFun x := ⟨C.res₁ R x, by
    rw [sectionIdeal, RingHom.mem_ker, evalSection_res₁]
    exact (congrArg _ x.2).trans (map_zero _)⟩
  map_add' _ _ := Subtype.ext (map_add (C.res₁ R) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (C.res₁ R) _ _)

omit [IsAlgClosed k] in
theorem isLocalChart_sectionIdeal₀ :
    IsLocalChart (C.res₀ R) (C.coord R) (C.sectionIdealRes₀ e) where
  map_smul a p := Subtype.ext (map_mul (C.res₀ R) a p)
  injective _ _ h := Subtype.ext (C.res₀_injective R (congrArg Subtype.val h))
  exists_pow m := by
    obtain ⟨n, x, hx⟩ := C.exists_pow_res₀ R m
    refine ⟨n, ⟨x, ?_⟩, Subtype.ext hx⟩
    change C.evalSection e (C.res₀ R x) = 0
    rw [show C.res₀ R x = _ from hx, map_mul, show C.evalSection e m = 0 from m.2, mul_zero]
  exists_preimage := ⟨_, C.res₀_tmul_t R⟩
  exists_pow_ring := C.exists_pow_res₀ R

omit [IsAlgClosed k] in
theorem isLocalChart_sectionIdeal₁ :
    IsLocalChart (C.res₁ R) (C.coord R)⁻¹ (C.sectionIdealRes₁ e) where
  map_smul a p := Subtype.ext (map_mul (C.res₁ R) a p)
  injective _ _ h := Subtype.ext (C.res₁_injective R (congrArg Subtype.val h))
  exists_pow m := by
    obtain ⟨n, x, hx⟩ := C.exists_pow_res₁ R m
    have h0 : algebraMap R (Localization.Away (e C.s)) (C.evalSection₁ e x) = 0 := by
      rw [← evalSection_res₁, show C.res₁ R x = _ from hx, map_mul,
        show C.evalSection e m = 0 from m.2, mul_zero]
    obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (e C.s)) _ _).1 h0
    refine ⟨l + n, ⟨((1 : R) ⊗ₜ C.s) ^ l * x, ?_⟩, Subtype.ext ?_⟩
    · change C.evalSection₁ e _ = 0
      rw [map_mul, map_pow]
      simpa [evalSection₁] using hl
    · change C.res₁ R (_ * _) = _
      rw [map_mul, map_pow, C.res₁_tmul_s, show C.res₁ R x = _ from hx, pow_add]
      exact (mul_assoc _ _ _).symm
  exists_preimage := ⟨_, C.res₁_tmul_s R⟩
  exists_pow_ring := C.exists_pow_res₁ R

/-- The ideal of a point on the overlap is invertible. -/
theorem invertible_sectionIdeal : Module.Invertible (R ⊗[k] C.A) (C.sectionIdeal e) :=
  have := C.invertible_sectionIdeal₁ e
  (C.isLocalChart_sectionIdeal₁ e).invertible_ideal_overlap

/-- The ideal of a point on the first chart is invertible: it contains the function
`1 - e s ⊗ t`, which is one where the coordinate vanishes. -/
theorem invertible_sectionIdeal₀ : Module.Invertible (R ⊗[k] C.A₀) (C.sectionIdeal₀ e) := by
  have := C.invertible_sectionIdeal e
  refine (C.isLocalChart_sectionIdeal₀ e).invertible_ideal_chart (C.res₀_injective R)
    (C.res₀_tmul_t R) (a := 1 - (e C.s) ⊗ₜ C.t) ?_ (c := e C.s ⊗ₜ 1) ?_
  · rw [sectionIdeal₀, RingHom.mem_ker]
    simp only [AlgHom.comp_apply, map_sub, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      evalSection,
      Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
    rw [mul_comm, sectionOverlap_i₀_mul, sub_self]
  · simp

/-- The bundle of functions vanishing at a point of the second chart. -/
noncomputable def Bundle.ofSection : C.Bundle R where
  M₀ := C.sectionIdeal₀ e
  M₁ := C.sectionIdeal₁ e
  M := C.sectionIdeal e
  invertible₀ := C.invertible_sectionIdeal₀ e
  invertible₁ := C.invertible_sectionIdeal₁ e
  invertible := C.invertible_sectionIdeal e
  ι₀ := C.sectionIdealRes₀ e
  ι₁ := C.sectionIdealRes₁ e
  map_smul₀ := (C.isLocalChart_sectionIdeal₀ e).map_smul
  map_smul₁ := (C.isLocalChart_sectionIdeal₁ e).map_smul
  injective₀ := (C.isLocalChart_sectionIdeal₀ e).injective
  injective₁ := (C.isLocalChart_sectionIdeal₁ e).injective
  exists_pow₀ := (C.isLocalChart_sectionIdeal₀ e).exists_pow
  exists_pow₁ := (C.isLocalChart_sectionIdeal₁ e).exists_pow

end ClassicalLanglands.Picard.TwoChartCurve
