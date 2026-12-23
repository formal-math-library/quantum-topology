import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.SectionBundle
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Morphism

/-!
# The two charts of the Abel-Jacobi family agree

Exchanging the charts of a two-chart curve gives the family of a moving point of the first
chart. For a point of the overlap the two families are the ideals of that point on the three
rings, so they are isomorphic.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.swap`, `TwoChartCurve.Bundle.swap`,
  `TwoChartCurve.Bundle.unswap`.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_ofSection_swap_iso`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The curve with the two charts exchanged. -/
@[reducible]
def swap : TwoChartCurve k where
  A₀ := C.A₁
  A₁ := C.A₀
  A := C.A
  t := C.s
  s := C.t
  i₀ := C.i₁
  i₁ := C.i₀
  injective₀ := C.injective₁
  injective₁ := C.injective₀
  exists_pow₀ := C.exists_pow₁
  exists_pow₁ := C.exists_pow₀
  mul_eq_one := (mul_comm _ _).trans C.mul_eq_one
  finite₀ := C.finite₁
  finite₁ := C.finite₀
  transcendental₀ := C.transcendental₁
  transcendental₁ := C.transcendental₀

variable {R : Type u} [CommRing R] [Algebra k R]

theorem coord_swap : C.swap.coord R = (C.coord R)⁻¹ :=
  Units.ext rfl

variable {C} in
/-- A bundle on the curve with exchanged charts as a bundle on the curve. -/
def Bundle.unswap (L : C.swap.Bundle R) : C.Bundle R where
  M₀ := L.M₁
  M₁ := L.M₀
  M := L.M
  moduleChart₀ := L.moduleChart₁
  moduleChart₁ := L.moduleChart₀
  moduleChart := L.moduleChart
  tower₀ := L.tower₁
  tower₁ := L.tower₀
  tower := L.tower
  invertible₀ := L.invertible₁
  invertible₁ := L.invertible₀
  invertible := L.invertible
  ι₀ := L.ι₁
  ι₁ := L.ι₀
  map_smul₀ := L.map_smul₁
  map_smul₁ := L.map_smul₀
  injective₀ := L.injective₁
  injective₁ := L.injective₀
  exists_pow₀ := L.exists_pow₁
  exists_pow₁ := L.exists_pow₀

variable {C} in
/-- A bundle on the curve as a bundle on the curve with exchanged charts. -/
def Bundle.swap (L : C.Bundle R) : C.swap.Bundle R where
  M₀ := L.M₁
  M₁ := L.M₀
  M := L.M
  moduleChart₀ := L.moduleChart₁
  moduleChart₁ := L.moduleChart₀
  moduleChart := L.moduleChart
  tower₀ := L.tower₁
  tower₁ := L.tower₀
  tower := L.tower
  invertible₀ := L.invertible₁
  invertible₁ := L.invertible₀
  invertible := L.invertible
  ι₀ := L.ι₁
  ι₁ := L.ι₀
  map_smul₀ := L.map_smul₁
  map_smul₁ := L.map_smul₀
  injective₀ := L.injective₁
  injective₁ := L.injective₀
  exists_pow₀ := L.exists_pow₁
  exists_pow₁ := L.exists_pow₀

/-- Evaluation on the overlap at a point of the overlap. -/
noncomputable def evalOverlap (g : C.A →ₐ[k] R) : R ⊗[k] C.A →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) g fun _ _ ↦ Commute.all _ _

theorem sectionIdeal₁_comp (g : C.A →ₐ[k] R) :
    C.sectionIdeal₁ (g.comp C.i₁) = RingHom.ker ((C.evalOverlap g).comp (C.res₁ R)) := by
  refine congrArg RingHom.ker (Algebra.TensorProduct.ext' fun r a ↦ ?_)
  simp [evalSection₁, evalOverlap]

theorem isUnit_apply_s (g : C.A →ₐ[k] R) : IsUnit (g.comp C.i₁ C.s) :=
  IsUnit.of_mul_eq_one (g (C.i₀ C.t)) (by
    rw [AlgHom.comp_apply, ← map_mul, mul_comm, C.mul_eq_one, map_one])

theorem evalSection_comp (g : C.A →ₐ[k] R) :
    C.evalSection (g.comp C.i₁) =
      (Algebra.ofId R (Localization.Away (g.comp C.i₁ C.s))).comp (C.evalOverlap g) := by
  refine Algebra.TensorProduct.ext' fun r a ↦ ?_
  obtain ⟨n, b, hb : C.i₁ b = _⟩ := C.exists_pow₁ a
  have hb' : algebraMap R (Localization.Away (g.comp C.i₁ C.s)) (g (C.i₁ C.s)) ^ n *
        C.sectionOverlap (g.comp C.i₁) a =
      algebraMap R (Localization.Away (g.comp C.i₁ C.s)) (g (C.i₁ C.s)) ^ n *
        algebraMap R _ (g a) := by
    have h₁ := congrArg (C.sectionOverlap (g.comp C.i₁)) hb
    have h₂ := congrArg (algebraMap R (Localization.Away (g.comp C.i₁ C.s))) (congrArg g hb)
    simp only [map_mul, map_pow, sectionOverlap_i₁] at h₁ h₂
    exact h₁.symm.trans h₂
  have hu : IsUnit (algebraMap R (Localization.Away (g.comp C.i₁ C.s)) (g (C.i₁ C.s))) :=
    (C.isUnit_apply_s g).map (algebraMap R _)
  rw [evalSection, Algebra.TensorProduct.lift_tmul]
  change algebraMap R _ r * _ = algebraMap R _ (C.evalOverlap g (r ⊗ₜ a))
  rw [evalOverlap, Algebra.TensorProduct.lift_tmul, map_mul, (hu.pow n).mul_left_cancel hb']
  rfl

theorem sectionIdeal_comp (g : C.A →ₐ[k] R) :
    C.sectionIdeal (g.comp C.i₁) = RingHom.ker (C.evalOverlap g) := by
  let ψ := IsLocalization.atUnit R (Localization.Away (g.comp C.i₁ C.s)) _ (C.isUnit_apply_s g)
  have hψ : ∀ y, ψ y = algebraMap R (Localization.Away (g.comp C.i₁ C.s)) y := fun y ↦ by
    simpa using ψ.commutes y
  ext x
  rw [sectionIdeal, evalSection_comp]
  change algebraMap R (Localization.Away (g.comp C.i₁ C.s)) (C.evalOverlap g x) = 0 ↔
    C.evalOverlap g x = 0
  rw [← hψ, map_eq_zero_iff ψ ψ.injective]

theorem sectionIdeal₀_comp (g : C.A →ₐ[k] R) :
    C.sectionIdeal₀ (g.comp C.i₁) = RingHom.ker ((C.evalOverlap g).comp (C.res₀ R)) := by
  ext x
  change C.res₀ R x ∈ C.sectionIdeal (g.comp C.i₁) ↔ _
  rw [sectionIdeal_comp]
  rfl

/-- For a point of the overlap the families of the two charts are isomorphic. -/
theorem exists_ofSection_swap_iso [IsAlgClosed k] (g : C.A →ₐ[k] R) :
    ∃ h : Bundle.Hom (Bundle.ofSection C.swap (g.comp C.i₀)).unswap
        (Bundle.ofSection C (g.comp C.i₁)),
      Function.Bijective h.map₀ ∧ Function.Bijective h.map₁ ∧ Function.Bijective h.map := by
  have e₀ : C.swap.sectionIdeal₁ (g.comp C.i₀) = C.sectionIdeal₀ (g.comp C.i₁) :=
    (C.swap.sectionIdeal₁_comp g).trans (C.sectionIdeal₀_comp g).symm
  have e₁ : C.swap.sectionIdeal₀ (g.comp C.i₀) = C.sectionIdeal₁ (g.comp C.i₁) :=
    (C.swap.sectionIdeal₀_comp g).trans (C.sectionIdeal₁_comp g).symm
  have e : C.swap.sectionIdeal (g.comp C.i₀) = C.sectionIdeal (g.comp C.i₁) :=
    (C.swap.sectionIdeal_comp g).trans (C.sectionIdeal_comp g).symm
  exact ⟨⟨(LinearEquiv.ofEq _ _ e₀).toLinearMap, (LinearEquiv.ofEq _ _ e₁).toLinearMap,
    (LinearEquiv.ofEq _ _ e).toLinearMap, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    (LinearEquiv.ofEq _ _ e₀).bijective, (LinearEquiv.ofEq _ _ e₁).bijective,
    (LinearEquiv.ofEq _ _ e).bijective⟩

end ClassicalLanglands.Picard.TwoChartCurve
