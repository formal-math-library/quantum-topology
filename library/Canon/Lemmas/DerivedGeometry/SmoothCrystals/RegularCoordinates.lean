import Canon.Lemmas.DerivedGeometry.SmoothCrystals.ClosedInverseImage
import Canon.Lemmas.LanglandsSatake.Exact.PointCostalk

/-!
# Coordinates are regular sequences

Coordinates are regular modulo others, on the functions and on projective modules over the
differential operators.

## Main results

* `DerivedGeometry.CoordinateSystem.mem_span_of_coord_mul_mem`
* `DerivedGeometry.SmoothCrystals.mem_smul_top_of_mulOperator_coord_smul_mem`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

/-- **Coordinates are regular modulo others.** -/
theorem CoordinateSystem.mem_span_of_coord_mul_mem {k R : Type u} {ι : Type*} [Field k]
    [CommRing R] [Algebra k R] [Algebra.Smooth k R] [Finite ι] (c : CoordinateSystem k R ι)
    {s : Set ι} {i : ι} (hi : i ∉ s) {r : R} (hr : c.coord i * r ∈ Ideal.span (c.coord '' s)) :
    r ∈ Ideal.span (c.coord '' s) := by
  classical
  have := Fintype.ofFinite ι
  let e : (sᶜ : Set ι) ⊕ s ≃ ι := (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl s)
  let c' := c.reindex e.symm
  have hs : c'.subspaceIdeal = Ideal.span (c.coord '' s) :=
    congrArg Ideal.span (Set.image_eq_range c.coord s).symm
  have := c'.smooth_quotient_subspaceIdeal
  rw [← hs] at hr ⊢
  exact Ideal.Quotient.eq_zero_iff_mem.1 (c'.quotient.eq_zero_of_coord_mul ⟨i, hi⟩
    ((map_mul _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hr)))

namespace SmoothCrystals

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n)) {M : ModuleCat.{u} (differentialOperators k R)} [Projective M]

include c in
/-- Projective modules over the operators are flat over the functions. -/
theorem flat_of_projective : Module.Flat R M := by
  have h := LanglandsSatake.projective_restrictScalars_coeff c.differentialFrame M
  have : Module.Projective R M := (IsProjective.iff_projective (R := R) _).2 h
  infer_instance

/-- **Coordinates are regular on projective modules** over the operators, modulo others. -/
theorem mem_smul_top_of_mulOperator_coord_smul_mem [Algebra.Smooth k R] {s : Set (Fin n)}
    {i : Fin n} (hi : i ∉ s) {x : M} (hx : mulOperator (k := k) (c.coord i) • x ∈
      (Ideal.span (c.coord '' s) • ⊤ : Submodule R M)) :
    x ∈ (Ideal.span (c.coord '' s) • ⊤ : Submodule R M) := by
  have := flat_of_projective c (M := M)
  have h : IsSMulRegular (R ⧸ Ideal.span (c.coord '' s)) (c.coord i) :=
    .of_right_eq_zero_of_smul fun r hr => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (c.mem_span_of_coord_mul_mem hi (Ideal.Quotient.eq_zero_iff_mem.1 hr))
  exact (Submodule.Quotient.mk_eq_zero _).1 ((LanglandsSatake.isSMulRegular_flat_quotient
    (M := M) h).right_eq_zero_of_smul ((Submodule.Quotient.mk_eq_zero _).2 hx))

end SmoothCrystals

end DerivedGeometry

end
