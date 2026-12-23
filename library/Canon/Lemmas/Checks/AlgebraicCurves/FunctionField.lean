/-
The field of meromorphic functions on a connected Riemann surface.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RiemannRoch

/-!
# The field of meromorphic functions

On a connected Riemann surface the meromorphic functions modulo those that vanish off a discrete set
form a field.  An element has a function that is holomorphic where it has no pole.

## Main definitions

* `Checks.AlgebraicCurves.meromorphicFunctions X`, `Checks.AlgebraicCurves.FunctionField X`.
* `FunctionField.toFun φ`, `FunctionField.order φ x`: the function of an element and its order.

## Main results

* `Checks.AlgebraicCurves.toField_eq_iff`: functions that are one element.
* `FunctionField.order_mul`, `FunctionField.le_order_add`, `FunctionField.order_eq_top_iff`.
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.AlgebraicCurves

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The meromorphic functions on a Riemann surface. -/
def meromorphicFunctions : Subalgebra ℂ (X → ℂ) where
  carrier := {f | RiemannSurface.MeromorphicOn f univ}
  mul_mem' hf hg x hx := (hf x hx).mul (hg x hx)
  add_mem' hf hg x hx := (hf x hx).add (hg x hx)
  algebraMap_mem' c _ _ := MeromorphicAt.const c _

variable {X}

/-- The order of a product. -/
theorem order_mul (f g : meromorphicFunctions X) (x : X) :
    RiemannSurface.order ((f * g : meromorphicFunctions X) : X → ℂ) x =
      RiemannSurface.order (f : X → ℂ) x + RiemannSurface.order (g : X → ℂ) x :=
  meromorphicOrderAt_mul (f.2 x trivial) (g.2 x trivial)

/-- The order of a sum. -/
theorem le_order_add (f g : meromorphicFunctions X) (x : X) :
    min (RiemannSurface.order (f : X → ℂ) x) (RiemannSurface.order (g : X → ℂ) x) ≤
      RiemannSurface.order ((f + g : meromorphicFunctions X) : X → ℂ) x :=
  meromorphicOrderAt_add (f.2 x trivial) (g.2 x trivial)

variable (X)

/-- The functions that vanish near every point, the point left out. -/
def nullFunctions : Ideal (meromorphicFunctions X) where
  carrier := {f | ∀ x, RiemannSurface.order (f : X → ℂ) x = ⊤}
  zero_mem' x := meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)
  add_mem' {f g} hf hg x := top_le_iff.1 <| by simpa [hf x, hg x] using le_order_add f g x
  smul_mem' f g hg x := by rw [smul_eq_mul, order_mul, hg x, add_top]

variable {X}

/-- The inverse of a meromorphic function. -/
theorem exists_mul_sub_one_mem [ConnectedSpace X] {f : meromorphicFunctions X}
    (hf : f ∉ nullFunctions X) : ∃ g, f * g - 1 ∈ nullFunctions X := by
  have h : ∀ x, RiemannSurface.order (f : X → ℂ) x ≠ ⊤ := fun x hx => hf fun y =>
    order_eq_top_of_mem_connectedComponent f.2 hx
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  refine ⟨⟨(f : X → ℂ)⁻¹, fun x hx => (f.2 x hx).inv⟩, fun x => meromorphicOrderAt_eq_top_iff.2 ?_⟩
  filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (f.2 x trivial)).1 (h x)]
    with w hw
  exact sub_eq_zero.2 (mul_inv_cancel₀ hw)

/-- The order of a constant. -/
theorem order_algebraMap {c : ℂ} (hc : c ≠ 0) (x : X) :
    RiemannSurface.order (algebraMap ℂ (meromorphicFunctions X) c : X → ℂ) x = 0 := by
  classical exact (meromorphicOrderAt_const _ c).trans (if_neg hc)

instance [ConnectedSpace X] : (nullFunctions X).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J f hJ hf hfJ => ?_⟩
  · obtain ⟨x⟩ : Nonempty X := inferInstance
    have h1 := h x
    rw [← map_one (algebraMap ℂ _), order_algebraMap one_ne_zero] at h1
    exact WithTop.zero_ne_top h1
  · obtain ⟨g, hg⟩ := exists_mul_sub_one_mem hf
    simpa using sub_mem (J.mul_mem_right g hfJ) (hJ hg)

variable (X) [ConnectedSpace X]

/-- The field of meromorphic functions on a connected Riemann surface. -/
def FunctionField : Type _ :=
  meromorphicFunctions X ⧸ nullFunctions X

attribute [local instance] Ideal.Quotient.field in
instance : Field (FunctionField X) :=
  inferInstanceAs (Field (meromorphicFunctions X ⧸ nullFunctions X))

instance : Algebra ℂ (FunctionField X) :=
  inferInstanceAs (Algebra ℂ (meromorphicFunctions X ⧸ nullFunctions X))

variable {X}

/-- A meromorphic function as an element of the field. -/
def toField : meromorphicFunctions X →ₐ[ℂ] FunctionField X :=
  Ideal.Quotient.mkₐ ℂ (nullFunctions X)

theorem toField_surjective : Function.Surjective (toField (X := X)) :=
  Ideal.Quotient.mk_surjective

/-- Functions are one element if they agree off a discrete set. -/
theorem toField_eq_iff {f g : meromorphicFunctions X} :
    toField f = toField g ↔ (f : X → ℂ) =ᶠ[codiscrete X] g := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem f g).trans
    ⟨fun h => ?_, fun h x => meromorphicOrderAt_eq_top_iff.2 ?_⟩
  · filter_upwards [RiemannSurface.eventuallyEq_zero_of_order_eq_top h] with x hx
    exact sub_eq_zero.1 hx
  · have h1 := mem_codiscrete.1 h x
    rw [disjoint_principal_right, compl_compl] at h1
    exact ((tendsto_chartAt_symm_punctured x).eventually h1).mono fun w hw => sub_eq_zero.2 hw

/-- An element is a function that is holomorphic where it has no pole. -/
theorem exists_toField_eq (φ : FunctionField X) : ∃ f : meromorphicFunctions X, toField f = φ ∧
    ∀ x, 0 ≤ RiemannSurface.order (f : X → ℂ) x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f : X → ℂ) x := by
  obtain ⟨f, rfl⟩ := toField_surjective φ
  obtain ⟨F, h1, h2, h3⟩ := RiemannSurface.MeromorphicOn.exists_eventuallyEq f.2
  exact ⟨⟨F, h2⟩, toField_eq_iff.2 h1, fun x hx => h3 x
    (hx.trans_eq (RiemannSurface.order_congr h1 x))⟩

namespace FunctionField

/-- The function of an element; it is holomorphic where it has no pole. -/
def toFun (φ : FunctionField X) : meromorphicFunctions X :=
  (exists_toField_eq φ).choose

@[simp]
theorem toField_toFun (φ : FunctionField X) : toField φ.toFun = φ :=
  (exists_toField_eq φ).choose_spec.1

/-- The order of an element at a point. -/
def order (φ : FunctionField X) (x : X) : WithTop ℤ :=
  RiemannSurface.order (φ.toFun : X → ℂ) x

/-- The function is holomorphic where it has no pole. -/
theorem mdifferentiableAt_toFun {φ : FunctionField X} {x : X} (h : 0 ≤ φ.order x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ.toFun : X → ℂ) x :=
  (exists_toField_eq φ).choose_spec.2 x h

/-- The order is that of every function. -/
theorem order_toField (f : meromorphicFunctions X) (x : X) :
    (toField f).order x = RiemannSurface.order (f : X → ℂ) x :=
  RiemannSurface.order_congr (toField_eq_iff.1 (toField_toFun _)) x

/-- The order of a product. -/
theorem order_mul (φ ψ : FunctionField X) (x : X) :
    (φ * ψ).order x = φ.order x + ψ.order x := by
  obtain ⟨f, rfl⟩ := toField_surjective φ
  obtain ⟨g, rfl⟩ := toField_surjective ψ
  rw [← map_mul, order_toField, order_toField, order_toField, AlgebraicCurves.order_mul]

/-- The order of a sum. -/
theorem le_order_add (φ ψ : FunctionField X) (x : X) :
    min (φ.order x) (ψ.order x) ≤ (φ + ψ).order x := by
  obtain ⟨f, rfl⟩ := toField_surjective φ
  obtain ⟨g, rfl⟩ := toField_surjective ψ
  rw [← map_add, order_toField, order_toField, order_toField]
  exact AlgebraicCurves.le_order_add f g x

/-- The order of a constant. -/
theorem order_algebraMap {c : ℂ} (hc : c ≠ 0) (x : X) :
    (algebraMap ℂ (FunctionField X) c).order x = 0 := by
  rw [← toField.commutes, order_toField, AlgebraicCurves.order_algebraMap hc]

/-- Only zero has infinite order. -/
theorem order_eq_top_iff {φ : FunctionField X} {x : X} : φ.order x = ⊤ ↔ φ = 0 := by
  obtain ⟨f, rfl⟩ := toField_surjective φ
  rw [order_toField, ← map_zero toField]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact toField_eq_iff.2 (RiemannSurface.eventuallyEq_zero_of_order_eq_top fun y =>
      order_eq_top_of_mem_connectedComponent f.2 h
        (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))
  · rw [RiemannSurface.order_congr (toField_eq_iff.1 h)]
    exact (zero_mem (nullFunctions X) :) x

end FunctionField

end Checks.AlgebraicCurves
