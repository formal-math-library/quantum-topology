import Canon.Geometry.Manifold.LineBundle.Section
import Canon.NumberTheory.ModularForms.LineBundle
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Tests for the sections of a holomorphic line bundle

`Bundle.lineBundleSections L U` is checked on the trivial line bundle, where it is the group of
holomorphic functions on `U`, and on the tangent bundle of `ℂ`, where it is the group of
holomorphic vector fields on `U`. The exponential and `z ↦ z⁻¹` on the punctured plane are
sections; complex conjugation is not. Restriction to smaller open subsets, the local nature of
holomorphy and multiplication by complex numbers are proved for every line bundle.
-/

namespace Bundle.LineBundleSectionsSanity

open TopologicalSpace
open scoped Manifold ContDiff

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  (L : X → Type*) [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)]

/-- The group operation of `Γ(U, L)` is fibrewise addition. -/
theorem coe_add_apply (U : Opens X) (s t : lineBundleSections L U) (x : U) :
    (s + t).1 x = s.1 x + t.1 x :=
  rfl

/-- The restriction of a section over `U` to a smaller open subset `V` is a section over `V`. -/
theorem restrict_mem_lineBundleSections {U V : Opens X} (h : V ≤ U) {s : Π x : U, L x}
    (hs : s ∈ lineBundleSections L U) :
    (fun x : V => s ⟨x, h x.2⟩) ∈ lineBundleSections L V :=
  MDifferentiable.comp (g := fun x : U => TotalSpace.mk' ℂ (x : X) (s x)) hs
    ((contMDiff_inclusion (n := 1) h).mdifferentiable one_ne_zero)

/-- Holomorphy of a section is a local condition: a section over `U` whose restrictions to the
members of an open cover of `U` are sections is a section. -/
theorem mem_lineBundleSections_of_forall_exists_restrict {U : Opens X} {s : Π x : U, L x}
    (h : ∀ x : U, ∃ (V : Opens X) (hV : V ≤ U), (x : X) ∈ V ∧
      (fun y : V => s ⟨y, hV y.2⟩) ∈ lineBundleSections L V) :
    s ∈ lineBundleSections L U := by
  refine (mdifferentiable_mk_iff_extendSection L U s).2 fun x => ?_
  obtain ⟨V, hV, hxV, hs⟩ := h x
  refine ((mdifferentiable_mk_iff_extendSection L V _).1 hs ⟨x, hxV⟩).congr_of_eventuallyEq ?_
  filter_upwards [V.isOpen.mem_nhds hxV] with y hy
  exact congrArg (TotalSpace.mk' ℂ y)
    ((extendSection_apply_coe L U s ⟨y, hV hy⟩).trans
      (extendSection_apply_coe L V (fun y : V => s ⟨y, hV y.2⟩) ⟨y, hy⟩).symm)

/-- `Γ(U, L)` is closed under multiplication by complex numbers. -/
theorem smul_mem_lineBundleSections (U : Opens X) (c : ℂ) {s : Π x : U, L x}
    (hs : s ∈ lineBundleSections L U) : c • s ∈ lineBundleSections L U := by
  refine (mdifferentiable_mk_iff_extendSection L U (c • s)).2 fun x => ?_
  refine (((mdifferentiable_mk_iff_extendSection L U s).1 hs x).smul_const_section
    (a := c)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  by_cases h : y ∈ U <;> simp [extendSection, h]

/-- For the trivial line bundle `X × ℂ`, the sections over `U` are the holomorphic functions on
`U`. -/
theorem mem_lineBundleSections_trivial_iff (U : Opens X) (s : Π x : U, Bundle.Trivial X ℂ x) :
    s ∈ lineBundleSections (Bundle.Trivial X ℂ) U ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U => (s x : ℂ)) := by
  change MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ))
    (fun x : U => TotalSpace.mk' ℂ (x : X) (s x)) ↔ _
  refine forall_congr' fun x => ?_
  rw [mdifferentiableAt_totalSpace]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x

end General

section Plane

/-- A function on `ℂ` is holomorphic on the complex manifold `U` if and only if it is
complex differentiable on the open set `U`. -/
theorem mdifferentiable_restrict_iff (U : Opens ℂ) (f : ℂ → ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : U => f z) ↔ DifferentiableOn ℂ f U := by
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : U => f z) ↔
      ∀ z : U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
    forall_congr' fun z =>
      ((differentiableWithinAt_localInvariantProp (I := 𝓘(ℂ))
        (I' := 𝓘(ℂ))).liftPropAt_iff_comp_subtype_val f z).symm
  rw [h1]
  refine ⟨fun h z hz => ?_, fun h z => ?_⟩
  · exact (mdifferentiableAt_iff_differentiableAt.1 (h ⟨z, hz⟩)).differentiableWithinAt
  · exact mdifferentiableAt_iff_differentiableAt.2 (h.differentiableAt (U.isOpen.mem_nhds z.2))

/-- Over an open subset `U` of `ℂ`, a function `f : ℂ → ℂ` restricts to a section of the trivial
line bundle over `U` if and only if it is complex differentiable on `U`. -/
theorem restrict_mem_lineBundleSections_trivial_iff (U : Opens ℂ) (f : ℂ → ℂ) :
    (fun z : U => (f z : Bundle.Trivial ℂ ℂ (z : ℂ))) ∈
      lineBundleSections (Bundle.Trivial ℂ ℂ) U ↔ DifferentiableOn ℂ f U := by
  rw [mem_lineBundleSections_trivial_iff]
  exact mdifferentiable_restrict_iff U f

/-- A function `f : ℂ → ℂ`, read as a vector field, restricts to a section of the tangent bundle
of `ℂ` over an open subset `U` if and only if it is complex differentiable on `U`: the sections of
the tangent bundle over `U` are the holomorphic vector fields on `U`. -/
theorem restrict_mem_lineBundleSections_tangent_iff (U : Opens ℂ) (f : ℂ → ℂ) :
    (fun z : U => (f z : TangentSpace 𝓘(ℂ) (z : ℂ))) ∈
      lineBundleSections (TangentSpace 𝓘(ℂ) : ℂ → Type) U ↔ DifferentiableOn ℂ f U := by
  have h0 : (fun z : U => (f z : TangentSpace 𝓘(ℂ) (z : ℂ))) ∈
      lineBundleSections (TangentSpace 𝓘(ℂ) : ℂ → Type) U ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : U => f z) := by
    change MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ))
      (fun z : U => (⟨(z : ℂ), f z⟩ : TangentBundle 𝓘(ℂ) ℂ)) ↔ _
    refine forall_congr' fun x => ?_
    rw [mdifferentiableAt_totalSpace]
    simp only [trivializationAt_model_space_apply]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x
  rw [h0]
  exact mdifferentiable_restrict_iff U f

/-- The exponential is a section of the trivial line bundle over every open subset of `ℂ`. -/
theorem exp_mem_lineBundleSections (U : Opens ℂ) :
    (fun z : U => (Complex.exp z : Bundle.Trivial ℂ ℂ (z : ℂ))) ∈
      lineBundleSections (Bundle.Trivial ℂ ℂ) U :=
  (restrict_mem_lineBundleSections_trivial_iff U Complex.exp).2
    Complex.differentiable_exp.differentiableOn

/-- Complex conjugation is nowhere complex differentiable. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (starRingEnd ℂ) z := by
  intro h
  have h2 := (differentiableAt_complex_iff_differentiableAt_real.1 h).2
  have h3 : fderiv ℝ (starRingEnd ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := Complex.conjCLE.fderiv
  rw [h3] at h2
  have h4 := congrArg Complex.im h2
  norm_num at h4

/-- Complex conjugation, a continuous section of the trivial line bundle over `ℂ`, is not a
holomorphic section. -/
theorem conj_notMem_lineBundleSections :
    (fun z : (⊤ : Opens ℂ) => (starRingEnd ℂ (z : ℂ) : Bundle.Trivial ℂ ℂ (z : ℂ))) ∉
      lineBundleSections (Bundle.Trivial ℂ ℂ) (⊤ : Opens ℂ) := fun h =>
  not_differentiableAt_conj 0
    (((restrict_mem_lineBundleSections_trivial_iff ⊤ (starRingEnd ℂ)).1 h).differentiableAt
      ((⊤ : Opens ℂ).isOpen.mem_nhds trivial))

/-- Sections over `U` need not extend to `X`: `z ↦ z⁻¹` is a section of the trivial line bundle
over the punctured plane. -/
theorem inv_mem_lineBundleSections :
    (fun z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) =>
      ((z : ℂ)⁻¹ : Bundle.Trivial ℂ ℂ (z : ℂ))) ∈
      lineBundleSections (Bundle.Trivial ℂ ℂ) (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) :=
  (restrict_mem_lineBundleSections_trivial_iff _ fun z => z⁻¹).2
    fun _ hz => (differentiableAt_inv hz).differentiableWithinAt

end Plane

end Bundle.LineBundleSectionsSanity
