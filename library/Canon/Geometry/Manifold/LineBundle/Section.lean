import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Sections of a holomorphic line bundle over an open subset

For a holomorphic line bundle `L` over a Riemann surface `X` and an open subset `U` of `X`,
`Bundle.lineBundleSections L U` is the group `Γ(U, L)` of holomorphic sections of `L` over `U`,
under fibrewise addition.

The base `X` is a complex manifold modelled on `ℂ` (it need not be connected), and `L` is a
vector bundle with fibre `ℂ` whose coordinate changes are holomorphic. A section over `U` is a
dependent function `s : Π x : U, L x`; it is holomorphic when the map `x ↦ (x, s x)` from the
complex manifold `U` to the total space of `L` is complex differentiable.
-/

namespace Bundle

open TopologicalSpace
open scoped Manifold ContDiff

section Extend

variable {X : Type*} [TopologicalSpace X] (L : X → Type*) [∀ x, AddCommGroup (L x)]

/-- A section of `L` over the open subset `U`, extended by zero to all of `X`. -/
noncomputable def extendSection (U : Opens X) (s : Π x : U, L x) : Π x : X, L x := fun x =>
  open Classical in if h : x ∈ U then s ⟨x, h⟩ else 0

theorem extendSection_apply_coe (U : Opens X) (s : Π x : U, L x) (x : U) :
    extendSection L U s x = s x :=
  dif_pos x.2

theorem extendSection_add (U : Opens X) (s t : Π x : U, L x) :
    extendSection L U (s + t) = extendSection L U s + extendSection L U t := by
  funext x
  by_cases h : x ∈ U <;> simp [extendSection, h]

theorem extendSection_neg (U : Opens X) (s : Π x : U, L x) :
    extendSection L U (-s) = -extendSection L U s := by
  funext x
  by_cases h : x ∈ U <;> simp [extendSection, h]

theorem extendSection_zero (U : Opens X) :
    extendSection L U (0 : Π x : U, L x) = 0 := by
  funext x
  by_cases h : x ∈ U <;> simp [extendSection, h]

end Extend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  (L : X → Type*) [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

omit [∀ x, Module ℂ (L x)] [VectorBundle ℂ ℂ L] in
/-- The map `x ↦ (x, s x)` from `U` to the total space of `L` is complex differentiable if and
only if the extension of `s` by zero is complex differentiable, as a section of `L`, at every
point of `U`. -/
theorem mdifferentiable_mk_iff_extendSection (U : Opens X) (s : Π x : U, L x) :
    MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) (fun x : U => TotalSpace.mk' ℂ (x : X) (s x)) ↔
      ∀ x : U, MDifferentiableAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ))
        (fun y : X => TotalSpace.mk' ℂ y (extendSection L U s y)) x := by
  have h : (fun x : U => TotalSpace.mk' ℂ (x : X) (s x)) =
      (fun y : X => TotalSpace.mk' ℂ y (extendSection L U s y)) ∘ Subtype.val :=
    funext fun x => congrArg (TotalSpace.mk' ℂ (x : X)) (extendSection_apply_coe L U s x).symm
  rw [h]
  exact forall_congr' fun x =>
    ((differentiableWithinAt_localInvariantProp (I := 𝓘(ℂ))
      (I' := 𝓘(ℂ).prod 𝓘(ℂ))).liftPropAt_iff_comp_subtype_val _ x).symm

/-- `Γ(U, L)`: the group, under fibrewise addition, of holomorphic sections over the open subset
`U` of a holomorphic line bundle `L` on a Riemann surface `X`. A section is a dependent function
`s : Π x : U, L x`, and it is holomorphic when `x ↦ (x, s x)`, from the complex manifold `U` to
the total space of `L`, is complex differentiable. Of the surface `X` only the holomorphic atlas
is used: it need not be connected, Hausdorff or second countable.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.58.
See more: McMullen, Riemann Surfaces (Math 213b course notes), §14 (Holomorphic and meromorphic
sections); Robbin and Salamon, Introduction to Differential Topology, Definition 8.5.3 -/
def lineBundleSections [IsManifold 𝓘(ℂ) ω X] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] (U : Opens X) :
    AddSubgroup (Π x : U, L x) where
  carrier := {s | MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ))
    (fun x : U => TotalSpace.mk' ℂ (x : X) (s x))}
  zero_mem' := (mdifferentiable_mk_iff_extendSection L U 0).2 (by
    rw [extendSection_zero]
    exact fun x => mdifferentiableAt_zeroSection ℂ L)
  add_mem' {s t} hs ht := (mdifferentiable_mk_iff_extendSection L U (s + t)).2 (by
    rw [extendSection_add]
    exact fun x => mdifferentiableAt_add_section
      ((mdifferentiable_mk_iff_extendSection L U s).1 hs x)
      ((mdifferentiable_mk_iff_extendSection L U t).1 ht x))
  neg_mem' {s} hs := (mdifferentiable_mk_iff_extendSection L U (-s)).2 (by
    rw [extendSection_neg]
    exact fun x => mdifferentiableAt_neg_section
      ((mdifferentiable_mk_iff_extendSection L U s).1 hs x))

end Bundle
