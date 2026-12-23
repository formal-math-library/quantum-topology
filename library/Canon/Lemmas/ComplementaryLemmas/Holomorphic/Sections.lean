import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Holomorphic functions on open subsets of the complex line

The smooth functions over `ℂ` on an open subset of the complex line, as a manifold, are the
differentiable functions.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic.Line

/-- The holomorphic functions on an open subset of the complex line. -/
abbrev Fn (V : Opens ℂ) : Type := C^∞⟮𝓘(ℂ), V; 𝓘(ℂ), ℂ⟯

variable {V : Opens ℂ}

/-- A differentiable function as a section. -/
def ofDiff (V : Opens ℂ) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F V) : Fn V :=
  ⟨fun x => F x, fun _ => contMDiffAt_subtype_iff.2
    ((hF.contDiffOn V.isOpen).contDiffAt (V.isOpen.mem_nhds (Subtype.prop _))).contMDiffAt⟩

@[simp]
theorem ofDiff_apply (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F V) (x : V) : ofDiff V F hF x = F x :=
  rfl

/-- The function on the whole line that is zero outside of the open subset. -/
def extend (f : Fn V) : ℂ → ℂ := Function.extend Subtype.val f 0

@[simp]
theorem extend_apply (f : Fn V) (x : V) : extend f x = f x :=
  Subtype.val_injective.extend_apply _ _ _

theorem differentiableOn_extend (f : Fn V) : DifferentiableOn ℂ (extend f) V := fun x hx => by
  have h := f.contMDiff ⟨x, hx⟩
  have h1 : (f : V → ℂ) = fun y : V => extend f y := funext fun y => (extend_apply f y).symm
  rw [h1, contMDiffAt_subtype_iff] at h
  exact (h.contDiffAt.differentiableAt (by simp)).differentiableWithinAt

theorem differentiableAt_extend (f : Fn V) (x : V) : DifferentiableAt ℂ (extend f) x :=
  (differentiableOn_extend f).differentiableAt (V.isOpen.mem_nhds x.2)

theorem extend_eventuallyEq {f : Fn V} {F : ℂ → ℂ} (h : ∀ x : V, f x = F x) (x : V) :
    extend f =ᶠ[nhds (x : ℂ)] F := by
  filter_upwards [V.isOpen.mem_nhds x.2] with y hy
  rw [← h ⟨y, hy⟩, ← extend_apply f ⟨y, hy⟩]

end ComplementaryLemmas.Holomorphic.Line
