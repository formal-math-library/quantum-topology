/-
Linear differential operators between the smooth sections of vector bundles.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Linear differential operators between bundles

Let `M` be a smooth manifold and let `V`, `W` be vector bundles over it with fibres over
`𝕜`, the real or the complex numbers.

* `Manifold.contMDiffSections I 𝕜 F V`: the `𝕜`-module of smooth sections of `V`.
* `Manifold.IsDifferentialOperator m D`: the `𝕜`-linear map `D` between smooth sections is a
  differential operator with smooth coefficients of order at most `m`, by the criterion of
  commutators: order zero means commuting with multiplication by smooth functions, and order at
  most `m + 1` means that all commutators with these multiplications have order at most `m`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (𝕜 : Type*) [RCLike 𝕜]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {I 𝕜 F V}

omit [IsScalarTower ℝ 𝕜 F] in
variable (𝕜) in
include 𝕜 in
/-- The sum of two smooth sections is smooth. -/
theorem contMDiff_section_add {s t : ∀ x, V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (t x)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x + t x) := by
  intro x₀
  have hs₀ := (contMDiffAt_section x₀).1 (hs x₀)
  have ht₀ := (contMDiffAt_section x₀).1 (ht x₀)
  refine (contMDiffAt_section x₀).2 ((hs₀.add ht₀).congr_of_eventuallyEq ?_)
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀)] with x hx
  exact ((trivializationAt F V x₀).linear 𝕜 hx).1 (s x) (t x)

/-- A smooth section multiplied by a smooth `𝕜`-valued function is smooth. -/
theorem contMDiff_section_smul {a : M → 𝕜} {s : ∀ x, V x} (ha : ContMDiff I 𝓘(ℝ, 𝕜) ∞ a)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (a x • s x) := by
  intro x₀
  have hs₀ := (contMDiffAt_section x₀).1 (hs x₀)
  have hsm : ContDiff ℝ ∞ fun p : 𝕜 × F => p.1 • p.2 := contDiff_fst.smul contDiff_snd
  refine (contMDiffAt_section x₀).2
    ((hsm.contMDiff.contMDiffAt.comp x₀ ((ha x₀).prodMk_space hs₀)).congr_of_eventuallyEq ?_)
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀)] with x hx
  exact ((trivializationAt F V x₀).linear 𝕜 hx).2 (a x) (s x)

variable (I 𝕜 F V) in
/-- The smooth sections of the vector bundle `V` over the smooth manifold `M`, as a
`𝕜`-submodule of all sections; `𝕜` is `ℝ` or `ℂ` and smoothness is over the reals.

See more: standard textbooks -/
def contMDiffSections : Submodule 𝕜 (∀ x, V x) where
  carrier := {s | ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x)}
  add_mem' hs ht := contMDiff_section_add 𝕜 hs ht
  zero_mem' := by
    intro x₀
    refine (contMDiffAt_section x₀).2 ((contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_)
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    exact ((trivializationAt F V x₀).linear 𝕜 hx).map_zero
  smul_mem' c _ hs := contMDiff_section_smul (a := fun _ => c) contMDiff_const hs

/-- A smooth section is a smooth map into the total space of its bundle. -/
theorem contMDiffSections.contMDiff (s : contMDiffSections I 𝕜 F V) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s.1 x) :=
  s.2

/-- Multiplication of smooth sections by a smooth real function. -/
def contMDiffSections.smulFun (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F V where
  toFun s := ⟨fun x => (f x : 𝕜) • s.1 x,
    contMDiff_section_smul ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp_contMDiff f.contMDiff) s.2⟩
  map_add' s t := Subtype.ext (funext fun x => smul_add (f x : 𝕜) (s.1 x) (t.1 x))
  map_smul' c s := Subtype.ext (funext fun x => smul_comm (f x : 𝕜) c (s.1 x))

/-- The value of a section multiplied by a function. -/
@[simp]
theorem contMDiffSections.smulFun_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (s : contMDiffSections I 𝕜 F V) (x : M) :
    (contMDiffSections.smulFun f s).1 x = (f x : 𝕜) • s.1 x :=
  rfl

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- The commutator `[D, f]` of a linear map between smooth sections and the multiplication by a
smooth real function. -/
def commutatorFun (D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W :=
  D ∘ₗ contMDiffSections.smulFun f - contMDiffSections.smulFun f ∘ₗ D

/-- The `𝕜`-linear map `D` from smooth sections of `V` to smooth sections of `W` is a linear
differential operator with smooth coefficients of order at most `m`: for `m = 0` it commutes with
multiplication by smooth functions, and for `m + 1` each commutator `[D, f]` is of order at most
`m`. For bundles with finite-dimensional fibres these are the maps given, in charts and local
frames, by `∑_{|α| ≤ m} A_α(x) ∂^α` with smooth matrices `A_α`.

See more: bohn-intro-sw-3-manifolds p.121
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Nicolaescu, Lectures on the geometry of manifolds, §10.1.1, Remark 10.1.1; Schnell, Complex
Manifolds; Wikipedia, Differential operator
Convention: order means order at most `m`; the functions in the commutators are real. -/
def IsDifferentialOperator : ℕ → (contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) → Prop
  | 0, D => ∀ f, commutatorFun D f = 0
  | m + 1, D => ∀ f, IsDifferentialOperator m (commutatorFun D f)

end Manifold
