/-
Harmonic spinors on super Euclidean surfaces.
-/
import Canon.FurtherTheory.StolzTeichner.SuperPlane
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Harmonic spinors

The spinors on a Euclidean spin surface are the odd functions on the super Euclidean surface that
belongs to it: in a chart they are `f θ`, with a complex function `f`.  They are harmonic if the
Dirac operator `e₁ ∂/∂x + e₂ ∂/∂y` makes them zero.

## Main definitions

* `FurtherTheory.CSManifold.oddFunctions M U`: the odd functions on an open set, which are the
  spinors if `M` is a super Euclidean surface or the core of a collar.
* `FurtherTheory.cliffordMul v`: the multiplication of spinors by vectors.
* `FurtherTheory.harmonicSpinors Y U`: the harmonic spinors on an open set of a super Euclidean
  surface.
-/

open TopologicalSpace Topology Complex
open scoped ComplexConjugate

noncomputable section

universe u

namespace FurtherTheory

namespace CSManifold

variable {M : CSManifold.{u}}

/-- The odd functions on an open set. -/
def oddFunctions (M : CSManifold.{u}) (U : Opens M.space) : Submodule ℂ (M.functions U) where
  carrier := {a | (M.functions U).parity a = -a}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, neg_add]
  smul_mem' c a ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [(M.functions U).parity_smul, ha, smul_neg]

/-- Near the point `x` the function `a` is a multiple of the function `θ`, with a coefficient of
value `c` at `x`. -/
def HasCoefficient {U V : Opens M.space} (a : M.functions U) (θ : M.functions V) (x : M.space)
    (c : ℂ) : Prop :=
  ∃ (W : Opens M.space) (h : W ≤ U) (h' : W ≤ V) (f : M.functions W), x ∈ W ∧
    M.HasValue f x c ∧ M.restrict h a = f * M.restrict h' θ

theorem hasCoefficient_zero {U V : Opens M.space} (θ : M.functions V) {x : M.space} (hU : x ∈ U)
    (hV : x ∈ V) : HasCoefficient (0 : M.functions U) θ x 0 := by
  have h : M.HasValue (0 : M.functions (U ⊓ V)) x 0 := by
    obtain ⟨φ, hφ⟩ := M.exists_value (U := U ⊓ V) ⟨hU, hV⟩
    rw [hφ, map_zero]
  exact ⟨U ⊓ V, inf_le_left, inf_le_right, 0, ⟨hU, hV⟩, h, by rw [map_zero, zero_mul]⟩

theorem HasCoefficient.add {U V : Opens M.space} {a b : M.functions U} {θ : M.functions V}
    {x : M.space} {c d : ℂ} (ha : HasCoefficient a θ x c) (hb : HasCoefficient b θ x d) :
    HasCoefficient (a + b) θ x (c + d) := by
  obtain ⟨W, h, h', f, hx, hf, e⟩ := ha
  obtain ⟨W', k, k', g, hx', hg, e'⟩ := hb
  obtain ⟨φ, hφ⟩ := M.exists_value (U := W ⊓ W') ⟨hx, hx'⟩
  have hf' := hf.restrict (inf_le_left : W ⊓ W' ≤ W) ⟨hx, hx'⟩
  have hg' := hg.restrict (inf_le_right : W ⊓ W' ≤ W') ⟨hx, hx'⟩
  refine ⟨W ⊓ W', inf_le_left.trans h, inf_le_left.trans h', M.restrict inf_le_left f +
    M.restrict inf_le_right g, ⟨hx, hx'⟩, ?_, ?_⟩
  · rw [hφ] at hf' hg' ⊢
    rw [map_add, hf', hg']
  · have e₁ := congrArg (M.restrict (inf_le_left : W ⊓ W' ≤ W)) e
    have e₂ := congrArg (M.restrict (inf_le_right : W ⊓ W' ≤ W')) e'
    rw [map_mul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
    rw [map_add, e₁, e₂, add_mul]

theorem HasCoefficient.smul {U V : Opens M.space} {a : M.functions U} {θ : M.functions V}
    {x : M.space} {c : ℂ} (ha : HasCoefficient a θ x c) (r : ℂ) :
    HasCoefficient (r • a) θ x (r * c) := by
  obtain ⟨W, h, h', f, hx, hf, e⟩ := ha
  obtain ⟨φ, hφ⟩ := M.exists_value (U := W) hx
  refine ⟨W, h, h', r • f, hx, ?_, ?_⟩
  · rw [hφ] at hf ⊢
    rw [map_smul, hf, smul_eq_mul]
  · rw [map_smul, e, smul_mul_assoc]

end CSManifold

/-- The Clifford multiplication by a vector `v` of the plane `ℝ² = ℂ` on the module
`N = ℂℓ(ℝ²) ⊗ Δ^∨`, a tensor product over the even part of the Clifford algebra.  The even part of
`N` is the line `Δ^∨`, on which `e₁ e₂` acts as `i`, since rotations act on `Δ` with weight `-1/2`,
and the odd part is `e₁ Δ^∨`. -/
def cliffordMul (v : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  (-v • LinearMap.snd ℂ ℂ ℂ).prod (conj v • LinearMap.fst ℂ ℂ ℂ)

variable {S : CSManifold.{u}}

/-- The harmonic spinors on an open set `U` of a Euclidean spin surface.  Spinors, with values in
the even part `Δ^∨` of `N`, are the odd functions on the super Euclidean surface `Y` over the point
that belongs to the spin surface: in a chart they are `f θ`, with a function `f` of the coordinate
`z = x + i y`.  They are harmonic if the Dirac operator sends them to zero, which means that
`e₁ ∂f/∂x + e₂ ∂f/∂y = 0` in `N`.

See more: stolz-teichner-supersymmetric-field-theories p.57
See more: stolz-teichner-supersymmetric-field-theories p.48
See more: stolz-teichner-supersymmetric-field-theories p.58
Convention: `Δ` has the weight `-1/2` that p.48 fixes, so that a spinor `f θ` is harmonic if `f` is antiholomorphic; parameter spaces other than the point, for which the source has no spinors, are allowed but not used. -/
def harmonicSpinors (Y : EuclideanFamily S) (U : Opens Y.total.space) :
    Submodule ℂ (Y.total.functions U) where
  carrier := {a | a ∈ Y.total.oddFunctions U ∧ ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, x ∈ U →
    ∃ f : ℂ → ℂ, ∀ᶠ y in 𝓝 x, ∃ (w : ℂ) (L : ℂ →L[ℝ] ℂ), Y.total.HasValue c.coords.z y w ∧
      CSManifold.HasCoefficient a c.coords.θ y (f w) ∧ HasFDerivAt f L w ∧
        cliffordMul 1 (L 1, 0) + cliffordMul I (L I, 0) = 0}
  zero_mem' := ⟨zero_mem _, fun c _ x hx hU => ⟨0, by
    filter_upwards [c.domain.2.mem_nhds hx, U.2.mem_nhds hU] with y hy hyU
    obtain ⟨w, hw, -⟩ := c.coords.conj y hy
    exact ⟨w, 0, hw, CSManifold.hasCoefficient_zero _ hyU hy, hasFDerivAt_const 0 w,
      (congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero 0)⟩⟩⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun c hc x hx hU => by
    obtain ⟨f, hf⟩ := ha.2 c hc x hx hU
    obtain ⟨g, hg⟩ := hb.2 c hc x hx hU
    refine ⟨f + g, ?_⟩
    filter_upwards [c.domain.2.mem_nhds hx, hf, hg] with y hy ⟨w, L, hw, hf, hL, h⟩
      ⟨w', L', hw', hg, hL', h'⟩
    obtain rfl := hw.unique hy hw'
    refine ⟨w, L + L', hw, hf.add hg, hL.add hL', ?_⟩
    have e := congrArg₂ (· + ·) h h'
    simp only [add_add_add_comm _ _ (cliffordMul 1 _), ← map_add] at e
    simpa using e⟩
  smul_mem' r a ha := ⟨Submodule.smul_mem _ _ ha.1, fun c hc x hx hU => by
    obtain ⟨f, hf⟩ := ha.2 c hc x hx hU
    refine ⟨r • f, hf.mono ?_⟩
    rintro y ⟨w, L, hw, hf, hL, h⟩
    refine ⟨w, r • L, hw, hf.smul r, hL.const_smul r, ?_⟩
    have e := congrArg (r • ·) h
    simp only [smul_add, ← map_smul] at e
    simpa using e⟩

end FurtherTheory

end
