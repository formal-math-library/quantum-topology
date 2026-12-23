/-
Sobolev spaces of order one on domains of the plane, and on the strip with boundary conditions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sobolev spaces of order one on the strip

A map of class `W^{1,p}` is recorded together with its two weak partial derivatives, as an element
of `L^p` with values in `V × V × V`.  This makes first order differential operators act by
pointwise formulas.

## Main definitions

* `FloerAnalysis.HasWeakPartial U v f g`: `g` is the weak derivative of `f` along `v` in the
  interior of `U`.
* `FloerAnalysis.sobolevSpace U V p`: the space `W^{1,p}` of maps on `U` with values in `V`.
* `FloerAnalysis.stripBoundarySpace F₀ F₁ p`: the maps of class `W^{1,p}` on the strip with the
  values on the two edges in the given paths of subspaces.
-/

open scoped ContDiff ENNReal
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function `g` is a weak derivative of `f` along the vector `v` on the plane domain `U`: for
every smooth real function `w` with compact support inside the interior of `U`, the products
`w • g` and `(∂ᵥ w) • f` are integrable over `U` and integration by parts holds without boundary
term. -/
def HasWeakPartial [CompleteSpace V] (U : Set (ℝ × ℝ)) (v : ℝ × ℝ) (f g : ℝ × ℝ → V) : Prop :=
  ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ interior U →
    IntegrableOn (fun x => w x • g x) U ∧ IntegrableOn (fun x => fderiv ℝ w x v • f x) U ∧
      ∫ x in U, w x • g x = -∫ x in U, fderiv ℝ w x v • f x

variable [CompleteSpace V]

theorem HasWeakPartial.add {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g f' g' : ℝ × ℝ → V}
    (h : HasWeakPartial U v f g) (h' : HasWeakPartial U v f' g') :
    HasWeakPartial U v (f + f') (g + g') := by
  intro w hw hc hs
  obtain ⟨hg, hf, he⟩ := h w hw hc hs
  obtain ⟨hg', hf', he'⟩ := h' w hw hc hs
  simp only [Pi.add_apply, smul_add]
  refine ⟨hg.add hg', hf.add hf', ?_⟩
  rw [integral_add hg hg', integral_add hf hf', he, he', neg_add]

theorem HasWeakPartial.const_smul {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : HasWeakPartial U v f g) (c : ℝ) : HasWeakPartial U v (c • f) (c • g) := by
  intro w hw hc hs
  obtain ⟨hg, hf, he⟩ := h w hw hc hs
  simp only [Pi.smul_apply, smul_comm _ c]
  exact ⟨hg.smul c, hf.smul c, by rw [integral_smul, integral_smul, he, smul_neg]⟩

theorem HasWeakPartial.congr {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g f' g' : ℝ × ℝ → V}
    (h : HasWeakPartial U v f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : HasWeakPartial U v f' g' := by
  intro w hw hc hs
  obtain ⟨h₁, h₂, he⟩ := h w hw hc hs
  have e₁ : (fun x => w x • g x) =ᵐ[volume.restrict U] fun x => w x • g' x :=
    hg.mono fun x hx => by simp only [hx]
  have e₂ : (fun x => fderiv ℝ w x v • f x) =ᵐ[volume.restrict U]
      fun x => fderiv ℝ w x v • f' x := hf.mono fun x hx => by simp only [hx]
  refine ⟨h₁.congr e₁, h₂.congr e₂, ?_⟩
  rw [← integral_congr_ae e₁, ← integral_congr_ae e₂, he]

theorem hasWeakPartial_zero (U : Set (ℝ × ℝ)) (v : ℝ × ℝ) :
    HasWeakPartial U v (0 : ℝ × ℝ → V) 0 := by
  intro w _ _ _
  simp

variable (V) in
/-- The Sobolev space `W^{1,p}` of maps on the plane domain `U` with values in `V`: the classes
`ξ` in `L^p` with values in `V × V × V` whose second component is a weak derivative of the first
in the direction of the first coordinate and whose third one is one in the direction of the second
coordinate.  The first component is the map, the other two its partial derivatives, which are
kept as data.

See more: standard ; ozsvath-szabo-holomorphic-disks p.27 ; ozsvath-szabo-holomorphic-disks p.21
Convention: order one, no weight (`δ = 0`, as on pp. 21, 27), trivial bundle `V`, flat connection; test functions live in the interior of `U`, meant open up to a null set, as the closed strip (else only the interior is constrained); norm: `L^p` of the max of map and partials, an equivalent one. -/
def sobolevSpace (U : Set (ℝ × ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (V × V × V) p (volume.restrict U)) where
  carrier := {ξ | HasWeakPartial U (1, 0) (fun x => (ξ x).1) (fun x => (ξ x).2.1) ∧
    HasWeakPartial U (0, 1) (fun x => (ξ x).1) (fun x => (ξ x).2.2)}
  add_mem' {ξ η} hξ hη := by
    have h := Lp.coeFn_add ξ η
    refine ⟨(hξ.1.add hη.1).congr ?_ ?_, (hξ.2.add hη.2).congr ?_ ?_⟩ <;>
    · filter_upwards [h] with x hx
      rw [hx]
      rfl
  zero_mem' := by
    have h := Lp.coeFn_zero (V × V × V) p (volume.restrict U)
    refine ⟨(hasWeakPartial_zero U _).congr ?_ ?_, (hasWeakPartial_zero U _).congr ?_ ?_⟩ <;>
    · filter_upwards [h] with x hx
      rw [hx]
      rfl
  smul_mem' c ξ hξ := by
    have h := Lp.coeFn_smul c ξ
    refine ⟨(hξ.1.const_smul c).congr ?_ ?_, (hξ.2.const_smul c).congr ?_ ?_⟩ <;>
    · filter_upwards [h] with x hx
      rw [hx]
      rfl

/-- The space of maps of class `W^{1,p}` on the strip `[0, 1] × ℝ`, in the coordinates `(s, t)`,
with `ξ (0, t)` in `F₀ t` and `ξ (1, t)` in `F₁ t` for every `t`: the elements of the Sobolev
space with a representative continuous on the closed strip whose values on the two edges lie in
these subspaces.  Such a representative is unique on the strip.

See more: ozsvath-szabo-holomorphic-disks p.27 ; ozsvath-szabo-holomorphic-disks p.21
Convention: `F₀` is the condition at `s = 0`, `F₁` at `s = 1` (p. 27 numbers the other way), any families of subspaces; no weight; edge values: of the representative continuous on the closed strip, which exists for `2 < p`; for `p ≤ 2`, not in the source, only maps with one belong; p. 27's `∂f = 0` left out. -/
def stripBoundarySpace (F₀ F₁ : ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) where
  carrier := {ξ | ξ ∈ sobolevSpace V (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p ∧ ∃ u : ℝ × ℝ → V, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
    (fun x => (ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u ∧
    ∀ t : ℝ, u (0, t) ∈ F₀ t ∧ u (1, t) ∈ F₁ t}
  add_mem' {ξ η} := by
    rintro ⟨hξ, u, hu, he, hb⟩ ⟨hη, u', hu', he', hb'⟩
    refine ⟨add_mem hξ hη, u + u', hu.add hu', ?_,
      fun t => ⟨add_mem (hb t).1 (hb' t).1, add_mem (hb t).2 (hb' t).2⟩⟩
    filter_upwards [Lp.coeFn_add ξ η, he, he'] with x hx h₁ h₂
    rw [hx]
    simp [h₁, h₂]
  zero_mem' := by
    refine ⟨zero_mem _, 0, continuousOn_const, ?_, fun t => ⟨zero_mem _, zero_mem _⟩⟩
    filter_upwards [Lp.coeFn_zero (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))] with x hx
    rw [hx]
    rfl
  smul_mem' c ξ := by
    rintro ⟨hξ, u, hu, he, hb⟩
    refine ⟨Submodule.smul_mem _ c hξ, c • u, hu.const_smul c, ?_,
      fun t => ⟨Submodule.smul_mem _ c (hb t).1, Submodule.smul_mem _ c (hb t).2⟩⟩
    filter_upwards [Lp.coeFn_smul c ξ, he] with x hx h₁
    rw [hx]
    simp [h₁]

end FloerAnalysis
