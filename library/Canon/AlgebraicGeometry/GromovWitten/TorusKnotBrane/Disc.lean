/-
The deformations and obstructions of the invariant discs of a torus-knot brane.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneRotation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Deformations of the invariant discs

The discs `f(t) = (t^(Qμ), t^(Pμ), 0)`, `|t| ≤ 1`, of the resolved conifold `X` have their boundary
on the brane `L`, and the circle carries them to themselves, turning them.  The deformations and
the obstructions of the map `f` are the cohomology groups `H⁰` and `H¹` of the sheaf of the
holomorphic sections of `f^*TX` whose boundary values are tangent to `L`.  They are computed with
the cover of the disc by its interior `|t| < 1` and the punctured disc `0 < |t| ≤ 1`, and the circle
acts on them.

## Main definitions

* `GromovWitten.TorusKnotBrane.discH0`: the group `H⁰`, the infinitesimal deformations of `f`.
* `GromovWitten.TorusKnotBrane.discH1`: the group `H¹`, the obstructions of `f`.
* `GromovWitten.TorusKnotBrane.movingEuler`: the Euler class of the moving part.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Metric

/-- The interior of the punctured disc, where the two sets of the cover meet. -/
def puncturedDisc : Set ℂ :=
  ball 0 1 \ {0}

/-- The circle preserves the punctured disc. -/
theorem mul_mem_puncturedDisc (c : Circle) {t : ℂ} :
    c * t ∈ puncturedDisc ↔ t ∈ puncturedDisc := by
  simp [puncturedDisc, Circle.norm_coe]

/-- The holomorphic sections of `f^*TX` over the intersection of the cover, as functions on `ℂ` that
vanish elsewhere. -/
def puncturedSections : Submodule ℝ (ℂ → Fin 3 → ℂ) where
  carrier := {s | DifferentiableOn ℂ s puncturedDisc ∧ ∀ t ∉ puncturedDisc, s t = 0}
  add_mem' hs ht := ⟨hs.1.add ht.1, fun t h => by rw [Pi.add_apply, hs.2 t h, ht.2 t h, add_zero]⟩
  zero_mem' := ⟨differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' a s hs := ⟨hs.1.const_smul a, fun t h => by rw [Pi.smul_apply, hs.2 t h, smul_zero]⟩

/-- The circle acts holomorphically. -/
theorem differentiable_rotation (P Q : ℕ) (c : Circle) : Differentiable ℂ (rotation P Q c) :=
  differentiable_pi.2 fun i =>
    (differentiable_apply i).const_smul (c ^ (![Q, P, -(P + Q)] : Fin 3 → ℤ) i)

/-- The circle acts on the sections along the disc `f` of winding `μ`: when `c` turns the disc,
`c^μ` turns the chart. -/
def sectionRotation (P Q μ : ℕ) : Representation ℝ Circle puncturedSections where
  toFun c :=
    { toFun := fun s => ⟨fun t => rotation P Q (c ^ μ) (s.1 ((c⁻¹ : Circle) * t)),
        (differentiable_rotation P Q (c ^ μ)).comp_differentiableOn
          (s.2.1.comp (differentiable_id.const_mul _).differentiableOn fun _ =>
            (mul_mem_puncturedDisc c⁻¹).2), fun t ht => by
          have h := s.2.2 _ (mt (mul_mem_puncturedDisc c⁻¹).1 ht)
          exact funext fun i => (congrArg _ (congrFun h i)).trans (smul_zero _)⟩
      map_add' := fun s t => by
        ext z i
        exact smul_add (M := Circle) _ (s.1 ((c⁻¹ : Circle) * z) i) _
      map_smul' := fun a s => by
        ext z i
        exact smul_comm (M := Circle) _ a (s.1 ((c⁻¹ : Circle) * z) i) }
  map_one' := by
    ext s z i
    simp [rotation]
  map_mul' a b := by
    ext s z i
    simp [rotation, mul_pow, mul_zpow, mul_smul, mul_assoc]

/-- The sections that extend to the interior of the disc. -/
def interiorSections (P Q μ : ℕ) : Subrepresentation (sectionRotation P Q μ) where
  toSubmodule :=
    { carrier := {s | ∃ F : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        Set.EqOn s.1 F puncturedDisc}
      add_mem' := fun ⟨F, hF, hs⟩ ⟨G, hG, ht⟩ => ⟨F + G, hF.add hG, fun t h =>
        congrArg₂ (· + ·) (hs h) (ht h)⟩
      zero_mem' := ⟨0, differentiableOn_const 0, Set.eqOn_refl _ _⟩
      smul_mem' := fun a _ ⟨F, hF, hs⟩ => ⟨a • F, hF.const_smul a, fun t h =>
        congrArg (a • ·) (hs h)⟩ }
  apply_mem_toSubmodule c s := fun ⟨F, hF, hs⟩ =>
    ⟨fun t => rotation P Q (c ^ μ) (F ((c⁻¹ : Circle) * t)),
      (differentiable_rotation P Q (c ^ μ)).comp_differentiableOn
        (hF.comp (differentiable_id.const_mul _).differentiableOn fun t => by
          simp [Circle.norm_coe]),
      fun t ht => congrArg (rotation P Q (c ^ μ)) (hs ((mul_mem_puncturedDisc c⁻¹).2 ht))⟩

/-- The sections that extend to the boundary of the disc, where they are tangent to the brane. -/
def boundarySections (P Q : ℕ) (ε : ℝ) (μ : ℕ) : Subrepresentation (sectionRotation P Q μ) where
  toSubmodule :=
    { carrier := {s | ∃ F : ℂ → Fin 3 → ℂ, ContinuousOn F (closedBall 0 1 \ {0}) ∧
        Set.EqOn s.1 F puncturedDisc ∧
          ∀ z : Circle, F z ∈ braneTangent P Q ε (discMap P Q μ z)}
      add_mem' := fun ⟨F, hF, hs, hf⟩ ⟨G, hG, ht, hg⟩ =>
        ⟨F + G, hF.add hG, fun t h => congrArg₂ (· + ·) (hs h) (ht h),
          fun z => Submodule.add_mem _ (hf z) (hg z)⟩
      zero_mem' := ⟨0, continuousOn_const, Set.eqOn_refl _ _, fun _ => Submodule.zero_mem _⟩
      smul_mem' := fun a _ ⟨F, hF, hs, hf⟩ =>
        ⟨a • F, hF.const_smul a, fun t h => congrArg (a • ·) (hs h),
          fun z => Submodule.smul_mem _ a (hf z)⟩ }
  apply_mem_toSubmodule c s := fun ⟨F, hF, hs, hf⟩ =>
    ⟨fun t => rotation P Q (c ^ μ) (F ((c⁻¹ : Circle) * t)),
      (differentiable_rotation P Q (c ^ μ)).continuous.comp_continuousOn
        (hF.comp (continuous_id.const_mul _).continuousOn fun t => by
          simp +contextual [Circle.norm_coe]),
      fun t ht => congrArg (rotation P Q (c ^ μ)) (hs ((mul_mem_puncturedDisc c⁻¹).2 ht)),
      fun z => by
        have h := rotation_mem_tangent (c ^ μ) (hf (c⁻¹ * z))
        rw [rotation_discMap, ← Circle.coe_mul, mul_inv_cancel_left] at h
        exact h⟩

/-- The **cohomology group** `H⁰(Δ, 𝒯)` of the disc `f(t) = (t^(Qμ), t^(Pμ), 0)`, `|t| ≤ 1`, with
its boundary on the brane, a representation of the circle.  Here `𝒯` is the sheaf of the holomorphic
sections of `f^*TX` with boundary values tangent to the brane, and the elements of the group are the
sections over the overlap of the cover that extend to both of its sets.  They are the infinitesimal
deformations of the map `f`; those that come from automorphisms of the disc are not divided out.  By
restriction it corresponds to the sections over the whole closed disc that are continuous,
holomorphic in the interior and tangent to the brane on the boundary
(`GromovWitten.TorusKnotBrane.exists_discSections_equiv_discH0`).

See more: dsv-large-n-duality p.41
See more: dsv-large-n-duality p.40
See more: dsv-large-n-duality p.46
Convention: with the circle action of p.46; `f` is the `μ`-fold cover of the page's disc, and when `c` turns it, `c^μ` turns the chart; a section over the overlap is `0` elsewhere; boundary values are continuous; meant for `ε > 0`, `μ ≥ 1` and coprime positive `P`, `Q`. -/
def discH0 (P Q : ℕ) (ε : ℝ) (μ : ℕ) : Rep ℝ Circle :=
  .of (X := (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toSubmodule)
    (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toRepresentation

/-- The **cohomology group** `H¹(Δ, 𝒯)` of the disc `f(t) = (t^(Qμ), t^(Pμ), 0)`, `|t| ≤ 1`, with
its boundary on the brane, a representation of the circle.  Here `𝒯` is the sheaf of the holomorphic
sections of `f^*TX` with boundary values tangent to the brane, and the group consists of the
sections over the overlap of the cover modulo the sums of sections that extend to one of its sets.
They are the obstructions to deforming the map `f`.  Every class is that of exactly one section
`∑ γₙ tⁿ ∂_ζ` with `-min P Q * μ < n < 0`, where `ζ` is the third coordinate
(`GromovWitten.TorusKnotBrane.existsUnique_discH1_mk`).

See more: dsv-large-n-duality p.46
See more: dsv-large-n-duality p.43
See more: dsv-large-n-duality p.41
Convention: with the circle action of p.46; `f` is the `μ`-fold cover of the page's disc, and when `c` turns it, `c^μ` turns the chart; a section over the overlap is `0` elsewhere; boundary values are continuous; meant for `ε > 0`, `μ ≥ 1` and coprime positive `P`, `Q`. -/
def discH1 (P Q : ℕ) (ε : ℝ) (μ : ℕ) : Rep ℝ Circle :=
  .of ((sectionRotation P Q μ).quotient
    (interiorSections P Q μ ⊔ boundarySections P Q ε μ).toSubmodule
    (interiorSections P Q μ ⊔ boundarySections P Q ε μ).apply_mem_toSubmodule)

/-- The vectors of weight `±k` of a real representation of the circle. -/
def weightPart {V : Type*} [AddCommMonoid V] [Module ℝ V] (ρ : Representation ℝ Circle V)
    (k : ℕ) : Submodule ℝ V where
  carrier := {v | ∀ c : Circle, ρ c v + ρ c⁻¹ v = (2 * ((c : ℂ) ^ k).re) • v}
  add_mem' := fun hv hw c => by
    rw [map_add, map_add, smul_add, ← hv c, ← hw c, add_add_add_comm]
  zero_mem' := fun c => by simp
  smul_mem' := fun a v hv c => by rw [map_smul, map_smul, ← smul_add, hv c, smul_comm]

/-- The Euler class, up to its sign, of the moving part of a real representation of the circle: the
product of its weights `k > 0`, the weight `1` being `w`. -/
def movingEuler {V K : Type*} [AddCommMonoid V] [Module ℝ V] [Field K]
    (ρ : Representation ℝ Circle V) (w : K) : K :=
  ∏ᶠ k : ℕ, ((k + 1) * w) ^ (Module.finrank ℝ (weightPart ρ (k + 1)) / 2)

end GromovWitten.TorusKnotBrane
