/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Decomposition

/-!
# Recognising the classes of the corner arcs

Let the elements `C b ε` contain in their orbits the classes of all arcs around the cusp which
`b` leaves, let `C b 1` be the class of a diagram with the states `+` and the totals `v b`, with
the excesses `2` in the fan and `0` elsewhere, and `C b (-1)` a right inverse of `C b 1`, up to
units.  If the products of such a diagram with the `C b 1` are such diagrams up to units and
products with them bring every element into the span of their classes, the elements are corner
classes: by the additivity of the totals multiplication by `C b 1` shifts the totals by `v b`.

## Main statements

* `Skein.IsCornerClasses.of_mul_isPlusDiagram`.
-/

universe u t

open scoped Manifold ContDiff
open Set Function MulAction Surface Surface.IdealRealization Surface.ClosurePattern
  Skein.MullerSmoothing Skein.CornerFamily

noncomputable section

namespace Skein.IsCornerClasses

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ f k, side f k = e} {R : Type*} [CommRing R]
  [Nontrivial R] {r : Rˣ} {v : BoundarySide side → E → ℤ}
  {C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r}

/-- **Recognising the classes of the corner arcs.** -/
theorem of_mul_isPlusDiagram
    (excess : ∀ b d, (d ∈ cuspCorners hs.out b → cornerExcess side (v b) d = 2) ∧
      (d ∉ cuspCorners hs.out b → cornerExcess side (v b) d = 0))
    (mem_orbit : ∀ (b : BoundarySide side) (ε : ℤˣ) (g : ℝ → IdealRealization side) (η : ℝ → ℝ)
      (ρ : ℝ), 0 < ρ → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) x ≠ 0) →
      (∀ x ∈ Icc (0 : ℝ) 1,
        (g x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ x = 0 ∨ x = 1)) →
      InjOn g (Icc 0 1) → ContDiffOn ℝ ∞ η (Icc 0 1) →
      ∀ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand g η ρ),
      (∃ d, IsAroundCusp b (IdealTriangulation.arcEnd (fun _ : Fin 1 => g) (0, d))) →
        reducedClass r (arcTangle h ε ε) ∈ orbit Rˣ (C b ε))
    (plus : ∀ b, ∃ z, HasPlusType hsurj r z (v b) ∧ C b 1 ∈ orbit Rˣ z)
    (inverse : ∀ b, C b 1 * C b (-1) ∈ orbit Rˣ 1)
    (mul : ∀ b (D : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)), IsPlusDiagram D →
      (∃ D', IsPlusDiagram D' ∧ C b 1 * reducedClass r D ∈ orbit Rˣ (reducedClass r D')) ∧
      ∃ D', IsPlusDiagram D' ∧ reducedClass r D * C b 1 ∈ orbit Rˣ (reducedClass r D'))
    (absorb : ∀ a : ReducedStatedSkein (orientation (side := side)) R r,
      ∃ L : List (BoundarySide side), a * (L.map fun b => C b 1).prod ∈ Submodule.span R
        {z | ∃ D, IsPlusDiagram D ∧ reducedClass r D = z}) :
    IsCornerClasses hsurj r v C := by
  have hone : plusClass hsurj r (0 : E → ℤ) = 1 := hasPlusType_one.eq_plusClass.symm
  have hdiag : ∀ {ν : E → ℤ}, ν ∈ plusTypes hsurj r →
      ∃ D, IsPlusDiagram D ∧ plusClass hsurj r ν = reducedClass r D := fun hν => by
    obtain ⟨D, -, -, hD, hz, -⟩ := hasPlusType_plusClass hν
    exact ⟨D, hD, hz⟩
  -- the product of two classes determines its type
  have key : ∀ {x y z : ReducedStatedSkein (orientation (side := side)) R r} {a b : E → ℤ}
      {D : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}, HasPlusType hsurj r x a →
      HasPlusType hsurj r y b → IsPlusDiagram D → z = x * y →
      z ∈ orbit Rˣ (reducedClass r D) →
      a + b ∈ plusTypes hsurj r ∧ z ∈ orbit Rˣ (plusClass hsurj r (a + b)) := by
    rintro x y z a b D hx hy hD rfl hz
    obtain ⟨c, hc⟩ := hD.exists_hasPlusType (hsurj := hsurj) (r := r)
    obtain rfl := hx.eq_add_of_mul_mem_orbit hy hc hz
    exact ⟨⟨_, hc⟩, hc.eq_plusClass ▸ hz⟩
  have shift : ∀ b, ∀ ν ∈ plusTypes hsurj r, ν + v b ∈ plusTypes hsurj r ∧
      C b 1 * plusClass hsurj r ν ∈ orbit Rˣ (plusClass hsurj r (ν + v b)) ∧
      plusClass hsurj r ν * C b 1 ∈ orbit Rˣ (plusClass hsurj r (ν + v b)) := by
    intro b ν hν
    obtain ⟨z, hz, hCz⟩ := plus b
    obtain ⟨D, hD, hDν⟩ := hdiag hν
    obtain ⟨⟨D₁, hD₁, h₁⟩, D₂, hD₂, h₂⟩ := mul b D hD
    rw [← hDν] at h₁ h₂
    obtain ⟨ha, hb⟩ := key hz (hasPlusType_plusClass hν) hD₁ rfl
      (mem_orbit_trans (mul_right_mem_orbit _ (mem_orbit_symm.1 hCz)) h₁)
    obtain ⟨-, hb'⟩ := key (hasPlusType_plusClass hν) hz hD₂ rfl
      (mem_orbit_trans (mul_left_mem_orbit _ (mem_orbit_symm.1 hCz)) h₂)
    rw [add_comm] at ha hb
    exact ⟨ha, mem_orbit_trans (mul_right_mem_orbit _ hCz) hb,
      mem_orbit_trans (mul_left_mem_orbit _ hCz) hb'⟩
  exact {
    excess_eq_two := fun b d hd => (excess b d).1 hd
    excess_eq_zero := fun b d hd => (excess b d).2 hd
    mem_orbit := mem_orbit
    isCornerFamily := {
      add_mem := fun b ν hν => (shift b ν hν).1
      cp_mul := fun b ν hν => (shift b ν hν).2.1
      mul_cp := fun b ν hν => (shift b ν hν).2.2
      cp_mul_cm := inverse
      zero_mem := ⟨1, hasPlusType_one⟩
      eq_one := hone
      linearIndependent := linearIndependent_plusClass
      exists_mul_mem := fun a => by
        obtain ⟨L, hL⟩ := absorb a
        refine ⟨L, Submodule.span_mono ?_ hL⟩
        rintro z ⟨D, hD, rfl⟩
        obtain ⟨ν, hν⟩ := hD.exists_hasPlusType (hsurj := hsurj) (r := r)
        exact ⟨ν, ⟨_, hν⟩, hν.eq_plusClass.symm⟩ } }

end Skein.IsCornerClasses
