/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Absorb
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCuspArch
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Classes
import Canon.Bridge.Proofs.MullerBasisProof.Corners.CornerMul
import Canon.Bridge.Proofs.MullerBasisProof.Corners.SingleArc
import Canon.Lemmas.Skein.MullerBasisProof.Corners.InverseArcs

/-!
# The classes of the arcs around the cusps exist

At every cusp which a boundary side leaves the class of a band over the standard curve of a chart
with the states `+` and that of its inverse with the states `-` are corner classes.

## Main statements

* `Skein.exists_isCornerClasses`.
-/

universe u t

open scoped Manifold ContDiff
open Set Function MulAction Surface Surface.IdealRealization Surface.ClosurePattern
  Skein.CornerFamily Skein.PuncturedHalfPlane

noncomputable section

namespace Skein

variable {F : Type u} {E : Type t} [Finite F] [Nonempty F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- The standard curve of an oriented chart at a cusp is around the cusp. -/
theorem exists_isAroundCusp_arch (hsurj : ∀ e, ∃ f k, side f k = e) {b : BoundarySide side}
    {c : ℝ} {ψ : EuclideanHalfSpace 2 → IdealRealization side}
    (hψ : IsCuspCorner b.1.1 b.1.2 c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd
      (fun _ : Fin 1 => fun t => ψ (arch (fun t => 2 * t - 1) t)) (0, d)) :=
  ⟨false, hψ.isAroundCusp hc hc' hsurj (z := arch (fun t => 2 * t - 1))
    (contMDiffOn_arch (by fun_prop)).continuousOn (fun t _ => arch_ne_zero t) one_pos one_pos
    arch_zero_eq_halfPlanePt arch_one_eq_halfPlanePt fun t _ => by simp [IdealTriangulation.arcEnd]⟩

/-- **The classes of the arcs around the cusps exist.** -/
theorem exists_isCornerClasses (hsurj : ∀ e, ∃ f k, side f k = e) {R : Type*} [CommRing R]
    [Nontrivial R] (r : Rˣ) :
    ∃ (v : BoundarySide side → E → ℤ)
      (C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r),
      IsCornerClasses hsurj r v C := by
  classical
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  choose ψ c η z s s' η' hU hN hψ hsm hs0 hz hzi hinv using fun b =>
    exists_cornerArc_mul_mem_orbit_one hsurj b R r
  choose v hv using fun b => exists_cuspArc_totals hsurj (R := R) r b
  set C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r :=
    fun b ε => if ε = 1 then reducedClass r (arcTangle (hU b) 1 1)
      else reducedClass r (arcTangle (hN b) (-1) (-1)) with hC
  have hC1 : ∀ b, C b 1 = reducedClass r (arcTangle (hU b) 1 1) := fun b => if_pos rfl
  have hC2 : ∀ b, C b (-1) = reducedClass r (arcTangle (hN b) (-1) (-1)) := fun b =>
    if_neg (by decide)
  have harch : ∀ {b : BoundarySide side} {c₁ : ℝ}
      {ψ₁ : EuclideanHalfSpace 2 → IdealRealization side} {η₁ : ℝ → ℝ} {ρ₁ : ℝ},
      0 < c₁ → c₁ ≤ 1 / 16 → IsCuspCorner b.1.1 b.1.2 c₁ ψ₁ →
      IsOrientedCorner (orientation (side := side)) ψ₁ →
      ∀ h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand (fun t => ψ₁ (arch (fun t => 2 * t - 1) t)) η₁ ρ₁),
      reducedClass r (arcTangle h₁ 1 1) ∈ orbit Rˣ (C b 1) := by
    intro b c₁ ψ₁ η₁ ρ₁ hc hc' hcusp hor h₁
    rw [hC1]
    exact arcTangle_mem_orbit_of_isAroundCusp hsurj r b 1 h₁ (hU b) hor.injOn_arch
      (hψ b).2.2.2.injOn_arch (exists_isAroundCusp_arch hsurj hcusp hc hc')
      (exists_isAroundCusp_arch hsurj (hψ b).2.2.1 (hψ b).1 (hψ b).2.1)
  have haroundN : ∀ b, ∃ d, IsAroundCusp b (IdealTriangulation.arcEnd
      (fun _ : Fin 1 => fun t => ψ b (z b t)) (0, d)) := fun b =>
    ⟨false, (hψ b).2.2.1.isAroundCusp (hψ b).1 (hψ b).2.1 hsurj (hz b).1.continuousOn
      (fun t _ => (hz b).2.2.1 t) (hs0 b).1 (hs0 b).2.1 (hs0 b).2.2.1 (hs0 b).2.2.2
      fun t _ => by simp [IdealTriangulation.arcEnd]⟩
  refine ⟨v, C, IsCornerClasses.of_mul_isPlusDiagram (fun b d => (hv b).1 d)
    (fun b ε g η₁ ρ₁ hρ hg hne hbd hinj hη₁ h hb => ?_) (fun b => ?_)
    (fun b => by rw [hC1, hC2]; exact hinv b) (fun b D hD => ?_) fun a => ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [hC1]
      exact arcTangle_mem_orbit_of_isAroundCusp hsurj r b 1 h (hU b) hinj
        (hψ b).2.2.2.injOn_arch hb
        (exists_isAroundCusp_arch hsurj (hψ b).2.2.1 (hψ b).1 (hψ b).2.1)
    · rw [hC2]
      exact arcTangle_mem_orbit_of_isAroundCusp hsurj r b (-1) h (hN b) hinj
        (hzi b) hb (haroundN b)
  · rw [hC1]
    exact (hv b).2 (hU b) (hψ b).2.2.2.injOn_arch
      (exists_isAroundCusp_arch hsurj (hψ b).2.2.1 (hψ b).1 (hψ b).2.1)
  · obtain ⟨δ, hδ, hmul⟩ :=
      StatedSkein.exists_cornerBand_mul_mem_orbit hsurj R r D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
    obtain ⟨ψ₁, c₁, hc₁, hc₁', hlt, hcusp, -⟩ := exists_isCuspCorner_of_isBoundaryEdge hsurj
      (isBoundaryEdge_ofSide_side hsurj b) (t₀ := δ * (Real.pi / 4)) (by positivity)
    have hor := hcusp.isOrientedCorner hsurj b.2 hc₁ hc₁'
    have hu := mem_orbit_symm.1 (harch hc₁ hc₁' hcusp hor hor.isTangleParam_arch)
    have hle : c₁ ≤ δ := le_of_mul_le_mul_right hlt.le (by positivity)
    obtain ⟨D₁, a1, a2, a3, a4, h1⟩ := hmul b c₁ ψ₁ hc₁ hle hcusp _ (1 / 4) (by norm_num)
      contDiffOn_id hor.isTangleParam_arch true
    obtain ⟨D₂, b1, b2, b3, b4, h2⟩ := hmul b c₁ ψ₁ hc₁ hle hcusp _ (1 / 4) (by norm_num)
      contDiffOn_id hor.isTangleParam_arch false
    have h1' := ofStatedSkein_mem_orbit h1
    have h2' := ofStatedSkein_mem_orbit h2
    simp only [cond_true, cond_false, map_mul] at h1' h2'
    exact ⟨⟨D₁, ⟨a1, a2, a3, a4⟩, mem_orbit_trans (mul_right_mem_orbit _ hu) h1'⟩,
      ⟨D₂, ⟨b1, b2, b3, b4⟩, mem_orbit_trans (mul_left_mem_orbit _ hu) h2'⟩⟩
  · obtain ⟨L, hL, hspan⟩ :=
      ReducedStatedSkein.exists_cornerBand_list_mul_prod_mem_span hsurj r a
    have key : ∀ L : List (ReducedStatedSkein (orientation (side := side)) R r),
        (∀ u ∈ L, ∃ b, u ∈ orbit Rˣ (C b 1)) →
        ∃ L' : List (BoundarySide side), L.prod ∈ orbit Rˣ (L'.map fun b => C b 1).prod := by
      intro L hL
      induction L with
      | nil => exact ⟨[], mem_orbit_self _⟩
      | cons u L ih =>
        obtain ⟨b, hb⟩ := hL u List.mem_cons_self
        obtain ⟨L', hL'⟩ := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        exact ⟨b :: L', by
          simp only [List.prod_cons, List.map_cons]
          exact orbit_mul_orbit hb hL'⟩
    obtain ⟨L', hL'⟩ := key L fun u hu => by
      obtain ⟨b, ψ₁, c₁, hor, T, hc, hc', hcusp, -, ⟨-, rfl⟩ | ⟨-, rfl⟩, rfl⟩ := hL u hu
      exacts [⟨b, harch hc hc' hcusp hor _⟩, ⟨b, harch hc hc' hcusp hor _⟩]
    refine ⟨L', ?_⟩
    obtain ⟨w, hw⟩ := mul_left_mem_orbit a (mem_orbit_symm.1 hL')
    rw [← show w • (a * L.prod) = _ from hw, Units.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ hspan)
    rintro _ ⟨X, x1, x2, x3, x4, rfl⟩
    exact ⟨X, ⟨x1, x2, x3, x4⟩, rfl⟩

end Skein
