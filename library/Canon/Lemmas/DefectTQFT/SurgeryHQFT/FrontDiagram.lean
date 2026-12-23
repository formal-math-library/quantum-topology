/-
Diagrams over planar drawings.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.PlanarProjection

/-!
# Diagrams over a planar drawing

Curves in space over the curves of a planar drawing, in the plane of the centres and parallel to
it at the ends and framed on the side of the viewer, form a diagram with the squares of the
drawing.

## Main results

* `RibbonGraphB.Diagram.exists_over_planar`: the diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {G : RibbonGraphB}

/-- **Curves over a planar drawing form a diagram.** -/
theorem exists_over_planar {P : PlanarCurves G} {col : G.Colouring C} (hP : P.IsGood col A B)
    (hA : A.IsCentred) (hB : B.IsCentred) (γ ν : Fin G.ribbons → ℝ → ℝ × ℝ × ℝ)
    (hγ : ∀ r, ContDiff ℝ ∞ (γ r)) (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (hproj : ∀ r s, (γ r s).2 = P.curve r s)
    (hdepth : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (γ r s).1 ∈ Ioo (0 : ℝ) 1)
    (hfront : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (ν r s).1 = 1 ∧
      0 < viewerPart (deriv (γ r) s) (ν r s))
    (hleg : ∀ c top, ∀ b ∈ G.legs c top,
      (γ b.1 (level b.2)).1 = 1 / 2 ∧ (deriv (γ b.1) (level b.2)).1 = 0)
    (hfree : ∀ b, G.IsFree b → ∀ᶠ s in 𝓝[Icc 0 1] (level b.2),
      (γ b.1 s).1 = 1 / 2 ∧ ν b.1 s = (1, 0, 0)) :
    ∃ D : Diagram A B, D.shape =
      Shape.mk G col (fun r => γ r) (fun r => ν r) (fun c q => (1 / 2, P.square c q)) := by
  obtain ⟨D₀, hD₀⟩ := hP.exists_diagram hA hB
  let E := D₀.ofShape _ hD₀
  have hderiv : ∀ r s, (deriv (γ r) s).2 = deriv (P.curve r) s := fun r s => by
    have h := hasFDerivAt_snd.comp_hasDerivAt s ((hγ r).differentiable (by simp) s).hasDerivAt
    rw [← funext (hproj r)]
    exact h.deriv.symm
  have hfd := fun c => PlanarCurves.fderiv_square P (hP.contDiff_across c)
  have hcent : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
    intro top a ha
    cases top
    · exact hA a ha
    · exact hB a ha
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hend : ∀ b, G.IsFree b → γ b.1 (level b.2) = (1 / 2, P.curve b.1 (level b.2)) := fun b hb =>
    Prod.ext ((hfree b hb).self_of_nhdsWithin (hlev _)).1 (hproj _ _)
  refine ⟨{
    graph := G
    colouring := col
    strand := γ
    framing := ν
    plaque := fun c q => (1 / 2, P.square c q)
    boundary_covered := fun top a ha => ?_
    plaque_upward := E.plaque_upward
    strand_contDiff := hγ
    framing_contDiff := hν
    plaque_contDiff := E.plaque_contDiff
    framing_independent := fun r s hs => ?_
    plaque_immersion := E.plaque_immersion
    annular_periodic := fun r hr => by simp [hP.annular r] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    plaque_injective := E.plaque_injective
    strand_plaque := fun r c s q hs hq e => ?_
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs hf => ?_
    plaque_mem_openCube := E.plaque_mem_openCube
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨b, hb, e⟩ := hP.covered top a ha
    refine ⟨b, hb, ?_⟩
    rw [hend b hb, e, (hcent top a ha).1]
  · obtain ⟨-, h⟩ := hfront r s hs
    exact linearIndependent_of_viewerPart (by rw [hderiv]; exact hP.regular r s hs) h.ne'
  · have e2 := congrArg Prod.snd e
    rw [hproj, hproj] at e2
    obtain ⟨rfl, rfl⟩ := hP.injective r r' s hs s' hs' e2
    exact ⟨rfl, Or.inl rfl⟩
  · have e2 := congrArg Prod.snd e
    rw [hproj] at e2
    exact hP.avoids r c s hs q hq e2
  · obtain ⟨xs, h1, h2, h3⟩ := hP.attached c top
    refine ⟨xs, h1, h2, ?_⟩
    have h4 := List.forall₂_iff_get.1 h3
    refine List.forall₂_iff_get.2 ⟨h4.1, fun i hi hi' => ?_⟩
    obtain ⟨hpt, hout⟩ := h4.2 i hi hi'
    obtain ⟨hx₀, hx₁⟩ := hleg c top _ (List.get_mem _ _)
    set b := (G.legs c top).get ⟨i, hi⟩
    set x := xs.get ⟨i, hi'⟩
    have hq : (x, level top) ∈ unitSquare :=
      ⟨⟨(h2 x (List.get_mem _ _)).1.le, (h2 x (List.get_mem _ _)).2.le⟩, hlev _⟩
    have hg := (hP.across_increases c _ hq).ne'
    have hh := (hP.high_pos c).ne'
    refine ⟨Prod.ext hx₀ ((hproj _ _).trans hpt), ?_, ?_⟩
    · set d := deriv (P.curve b.1) (level b.2)
      set β := outward top * (-outward b.2 * d.2) / P.high c with hβ
      set g₁ := fderiv ℝ (P.across c) (x, level top) (1, 0)
      set g₂ := fderiv ℝ (P.across c) (x, level top) (0, 1)
      refine ⟨(-outward b.2 * d.1 - β * outward top * g₂) / g₁, β,
        div_pos hout (hP.high_pos c), ?_⟩
      rw [hfd, hfd, show deriv (γ b.1) (level b.2) = (0, d) from Prod.ext hx₁ (hderiv _ _)]
      have hsq : ∀ e : Bool, outward e * outward e = 1 := fun e => by cases e <;> simp [outward]
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · simp
        field_simp
        ring
      · simp [hβ]
        field_simp
        linear_combination (outward b.2 * d.2) * hsq top
    · rw [hfd, hfd]
      have h := (hfront b.1 (level b.2) (hlev _)).1
      simp [det3, h]
      exact mul_pos (hP.across_increases c _ hq) (hP.high_pos c)
  · have h := hP.mem r s hs hf
    rw [← hproj] at h
    exact ⟨⟨hdepth r s hs, h.1⟩, h.2⟩
  · obtain ⟨top, a, ha, hcol, hdir, hpt, hev⟩ := hP.free b hb
    obtain ⟨h1, h2⟩ := hcent top a ha
    have hn := ((hfree b hb).self_of_nhdsWithin (hlev _)).2
    refine ⟨top, a, ha, hcol, hdir, ?_, ?_, ?_⟩
    · rw [hend b hb, hpt, h1]
    · rw [hn, h2]
    · filter_upwards [hev, hfree b hb] with s hs hs'
      exact ⟨hs'.1.trans h1.symm, by rw [hproj]; exact hs, hs'.2.trans hn.symm⟩

end RibbonGraphB.Diagram

end
