/-
Ribbon diagrams whose projection to the plane of the centres has no crossings.
-/
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# Diagrams without crossings in the projection

A ribbon diagram with coupons in the plane of the centres whose projection to that plane is a
planar drawing, and whose framings stay on the side of the viewer when they are made orthogonal
to the velocities, is deformed into the drawing by pushing it into the plane.

## Main results

* `RibbonGraphB.Diagram.exists_planar_presentedVal_eq`: it has the value of the planar drawing.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The component of `w` towards the viewer after a multiple of `τ` is added that makes its
projection orthogonal to that of `τ`, scaled by the square of the projection of `τ`. -/
def viewerPart (τ w : ℝ × ℝ × ℝ) : ℝ :=
  w.1 * (τ.2.1 ^ 2 + τ.2.2 ^ 2) - τ.1 * (w.2.1 * τ.2.1 + w.2.2 * τ.2.2)

theorem viewerPart_self (τ : ℝ × ℝ × ℝ) : viewerPart τ τ = 0 := by
  simp only [viewerPart]
  ring

theorem viewerPart_add_smul (τ w w' : ℝ × ℝ × ℝ) (a b : ℝ) :
    viewerPart τ (a • w + b • w') = a * viewerPart τ w + b * viewerPart τ w' := by
  simp [viewerPart]
  ring

theorem linearIndependent_of_viewerPart {τ w : ℝ × ℝ × ℝ} (hτ : τ.2 ≠ 0)
    (h : viewerPart τ w ≠ 0) : LinearIndependent ℝ ![τ, w] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  have hb : b = 0 := by
    have h0 : viewerPart τ 0 = 0 := by simp [viewerPart]
    have := congrArg (viewerPart τ) e
    rw [viewerPart_add_smul, viewerPart_self, h0, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right h
  subst hb
  refine ⟨(smul_eq_zero.1 ?_).resolve_right hτ, rfl⟩
  simpa using congrArg Prod.snd e

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Pushing a diagram without crossings into the plane.**  A diagram with coupons in the plane
of the centres that projects to a planar drawing, framed on the side of the viewer, has the value
of that drawing. -/
theorem exists_planar_presentedVal_eq (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (D : Diagram A B) (P : PlanarCurves D.graph)
    (hP : P.IsGood D.colouring A B) (hstrand : ∀ r s, (D.strand r s).2 = P.curve r s)
    (hplaque : ∀ c q, D.plaque c q = (1 / 2, P.square c q))
    (hfront : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (D.framing r s).1 ∧
      0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) :
    ∃ D' : Diagram A B, D'.shape = P.shape D.colouring ∧
      D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  set c : ℝ → ℝ := smoothStep 0 1
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hc0 : c 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hc1 : c 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have hcc : ContDiff ℝ ∞ fun z : ℝ × ℝ => c z.1 := (contDiff_smoothStep 0 1).comp contDiff_fst
  let γ : Fin D.graph.ribbons → ℝ → ℝ → ℝ × ℝ × ℝ := fun r u s =>
    ((1 - u) * (D.strand r s).1 + u * (1 / 2), (D.strand r s).2)
  let ν : Fin D.graph.ribbons → ℝ → ℝ → ℝ × ℝ × ℝ := fun r u s =>
    (1 - u) • D.framing r s + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have hγ : ∀ r u, ContDiff ℝ ∞ (γ r u) := fun r u =>
    (((D.strand_contDiff r).fst.const_smul (1 - u)).add contDiff_const).prodMk
      (D.strand_contDiff r).snd
  have hdγ : ∀ r u s, deriv (γ r u) s =
      ((1 - u) * (deriv (D.strand r) s).1, (deriv (D.strand r) s).2) := fun r u s => by
    have h := ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
    exact ((((hasFDerivAt_fst.comp_hasDerivAt s h).const_mul (1 - u)).add_const _).prodMk
      (hasFDerivAt_snd.comp_hasDerivAt s h)).deriv
  have hplane : ∀ r s, (deriv (D.strand r) s).2 = deriv (P.curve r) s := fun r s => by
    have h := hasFDerivAt_snd.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
    rw [← funext (hstrand r)]
    exact h.deriv.symm
  -- a point where a ribbon meets the plane stays
  have hstay : ∀ r u s, (D.strand r s).1 = 1 / 2 → γ r u s = D.strand r s := fun r u s h => by
    refine Prod.ext ?_ rfl
    simp only [γ, h]
    ring
  have hcent : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
    intro top a ha
    cases top
    · exact hA a ha
    · exact hB a ha
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∃ S : Diagram A B,
      S.shape = ⟨D.graph, D.colouring, fun r s => γ r u s, fun r s => ν r u s, D.plaque⟩ := by
    intro u hu
    refine ⟨{
      graph := D.graph
      colouring := D.colouring
      strand := fun r => γ r u
      framing := fun r => ν r u
      plaque := D.plaque
      boundary_covered := fun top a ha => ?_
      plaque_upward := D.plaque_upward
      strand_contDiff := fun r => hγ r u
      framing_contDiff := fun r =>
        ((D.framing_contDiff r).const_smul (1 - u)).add contDiff_const
      plaque_contDiff := D.plaque_contDiff
      framing_independent := fun r s hs => ?_
      plaque_immersion := D.plaque_immersion
      annular_periodic := fun r hr => by simp [hP.annular r] at hr
      strand_injective := fun r r' s s' hs hs' e => ?_
      plaque_injective := D.plaque_injective
      strand_plaque := fun r k s q hs hq e => ?_
      legs_attached := fun k top => ?_
      strand_mem_openCube := fun r s hs hf => ?_
      plaque_mem_openCube := D.plaque_mem_openCube
      free_end := fun b hb => ?_ }, rfl⟩
    · obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
      refine ⟨b, hb, (hstay _ _ _ ?_).trans e⟩
      rw [e]
      exact (hcent top a ha).1
    · obtain ⟨h1, h2⟩ := hfront r s hs
      have hv : (deriv (D.strand r) s).2 ≠ 0 := by rw [hplane]; exact hP.regular r s hs
      rw [hdγ]
      refine linearIndependent_of_viewerPart hv (ne_of_gt ?_)
      rw [viewerPart_add_smul]
      have hsq : 0 < (deriv (D.strand r) s).2.1 ^ 2 + (deriv (D.strand r) s).2.2 ^ 2 := by
        by_contra hle
        apply hv
        refine Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_) (pow_eq_zero_iff two_ne_zero |>.1 ?_)
          <;> nlinarith [sq_nonneg (deriv (D.strand r) s).2.1, sq_nonneg (deriv (D.strand r) s).2.2]
      simp only [viewerPart] at h2 ⊢
      simp only [one_mul, zero_mul, zero_add, mul_zero, sub_zero]
      have h3 := mul_pos h1 hsq
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simpa using hsq
      · refine add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) ?_)
          (mul_nonneg hu.1 hsq.le)
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · simpa using h2
        · nlinarith [mul_pos hu0 h3, mul_pos (sub_pos.2 hlt) h2]
    · have e2 : (D.strand r s).2 = (D.strand r' s').2 := by simpa [γ] using congrArg Prod.snd e
      rw [hstrand, hstrand] at e2
      obtain ⟨rfl, rfl⟩ := hP.injective r r' s hs s' hs' e2
      exact ⟨rfl, Or.inl rfl⟩
    · have e2 : (D.strand r s).2 = (D.plaque k q).2 := by simpa [γ] using congrArg Prod.snd e
      rw [hstrand, hplaque] at e2
      exact hP.avoids r k s hs q hq e2
    · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached k top
      refine ⟨xs, h1, h2, ?_⟩
      have h4 := List.forall₂_iff_get.1 h3
      refine List.forall₂_iff_get.2 ⟨h4.1, fun i hi hi' => ?_⟩
      obtain ⟨hpt, ⟨a, β, hβ, hvel⟩, hdet⟩ := h4.2 i hi hi'
      set b := (D.graph.legs k top).get ⟨i, hi⟩
      set x := xs.get ⟨i, hi'⟩
      have hq : (x, level top) ∈ unitSquare := by
        refine ⟨⟨(h2 x (List.get_mem _ _)).1.le, (h2 x (List.get_mem _ _)).2.le⟩, ?_⟩
        cases top <;> simp [level]
      have hD : ∀ w, fderiv ℝ (D.plaque k) (x, level top) w =
          (0, fderiv ℝ (P.across k) (x, level top) w, P.high k * w.2) := fun w => by
        rw [funext (hplaque k)]
        exact PlanarCurves.fderiv_square P (hP.contDiff_across k) _ w
      have hx : (deriv (D.strand b.1) (level b.2)).1 = 0 := by
        have := congrArg Prod.fst hvel
        simp [hD] at this
        rcases this with h | h
        · exact absurd h (by cases b.2 <;> simp [outward])
        · exact h
      refine ⟨(hstay _ _ _ (by rw [hpt, hplaque])).trans hpt, ⟨a, β, hβ, ?_⟩, ?_⟩
      · rw [hdγ, hx, mul_zero]
        rw [show ((0 : ℝ), (deriv (D.strand b.1) (level b.2)).2) = deriv (D.strand b.1) (level b.2)
          from Prod.ext hx.symm rfl]
        exact hvel
      · have hh := mul_pos (hP.across_increases k _ hq) (hP.high_pos k)
        simp only [hD, ν] at hdet ⊢
        simp [det3] at hdet ⊢
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · linarith
        · nlinarith [mul_pos hu0 hh, mul_nonneg (sub_nonneg.2 hu.2) hdet.le]
    · obtain ⟨hxy, ht⟩ := D.strand_mem_openCube r s hs hf
      refine ⟨⟨?_, hxy.2⟩, ht⟩
      show (1 - u) * (D.strand r s).1 + u * (1 / 2) ∈ Ioo (0 : ℝ) 1
      exact convex_Ioo (0 : ℝ) 1 hxy.1 (by norm_num) (sub_nonneg.2 hu.2) hu.1 (by ring)
    · obtain ⟨top, a, ha, hcol, hdir, hp, hn, hev⟩ := D.free_end b hb
      obtain ⟨h1, h2⟩ := hcent top a ha
      have hn' : D.framing b.1 (level b.2) = (1, 0, 0) := by rw [hn, h2]
      refine ⟨top, a, ha, hcol, hdir, (hstay _ _ _ (by rw [hp]; exact h1)).trans hp, ?_, ?_⟩
      · show (1 - u) • D.framing b.1 (level b.2) + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
        rw [hn', ← add_smul, sub_add_cancel, one_smul, h2]
      · filter_upwards [hev] with s hs
        obtain ⟨e1, e2, e3⟩ := hs
        refine ⟨?_, e2, ?_⟩
        · rw [hstay _ _ _ (e1.trans h1)]
          exact e1
        · show (1 - u) • D.framing b.1 s + _ = (1 - u) • D.framing b.1 (level b.2) + _
          rw [e3]
  let F : Family A B univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => γ r (c z.1) z.2
      framing := fun r z => ν r (c z.1) z.2
      plaque := fun k z => D.plaque k z.2
      strand_contDiffOn := fun r => (((contDiff_const.sub hcc).mul
        ((D.strand_contDiff r).fst.comp contDiff_snd)).add (hcc.mul contDiff_const)).prodMk
          ((D.strand_contDiff r).snd.comp contDiff_snd) |>.contDiffOn
      framing_contDiffOn := fun r => (((contDiff_const.sub hcc).smul
        ((D.framing_contDiff r).comp contDiff_snd)).add (hcc.smul contDiff_const)).contDiffOn
      plaque_contDiffOn := fun k => ((D.plaque_contDiff k).comp contDiff_snd).contDiffOn
      exists_diagram := fun u _ => hmem _ (hc u) }
  refine ⟨F.diagram 1 (mem_univ _), ?_, ?_⟩
  · rw [F.shape_diagram]
    simp only [F, γ, ν, Family.shapeAt, PlanarCurves.shape, Shape.mk, hc1, sub_self, zero_mul,
      one_mul, zero_add, zero_smul, one_smul, hstrand]
    simp only [funext fun k => funext (hplaque k)]
  · have e0 : D = F.diagram 0 (mem_univ _) := F.eq_diagram _ (by
      simp only [F, γ, ν, Family.shapeAt, shape, hc0, sub_zero, zero_mul, one_mul, add_zero,
        zero_smul, one_smul])
    have e : (F.diagram 0 (mem_univ _)).presentedVal hθ hA hB =
        (F.diagram 1 (mem_univ _)).presentedVal hθ hA hB :=
      Family.presentedVal_eq hθ hA hB univ F isOpen_univ inferInstance hP.annular 0 1
        (mem_univ _) (mem_univ _)
    rwa [← e0] at e

end RibbonGraphB.Diagram
