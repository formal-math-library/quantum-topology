/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Frames
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Paste
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Pasted regular systems

The pasted system of two regular systems is regular when the two maps are local diffeomorphisms
off the boundary, the sewn charts of the seam are, and the free faces keep their collars.  In a
gluing of two bordisms all of this holds: at a seam pair the sewn chart is the bicollar.

## Main results

* `DefectTQFT.TetraSystem.CanPaste.isRegular_paste`: the pasted system is regular.
* `DefectTQFT.TetraSystem.canPaste_of_isGluing`: systems paste along a gluing.
* `DefectTQFT.TetraSystem.CanPaste.isRegular_of_isGluing`: the result is regular.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open BordismB BordismB.IsGluing RibbonGraphB

noncomputable section

namespace DefectTQFT.TetraSystem

variable {P₁ Q₁ P₂ Q₂ P Q : ClosedOrientedManifold 2}

/-- A point of the regular part of a tetrahedron is inside the bordism. -/
theorem chart_notMem_boundary {V : BordismB P Q}
    (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (t : Fin T.card)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    T.chart t p ∉ (𝓡∂ (2 + 1)).boundary V.carrier := by
  have ho : p ∈ DualModel.openTetrahedron := by
    rcases hp with ⟨q, hq, rfl⟩ | hp
    · exact DualModel.square_mem_openTetrahedron hq
    · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact DualModel.leg_mem_openTetrahedron j hs
  rw [T.chart_of_mem (openTetrahedron_mem_stdSimplex ho)]
  intro h
  obtain ⟨j, hj, -⟩ := (T.mem_boundary t ⟨_, openTetrahedron_mem_stdSimplex ho⟩
    (Finset.card_le_one.2 fun i hi => absurd (Finset.mem_filter.1 hi).2 (ho i).ne')).1 h
  exact (ho j).ne' hj

/-- The barycentre of the standard triangle. -/
def triangleCentre : stdSimplex ℝ (Fin 3) :=
  ⟨_, faceWeights_mem (u := 0) (v := 0) (by norm_num) (by norm_num)⟩

theorem card_zero_triangleCentre (j : Fin 4) :
    (Finset.univ.filter fun i => stdSimplex.map j.succAbove triangleCentre i = 0).card ≤ 1 := by
  have key : ∀ l, stdSimplex.map j.succAbove triangleCentre l = 0 → l = j := fun l hl => by
    rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨m, rfl⟩
    · rfl
    · have := (stdSimplex.map_succAbove_apply j triangleCentre m).symm.trans hl
      fin_cases m <;> norm_num [triangleCentre, faceWeights] at this
  exact Finset.card_le_one.2 fun i hi i' hi' =>
    (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm

theorem chart_inward_zero {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    (a : Fin T.card × Fin 4) : T.chart a.1 (inward a.2 0 0 0) =
      T.cell a.1 (stdSimplex.map a.2.succAbove triangleCentre) :=
  T.chart_inward_face a (by norm_num) (by norm_num)

/-- The sewn chart of two glued faces starts inside. -/
theorem sew_zero_notMem {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    {a b : Fin T.card × Fin 4} (h : T.mate a = some b) : T.sew a b 0 ∉ B := by
  have e : T.sew a b 0 = T.chart a.1 (inward a.2 0 0 0) := (if_pos le_rfl).trans (by simp)
  rw [e, chart_inward_zero]
  intro hb
  obtain ⟨j, hj, hm⟩ := (T.mem_boundary a.1 _ (card_zero_triangleCentre a.2)).1 hb
  obtain rfl : j = a.2 := Finset.card_le_one.1 (card_zero_triangleCentre a.2) j
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) a.2
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self a.2 _⟩)
  exact Option.some_ne_none _ (h.symm.trans hm)

variable {V₁ : BordismB P₁ Q₁} {V₂ : BordismB P₂ Q₂} {V : BordismB P Q}
  {T₁ : TetraSystem V₁.carrier ((𝓡∂ (2 + 1)).boundary V₁.carrier)}
  {T₂ : TetraSystem V₂.carrier ((𝓡∂ (2 + 1)).boundary V₂.carrier)}
  {j₁ : C(V₁.carrier, V.carrier)} {j₂ : C(V₂.carrier, V.carrier)}

open scoped Classical in
/-- The pasted system is regular. -/
theorem CanPaste.isRegular_paste (h : CanPaste T₁ T₂ j₁ j₂ ((𝓡∂ (2 + 1)).boundary V.carrier))
    (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular)
    (hd₁ : ∀ x ∉ (𝓡∂ (2 + 1)).boundary V₁.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ x ∧
        V₁.orientation.PreservesAt V.orientation j₁ x)
    (hd₂ : ∀ x ∉ (𝓡∂ (2 + 1)).boundary V₂.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ x ∧
        V₂.orientation.PreservesAt V.orientation j₂ x)
    (hseam : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (h.paste.sew (left T₁ T₂ a) (right T₁ T₂ b)) 0 ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (h.paste.sew (right T₁ T₂ b) (left T₁ T₂ a)) 0)
    (hend₁ : ∀ a, T₁.mate a = none → (¬ ∃ b, IsSeamPair T₁ T₂ j₁ j₂ a b) → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          j₁ (T₁.chart a.1 (inward a.2 u v s)) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          j₁ (T₁.chart a.1 (inward a.2 u v s)) = V.outCollar (Manifold.halfLineMk s, g (u, v)))
    (hend₂ : ∀ b, T₂.mate b = none → (¬ ∃ a, IsSeamPair T₁ T₂ j₁ j₂ a b) → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          j₂ (T₂.chart b.1 (inward b.2 u v s)) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          j₂ (T₂.chart b.1 (inward b.2 u v s)) = V.outCollar (Manifold.halfLineMk s, g (u, v))) :
    h.paste.IsRegular where
  chart_regular t p hp := by
    induction t using Fin.addCases with
    | left t =>
      obtain ⟨hreg, hor⟩ := hT₁.chart_regular t p hp
      obtain ⟨hj, hjo⟩ := hd₁ _ (chart_notMem_boundary T₁ t hp)
      rw [show h.paste.chart (Fin.castAdd _ t) = j₁ ∘ T₁.chart t from
        funext (h.chart_paste_left t)]
      refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hreg hj, ?_⟩
      rw [show h.paste.positive (Fin.castAdd _ t) = T₁.positive t by simp [CanPaste.paste]]
      exact hjo.comp hor (hj.mdifferentiableAt (by simp)) (hreg.mdifferentiableAt (by simp))
    | right t =>
      obtain ⟨hreg, hor⟩ := hT₂.chart_regular t p hp
      obtain ⟨hj, hjo⟩ := hd₂ _ (chart_notMem_boundary T₂ t hp)
      rw [show h.paste.chart (Fin.natAdd _ t) = j₂ ∘ T₂.chart t from
        funext (h.chart_paste_right t)]
      refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hreg hj, ?_⟩
      rw [show h.paste.positive (Fin.natAdd _ t) = T₂.positive t by simp [CanPaste.paste]]
      exact hjo.comp hor (hj.mdifferentiableAt (by simp)) (hreg.mdifferentiableAt (by simp))
  sew_regular c d e := by
    rcases left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a d).1 e with ⟨a', ha, rfl⟩ | ⟨b, hb, rfl⟩
      · have hs : h.paste.sew (left T₁ T₂ a) (left T₁ T₂ a') = j₁ ∘ T₁.sew a a' := funext fun w => by
          simp only [sew, Function.comp_apply]
          split <;> exact h.chart_paste_left _ _
        rw [hs]
        exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier (hT₁.sew_regular a a' ha)
          (hd₁ _ (T₁.sew_zero_notMem ha)).1
      · exact (hseam a b hb).1
    · rcases (h.pasteMate_right b d).1 e with ⟨b', hb, rfl⟩ | ⟨a, ha, rfl⟩
      · have hs : h.paste.sew (right T₁ T₂ b) (right T₁ T₂ b') = j₂ ∘ T₂.sew b b' :=
          funext fun w => by
            simp only [sew, Function.comp_apply]
            split <;> exact h.chart_paste_right _ _
        rw [hs]
        exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier (hT₂.sew_regular b b' hb)
          (hd₂ _ (T₂.sew_zero_notMem hb)).1
      · exact (hseam a b ha).2
  collar_regular c e := by
    rcases left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨hm, hn⟩ := (h.pasteMate_left_eq_none a).1 e
      obtain ⟨δ, hδ, hg⟩ := hend₁ a hm hn
      exact ⟨δ, hδ, hg.imp
        (fun ⟨g, hg, he⟩ => ⟨g, hg, fun u v s hu hv h0 hs =>
          (h.chart_paste_left _ _).trans (he u v s hu hv h0 hs)⟩)
        fun ⟨g, hg, he⟩ => ⟨g, hg, fun u v s hu hv h0 hs =>
          (h.chart_paste_left _ _).trans (he u v s hu hv h0 hs)⟩⟩
    · obtain ⟨hm, hn⟩ := (h.pasteMate_right_eq_none b).1 e
      obtain ⟨δ, hδ, hg⟩ := hend₂ b hm hn
      exact ⟨δ, hδ, hg.imp
        (fun ⟨g, hg, he⟩ => ⟨g, hg, fun u v s hu hv h0 hs =>
          (h.chart_paste_right _ _).trans (he u v s hu hv h0 hs)⟩)
        fun ⟨g, hg, he⟩ => ⟨g, hg, fun u v s hu hv h0 hs =>
          (h.chart_paste_right _ _).trans (he u v s hu hv h0 hs)⟩⟩

section Gluing

variable {R : ClosedOrientedManifold 2} {U₁ : BordismB P R} {U₂ : BordismB R Q}
  {X : BordismB P Q} {k₁ : C(U₁.carrier, X.carrier)} {k₂ : C(U₂.carrier, X.carrier)}
  {S₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {S₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}

/-- Systems in two bordisms paste along a gluing when every free face is at the outer end or has
a partner across the seam. -/
theorem canPaste_of_isGluing (hg : BordismB.IsGluing U₁ U₂ X k₁ k₂)
    (h₁ : ∀ a, S₁.mate a = none →
      (∀ q, S₁.cell a.1 (stdSimplex.map a.2.succAbove q) ∈ range U₁.inEnd) ∨
        ∃ b, IsSeamPair S₁ S₂ k₁ k₂ a b)
    (h₂ : ∀ b, S₂.mate b = none →
      (∀ q, S₂.cell b.1 (stdSimplex.map b.2.succAbove q) ∈ range U₂.outEnd) ∨
        ∃ a, IsSeamPair S₁ S₂ k₁ k₂ a b) :
    CanPaste S₁ S₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier) where
  injective₁ := hg.injective_left
  injective₂ := hg.injective_right
  cover := hg.range_union
  meet x y e := by
    obtain ⟨z, rfl, rfl⟩ := (hg.eq_iff x y).1 e
    refine ⟨?_, ?_, fun hb => ((hg.left_mem_boundary_iff _).1 hb).2
      ((mem_outSeam_iff U₁ _).2 ⟨z, rfl⟩)⟩
    · exact (Set.ext_iff.1 U₁.boundary_eq _).2 (Or.inr ((mem_outSeam_iff U₁ _).2 ⟨z, rfl⟩))
    · exact (Set.ext_iff.1 U₂.boundary_eq _).2 (Or.inl ((mem_inSeam_iff U₂ _).2 ⟨z, rfl⟩))
  mem₁ x hx := ((hg.left_mem_boundary_iff x).1 hx).1
  mem₂ x hx := ((hg.right_mem_boundary_iff x).1 hx).1
  free₁ a ha := (h₁ a ha).imp (fun hq q => by
    obtain ⟨z, hz⟩ := hq q
    refine (hg.left_mem_boundary_iff _).2 ⟨?_, fun hs => ?_⟩
    · exact (Set.ext_iff.1 U₁.boundary_eq _).2 (Or.inl ((mem_inSeam_iff U₁ _).2 ⟨z, hz.symm⟩))
    · obtain ⟨y, hy⟩ := (mem_outSeam_iff U₁ _).1 hs
      exact U₁.inCollar_ne_outCollar _ _ (hz.trans hy)) id
  free₂ b hb := (h₂ b hb).imp (fun hq q => by
    obtain ⟨z, hz⟩ := hq q
    refine (hg.right_mem_boundary_iff _).2 ⟨?_, fun hs => ?_⟩
    · exact (Set.ext_iff.1 U₂.boundary_eq _).2 (Or.inr ((mem_outSeam_iff U₂ _).2 ⟨z, hz.symm⟩))
    · obtain ⟨y, hy⟩ := (mem_inSeam_iff U₂ _).1 hs
      exact U₂.inCollar_ne_outCollar _ _ (hy.symm.trans hz.symm)) id

/-- A map of the plane and the height as a map into the product with the line. -/
theorem isLocalDiffeomorphAt_height_prod {g : ℝ × ℝ → R.carrier}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) (σ : ℝ) (hσ : σ ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun w : ℝ × ℝ × ℝ => (σ * w.2.2, g (w.1, w.2.1))) 0 := by
  let L : (ℝ × ℝ × ℝ) ≃ ℝ × (ℝ × ℝ) :=
    { toFun := fun w => (σ * w.2.2, (w.1, w.2.1))
      invFun := fun w => (w.2.1, w.2.2, σ⁻¹ * w.1)
      left_inv := fun w => by ext <;> simp [hσ]
      right_inv := fun w => by ext <;> simp [hσ] }
  have h₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞ L :=
    ((by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => σ * w.2.2).contMDiff).prodMk
      ((by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)).contMDiff)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L.symm :=
    ((by fun_prop : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ) => (w.2.1, w.2.2, σ⁻¹ * w.1)).contMDiff).comp
      (contMDiff_fst.prodMk_space contMDiff_snd)
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞ L 0 :=
    ⟨{ toPartialEquiv := L.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_univ
       contMDiffOn_toFun := h₁.contMDiffOn
       contMDiffOn_invFun := h₂.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩
  have h0 : L 0 = (0, 0) := by simp [L]
  exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × R.carrier) hL
    (g := Prod.map id g) (h0 ▸ IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0) hg)

/-- The pasted system of regular systems in a gluing is regular. -/
theorem CanPaste.isRegular_of_isGluing (hg : BordismB.IsGluing U₁ U₂ X k₁ k₂)
    (h : CanPaste S₁ S₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier))
    (hS₁ : S₁.IsRegular) (hS₂ : S₂.IsRegular) : h.paste.IsRegular := by
  classical
  refine h.isRegular_paste hS₁ hS₂ (fun x hx => ?_) (fun x hx => ?_) (fun a b hp => ?_)
    (fun a ha hn => ?_) (fun b hb hn => ?_)
  · have hns : x ∉ U₁.outCollar '' {p | p.1.1 0 = 0} := fun hs =>
      hx ((Set.ext_iff.1 U₁.boundary_eq _).2 (Or.inr hs))
    exact ⟨hg.isLocalDiffeomorphAt_left x hns, hg.preservesAt_left x hns⟩
  · have hns : x ∉ U₂.inCollar '' {p | p.1.1 0 = 0} := fun hs =>
      hx ((Set.ext_iff.1 U₂.boundary_eq _).2 (Or.inl hs))
    exact ⟨hg.isLocalDiffeomorphAt_right x hns, hg.preservesAt_right x hns⟩
  · obtain ⟨y, hy₁, hy₂⟩ := (hg.eq_iff _ _).1 (hp.2.2.2 triangleCentre)
    rw [← chart_inward_zero] at hy₁
    rw [← chart_inward_zero] at hy₂
    obtain ⟨δ₁, hδ₁, hc₁⟩ := hS₁.collar_regular a hp.1
    obtain ⟨δ₂, hδ₂, hc₂⟩ := hS₂.collar_regular b hp.2.1
    obtain ⟨g₁, hg₁, he₁⟩ := hc₁.resolve_left fun ⟨g, _, he⟩ => U₁.inCollar_ne_outCollar _ _
      ((he 0 0 0 (by simpa) (by simpa) le_rfl hδ₁).symm.trans hy₁)
    obtain ⟨g₂, hg₂, he₂⟩ := hc₂.resolve_right fun ⟨g, _, he⟩ => U₂.inCollar_ne_outCollar _ _
      (hy₂.symm.trans (he 0 0 0 (by simpa) (by simpa) le_rfl hδ₂))
    obtain ⟨δ, hδ, hδ₁', hδ₂', hδ₆⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ (1 / 6 : ℝ) :=
      ⟨min (min δ₁ δ₂) (1 / 6), lt_min (lt_min hδ₁ hδ₂) (by norm_num),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hgg : ∀ u v : ℝ, |u| < δ → |v| < δ → g₁ (u, v) = g₂ (u, v) := fun u v hu hv => by
      have e := hp.2.2.2 ⟨_, faceWeights_mem (hu.trans_le hδ₆) (hv.trans_le hδ₆)⟩
      rw [← S₁.chart_inward_face a (hu.trans_le hδ₆) (hv.trans_le hδ₆),
        ← S₂.chart_inward_face b (hu.trans_le hδ₆) (hv.trans_le hδ₆),
        he₁ u v 0 (hu.trans_le hδ₁') (hv.trans_le hδ₁') le_rfl hδ₁,
        he₂ u v 0 (hu.trans_le hδ₂') (hv.trans_le hδ₂') le_rfl hδ₂] at e
      obtain ⟨z, e₁, e₂⟩ := (hg.eq_iff _ _).1 e
      exact (congrArg Prod.snd (U₁.injective_outCollar e₁)).trans
        (congrArg Prod.snd (U₂.injective_inCollar e₂)).symm
    have hU : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, |w.1| < δ ∧ |w.2.1| < δ ∧ |w.2.2| < δ :=
      eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun z hz => by
        simpa [Prod.norm_def, and_assoc] using hz
    have hbic := hg.isLocalDiffeomorphAt_bicollar (g₁ 0)
    have hl : ∀ σ : ℝ, σ ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun w : ℝ × ℝ × ℝ => bicollar U₁ U₂ k₁ k₂ (σ * w.2.2, g₁ (w.1, w.2.1))) 0 := fun σ hσ =>
      IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) X.carrier
        (isLocalDiffeomorphAt_height_prod hg₁ σ hσ) (g := bicollar U₁ U₂ k₁ k₂)
        (by simpa [Prod.mk_zero_zero] using hbic)
    constructor
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hl 1 one_ne_zero) ?_
      filter_upwards [hU] with w ⟨hu, hv, hs⟩
      simp only [sew, bicollar, one_mul]
      split_ifs with hw
      · erw [h.chart_paste_left, he₁ _ _ _ (hu.trans_le hδ₁') (hv.trans_le hδ₁') (by linarith)
          (by linarith [(abs_lt.1 hs).1])]
      · erw [h.chart_paste_right, he₂ _ _ _ (hu.trans_le hδ₂') (hv.trans_le hδ₂')
          (by linarith) (by linarith [(abs_lt.1 hs).2]), hgg _ _ hu hv]
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hl (-1) (by norm_num)) ?_
      filter_upwards [hU] with w ⟨hu, hv, hs⟩
      simp only [sew, bicollar, neg_mul, one_mul, neg_neg]
      rcases lt_trichotomy w.2.2 0 with hw | hw | hw
      · rw [if_neg (by linarith), if_pos hw.le]
        erw [h.chart_paste_right, he₂ _ _ _
          (hu.trans_le hδ₂') (hv.trans_le hδ₂') (by linarith) (by linarith [(abs_lt.1 hs).1]),
          hgg _ _ hu hv]
      · rw [hw, if_pos (by simp), if_pos le_rfl, neg_zero]
        erw [h.chart_paste_right,
          he₂ _ _ _ (hu.trans_le hδ₂') (hv.trans_le hδ₂') le_rfl hδ₂, ← hgg _ _ hu hv,
          (hg.eq_iff _ _).2 ⟨_, rfl, rfl⟩]
      · rw [if_pos (by linarith), if_neg (not_le.2 hw)]
        erw [h.chart_paste_left, he₁ _ _ _
          (hu.trans_le hδ₁') (hv.trans_le hδ₁') hw.le (by linarith [(abs_lt.1 hs).2])]
  · obtain ⟨δ, hδ, hc⟩ := hS₁.collar_regular a ha
    have hb := (h.free₁ a ha).resolve_right hn triangleCentre
    rw [← chart_inward_zero] at hb
    obtain ⟨g, hgl, he⟩ := hc.resolve_right fun ⟨g, _, he⟩ =>
      ((hg.left_mem_boundary_iff _).1 hb).2 ((mem_outSeam_iff U₁ _).2
        ⟨_, he 0 0 0 (by simpa) (by simpa) le_rfl hδ⟩)
    obtain ⟨ε, hε, hcol⟩ := hg.exists_inCollar
    refine ⟨min δ ε, lt_min hδ hε, Or.inl ⟨g, hgl, fun u v s hu hv h0 hs => ?_⟩⟩
    rw [he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) h0
      (hs.trans_le (min_le_left _ _))]
    exact hcol _ (by simpa [Manifold.halfLineMk, h0] using hs.trans_le (min_le_right _ _))
  · obtain ⟨δ, hδ, hc⟩ := hS₂.collar_regular b hb
    have hbd := (h.free₂ b hb).resolve_right hn triangleCentre
    rw [← chart_inward_zero] at hbd
    obtain ⟨g, hgl, he⟩ := hc.resolve_left fun ⟨g, _, he⟩ =>
      ((hg.right_mem_boundary_iff _).1 hbd).2 ((mem_inSeam_iff U₂ _).2
        ⟨_, he 0 0 0 (by simpa) (by simpa) le_rfl hδ⟩)
    obtain ⟨ε, hε, hcol⟩ := hg.exists_outCollar
    refine ⟨min δ ε, lt_min hδ hε, Or.inr ⟨g, hgl, fun u v s hu hv h0 hs => ?_⟩⟩
    rw [he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) h0
      (hs.trans_le (min_le_left _ _))]
    exact hcol _ (by simpa [Manifold.halfLineMk, h0] using hs.trans_le (min_le_right _ _))

end Gluing

end DefectTQFT.TetraSystem

end
