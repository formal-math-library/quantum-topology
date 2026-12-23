/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Drawing
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.RibbonSet

/-!
# The coloured points of a drawn system

The coloured points of the drawing of a system are those of its legs up to the cuts and those of
its crossings of common faces, all of them read.

## Main definitions

* `DefectTQFT.TetraSystem.legPoints`: the coloured points of a leg under a map of the model.
* `DefectTQFT.TetraSystem.crossPoints`: those of a crossing.

## Main results

* `DefectTQFT.TetraSystem.IsDrawnBy.strandFigure_drawing`: the points of the drawing.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open RibbonGraphB
open LatticeConjectures.Skein (IsPositiveMap)

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {C : Type u}

/-- The coloured points of the leg to the face `j` under a map `Φ`, at the times `S`. -/
def legPoints (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (o : ℝ) (X : C) (S : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ribbonSet (fun u => Φ (DualModel.leg j u))
    (fun u => fderiv ℝ Φ (DualModel.leg j u) (DualModel.legFraming j u)) o X S

/-- The coloured points where a strand crosses a common face, under a map `Ψ`. -/
def crossPoints (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ribbonSet (fun t => Ψ (0, 0, t)) (fun t => fderiv ℝ Ψ (0, 0, t) (1, 0, 0)) 1 X {0}

theorem hasDerivAt_vertical (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (p.1, p.2, t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2).prodMk (hasDerivAt_id t))

theorem hasDerivAt_leg_image {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {u : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (DualModel.leg j u)) :
    HasDerivAt (fun u => Φ (DualModel.leg j u))
      (fderiv ℝ Φ (DualModel.leg j u) (deriv (DualModel.leg j) u)) u :=
  hΦ.hasFDerivAt.comp_hasDerivAt u
    ((DualModel.contDiff_leg j).differentiable (by simp) u).hasDerivAt

/-- The coloured points of a leg under a composite. -/
theorem image_legPoints {g Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {o : ℝ} {X : C} {S : Set ℝ}
    (hΦ : ∀ u ∈ S, DifferentiableAt ℝ Φ (DualModel.leg j u)) (hg : Differentiable ℝ g) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) '' legPoints Φ j o X S =
      legPoints (g ∘ Φ) j o X S := by
  have h : ∀ u ∈ S, fderiv ℝ (g ∘ Φ) (DualModel.leg j u) (DualModel.legFraming j u) =
      fderiv ℝ g (Φ (DualModel.leg j u))
        (fderiv ℝ Φ (DualModel.leg j u) (DualModel.legFraming j u)) := fun u hu => by
    rw [fderiv_comp _ (hg _) (hΦ u hu)]
    rfl
  rw [legPoints, image_ribbonSet (fun u hu => (hasDerivAt_leg_image (hΦ u hu)).differentiableAt)
    fun u _ => hg _]
  exact ext fun z => exists_congr fun u => and_congr_right fun hu => by
    simp only [comp_apply, h u hu]
    rfl

/-- The coloured points of a crossing under a composite. -/
theorem image_crossPoints {g Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : C}
    (hΨ : DifferentiableAt ℝ Ψ 0) (hg : Differentiable ℝ g) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) '' crossPoints Ψ X =
      crossPoints (g ∘ Ψ) X := by
  have h0 : ∀ t ∈ ({0} : Set ℝ), DifferentiableAt ℝ Ψ (0, 0, t) := by
    rintro t rfl
    exact hΨ
  have hγ : ∀ t ∈ ({0} : Set ℝ), DifferentiableAt ℝ (fun t => Ψ (0, 0, t)) t := fun t ht =>
    ((h0 t ht).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vertical (0, 0) t)).differentiableAt
  rw [crossPoints, image_ribbonSet hγ fun t _ => hg _]
  exact ext fun z => exists_congr fun t => and_congr_right fun ht => by
    simp only [comp_apply, fderiv_comp _ (hg _) (h0 t ht)]
    rfl

variable [Category.{v} C]

/-- The ribbons of an image of the piece of the model. -/
theorem fst_map_pieceFigure {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {pos : Bool} {obj : Fin 4 → C}
    {cp : Arrow C} (hΦ : ∀ j, ∀ u ∈ Ico (0 : ℝ) 1, DifferentiableAt ℝ Φ (DualModel.leg j u)) :
    (Figure.map Φ (DualModel.pieceFigure pos obj cp)).1 =
      ⋃ j, legPoints Φ j (outward (pos == DualModel.isUpper j)) (obj j) (Ico 0 1) := by
  have e : (DualModel.pieceFigure pos obj cp).1 =
      ⋃ j, legPoints id j (outward (pos == DualModel.isUpper j)) (obj j) (Ico 0 1) := by
    ext z
    simp only [DualModel.pieceFigure, legPoints, ribbonSet, mem_ofPred_eq, mem_iUnion, id_eq,
      fderiv_id, ContinuousLinearMap.id_apply]
  show _ '' (DualModel.pieceFigure pos obj cp).1 = _
  rw [e, image_iUnion]
  refine iUnion_congr fun j => ?_
  simp only [legPoints, id_eq, fderiv_id, ContinuousLinearMap.id_apply]
  rw [image_ribbonSet
    (fun u _ => (DualModel.contDiff_leg j).differentiable (by simp) u) (hΦ j)]
  rfl

/-- The ribbons of an image of the crossing. -/
theorem fst_map_crossFigure {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : C} (hΨ : DifferentiableAt ℝ Ψ 0) :
    (Figure.map Ψ (DualModel.crossFigure X)).1 = crossPoints Ψ X := by
  have e : (DualModel.crossFigure X).1 =
      ribbonSet (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) (fun _ => (1, 0, 0)) 1 X {0} := by
    ext z
    simp only [DualModel.crossFigure, ribbonSet, mem_ofPred_eq, mem_singleton_iff, exists_eq_left,
      (hasDerivAt_vertical (0, 0) 0).deriv, mul_one]
    rfl
  show _ '' (DualModel.crossFigure X).1 = _
  rw [e, image_ribbonSet (fun t _ => (hasDerivAt_vertical (0, 0) t).differentiableAt) ?_]
  · rfl
  · rintro t rfl
    exact hΨ

variable [MonoidalCategory C] {K : Set (ℝ × ℝ × ℝ)}
  {T : TetraSystem K (Subtype.val ⁻¹' frontier K)} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {cut : Fin T.card × Fin 4 → ℝ} {d : T.DualData C} {A B : Boundary C}

namespace IsDrawnBy

variable (h : T.IsDrawnBy f cut d A B)
include h

/-- At the point of a leg the drawing has the point and, up to class and sign, the tangents of
the leg. -/
theorem drawing_at_leg (c : Fin T.card × Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hle : T.mate c = none → u ≤ cut c) :
    T.readParam cut c u ∈ Icc (0 : ℝ) 1 ∧
      h.strand (T.arcEquiv (T.arcOf c)) (T.readParam cut c u) =
        f (T.spaceChart c.1 (DualModel.leg c.2 u)) ∧
      ∃ k : ℝ, 0 < k * outward (T.outgoing c) ∧
        deriv (h.strand (T.arcEquiv (T.arcOf c))) (T.readParam cut c u) =
          k • deriv (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u ∧
        ∃ a > (0 : ℝ), ∃ e : ℝ,
          h.framing (T.arcEquiv (T.arcOf c)) (T.readParam cut c u) =
            a • fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)
              (DualModel.legFraming c.2 u) +
            e • deriv (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u := by
  obtain ⟨k, hk, hv⟩ := exists_read_velocity h.regular h.positive_map h.cut_mem c
  obtain ⟨hs, h₁, h₂, h₃⟩ := hv u hu hle
  set r := T.arcEquiv (T.arcOf c)
  set s := T.readParam cut c u
  have hr : (T.arcEquiv.symm r).1 = (T.arcOf c).1 :=
    congrArg Subtype.val (T.arcEquiv.symm_apply_apply _)
  have hd : deriv (h.strand r) s =
      k • deriv (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u := by
    refine (h.deriv_strand r hs).trans ?_
    rw [hr, h₂, map_smul, (hasDerivAt_leg_image ((spaceChart_differentiable h.regular
      h.positive_map (leg_mem_smoothSet c.2 hu)).1.differentiableAt (by simp))).deriv]
  obtain ⟨μ, hμ⟩ := h.exists_framing_eq r hs
  refine ⟨hs, ?_, k, hk, hd, _, h.endScale_pos r, μ * k, ?_⟩
  · refine (h.strand_eq r hs).trans ?_
    rw [hr, h₁]
  · rw [hμ, hd, smul_smul, (h.readNormal_eq r hs).trans (by rw [hr, h₃])]

/-- At a crossing the drawing has the point and, up to class, the tangents of the crossing. -/
theorem drawing_at_crossing {a b : Fin T.card × Fin 4} (hm : T.mate a = some b)
    (ho : T.outgoing a = true) :
    h.strand (T.arcEquiv (T.arcOf a)) (1 / 2) = f (T.spaceSew a b 0) ∧
      deriv (h.strand (T.arcEquiv (T.arcOf a))) (1 / 2) =
        (17 / 10 : ℝ) • deriv (fun t => (f ∘ T.spaceSew a b) (0, 0, t)) 0 ∧
      ∃ e > (0 : ℝ), ∃ e' : ℝ, h.framing (T.arcEquiv (T.arcOf a)) (1 / 2) =
        e • fderiv ℝ (f ∘ T.spaceSew a b) 0 (1, 0, 0) +
          e' • deriv (fun t => (f ∘ T.spaceSew a b) (0, 0, t)) 0 := by
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := read_crossing (cut := cut) h.regular h.positive_map hm
  set r := T.arcEquiv (T.arcOf a)
  have hr : (T.arcEquiv.symm r).1 = a := by
    rw [show T.arcEquiv.symm r = T.arcOf a from T.arcEquiv.symm_apply_apply _,
      T.arcOf_of_isArc (Or.inl ho)]
  have hG : DifferentiableAt ℝ (f ∘ T.spaceSew a b) 0 :=
    ((h.positive_map.contDiffOn.contDiffAt univ_mem).comp 0
      (h.regular.smooth_sew a b hm).self_of_nhds).differentiableAt (by simp)
  have hd : deriv (h.strand r) (1 / 2) =
      (17 / 10 : ℝ) • deriv (fun t => (f ∘ T.spaceSew a b) (0, 0, t)) 0 := by
    refine (h.deriv_strand r hs).trans ?_
    rw [hr, h₂]
    congr 1
    exact ((hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_vertical (0, 0) 0)
      rfl).deriv).symm
  obtain ⟨μ, hμ⟩ := h.exists_framing_eq r hs
  refine ⟨?_, hd, endScale (T := T) (f := f) (cut := cut) r * (1 / 2),
    mul_pos (h.endScale_pos r) (by norm_num), μ * (17 / 10), ?_⟩
  · refine (h.strand_eq r hs).trans ?_
    rw [hr, h₁]
  · rw [hμ, hd, ← smul_smul, ← smul_smul, (h.readNormal_eq r hs).trans (by rw [hr, h₃])]

variable [RightRigidCategory C]

/-- **The coloured points of the drawing.** -/
theorem strandFigure_drawing :
    h.drawing.strandFigure =
      (⋃ c : Fin T.card × Fin 4, legPoints (f ∘ T.spaceChart c.1) c.2
          (outward (T.outgoing c)) (d.obj c) {u ∈ Ico (0 : ℝ) 1 | T.mate c = none → u ≤ cut c}) ∪
        ⋃ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
          crossPoints (f ∘ T.spaceSew a b) (d.obj a) := by
  have hcol : ∀ c, d.colouring.ribbon (T.arcEquiv (T.arcOf c)) = d.obj c := fun c =>
    (congrArg (fun z : T.Arc => d.obj z.1) (T.arcEquiv.symm_apply_apply _)).trans (d.obj_arcOf c)
  have hsq : ∀ b, outward b ^ 2 = 1 := fun b => by cases b <;> simp [outward]
  have hdir : ∀ r, outward (T.dualGraph.dir r) = 1 := fun r => by simp [dualGraph, outward]
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, e, hz⟩
    obtain ⟨c, u, hu, hle, -, hr, hsc⟩ := h.exists_point r hs
    subst hr hsc
    replace hz : z = (h.strand (T.arcEquiv (T.arcOf c)) (T.readParam cut c u),
        (a * 1) • deriv (h.strand (T.arcEquiv (T.arcOf c))) (T.readParam cut c u),
        b • h.framing (T.arcEquiv (T.arcOf c)) (T.readParam cut c u) +
          e • deriv (h.strand (T.arcEquiv (T.arcOf c))) (T.readParam cut c u), d.obj c) := by
      rw [hz, ← hcol c, ← hdir (T.arcEquiv (T.arcOf c))]
      rfl
    rcases hu.2.lt_or_eq with hlt | rfl
    · obtain ⟨-, hp, k, hk, hv, a', ha', e', hn⟩ := h.drawing_at_leg c ⟨hu.1, hlt⟩ hle
      refine Or.inl (mem_iUnion.2 ⟨c, ?_⟩)
      exact mem_ribbonSet_of_eq (γ' := fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u))
        (t' := u) ⟨⟨hu.1, hlt⟩, hle⟩ hp.symm (by rwa [mul_one]) (hsq _) hv ha' hn ha hb hz
    · cases hm : T.mate c with
      | none => linarith [hle hm, (h.cut_mem c hm).2]
      | some c' =>
        obtain ⟨a₀, b₀, hab, hout, harc, hpar, hobj⟩ : ∃ a₀ b₀, T.mate a₀ = some b₀ ∧
            T.outgoing a₀ = true ∧ T.arcOf a₀ = T.arcOf c ∧ T.readParam cut c 1 = 1 / 2 ∧
            d.obj a₀ = d.obj c := by
          have hpar : T.readParam cut c 1 = 1 / 2 := by
            simp only [readParam, hm, Option.elim]
            split <;> norm_num
          cases ho : T.outgoing c
          · have ho' : T.outgoing c' = true := by simpa [ho] using T.outgoing_mate hm
            exact ⟨c', c, T.mate_symm c c' hm, ho', (arcOf_eq_of_mate hm).symm, hpar,
              (d.obj_mate c c' hm).symm⟩
          · exact ⟨c, c', hm, ho, rfl, hpar, rfl⟩
        obtain ⟨hp, hv, a', ha', e', hn⟩ := h.drawing_at_crossing hab hout
        refine Or.inr (mem_iUnion.2 ⟨a₀, mem_iUnion.2 ⟨b₀, mem_iUnion.2 ⟨⟨hab, hout⟩, ?_⟩⟩⟩)
        rw [← harc, hpar, ← hobj] at hz
        exact mem_ribbonSet_of_eq (γ' := fun t => (f ∘ T.spaceSew a₀ b₀) (0, 0, t))
          (mem_singleton (0 : ℝ)) hp.symm (by norm_num) (one_pow 2) hv ha' hn ha hb hz
  · rintro (hz | hz)
    · obtain ⟨c, u, ⟨hu, hle⟩, a, ha, b, hb, e, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨hs, hp, k, hk, hv, a', ha', e', hn⟩ := h.drawing_at_leg c hu hle
      have hk₀ : k ≠ 0 := fun e => by simp [e] at hk
      set r := T.arcEquiv (T.arcOf c)
      set s := T.readParam cut c u
      have hmem : ((f ∘ T.spaceChart c.1) (DualModel.leg c.2 u),
          (a * outward (T.outgoing c)) •
            deriv (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u,
          b • fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)
              (DualModel.legFraming c.2 u) +
            e • deriv (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u, d.obj c) ∈
          ribbonSet (h.strand r) (h.framing r) 1 (d.obj c) (Icc 0 1) := by
        refine mem_ribbonSet_of_eq (γ := fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u))
          (ν := fun u => fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)
            (DualModel.legFraming c.2 u)) (t := u) (k := k⁻¹) (b' := a'⁻¹)
          (c' := -(a'⁻¹ * e' * k⁻¹)) hs hp ?_ (one_pow 2) ?_ (inv_pos.2 ha') ?_ ha hb rfl
        · rw [mul_one, show k⁻¹ * outward (T.outgoing c) =
            (k * outward (T.outgoing c)) / (k * k) by field_simp]
          exact div_pos hk (mul_self_pos.2 hk₀)
        · rw [hv, smul_smul, inv_mul_cancel₀ hk₀, one_smul]
        · rw [hn, hv]
          simp only [smul_add, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul, neg_mul,
            show a'⁻¹ * e' * k⁻¹ * k = a'⁻¹ * e' by field_simp, neg_smul]
          abel
      obtain ⟨t, ht, a₁, ha₁, b₁, hb₁, c₁, e₁⟩ := hmem
      refine ⟨r, t, ht, a₁, ha₁, b₁, hb₁, c₁, e₁.trans ?_⟩
      rw [show outward (h.drawing.graph.dir r) = 1 from hdir r, ← hcol c]
      rfl
    · obtain ⟨a₀, b₀, hab, u, hu, a, ha, b, hb, e, rfl⟩ := by simpa only [mem_iUnion] using hz
      obtain ⟨hp, hv, a', ha', e', hn⟩ := h.drawing_at_crossing hab.1 hab.2
      obtain rfl : u = (0 : ℝ) := hu
      set r := T.arcEquiv (T.arcOf a₀)
      have hmem : ((f ∘ T.spaceSew a₀ b₀) (0, 0, 0),
          (a * 1) • deriv (fun t => (f ∘ T.spaceSew a₀ b₀) (0, 0, t)) 0,
          b • fderiv ℝ (f ∘ T.spaceSew a₀ b₀) (0, 0, 0) (1, 0, 0) +
            e • deriv (fun t => (f ∘ T.spaceSew a₀ b₀) (0, 0, t)) 0, d.obj a₀) ∈
          ribbonSet (h.strand r) (h.framing r) 1 (d.obj a₀) (Icc 0 1) := by
        refine mem_ribbonSet_of_eq (γ := fun t => (f ∘ T.spaceSew a₀ b₀) (0, 0, t))
          (ν := fun t => fderiv ℝ (f ∘ T.spaceSew a₀ b₀) (0, 0, t) (1, 0, 0)) (t := (0 : ℝ))
          (t' := 1 / 2) (k := 10 / 17) (b' := a'⁻¹) (c' := -(a'⁻¹ * e' * (10 / 17)))
          ⟨by norm_num, by norm_num⟩ hp (by norm_num) (one_pow 2) ?_ (inv_pos.2 ha') ?_ ha hb rfl
        · rw [hv, smul_smul]
          norm_num
        · rw [hn, hv]
          simp only [smul_add, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul, neg_mul, neg_smul,
            show a'⁻¹ * e' * (10 / 17) * (17 / 10) = a'⁻¹ * e' by ring]
          rw [← sub_eq_add_neg, add_sub_cancel_right]
          rfl
      obtain ⟨t, ht, a₁, ha₁, b₁, hb₁, c₁, e₁⟩ := hmem
      refine ⟨r, t, ht, a₁, ha₁, b₁, hb₁, c₁, e₁.trans ?_⟩
      rw [show outward (h.drawing.graph.dir r) = 1 from hdir r, ← hcol a₀]
      rfl

end IsDrawnBy

end DefectTQFT.TetraSystem

end
