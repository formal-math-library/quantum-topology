/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PieceFigure

/-!
# The figure of a dual graph, tetrahedron by tetrahedron

Inside a bordism the figure of the dual graph of a regular system consists of the images of the
pieces of the model under the tetrahedra and of one framed point on every common face, the image
of the straight crossing under the sewn chart.

## Main definitions

* `DefectTQFT.TetraSystem.DualData.innerFigure`: these images.

## Main results

* `DefectTQFT.TetraSystem.DualData.figure_ribbons`: they make the figure.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C]

section Germ

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}

/-- The tangents of a strand that is near a point the image of a framed curve of space are the
image of those of the curve, run at any positive rate. -/
theorem strandTangents_of_germ {F : ℝ × ℝ × ℝ → V.carrier}
    {γ : ℝ → TangentBundle (𝓡∂ (2 + 1)) V.carrier} {φ ν : ℝ → ℝ × ℝ × ℝ} {s m : ℝ}
    {v : ℝ × ℝ × ℝ} {col : C} (hs : s ∈ Icc (0 : ℝ) 1) (hm : 0 < m)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (φ s))
    (hφ : HasDerivAt φ (m • v) s)
    (h : γ =ᶠ[𝓝[Icc 0 1] s] fun u =>
      tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F ⟨φ u, ν u⟩) :
    strandTangents γ s col = (Figure.image (𝓡∂ (2 + 1)) F
      (({z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (φ s, a • v, b • ν s + c • v, col)}, ∅) : Figure C)).1 := by
  have hv := velocity_eq (γ := fun u => (γ u).proj) hs (F := F) (U := univ)
    hF.mdifferentiableWithinAt hφ (mapsTo_univ _ _)
    (h.mono fun u hu => congrArg Bundle.TotalSpace.proj hu)
  rw [mfderivWithin_univ] at hv
  have he := h.self_of_nhdsWithin hs
  have hp : (γ s).proj = F (φ s) := congrArg Bundle.TotalSpace.proj he
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (φ s)
  have hn : ((γ s).2 : EuclideanSpace ℝ (Fin (2 + 1))) = D (ν s) :=
    congrArg (fun p : TangentBundle (𝓡∂ (2 + 1)) V.carrier =>
      (p.2 : EuclideanSpace ℝ (Fin (2 + 1)))) he
  let w : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) s (1 : ℝ)
  have hw : w = m • D v := hv.trans (D.map_smul m v)
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨a * m, mul_pos ha hm, b, hb, c * m, rfl⟩, ?_⟩
    refine Sigma.ext hp.symm (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · show D ((a * m) • v) = a • w
      rw [hw, map_smul, mul_smul]
    · show D (b • ν s + (c * m) • v) = b • _ + c • w
      rw [hw, hn, map_add, map_smul, map_smul, mul_smul]
  · rintro ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨a / m, div_pos ha hm, b, hb, c / m, ?_⟩
    refine Sigma.ext hp.symm (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · show D (a • v) = (a / m) • w
      rw [hw, map_smul, smul_smul, div_mul_cancel₀ _ hm.ne']
    · show D (b • ν s + c • v) = b • _ + (c / m) • w
      rw [hw, hn, map_add, map_smul, map_smul, smul_smul (c / m), div_mul_cancel₀ _ hm.ne']

end Germ

namespace TetraSystem

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- The parameter of a point of a leg on its strand is affine, increasing at an outgoing face,
and the leg is all of the strand that is before its end. -/
theorem exists_arcParam_affine (a : Fin T.card × Fin 4) :
    ∃ m > (0 : ℝ), ∃ l, (∀ t, T.arcParam a t = outward (T.outgoing a) * m * t + l) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ outward (T.outgoing a) * (u - l) := by
  cases hm : T.mate a with
  | none =>
    refine ⟨1, one_pos, if T.outgoing a then 0 else 1, fun t => ?_, fun u hu => ?_⟩
    · simp only [arcParam, hm, Option.elim]
      cases T.outgoing a
      · simp [outward]
        ring
      · simp [outward]
    · cases T.outgoing a <;> simp [outward] <;> linarith [hu.1, hu.2]
  | some b =>
    refine ⟨1 / 2, by norm_num, if T.outgoing a then 0 else 1, fun t => ?_, fun u hu => ?_⟩
    · simp only [arcParam, hm, Option.elim]
      cases T.outgoing a <;> simp [outward] <;> ring
    · cases T.outgoing a <;> simp [outward] <;> linarith [hu.1, hu.2]

/-- Before its end the framed leg is the framed strand at its parameter. -/
theorem arcFrame_arcParam (a : Fin T.card × Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    T.arcFrame (T.arcOf a).1 (T.arcParam a t) = T.legFrame a t := by
  cases hm : T.mate a with
  | none =>
    rw [T.arcOf_of_isArc (Or.inr hm), arcFrame_of_none hm]
    simp only [arcParam, hm, Option.elim]
    cases T.outgoing a <;> simp
  | some d =>
    cases ho : T.outgoing a
    · rw [T.arcOf_val_of_not (by simp [IsArc, ho, hm]) hm, arcFrame_of_some (T.mate_symm a d hm)]
      simp only [arcParam, hm, Option.elim, ho, Bool.false_eq_true, if_false]
      rw [if_neg (by linarith [ht.2])]
      congr 1
      ring
    · rw [T.arcOf_of_isArc (Or.inl ho), arcFrame_of_some hm]
      simp only [arcParam, hm, Option.elim, ho, if_true]
      rw [if_pos (by linarith [ht.2])]
      congr 1
      ring

variable [MonoidalCategory C]

/-- The images of the pieces and of the crossings of the common faces. -/
def DualData.innerFigure (d : T.DualData C) : BordismFigure C V.carrier :=
  (⨆ t, Figure.image (𝓡∂ (2 + 1)) (T.chart t)
      (DualModel.pieceFigure (T.positive t) (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t)))) ⊔
    ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
      Figure.image (𝓡∂ (2 + 1)) (T.sew a b) (DualModel.crossFigure (d.obj a))

theorem DualData.mem_innerFigure_fst {d : T.DualData C}
    {z : Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C} :
    z ∈ d.innerFigure.1 ↔
      (∃ t, z ∈ (Figure.image (𝓡∂ (2 + 1)) (T.chart t) (DualModel.pieceFigure (T.positive t)
        (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t)))).1) ∨
      ∃ a b, (T.mate a = some b ∧ T.outgoing a = true) ∧
        z ∈ (Figure.image (𝓡∂ (2 + 1)) (T.sew a b) (DualModel.crossFigure (d.obj a))).1 := by
  simp only [innerFigure, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, mem_union,
    mem_iUnion, exists_prop]

/-- Before its end the tangents at a point of a leg are those of the piece. -/
theorem DualData.legTangents_of_lt (d : T.DualData C) (hT : T.IsRegular)
    (a : Fin T.card × Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    d.legTangents a t = (Figure.image (𝓡∂ (2 + 1)) (T.chart a.1)
      (({z | ∃ k > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (DualModel.leg a.2 t,
        k • (outward (T.outgoing a) • deriv (DualModel.leg a.2) t),
        b • DualModel.legFraming a.2 t + c • (outward (T.outgoing a) • deriv (DualModel.leg a.2) t),
        d.obj a)}, ∅) : Figure C)).1 := by
  obtain ⟨m, hm, l, hl, hback⟩ := exists_arcParam_affine (T := T) a
  set o := outward (T.outgoing a)
  have ho : o * o = 1 := by simp only [o]; cases T.outgoing a <;> simp [outward]
  let ψ : ℝ → ℝ := fun u => o / m * (u - l)
  have hinv : ∀ u, T.arcParam a (ψ u) = u := fun u => by
    rw [hl]
    simp only [ψ]
    field_simp
    linear_combination (u - l) * ho
  have hψ : ψ (T.arcParam a t) = t := by
    rw [hl]
    simp only [ψ]
    field_simp
    linear_combination m * t * ho
  have hd : HasDerivAt ψ (o / m) (T.arcParam a t) := by
    simpa [ψ] using ((hasDerivAt_id (T.arcParam a t)).sub_const l).const_mul (o / m)
  have hev : T.arcFrame (T.arcOf a).1 =ᶠ[𝓝[Icc 0 1] T.arcParam a t] fun u =>
      tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1)
        ⟨DualModel.leg a.2 (ψ u), DualModel.legFraming a.2 (ψ u)⟩ := by
    have hlt : ∀ᶠ u in 𝓝[Icc 0 1] T.arcParam a t, ψ u < 1 := mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (by simp only [ψ]; fun_prop) continuous_const).mem_nhds
        (show ψ (T.arcParam a t) < 1 by rw [hψ]; exact ht.2))
    filter_upwards [hlt, self_mem_nhdsWithin] with u hu hu'
    have h0 : 0 ≤ ψ u := by
      simp only [ψ, div_mul_eq_mul_div]
      exact div_nonneg (hback u hu') hm.le
    conv_lhs => rw [← hinv u]
    rw [arcFrame_arcParam a ⟨h0, hu⟩, legFrame_of_ne a hu.ne]
  have hφ : HasDerivAt (fun u => DualModel.leg a.2 (ψ u))
      (m⁻¹ • (o • deriv (DualModel.leg a.2) t)) (T.arcParam a t) := by
    have h := ((DualModel.contDiff_leg a.2).differentiable (by simp) (ψ _)).hasDerivAt.scomp _ hd
    rw [hψ, div_eq_inv_mul, mul_smul] at h
    exact h
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1)
      (DualModel.leg a.2 (ψ (T.arcParam a t))) := by
    rw [hψ]
    exact (hT.chart_regular a.1 _ (leg_mem_regularSet a.2 ht)).1.mdifferentiableAt (by simp)
  rw [DualData.legTangents, strandTangents_of_germ (T.arcParam_mem a (Ico_subset_Icc_self ht))
    (inv_pos.2 hm) hF hφ hev, hψ]

/-- At a common face the tangents at the end of either leg are the crossing. -/
theorem DualData.legTangents_one (d : T.DualData C) (hT : T.IsRegular)
    {a b : Fin T.card × Fin 4} (h : T.mate a = some b) (ho : T.outgoing a = true) :
    d.legTangents a 1 =
        (Figure.image (𝓡∂ (2 + 1)) (T.sew a b) (DualModel.crossFigure (d.obj a))).1 ∧
      d.legTangents b 1 = d.legTangents a 1 := by
  have hb : T.outgoing b = false := by simpa [ho] using T.outgoing_mate h
  have harc : (T.arcOf a).1 = a := by rw [T.arcOf_of_isArc (Or.inl ho)]
  constructor
  · obtain ⟨ε, hε, -, hsew⟩ := legFrame_eq_sew hT h
    have hev : T.arcFrame a =ᶠ[𝓝[Icc 0 1] (1 / 2 : ℝ)] fun u =>
        tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b)
          ⟨((0 : ℝ), (0 : ℝ), 17 / 10 * (u - 1 / 2)), ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))⟩ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
        (show 1 / 2 - ε / 2 < (1 / 2 : ℝ) by linarith)
        (show (1 / 2 : ℝ) < 1 / 2 + ε / 2 by linarith))] with u hu
      rw [arcFrame_of_some h]
      split <;> rename_i hu'
      · rw [(hsew (2 * u) ⟨by linarith [hu.1], by linarith⟩).1]
        congr 4
        ring
      · rw [(hsew (2 - 2 * u) ⟨by linarith [hu.2], by linarith [not_le.1 hu']⟩).2]
        congr 4
        ring
    have hφ : HasDerivAt (fun u => ((0 : ℝ), (0 : ℝ), 17 / 10 * (u - 1 / 2)))
        ((17 / 10 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (1 / 2 : ℝ) := by
      simpa using (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const _ (0 : ℝ)).prodMk
        (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul (17 / 10 : ℝ)))
    have hs : T.arcParam a 1 = 1 / 2 := by simp [arcParam, h, ho]
    have e : ((0 : ℝ), (0 : ℝ), (17 / 10 * (1 / 2 - 1 / 2) : ℝ)) = (0 : ℝ × ℝ × ℝ) := by simp
    rw [DualData.legTangents, harc, hs, strandTangents_of_germ (by norm_num) (by norm_num)
      (e.symm ▸ (hT.sew_regular a b h).mdifferentiableAt (by simp)) hφ hev]
    refine congrArg (Prod.fst ∘ Figure.image (𝓡∂ (2 + 1)) (T.sew a b)) (Prod.ext ?_ rfl)
    ext z
    constructor
    · rintro ⟨k, hk, l, hl, c, rfl⟩
      exact ⟨k, hk, l / 2, by positivity, c, by simp [Prod.ext_iff]; ring⟩
    · rintro ⟨k, hk, l, hl, c, rfl⟩
      exact ⟨k, hk, 2 * l, by positivity, c, by simp [Prod.ext_iff]; ring⟩
  · rw [DualData.legTangents, DualData.legTangents, ← arcOf_mate h, ← d.obj_mate a b h]
    congr 1
    simp [arcParam, h, T.mate_symm a b h, ho, hb]
    norm_num

variable [RightRigidCategory C]

/-- **The figure of the dual graph** is made of the images of the pieces and of the crossings. -/
theorem DualData.figure_ribbons {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (d : T.DualData C)
    (hT : T.IsRegular) (hd : d.MarksMatch) :
    (d.ribbons hT hd).figure = d.innerFigure := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · rw [d.figure_ribbons_fst hT hd, mem_innerFigure_fst]
    constructor
    · rintro ⟨hint, a, t, ht, hz⟩
      rcases ht.2.lt_or_eq with hlt | rfl
      · rw [d.legTangents_of_lt hT a ⟨ht.1, hlt⟩] at hz
        obtain ⟨_, ⟨k, hk, l, hl, c, rfl⟩, rfl⟩ := hz
        refine Or.inl ⟨a.1, _, ⟨a.2, t, ⟨ht.1, hlt⟩, k, hk, l, hl,
          c * outward (T.outgoing a), rfl⟩, ?_⟩
        simp [outgoing, smul_smul]
      · cases hm : T.mate a with
        | none =>
          refine absurd hint ?_
          rw [d.fst_of_mem_legTangents ht hz, legPoint_one, ← ModelWithCorners.compl_boundary,
            mem_compl_iff, not_not, chart_inward_zero]
          exact (T.mem_boundary a.1 _ (card_zero_triangleCentre a.2)).2
            ⟨a.2, stdSimplex.map_succAbove_apply_self a.2 _, hm⟩
        | some b =>
          right
          cases ho : T.outgoing a
          · have hb : T.outgoing b = true := by simpa [ho] using T.outgoing_mate hm
            refine ⟨b, a, ⟨T.mate_symm a b hm, hb⟩, ?_⟩
            obtain ⟨h₁, h₂⟩ := d.legTangents_one hT (T.mate_symm a b hm) hb
            rwa [← h₁, ← h₂]
          · exact ⟨a, b, ⟨hm, ho⟩, (d.legTangents_one hT hm ho).1 ▸ hz⟩
    · rintro (⟨t, _, ⟨j, s, hs, k, hk, l, hl, c, rfl⟩, rfl⟩ | ⟨a, b, ⟨hm, ho⟩, hz⟩)
      · refine ⟨interior_of_not_boundary (chart_notMem_boundary T t (leg_mem_regularSet j hs)),
          (t, j), s, Ico_subset_Icc_self hs, ?_⟩
        rw [d.legTangents_of_lt hT (t, j) hs]
        refine ⟨_, ⟨k, hk, l, hl, c * outward (T.outgoing (t, j)), rfl⟩, ?_⟩
        have ho : outward (T.outgoing (t, j)) * outward (T.outgoing (t, j)) = 1 := by
          cases T.outgoing (t, j) <;> simp [outward]
        simp [outgoing, smul_smul] at ho ⊢
        simp [mul_assoc, ho]
      · refine ⟨?_, a, 1, right_mem_Icc.2 zero_le_one, (d.legTangents_one hT hm ho).1 ▸ hz⟩
        obtain ⟨_, ⟨k, hk, l, hl, c, rfl⟩, rfl⟩ := hz
        exact interior_of_not_boundary (T.sew_zero_notMem hm)
  · rw [d.figure_ribbons_snd hT hd]
    simp only [innerFigure, Prod.snd_sup, Prod.snd_iSup, sup_eq_union, iSup_eq_iUnion, mem_union,
      mem_iUnion, Figure.image, DualModel.crossFigure, mem_empty_iff_false, false_and,
      exists_false, ofPred_false, or_false]
    refine exists_congr fun c => ⟨fun h => ⟨_, rfl, h.1, h.2⟩, ?_⟩
    rintro ⟨_, rfl, h₁, h₂⟩
    exact ⟨h₁, h₂⟩

end TetraSystem

end DefectTQFT

end
