/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteRegular

/-!
# The figure of a dual graph, leg by leg

The tangents of the strands of the dual graph of a regular system are read at the points of the
legs.  A map of bordisms that carries the tetrahedra of a system to some of those of another one
carries these tangents along, wherever the point is inside.

## Main definitions

* `DefectTQFT.TetraSystem.DualData.legTangents`: the tangents of the figure at a point of a leg.

## Main results

* `DefectTQFT.TetraSystem.DualData.figure_ribbons_fst`: the figure is made of them.
* `DefectTQFT.TetraSystem.DualData.legTangents_image`: they are carried along.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- The tangents of a figure at a point of a coloured framed strand. -/
def strandTangents (γ : ℝ → TangentBundle (𝓡∂ (2 + 1)) X) (s : ℝ) (col : C) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨(γ s).proj,
    (a • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) s (1 : ℝ),
      b • (γ s).2 +
        c • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) s (1 : ℝ),
      col)⟩}

/-- A map carries the tangents of a strand to those of its image, run faster or slower. -/
theorem strandTangents_image {k : X → Y} {γ : ℝ → TangentBundle (𝓡∂ (2 + 1)) X}
    {γ' : ℝ → TangentBundle (𝓡∂ (2 + 1)) Y} {s r m : ℝ} {col col' : C} (hcol : col' = col)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1)
      (r * s + m))
    (hk : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (γ (r * s + m)).proj)
    (h : ∀ᶠ u in 𝓝[Icc 0 1] s, r * u + m ∈ Icc (0 : ℝ) 1 ∧
      γ' u = tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (γ (r * u + m))) :
    strandTangents γ' s col' =
      (fun z => ⟨k z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k z.1 z.2.2.1, z.2.2.2⟩) ''
        strandTangents γ (r * s + m) col := by
  subst hcol
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (γ (r * s + m)).proj
  let v : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) (r * s + m) (1 : ℝ)
  have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ' u).proj) (Icc 0 1) s (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))) = D (r • v) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
    have hφ : HasDerivAt (fun u : ℝ => r * u + m) r s := by
      simpa using ((hasDerivAt_id s).const_mul r).add_const m
    have h1 := hγ.hasMFDerivWithinAt.comp s hφ.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      (subset_preimage_image (fun u : ℝ => r * u + m)
        (Icc (0 : ℝ) 1 ∩ (fun u => r * u + m) ⁻¹' Icc 0 1) |>.trans
        (preimage_mono (image_subset_iff.2 fun u hu => hu.2)))
    have h2 := hk.hasMFDerivAt.comp_hasMFDerivWithinAt s h1
    have h3 := (h2.mono_of_mem_nhdsWithin (t := Icc (0 : ℝ) 1)
      (inter_mem self_mem_nhdsWithin (h.mono fun u hu => hu.1))).congr_of_eventuallyEq
      (f₁ := fun u => (γ' u).proj) (h.mono fun u hu => congrArg Bundle.TotalSpace.proj hu.2)
      (congrArg Bundle.TotalSpace.proj (h.self_of_nhdsWithin hs).2)
    rw [h3.mfderivWithin hu]
    show D ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) (r * s + m))
      ((ContinuousLinearMap.toSpanSingleton ℝ r) (1 : ℝ))) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) (r * s + m)
    show D (L r) = D (r • L (1 : ℝ))
    rw [← L.map_smul, smul_eq_mul, mul_one]
  have he := (h.self_of_nhdsWithin hs).2
  let w : EuclideanSpace ℝ (Fin (2 + 1)) := (γ (r * s + m)).2
  let w' : EuclideanSpace ℝ (Fin (2 + 1)) := (γ' s).2
  have hw : w' = D w := by
    show (γ' s).2 = _
    rw [he]
    rfl
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨a * r, mul_pos ha hr, b, hb, c * r, rfl⟩, ?_⟩
    refine Sigma.ext (congrArg Bundle.TotalSpace.proj he).symm (heq_of_eq ?_)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show D ((a * r) • v) = a • _
      rw [hvel, mul_smul, map_smul]
    · show D (b • w + (c * r) • v) = b • w' + c • _
      rw [hvel, hw, map_add, map_smul, mul_smul, map_smul]
  · rintro ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨a / r, div_pos ha hr, b, hb, c / r, ?_⟩
    refine Sigma.ext (congrArg Bundle.TotalSpace.proj he).symm (heq_of_eq ?_)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show D (a • v) = (a / r) • _
      rw [hvel, ← map_smul, smul_smul, div_mul_cancel₀ _ hr.ne']
    · show D (b • w + c • v) = b • w' + (c / r) • _
      rw [hvel, hw, map_add, map_smul, map_smul, ← map_smul D (c / r), smul_smul,
        div_mul_cancel₀ _ hr.ne', map_smul]

namespace TetraSystem

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

theorem arcParam_mem (a : Fin T.card × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arcParam a t ∈ Icc (0 : ℝ) 1 := by
  cases hm : T.mate a <;> simp only [arcParam, hm, Option.elim] <;> split <;>
    constructor <;> linarith [ht.1, ht.2]

/-- The strand at the parameter of a point of a leg passes through it. -/
theorem proj_arcFrame_arcParam (a : Fin T.card × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.arcFrame (T.arcOf a).1 (T.arcParam a t)).proj = T.legPoint a t := by
  cases hm : T.mate a with
  | none =>
    rw [T.arcOf_of_isArc (Or.inr hm), arcFrame_of_none hm]
    simp only [arcParam, hm, Option.elim, legFrame]
    cases T.outgoing a <;> simp
  | some d =>
    cases ho : T.outgoing a
    · have hna : ¬ T.IsArc a := by simp [IsArc, ho, hm]
      rw [T.arcOf_val_of_not hna hm, arcFrame_of_some (T.mate_symm a d hm)]
      simp only [arcParam, hm, Option.elim, ho, Bool.false_eq_true, if_false]
      rcases ht.2.lt_or_eq with h | rfl
      · rw [if_neg (by linarith)]
        simp only [legFrame]
        congr 1
        ring
      · rw [if_pos (by norm_num)]
        simp only [legFrame, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, legPoint_one]
        exact (T.chart_inward_mate hm (by norm_num) (by norm_num)).symm
    · rw [T.arcOf_of_isArc (Or.inl ho), arcFrame_of_some hm]
      simp only [arcParam, hm, Option.elim, ho, if_true]
      rw [if_pos (by linarith [ht.2])]
      simp only [legFrame]
      congr 1
      ring

variable [Category.{v} C] [MonoidalCategory C]

/-- The tangents of the figure at the point `t` of the leg to a face. -/
def DualData.legTangents (d : T.DualData C) (a : Fin T.card × Fin 4) (t : ℝ) :
    Set (Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  strandTangents (T.arcFrame (T.arcOf a).1) (T.arcParam a t) (d.obj a)

theorem DualData.fst_of_mem_legTangents (d : T.DualData C) {a : Fin T.card × Fin 4} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    {z : Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ d.legTangents a t) : z.1 = T.legPoint a t := by
  obtain ⟨_, -, _, -, _, rfl⟩ := hz
  exact proj_arcFrame_arcParam a ht

variable [RightRigidCategory C]

/-- The figure of the dual graph is made of the tangents at the inner points of the legs. -/
theorem DualData.figure_ribbons_fst {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface}
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (d : T.DualData C)
    (hT : T.IsRegular) (hd : d.MarksMatch)
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    z ∈ (d.ribbons hT hd).figure.1 ↔ z.1 ∈ (𝓡∂ (2 + 1)).interior W.carrier ∧
      ∃ a, ∃ t ∈ Icc (0 : ℝ) 1, z ∈ d.legTangents a t := by
  have hout : ∀ r, outward ((d.ribbons hT hd).graph.dir r) = 1 := fun r => by
    simp [DualData.ribbons, dualGraph, outward]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, hint, rfl⟩
    obtain ⟨e, u, hu, -, harc, hsu⟩ := exists_legPoint (T.arcEquiv.symm r).2 hs
    refine ⟨hint, e, u, hu, a, ha, b, hb, c, ?_⟩
    have hc : d.obj e = (d.ribbons hT hd).colouring.ribbon r :=
      (d.obj_arcOf e).symm.trans (by rw [harc]; rfl)
    rw [hout, mul_one, ← hc, ← hsu, harc]
    rfl
  · rintro ⟨hint, e, u, hu, a, ha, b, hb, c, rfl⟩
    refine ⟨T.arcEquiv (T.arcOf e), T.arcParam e u, arcParam_mem e hu, a, ha, b, hb, c, ?_, ?_⟩
    · simpa [DualData.ribbons] using hint
    · erw [hout, mul_one]
      have hc : (d.ribbons hT hd).colouring.ribbon (T.arcEquiv (T.arcOf e)) = d.obj e := by
        show d.obj (T.arcEquiv.symm (T.arcEquiv (T.arcOf e))).1 = _
        rw [Equiv.symm_apply_apply, d.obj_arcOf]
      rw [hc]
      generalize hr : T.arcEquiv (T.arcOf e) = r
      have hr' : T.arcOf e = T.arcEquiv.symm r := by rw [← hr, Equiv.symm_apply_apply]
      rw [hr']
      rfl

section Image

variable {P' Q' : ClosedOrientedManifold 2} {U : BordismB P' Q'}
  {R : TetraSystem U.carrier ((𝓡∂ (2 + 1)).boundary U.carrier)} {k : U.carrier → V.carrier}
  {ι : Fin R.card × Fin 4 → Fin T.card × Fin 4}

/-- A map that carries tetrahedra to tetrahedra carries the framed legs along, inside. -/
theorem legFrame_image (hR : R.IsRegular) (hT : T.IsRegular)
    (hk : ∀ x ∉ (𝓡∂ (2 + 1)).boundary U.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k x)
    (hι : ∀ a, (ι a).2 = a.2) (hchart : ∀ a p, T.chart (ι a).1 p = k (R.chart a.1 p))
    (hmate : ∀ a a', R.mate a = some a' → T.mate (ι a) = some (ι a'))
    (a : Fin R.card × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hint : t < 1 ∨ R.mate a ≠ none) :
    T.legFrame (ι a) t = tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (R.legFrame a t) := by
  have hc : T.chart (ι a).1 = k ∘ R.chart a.1 := funext (hchart a)
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hreg := (hR.chart_regular a.1 _ (leg_mem_regularSet a.2 ⟨ht.1, hlt⟩)).1
    rw [legFrame_of_ne _ hlt.ne, legFrame_of_ne _ hlt.ne, hι, hc,
      tangentMap_comp_at _ (hk _ (chart_notMem_boundary R a.1 (leg_mem_regularSet a.2 ⟨ht.1, hlt⟩)))
        (hreg.mdifferentiableAt (by simp))]
  · obtain ⟨a', ha⟩ := Option.ne_none_iff_exists'.1 (hint.resolve_left (lt_irrefl 1))
    obtain ⟨ε, hε, -, h₁⟩ := legFrame_eq_sew hR ha
    obtain ⟨ε', hε', -, h₂⟩ := legFrame_eq_sew hT (hmate a a' ha)
    have hsew : T.sew (ι a) (ι a') = k ∘ R.sew a a' := funext fun w => by
      simp only [sew, Function.comp_apply, hι, hchart]
      split_ifs <;> rfl
    rw [(h₁ 1 ⟨by linarith, le_rfl⟩).1, (h₂ 1 ⟨by linarith, le_rfl⟩).1, hsew]
    have e : ((0 : ℝ), (0 : ℝ), (-(17 / 20 * (1 - 1)) : ℝ)) = (0 : ℝ × ℝ × ℝ) := by simp
    rw [e, tangentMap_comp_at (g := k) (f := R.sew a a')
      (⟨0, ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
      (hk _ (R.sew_zero_notMem ha)) ((hR.sew_regular a a' ha).mdifferentiableAt (by simp))]

omit [RightRigidCategory C] in
/-- A map that carries tetrahedra to tetrahedra carries the tangents of the figure along. -/
theorem DualData.legTangents_image (d : R.DualData C) (d' : T.DualData C) (hR : R.IsRegular)
    (hT : T.IsRegular)
    (hk : ∀ x ∉ (𝓡∂ (2 + 1)).boundary U.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k x)
    (hι : ∀ a, (ι a).2 = a.2) (hchart : ∀ a p, T.chart (ι a).1 p = k (R.chart a.1 p))
    (hmate : ∀ a a', R.mate a = some a' → T.mate (ι a) = some (ι a'))
    (hout : ∀ a, T.outgoing (ι a) = R.outgoing a) (hobj : ∀ a, d'.obj (ι a) = d.obj a)
    (a : Fin R.card × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : R.legPoint a t ∉ (𝓡∂ (2 + 1)).boundary U.carrier) :
    d'.legTangents (ι a) t =
      (fun z => ⟨k z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k z.1 z.2.2.1, z.2.2.2⟩) '' d.legTangents a t := by
  have hs := R.arcParam_mem a ht
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun u => (R.arcFrame (R.arcOf a).1 u).proj) (Icc 0 1) (R.arcParam a t) :=
    ((Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt _
      (arcFrame_smooth hR _ hs).1).mdifferentiableWithinAt (by simp)
  have hkx : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k
      (R.arcFrame (R.arcOf a).1 (R.arcParam a t)).proj := by
    rw [proj_arcFrame_arcParam a ht]
    exact hk _ hx
  suffices h : ∃ r > (0 : ℝ), ∃ m, r * T.arcParam (ι a) t + m = R.arcParam a t ∧
      ∀ᶠ u in 𝓝[Icc 0 1] T.arcParam (ι a) t, r * u + m ∈ Icc (0 : ℝ) 1 ∧
        T.arcFrame (T.arcOf (ι a)).1 u =
          tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (R.arcFrame (R.arcOf a).1 (r * u + m)) by
    obtain ⟨r, hr, m, hrm, hev⟩ := h
    rw [DualData.legTangents, DualData.legTangents, ← hrm]
    exact strandTangents_image (hobj a) (T.arcParam_mem _ ht) hr (hrm ▸ hγ) (hrm ▸ hkx) hev
  have himage := fun c (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (h : u < 1 ∨ R.mate c ≠ none) =>
    legFrame_image hR hT hk hι hchart hmate c hu h
  cases hm : R.mate a with
  | some a' =>
    have hm' := hmate a a' hm
    refine ⟨1, one_pos, 0, ?_, ?_⟩
    · simp only [arcParam, hm, hm', Option.elim, hout]
      ring
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine ⟨by simpa using hu, ?_⟩
    simp only [one_mul, add_zero]
    -- the strand runs through the two legs
    have key : ∀ c c', R.mate c = some c' →
        T.arcFrame (ι c) u = tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (R.arcFrame c u) := by
      intro c c' hc
      rw [arcFrame_of_some hc, arcFrame_of_some (hmate c c' hc)]
      split_ifs with h
      · exact himage c _ ⟨by linarith [hu.1], by linarith⟩ (Or.inr (by simp [hc]))
      · exact himage c' _ ⟨by linarith [hu.2], by linarith⟩
          (Or.inr (by simp [R.mate_symm c c' hc]))
    cases ho : R.outgoing a
    · rw [R.arcOf_val_of_not (by simp [IsArc, ho, hm]) hm,
        T.arcOf_val_of_not (by simp [IsArc, hout, ho, hm']) hm']
      exact key a' a (R.mate_symm a a' hm)
    · rw [R.arcOf_of_isArc (Or.inl ho), T.arcOf_of_isArc (Or.inl ((hout a).trans ho))]
      exact key a a' hm
  | none =>
    have hlt : t < 1 := ht.2.lt_or_eq.resolve_right fun h => hx (by
      subst h
      rw [legPoint_one, chart_inward_zero]
      exact (R.mem_boundary a.1 _ (card_zero_triangleCentre a.2)).2
        ⟨a.2, stdSimplex.map_succAbove_apply_self a.2 _, hm⟩)
    rw [R.arcOf_of_isArc (Or.inr hm)]
    cases hm' : T.mate (ι a) with
    | none =>
      refine ⟨1, one_pos, 0, ?_, ?_⟩
      · simp only [arcParam, hm, hm', Option.elim, hout]
        ring
      rw [T.arcOf_of_isArc (Or.inr hm')]
      simp only [arcParam, hm', Option.elim, hout]
      have hev : ∀ᶠ u in 𝓝[Icc 0 1] (if R.outgoing a = true then t else 1 - t),
          (if R.outgoing a = true then u else 1 - u) < 1 := by
        refine mem_nhdsWithin_of_mem_nhds ?_
        cases R.outgoing a
        · exact (isOpen_lt (by simp; fun_prop) continuous_const).mem_nhds (by simpa using hlt)
        · exact (isOpen_lt (by simp; fun_prop) continuous_const).mem_nhds (by simpa using hlt)
      filter_upwards [hev, self_mem_nhdsWithin] with u hu hu'
      refine ⟨by simpa using hu', ?_⟩
      simp only [one_mul, add_zero]
      rw [arcFrame_of_none hm', arcFrame_of_none hm, hout]
      exact himage a _ (by split <;> constructor <;> linarith [hu'.1, hu'.2]) (Or.inl hu)
    | some d'' =>
      rcases Bool.eq_false_or_eq_true (R.outgoing a) with ho | ho
      swap
      · have hna : ¬ T.IsArc (ι a) := by simp [IsArc, hout, ho, hm']
        refine ⟨2, two_pos, -1, ?_, ?_⟩
        · simp only [arcParam, hm, hm', Option.elim, hout, ho, Bool.false_eq_true, if_false]
          ring
        rw [T.arcOf_val_of_not hna hm']
        have hgt : 1 / 2 < T.arcParam (ι a) t := by
          simp only [arcParam, hm', Option.elim, hout, ho, Bool.false_eq_true, if_false]
          linarith
        filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hgt),
          self_mem_nhdsWithin] with u hu hu'
        refine ⟨⟨by linarith, by linarith [hu'.2]⟩, ?_⟩
        rw [arcFrame_of_some (T.mate_symm _ _ hm'), if_neg (not_le.2 hu), arcFrame_of_none hm, ho,
          if_neg Bool.false_ne_true, show 1 - (2 * u + -1) = 2 - 2 * u by ring]
        exact himage a _ ⟨by linarith [hu'.2], by linarith⟩ (Or.inl (by linarith))
      · refine ⟨2, two_pos, 0, ?_, ?_⟩
        · simp only [arcParam, hm, hm', Option.elim, hout, ho, if_true]
          ring
        rw [T.arcOf_of_isArc (Or.inl ((hout a).trans ho))]
        have hl : T.arcParam (ι a) t < 1 / 2 := by
          simp only [arcParam, hm', Option.elim, hout, ho, if_true]
          linarith
        filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hl),
          self_mem_nhdsWithin] with u hu hu'
        refine ⟨⟨by linarith [hu'.1], by linarith⟩, ?_⟩
        rw [arcFrame_of_some hm', if_pos hu.le, arcFrame_of_none hm, ho, if_pos rfl, add_zero]
        exact himage a _ ⟨by linarith [hu'.1], by linarith⟩ (Or.inl (by linarith))

end Image

end TetraSystem

end DefectTQFT

end
