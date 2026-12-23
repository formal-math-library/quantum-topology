/-
The standard picture of a planar piece with one coupon, with the same value.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponDeform

/-!
# The standard picture of a coupon piece

The framing of a piece with lanes is turned towards the viewer and the piece is then moved to the
standard heights and places; neither step changes the value.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.CouponLanes.targetSpan`: the heights of a standard lane.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.exists_deformed`: the standard diagram of equal value.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A planar curve along which the height changes monotonically is a ribbon over the heights. -/
theorem curveFigure_planar_monotone {F H f : ℝ → ℝ} (σ : Bool) (X : C) (hH : Differentiable ℝ H)
    (hf : Differentiable ℝ f) (he : ∀ s, f (H s) = F s) :
    ((∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv H s) →
      curveFigure (fun s => (1 / 2, F s, H s)) (fun _ => (1, 0, 0)) (outward σ) X =
        planarFigure (H '' Icc 0 1) f (X, σ)) ∧
    ((∀ s ∈ Icc (0 : ℝ) 1, deriv H s < 0) →
      curveFigure (fun s => (1 / 2, F s, H s)) (fun _ => (1, 0, 0)) (outward σ) X =
        planarFigure (H '' Icc 0 1) f (X, !σ)) := by
  refine ⟨fun hpos => curveFigureOn_planar_reparam _ X hH hpos
    fun s _ => ⟨hf _, .of_forall he⟩, fun hneg => ?_⟩
  have hrev : (fun s : ℝ => -1 * s + 1) '' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext x
    simp only [mem_image, mem_Icc]
    exact ⟨by rintro ⟨s, hs, rfl⟩; constructor <;> linarith [hs.1, hs.2],
      fun hx => ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have e := curveFigureOn_comp_affine_of_neg (Icc (0 : ℝ) 1)
    (fun s => (((1 : ℝ) / 2, F s, H s) : ℝ × ℝ × ℝ)) (fun _ => (1, 0, 0)) (outward !σ) X
    (show (-1 : ℝ) < 0 by norm_num) 1
  have eσ : -outward (!σ) = outward σ := by cases σ <;> simp [outward]
  rw [hrev, eσ] at e
  rw [curveFigure, ← e, curveFigureOn_planar_reparam (H := fun s => H (-1 * s + 1)) (f := f) _ X
    (by fun_prop) (fun s hs => ?_) fun s _ => ⟨hf _, .of_forall fun t => he _⟩,
    ← Set.image_image H (fun s => -1 * s + 1), hrev]
  · rfl
  · rw [deriv_comp_affine, smul_eq_mul]
    have hm : -1 * s + 1 ∈ Icc (0 : ℝ) 1 := hrev ▸ mem_image_of_mem _ hs
    linarith [hneg _ hm]

variable {X Y : Boundary C} {D : Diagram X Y}

/-- A ribbon in the plane of the centres has its velocity in that plane. -/
theorem deriv_strand_fst_eq_zero (hD : IsUprightDiagram D)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (D.strand r) s).1 = 0 := by
  have h1 : HasDerivAt (fun s => (D.strand r s).1) (deriv (D.strand r) s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1.hasDerivWithinAt
    ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 / 2 : ℝ)).congr
      (fun x hx => (hD.inPlane r x hx).1) (hD.inPlane r s hs).1)

section

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Framing a piece towards the viewer gives a diagram with the same value. -/
theorem exists_reframed (hθ : TensorCat.IsRibbon θ) (hD : IsUprightDiagram D) (hX : X.IsCentred)
    (hY : Y.IsCentred) :
    ∃ (D' : Diagram X Y) (h : D'.shape =
      Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque),
      D.presentedVal hθ hX hY = (D'.ofShape _ h).presentedVal hθ hX hY := by
  set c : ℝ → ℝ := smoothStep 0 1
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hcc : ContDiff ℝ ∞ c := contDiff_smoothStep 0 1
  have key : ∀ t, ∃ E : Diagram X Y, E.shape = Shape.mk D.graph D.colouring D.strand
      (fun r s => (1 - c t) • D.framing r s + c t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) D.plaque := by
    intro t
    set ν : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ :=
      fun r s => (1 - c t) • D.framing r s + c t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with hν
    have hν1 : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (ν r s).1 := fun r s hs => by
      simp only [hν, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      rcases (hc t).1.lt_or_eq with h | h
      · nlinarith [(hD.inPlane r s hs).2, (hc t).2]
      · rw [← h]
        simpa using (hD.inPlane r s hs).2
    have hlev : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
    refine ⟨{ D with
      framing := ν
      framing_contDiff := fun r => by
        exact ((D.framing_contDiff r).const_smul _).add contDiff_const
      framing_independent := fun r s hs => ?_
      annular_periodic := fun r hr => by simp [hD.annular r] at hr
      legs_attached := fun k top => ?_
      free_end := fun b hb => ?_ }, rfl⟩
    · rw [LinearIndependent.pair_iff]
      intro p q h
      have h1 := congrArg Prod.fst h
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, deriv_strand_fst_eq_zero hD r hs, mul_zero,
        zero_add, Prod.fst_zero] at h1
      obtain rfl : q = 0 := (mul_eq_zero.1 h1).resolve_right (hν1 r s hs).ne'
      rw [zero_smul, add_zero, smul_eq_zero] at h
      exact ⟨h.resolve_right ((D.framing_independent r s hs).ne_zero 0), rfl⟩
    · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached k top
      refine ⟨xs, h1, h2, ?_⟩
      obtain ⟨hlen, h4⟩ := List.forall₂_iff_get.1 h3
      refine List.forall₂_iff_get.2 ⟨hlen, fun i hi hi' => ⟨(h4 i hi hi').1, (h4 i hi hi').2.1, ?_⟩⟩
      have hq : (xs.get ⟨i, hi'⟩, level top) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self (h2 _ (List.get_mem _ _)), hlev top⟩
      obtain ⟨yl, yr, zb, zt, hlr, hbt, hu⟩ := hD.upright k
      rw [(fderiv_plaque_rectangle hu hq).1, (fderiv_plaque_rectangle hu hq).2]
      simpa [det3, mul_assoc] using mul_pos (mul_pos (sub_pos.2 hlr) (sub_pos.2 hbt))
        (hν1 ((D.graph.legs k top).get ⟨i, hi⟩).1 _
          (hlev ((D.graph.legs k top).get ⟨i, hi⟩).2))
    · obtain ⟨top, a, ha, hcol, hdir, hv, hf, hev⟩ := D.free_end b hb
      have ha1 : a.2.1 = (1, 0) := by cases top <;> [exact (hX a ha).2; exact (hY a ha).2]
      refine ⟨top, a, ha, hcol, hdir, hv, ?_, ?_⟩
      · show (1 - c t) • D.framing b.1 (level b.2) + _ = _
        rw [hf, ha1]
        simp
      · filter_upwards [hev] with s hs
        exact ⟨hs.1, hs.2.1, by simp only [hν, hs.2.2]⟩
  let F : Diagram.Family X Y univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => D.strand r z.2
      framing := fun r z => (1 - c z.1) • D.framing r z.2 + c z.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      plaque := fun k z => D.plaque k z.2
      strand_contDiffOn := fun r => ((D.strand_contDiff r).comp contDiff_snd).contDiffOn
      framing_contDiffOn := fun r => (((contDiff_const.sub (hcc.comp contDiff_fst)).smul
        ((D.framing_contDiff r).comp contDiff_snd)).add
          ((hcc.comp contDiff_fst).smul contDiff_const)).contDiffOn
      plaque_contDiffOn := fun k => ((D.plaque_contDiff k).comp contDiff_snd).contDiffOn
      exists_diagram := fun t _ => key t }
  have hc0 : c 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hc1 : c 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have e1 : (F.diagram 1 (mem_univ _)).shape =
      Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque := by
    rw [Diagram.Family.shape_diagram]
    simp [F, Diagram.Family.shapeAt, hc1]
  refine ⟨F.diagram 1 (mem_univ _), e1, ?_⟩
  rw [Diagram.ofShape_eq, ← Diagram.Family.presentedVal_eq hθ hX hY univ F isOpen_univ
    ordConnected_univ hD.annular 0 1 (mem_univ _) (mem_univ _)]
  refine congrArg (fun E : Diagram X Y => E.presentedVal hθ hX hY) (F.eq_diagram _ ?_)
  simp [F, Diagram.Family.shapeAt, Diagram.shape, hc0]

end

namespace CouponLanes

variable (L : CouponLanes D)

/-- The heights of a lane in the standard picture. -/
def targetSpan (r : Fin D.graph.ribbons) : Set ℝ :=
  if r ∈ L.below then Icc 0 (7 / 12) else if r ∈ L.above then Icc (2 / 3) 1 else Icc 0 1

/-- The changed heights of a ribbon. -/
theorem image_profile {φ : ℝ → ℝ} (hφ : L.IsProfile φ)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) :
    (fun s => φ (ribbonHeight D r s)) '' Icc 0 1 = L.targetSpan r := by
  obtain ⟨hm, hb, ht⟩ := hφ.bounds
  have hc := hφ.contDiff.continuous
  have hI : ∀ a b, a ≤ b → φ '' uIcc a b = Icc (φ a) (φ b) := fun a b hab => by
    rw [uIcc_of_le hab]
    exact Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hm.monotone hx.1, hm.monotone hx.2⟩)
      (intermediate_value_Icc hab hc.continuousOn)
  rw [← image_image φ (ribbonHeight D r), image_ribbonHeight hmono r, targetSpan]
  have hall := L.mem_all r
  have hn := L.nodup
  simp only [List.nodup_append, List.mem_append] at hn hall
  by_cases hbl : r ∈ L.below
  · rw [if_pos hbl, (L.below_ends r hbl).1, (L.below_ends r hbl).2, hI _ _ L.bot_pos.le,
      hφ.map_zero, hb]
  rw [if_neg hbl]
  by_cases hab : r ∈ L.above
  · rw [if_pos hab, (L.above_ends r hab).1, (L.above_ends r hab).2, hI _ _ L.top_lt_one.le,
      hφ.map_one, ht]
  have hr : r ∈ L.lefts ++ L.rights := by
    simp only [List.mem_append]
    tauto
  rw [if_neg hab]
  rcases L.through_ends r hr with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
  · rw [hI _ _ zero_le_one, hφ.map_zero, hφ.map_one]
  · rw [uIcc_comm, hI _ _ zero_le_one, hφ.map_zero, hφ.map_one]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The standard diagram of equal value.** -/
theorem exists_deformed (hθ : TensorCat.IsRibbon θ) (hD : IsUprightDiagram D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    {e : Fin D.graph.ribbons → ℝ → ℝ} (he : L.IsTarget e) :
    ∃ D₁ : Diagram X Y, D.presentedVal hθ hX hY = D₁.presentedVal hθ hX hY ∧
      (∀ z, z ∈ D₁.figure.1 ↔
        ∃ r, z ∈ (planarFigure (L.targetSpan r) (L.lane e r) (endOf D r)).1) ∧
      D₁.figure.2 = {(unitSquare.domRestrict fun q =>
        (1 / 2, 5 / 16 + q.1 / 8, 7 / 12 + q.2 / 12),
        Arrow.mk (D.colouring.coupon L.coupon))} := by
  obtain ⟨φ, hφ⟩ := L.exists_profile
  have hgood := fun u hu => L.isGood_deformCurves hD hX hY hmono he hφ (u := u) hu
  obtain ⟨E₀, hE₀⟩ := (hgood 0 (left_mem_Icc.2 zero_le_one)).exists_diagram hX hY
  obtain ⟨E₁, hE₁⟩ := (hgood 1 (right_mem_Icc.2 zero_le_one)).exists_diagram hX hY
  obtain ⟨D', hD', hval⟩ := exists_reframed hθ hD hX hY
  refine ⟨E₁.ofShape _ hE₁, hval.trans (Eq.trans ?_ (PlanarCurves.presentedVal_eq_of_family hθ
    (L.deformCurves e φ) (fun r => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) hgood hX hY
    (D := E₀.ofShape _ hE₀) rfl rfl)), fun z => ?_, ?_⟩
  · -- the reframed piece has the figure of the first stage
    refine Diagram.presentedVal_eq_of_figure_eq hθ hX hY ?_
    have hs : ∀ r, EqOn (D.strand r) (fun s => (1 / 2, (L.deformCurves e φ 0).curve r s))
        (Icc 0 1) := fun r s hs => by
      simp only [deformCurves, sub_zero, one_mul, zero_mul, add_zero]
      exact (L.strand_eq r s hs).trans (by rw [← L.strand_snd_fst r hs])
    have hp : ∀ c, unitSquare.domRestrict (D.plaque c) =
        unitSquare.domRestrict fun q => (1 / 2, (L.deformCurves e φ 0).square c q) := fun c => by
      funext q
      simp only [domRestrict_apply, deformCurves, PlanarCurves.square, sub_zero, one_mul, zero_mul,
        add_zero]
      rw [L.unique c, L.plaque_eq q q.2]
    refine Prod.ext (Set.ext fun z => exists_congr fun r => ?_)
      (congrArg range (funext fun c => ?_))
    · exact Set.ext_iff.1 (congrArg Prod.fst (curveFigureOn_congr zero_lt_one
        ((D.strand_contDiff r).differentiable (by simp))
        ((differentiable_const _).prodMk
          ((L.contDiff_deformCurves he hφ 0 r).differentiable (by simp)))
        (hs r) (fun _ _ => rfl) (outward (D.graph.dir r)) (D.colouring.ribbon r))) z
    · exact Prod.ext (hp c) rfl
  · have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => ribbonHeight D r z.2 :=
      (D.strand_contDiff r).snd.snd.comp contDiff_snd
    have hF : ContDiff ℝ ∞ (L.lane e r) := contDiff_laneTarget (he.contDiff r) _ _
    exact (((contDiff_const.sub contDiff_fst).mul
      ((D.strand_contDiff r).snd.fst.comp contDiff_snd)).add
        (contDiff_fst.mul (hF.comp (hφ.contDiff.comp ht)))).prodMk
      (((contDiff_const.sub contDiff_fst).mul ht).add (contDiff_fst.mul (hφ.contDiff.comp ht)))
  · simp only [deformCurves]
    fun_prop
  · simp only [deformCurves]
    fun_prop
  · simp only [deformCurves]
    fun_prop
  · refine exists_congr fun (r : Fin D.graph.ribbons) => ?_
    have hH : Differentiable ℝ fun s => φ (ribbonHeight D r s) :=
      (hφ.contDiff.differentiable (by simp)).comp
        ((D.strand_contDiff r).snd.snd.differentiable (by simp))
    have hf : Differentiable ℝ (L.lane e r) :=
      (contDiff_laneTarget (he.contDiff r) _ _).differentiable (by simp)
    have hd : ∀ s, deriv (fun s => φ (ribbonHeight D r s)) s =
        deriv φ (ribbonHeight D r s) * (deriv (D.strand r) s).2.2 := fun s =>
      (((hφ.contDiff.differentiable (by simp)) _).hasDerivAt.comp s
        (hasDerivAt_ribbonHeight (D := D) r s)).deriv
    have hc : (fun s => ((1 / 2 : ℝ), (L.deformCurves e φ 1).curve r s)) =
        fun s => (1 / 2, L.lane e r (φ (ribbonHeight D r s)), φ (ribbonHeight D r s)) := by
      funext s
      simp [deformCurves]
    obtain ⟨hup, hdown⟩ := curveFigure_planar_monotone (C := C)
      (F := fun s => L.lane e r (φ (ribbonHeight D r s))) (D.graph.dir r) (D.colouring.ribbon r)
      hH hf fun s => rfl
    show z ∈ (curveFigureOn (Icc 0 1) (fun s => ((1 / 2 : ℝ), (L.deformCurves e φ 1).curve r s))
      (fun _ => (1, 0, 0)) (outward (D.graph.dir r)) (D.colouring.ribbon r)).1 ↔ _
    rw [hc, ← L.image_profile hφ hmono r]
    by_cases h : ribbonHeight D r 0 < ribbonHeight D r 1
    · rw [show endOf D r = (D.colouring.ribbon r, D.graph.dir r) from congrArg _ (if_pos h)]
      exact Set.ext_iff.1 (congrArg Prod.fst (hup fun s hs => by
        rw [hd]
        exact mul_pos (hφ.deriv_pos _) ((deriv_ribbonHeight_sign hmono r hs).1 h))) z
    · rw [show endOf D r = (D.colouring.ribbon r, !D.graph.dir r) from congrArg _ (if_neg h)]
      exact Set.ext_iff.1 (congrArg Prod.fst (hdown fun s hs => by
        rw [hd]
        exact mul_neg_of_pos_of_neg (hφ.deriv_pos _) ((deriv_ribbonHeight_sign hmono r hs).2
          (lt_of_le_of_ne (not_lt.1 h) fun e => zero_ne_one (injOn_ribbonHeight hmono r
            (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e.symm))))) z
  · refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      obtain rfl := L.unique c
      refine Prod.ext (funext fun q => ?_) rfl
      simp only [domRestrict_apply, Diagram.ofShape, PlanarCurves.shape, deformCurves,
        PlanarCurves.square]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp; try ring)
    · rintro rfl
      refine ⟨L.coupon, Prod.ext (funext fun q => ?_) rfl⟩
      simp only [domRestrict_apply, Diagram.ofShape, PlanarCurves.shape, deformCurves,
        PlanarCurves.square]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp; try ring)

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end
