/-
The two sides of the glued disc of a gluing cobordism.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapCoord
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.Quotient
import Canon.Lemmas.DefectTQFT.Manifold.InverseNearCompact
import Canon.Lemmas.DefectTQFT.Manifold.SlabPush
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The sides of a glued disc

Near the top, a parametrisation of a gluing cobordism is read in the depth and the coordinates of a
cap on each of the two sides of a glued disc.  In a chart of the bordism round a part of the disc
each side continues smoothly past the disc, with invertible differential.

## Main definitions

* `DefectTQFT.FRS.discSegment δ`: the part of the meridian in a coupon of width `δ`.
* `DefectTQFT.FRS.ArcPairs.capSide P q i b`: the side `b` of the disc `i`.

## Main results

* `DefectTQFT.FRS.IsGluingParam.capSide_eq`: points met twice lie on the disc.
* `DefectTQFT.FRS.IsGluingParam.exists_sideExtension`: the continuation.
-/

open CategoryTheory DGGPR RibbonGraphB Set Topology Function
open Metric (ball)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The point of the plane on the meridian at the coordinate `x`. -/
def meridianPt (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1

theorem meridianPt_apply (x : ℝ) : meridianPt x 0 = x ∧ meridianPt x 1 = 0 := by
  simp [meridianPt]

theorem eq_meridianPt {w : EuclideanSpace ℝ (Fin 2)} (hw : w 1 = 0) : w = meridianPt (w 0) := by
  ext k
  fin_cases k <;> simp [meridianPt, hw]

theorem contDiff_meridianPt : ContDiff ℝ ∞ meridianPt :=
  contDiff_id.smul contDiff_const

/-- The part of the meridian in a coupon of width `δ`. -/
def discSegment (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  meridianPt '' Icc (-(δ / 2)) (δ / 2)

theorem isCompact_discSegment (δ : ℝ) : IsCompact (discSegment δ) :=
  isCompact_Icc.image contDiff_meridianPt.continuous

theorem mem_discSegment_iff {δ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ discSegment δ ↔ w 1 = 0 ∧ w 0 ∈ Icc (-(δ / 2)) (δ / 2) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(meridianPt_apply x).2, by rwa [(meridianPt_apply x).1]⟩
  · exact fun ⟨h1, h0⟩ => ⟨w 0, h0, (eq_meridianPt h1).symm⟩

theorem discSegment_subset_ball {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    discSegment δ ⊆ ball 0 1 := fun w hw => by
  obtain ⟨h1, h0⟩ := mem_discSegment_iff.1 hw
  refine mem_ball_of_sq_add_sq_lt_one ?_
  rw [h1]
  have := sq_le_sq' h0.1 h0.2
  nlinarith [hδ.1, hδ.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ}

/-- The side `b` of the disc `i`: at depth `z.1` below the point of the cap over `z.2`. -/
def ArcPairs.capSide (P : ArcPairs S) {X : Type}
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) (i : Fin P.num) (b : Bool)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : X :=
  cylinderLift q (slabParam 1 (-1) (P.capCoord i b) z)

/-- The point of the cylinder at depth `z.1` below the cap. -/
def ArcPairs.capDepth (P : ArcPairs S) (i : Fin P.num) (b : Bool)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : Icc (0 : ℝ) 1 × S.surface.carrier :=
  (projIcc (0 : ℝ) 1 zero_le_one (1 - z.1), P.capCoord i b z.2)

theorem ArcPairs.capSide_eq_depth (P : ArcPairs S) {X : Type}
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) (i : Fin P.num) (b : Bool)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : P.capSide q i b z = q (P.capDepth i b z) := by
  simp [capSide, cylinderLift, slabParam, capDepth, sub_eq_add_neg]

theorem ArcPairs.capDepth_fst {i : Fin P.num} {b : Bool} {z : ℝ × EuclideanSpace ℝ (Fin 2)}
    (h : z.1 ∈ Icc (0 : ℝ) 1) : ((P.capDepth i b z).1 : ℝ) = 1 - z.1 := by
  show (projIcc (0 : ℝ) 1 zero_le_one (1 - z.1) : ℝ) = _
  rw [projIcc_of_mem zero_le_one ⟨by linarith [h.2], by linarith [h.1]⟩]

theorem ArcPairs.capCoord_notMem_rims {i : Fin P.num} {b : Bool}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) : P.capCoord i b w ∉ P.rims := by
  intro h
  obtain ⟨j, c, p, ⟨hp, hp0⟩, e⟩ : ∃ j c p, (p ∈ hemisphere c ∧ p.2.2 = 0) ∧
      P.cap j c p = P.capCoord i b w := by
    simpa [ArcPairs.rims, and_assoc] using h
  obtain ⟨-, -, rfl⟩ := P.cap_injective j i c b _ _ hp (capPoint_mem hw).1 e
  exact (capPoint_mem hw).2 hp0

theorem ArcPairs.capDepth_notMem_seam {i : Fin P.num} {b : Bool}
    {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hw : z.2 ∈ ball 0 1) : P.capDepth i b z ∉ P.seam :=
  fun h => capCoord_notMem_rims hw h.2

theorem ArcPairs.identified_capCoord (i : Fin P.num) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) : P.Identified (P.capCoord i true w) (P.capCoord i false w) :=
  ⟨i, _, (capPoint_mem hw).1, Or.inl ⟨rfl, by rw [flipZ_capPoint]; rfl⟩⟩

/-- The coupon in depth and cap coordinates. -/
theorem ArcPairs.couponSquare_eq_capSide {X : Type} (q : Icc (0 : ℝ) 1 × S.surface.carrier → X)
    (δ : ℝ) (i : Fin P.num) (a : unitSquare) :
    P.couponSquare q δ i a =
      if (a : ℝ × ℝ).2 ≤ 1 / 2 then
        P.capSide q i false (1 / 4 - (a : ℝ × ℝ).2 / 2, meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2)))
      else P.capSide q i true
        (((a : ℝ × ℝ).2 - 1 / 2) / 2, meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2))) := by
  have hside : side false = -1 ∧ side true = 1 := by simp [side]
  obtain ⟨e0, e1⟩ := meridianPt_apply (δ * ((a : ℝ × ℝ).1 - 1 / 2))
  unfold ArcPairs.couponSquare
  dsimp only
  split_ifs <;> rw [P.capSide_eq_depth] <;> refine congrArg q ?_ <;>
    simp only [ArcPairs.capDepth, ArcPairs.capCoord, capPoint, e0, e1, hside.1, hside.2] <;>
    refine Prod.ext (congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_) (congrArg (P.cap i _) ?_)
  all_goals first | ring1 | simp

namespace IsGluingParam

variable {i j : Fin P.num}

/-- The two sides agree on the disc. -/
theorem capSide_zero (h : IsGluingParam P glue N q δ) {b c : Bool}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) :
    P.capSide q i b ((0 : ℝ), w) = P.capSide q i c ((0 : ℝ), w) := by
  have key : P.capSide q i true ((0 : ℝ), w) = P.capSide q i false ((0 : ℝ), w) := by
    rw [P.capSide_eq_depth, P.capSide_eq_depth]
    exact (h.eq_iff _ _).2 (Or.inr ⟨by rw [ArcPairs.capDepth_fst (by simp)]; norm_num,
      by rw [ArcPairs.capDepth_fst (by simp)]; norm_num, ArcPairs.identified_capCoord i hw⟩)
  cases b <;> cases c <;> first | rfl | exact key | exact key.symm

/-- Points met twice are on the disc, at the same coordinates. -/
theorem capSide_eq (h : IsGluingParam P glue N q δ) {b c : Bool}
    {z z' : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : z.1 ∈ Icc (0 : ℝ) 1) (hw : z.2 ∈ ball 0 1)
    (hz' : z'.1 ∈ Icc (0 : ℝ) 1) (hw' : z'.2 ∈ ball 0 1)
    (e : P.capSide q i b z = P.capSide q j c z') : i = j ∧ z = z' ∧ (z.1 ≠ 0 → b = c) := by
  rw [P.capSide_eq_depth, P.capSide_eq_depth, h.eq_iff] at e
  rcases e with e | ⟨e1, e2, k, p, hp, hor⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e1' := congrArg Subtype.val e1
    rw [ArcPairs.capDepth_fst hz, ArcPairs.capDepth_fst hz'] at e1'
    obtain ⟨hi, hb, hww⟩ := (ArcPairs.capCoord_eq_iff hw hw').1 e2
    exact ⟨hi, Prod.ext (by linarith) hww, fun _ => hb⟩
  · rw [ArcPairs.capDepth_fst hz] at e1
    rw [ArcPairs.capDepth_fst hz'] at e2
    have h0 : z.1 = z'.1 := by linarith
    have key : ∀ {l l' : Fin P.num} {d d' : Bool} {u u' : EuclideanSpace ℝ (Fin 2)},
        u ∈ ball 0 1 → u' ∈ ball 0 1 → P.capCoord l d u = P.cap k true p →
        P.capCoord l' d' u' = P.cap k false (flipZ p) → l = l' ∧ u = u' := by
      intro l l' d d' u u' hu hu' f1 f2
      obtain ⟨rfl, rfl, rfl⟩ := P.cap_injective l k d true _ _ (capPoint_mem hu).1 hp f1
      rw [flipZ_capPoint] at f2
      obtain ⟨hl, -, hu⟩ := (ArcPairs.capCoord_eq_iff hu' hu).1 f2
      exact ⟨hl.symm, hu.symm⟩
    have : i = j ∧ z.2 = z'.2 := by
      rcases hor with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact key hw hw' f1 f2
      · obtain ⟨hl, hu⟩ := key hw' hw f1 f2
        exact ⟨hl.symm, hu.symm⟩
    exact ⟨this.1, Prod.ext h0 this.2, fun hne => absurd (by linarith) hne⟩

/-- The sides are smooth up to the disc. -/
theorem contMDiffWithinAt_capSide (h : IsGluingParam P glue N q δ) {b : Bool}
    {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : z.1 ∈ Icc (0 : ℝ) 1) (hw : z.2 ∈ ball 0 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞ (P.capSide q i b)
      {y | y.1 ∈ Icc (0 : ℝ) 1} z := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (P.capDepth i b) {y | y.1 ∈ Icc (0 : ℝ) 1} z := by
    refine ContMDiffWithinAt.prodMk ?_ ?_
    · refine (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (1 - z.1)
        (show (1 - z.1) ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hz.2], by linarith [hz.1]⟩)).comp z
        (show ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ (Fin 2) => 1 - y.1 by
          fun_prop).contMDiff.contMDiffAt.contMDiffWithinAt
        ?_
      intro y (hy : y.1 ∈ Icc (0 : ℝ) 1)
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · exact ((ArcPairs.contMDiffAt_capCoord hw).comp z
        contDiffAt_snd.contMDiffAt).contMDiffWithinAt
  exact ((h.smooth _ (ArcPairs.capDepth_notMem_seam hw)).1.comp_contMDiffWithinAt z h1).congr
    (fun y _ => P.capSide_eq_depth q i b y) (P.capSide_eq_depth q i b z)

/-- **A side continues smoothly past the disc, read in a chart.** -/
theorem exists_sideExtension (h : IsGluingParam P glue N q δ) (i : Fin P.num) (b : Bool)
    (Φ : PartialDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ((ℝ × ℝ) × ℝ)
      N.toBordismB.carrier ∞)
    (hK : ∀ w ∈ discSegment δ, P.capSide q i b ((0 : ℝ), w) ∈ Φ.target) :
    ∃ (F : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ)
      (O : Set (ℝ × EuclideanSpace ℝ (Fin 2))),
      IsOpen O ∧ (∀ w ∈ discSegment δ, ((0 : ℝ), w) ∈ O) ∧
      O ⊆ Ioo (-(1 / 4)) (1 / 4) ×ˢ ball 0 1 ∧ ContDiff ℝ ∞ F ∧
      (∀ z ∈ O, 0 ≤ z.1 → P.capSide q i b z ∈ Φ.target ∧
        F z = Φ.toPartialEquiv.symm (P.capSide q i b z)) ∧
      ∀ w, ((0 : ℝ), w) ∈ O → Bijective (fderiv ℝ F ((0 : ℝ), w)) := by
  have hc : ContinuousOn (P.capSide q i b)
      (Ioo (-(1 / 4)) (1 / 4) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun z hz => by
    refine ContinuousAt.continuousWithinAt ?_
    rw [show P.capSide q i b = q ∘ P.capDepth i b from funext (P.capSide_eq_depth q i b)]
    exact h.continuous.continuousAt.comp ((continuous_projIcc.comp
      (continuous_const.sub continuous_fst)).continuousAt.prodMk
        ((ArcPairs.contMDiffAt_capCoord hz.2).continuousAt.comp continuousAt_snd))
  set U : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Ioo (-(1 / 4)) (1 / 4) ×ˢ ball 0 1 ∩ P.capSide q i b ⁻¹' Φ.target
  have hU : IsOpen U := hc.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) Φ.open_target
  set K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := (fun w => ((0 : ℝ), w)) '' discSegment δ
  have hKU : K ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨⟨by norm_num, by norm_num⟩, discSegment_subset_ball h.width hw⟩, hK w hw⟩
  have hmem : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), z ∈ U → 0 ≤ z.1 → z.1 ∈ Icc (0 : ℝ) 1 :=
    fun z hz h0 => ⟨h0, by linarith [hz.1.1.2]⟩
  have hf : ContDiffOn ℝ ∞ (fun z => Φ.toPartialEquiv.symm (P.capSide q i b z))
      (U ∩ {z | 0 ≤ z.1}) := by
    intro z hz
    refine ContMDiffWithinAt.contDiffWithinAt ?_
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz.1.2)).comp_contMDiffWithinAt
      z ((h.contMDiffWithinAt_capSide (hmem z hz.1 hz.2) hz.1.1.2).mono
        fun y hy => hmem y hy.1 hy.2)
  obtain ⟨F, O, hO, hKO, hOU, hF, hFf⟩ := exists_contDiff_eqOn_half hU hf
    ((isCompact_discSegment δ).image (continuous_const.prodMk continuous_id)) hKU
  refine ⟨F, O, hO, fun w hw => hKO (mem_image_of_mem _ hw), hOU.trans inter_subset_left, hF,
    fun z hz h0 => ⟨(hOU hz).2, hFf z hz h0⟩, fun w hw => ?_⟩
  -- read on the cylinder
  have hwU := hOU hw
  obtain ⟨D, hwD, hD⟩ := ArcPairs.isLocalDiffeomorphAt_capCoord (i := i) (b := b) hwU.1.2
  set a := P.capDepth i b ((0 : ℝ), w) with ha
  have ha1 : (a.1 : ℝ) = 1 := by rw [ha, ArcPairs.capDepth_fst (by simp)]; norm_num
  set π : Icc (0 : ℝ) 1 × S.surface.carrier → ℝ × EuclideanSpace ℝ (Fin 2) := fun y =>
    (1 - (y.1 : ℝ), D.toPartialEquiv.symm y.2)
  have hy : P.capCoord i b w ∈ D.target := by
    rw [hD hwD]; exact D.map_source hwD
  have hπa : π a = ((0 : ℝ), w) := Prod.ext (by simp [π, ha1])
    (show D.toPartialEquiv.symm (P.capCoord i b w) = w by rw [hD hwD]; exact D.left_inv hwD)
  have hπs : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) π a := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    refine MDifferentiableAt.prodMk ?_ ?_
    · exact ((show ContDiff ℝ ∞ fun t : ℝ => 1 - t by fun_prop).contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).mdifferentiable (by simp) a
    · exact ((D.contMDiffOn_invFun.contMDiffAt (D.open_target.mem_nhds hy)).mdifferentiableAt
        (by simp)).comp a mdifferentiableAt_snd
  have hev : F ∘ π =ᶠ[𝓝 a] Φ.toPartialEquiv.symm ∘ q := by
    have h1 : ∀ᶠ y in 𝓝 a, π y ∈ O ∧ y.2 ∈ D.target :=
      (hπs.continuousAt.eventually (hO.eventually_mem (by rw [hπa]; exact hw))).and
        (continuousAt_snd.eventually (D.open_target.eventually_mem hy))
    filter_upwards [h1] with y ⟨hyO, hyD⟩
    have h0 : 0 ≤ (π y).1 := by show (0 : ℝ) ≤ 1 - y.1; linarith [y.1.2.2]
    show F (π y) = Φ.toPartialEquiv.symm (q y)
    rw [hFf _ hyO h0, P.capSide_eq_depth]
    refine congrArg (fun x => Φ.toPartialEquiv.symm (q x)) (Prod.ext ?_ ?_)
    · show projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - (y.1 : ℝ))) = y.1
      rw [sub_sub_cancel, projIcc_val]
    · show P.capCoord i b (D.toPartialEquiv.symm y.2) = y.2
      rw [hD (D.map_target hyD)]
      exact D.right_inv hyD
  have hs : a ∉ P.seam := ArcPairs.capDepth_notMem_seam hwU.1.2
  have hqt : q a ∈ Φ.target := by
    have := hwU.2
    rwa [mem_preimage, P.capSide_eq_depth] at this
  have hrhs : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (Φ.toPartialEquiv.symm ∘ q) a) := by
    rw [mfderiv_comp (g := Φ.toPartialEquiv.symm) a ((Φ.symm.contMDiffOn.contMDiffAt
      (Φ.open_target.mem_nhds hqt)).mdifferentiableAt (by simp))
      ((h.smooth a hs).1.mdifferentiableAt (by simp))]
    exact ((Φ.symm.isLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ hqt).mfderivToContinuousLinearEquiv
      (by simp)).bijective.comp (Manifold.Orientation.PreservesAt.bijective_mfderiv (h.smooth a hs).2)
  rw [← hev.mfderiv_eq, mfderiv_comp a (hF.contMDiff.mdifferentiable (by simp) _) hπs, hπa,
    mfderiv_eq_fderiv] at hrhs
  have hsurj : Surjective (fderiv ℝ F ((0 : ℝ), w)) := fun x => by
    obtain ⟨v, hv⟩ := hrhs.2 x
    exact ⟨_, hv⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
    (show Surjective (fderiv ℝ F ((0 : ℝ), w) : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      (ℝ × ℝ) × ℝ) from hsurj), hsurj⟩

end IsGluingParam

end DefectTQFT.FRS
