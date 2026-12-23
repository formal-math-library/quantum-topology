/-
Cobordisms do not see the lengths of the framings at their marked points.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.RibbonGraph.Det3
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing the lengths of framings

A figure records framings up to positive factors only.  So the framing of a diagram may be
multiplied along each ribbon by a positive function which is constant near the ends, and a
decorated cobordism into or out of a surface gives one, with the same manifold, figure and weight,
into or out of the surface whose marked points have the same rays.

## Main definitions

* `DefectTQFT.MappingCylinder.SameRays`: marked points with the same rays.
* `DefectTQFT.MappingCylinder.reframeOut M`: the cobordism into the new marked points.
* `DefectTQFT.MappingCylinder.reframeIn M`: the cobordism out of the new marked points.

## Main results

* `DefectTQFT.MappingCylinder.eq_of_isProductEnd`: an end lies over one marked point only.
* `DefectTQFT.MappingCylinder.verticalFigure_withMarks`: vertical ribbons see rays only.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

universe v u

namespace RibbonGraphB

variable {C : Type u}

/-- A boundary with the framing at the position `x` multiplied by `μ x`. -/
def Boundary.reframe (B : Boundary C) (μ : ℝ × ℝ → ℝ) (hμ : ∀ x, 0 < μ x) : Boundary C where
  pts := (fun a => (a.1, μ a.1 • a.2.1, a.2.2)) '' B.pts
  finite := B.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact B.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact smul_ne_zero (hμ _).ne' (B.framing_ne_zero a ha)
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [B.position_injective a ha b hb h]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  (D : Diagram A B) (μ : Bool → ℝ × ℝ → ℝ) (hμ : ∀ top x, 0 < μ top x)

/-- The factor at a base of a ribbon: `μ top` on the two faces, `1` elsewhere. -/
def Diagram.endFactor (b : Fin D.graph.ribbons × Bool) : ℝ :=
  if (D.strand b.1 (level b.2)).2.2 = 1 then
    μ true ((D.strand b.1 (level b.2)).1, (D.strand b.1 (level b.2)).2.1)
  else if (D.strand b.1 (level b.2)).2.2 = 0 then
    μ false ((D.strand b.1 (level b.2)).1, (D.strand b.1 (level b.2)).2.1)
  else 1

/-- The factor along a ribbon, constant near both ends. -/
def Diagram.lineFactor (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  if D.graph.annular r then 1
  else (1 - Real.smoothTransition (3 * s - 1)) * D.endFactor μ (r, false) +
    Real.smoothTransition (3 * s - 1) * D.endFactor μ (r, true)

include hμ in
theorem Diagram.endFactor_pos (b : Fin D.graph.ribbons × Bool) : 0 < D.endFactor μ b := by
  unfold Diagram.endFactor
  split_ifs
  exacts [hμ _ _, hμ _ _, one_pos]

include hμ in
theorem Diagram.lineFactor_pos (r : Fin D.graph.ribbons) (s : ℝ) : 0 < D.lineFactor μ r s := by
  unfold Diagram.lineFactor
  split
  · exact one_pos
  · have h0 := Real.smoothTransition.nonneg (3 * s - 1)
    have h1 := Real.smoothTransition.le_one (3 * s - 1)
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      simpa using D.endFactor_pos μ hμ (r, false)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 h1) (D.endFactor_pos μ hμ (r, false)).le)
        (mul_pos h (D.endFactor_pos μ hμ (r, true)))

theorem Diagram.eventually_lineFactor {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false)
    (e : Bool) : ∀ᶠ s in 𝓝 (level e), D.lineFactor μ r s = D.endFactor μ (r, e) := by
  cases e
  · filter_upwards [eventually_lt_nhds (show level false < (1 : ℝ) / 3 by norm_num [level])]
      with s hs
    simp [Diagram.lineFactor, hr,
      Real.smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith)]
  · filter_upwards [eventually_gt_nhds (show (2 : ℝ) / 3 < level true by norm_num [level])]
      with s hs
    simp [Diagram.lineFactor, hr,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * s - 1 by linarith)]

/-- The diagram with the framing of each ribbon multiplied by its factor. -/
def Diagram.reframe :
    Diagram (A.reframe (μ false) (hμ false)) (B.reframe (μ true) (hμ true)) where
  graph := D.graph
  colouring := D.colouring
  strand := D.strand
  framing r s := D.lineFactor μ r s • D.framing r s
  plaque := D.plaque
  boundary_covered top a ha := by
    cases top
    · obtain ⟨a, ha, rfl⟩ := ha
      exact D.boundary_covered false a ha
    · obtain ⟨a, ha, rfl⟩ := ha
      exact D.boundary_covered true a ha
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff r := by
    refine ContDiff.smul (?_ : ContDiff ℝ ∞ (D.lineFactor μ r)) (D.framing_contDiff r)
    unfold Diagram.lineFactor
    split
    · exact contDiff_const
    · have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (3 * s - 1) :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const)
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (D.framing_independent r s hs) _ _ hab
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right (D.lineFactor_pos μ hμ r s).ne'⟩
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr := by
    obtain ⟨h1, h2⟩ := D.annular_periodic r hr
    exact ⟨h1, fun s => by simp [Diagram.lineFactor, hr, h2 s]⟩
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp fun b x hb => ?_⟩
    obtain ⟨he, hv, hd⟩ := hb
    refine ⟨he, hv, ?_⟩
    rw [det3_smul_right]
    exact mul_pos (D.lineFactor_pos μ hμ _ _) hd
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, hcol, hup, he, hν, hev⟩ := D.free_end b hb
    have hl := D.eventually_lineFactor μ hb.1 b.2
    have key : ∀ v : ℝ × ℝ, D.endFactor μ (b.1, b.2) • a.2.1 = v →
        IsVerticalEnd (D.strand b.1) (fun s => D.lineFactor μ b.1 s • D.framing b.1 s) b.2 top
          a.1 v := by
      rintro v rfl
      refine ⟨he, ?_, ?_⟩
      · show D.lineFactor μ b.1 (level b.2) • D.framing b.1 (level b.2) = _
        rw [hl.self_of_nhds, hν]
        simp
      · filter_upwards [hev, hl.filter_mono nhdsWithin_le_nhds] with s hs hls
        exact ⟨hs.1, hs.2.1, by rw [hls, hl.self_of_nhds, hs.2.2]⟩
    cases top
    · refine ⟨false, _, mem_image_of_mem _ ha, hcol, hup, key _ ?_⟩
      rw [Diagram.endFactor, if_neg (by rw [he]; norm_num [level]),
        if_pos (by rw [he]; norm_num [level]), he]
    · refine ⟨true, _, mem_image_of_mem _ ha, hcol, hup, key _ ?_⟩
      rw [Diagram.endFactor, if_pos (by rw [he]; norm_num [level]), he]

/-- The figure does not change. -/
theorem Diagram.figure_reframe : (D.reframe μ hμ).figure = D.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨r, s, hs, a, ha, b * D.lineFactor μ r s, mul_pos hb (D.lineFactor_pos μ hμ r s), c,
      congrArg (fun v => (D.strand r s, _, v + c • deriv (D.strand r) s, _)) (smul_smul b _ _)⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨r, s, hs, a, ha, b / D.lineFactor μ r s, div_pos hb (D.lineFactor_pos μ hμ r s), c, ?_⟩
    show _ = (D.strand r s, _, (b / D.lineFactor μ r s) • D.lineFactor μ r s • D.framing r s + _, _)
    rw [smul_smul, div_mul_cancel₀ _ (D.lineFactor_pos μ hμ r s).ne']
    rfl

end RibbonGraphB

namespace DefectTQFT.MappingCylinder

open BordismB Manifold

variable {C : Type u} {F : ClosedOrientedManifold 2}

/-- Every point of the one set is a point of the other, at the same place with the same sign and
colour and with a positive multiple of its framing. -/
def RaysInto (s t : Set (MarkedPoint C F)) : Prop :=
  ∀ p ∈ s, ∃ q ∈ t, q.pt = p.pt ∧ q.positive = p.positive ∧ q.colour = p.colour ∧
    ∃ c > (0 : ℝ), (q.vec : EuclideanSpace ℝ (Fin 2)) = c • (p.vec : EuclideanSpace ℝ (Fin 2))

/-- Two sets of marked points have the same points, signs, colours and rays of framings. -/
def SameRays (s t : Set (MarkedPoint C F)) : Prop := RaysInto s t ∧ RaysInto t s

/-- The relation is symmetric. -/
theorem SameRays.symm {s t : Set (MarkedPoint C F)} (h : SameRays s t) : SameRays t s :=
  ⟨h.2, h.1⟩

/-- Marked points with the same rays lie at the same points. -/
theorem SameRays.image_pt {s t : Set (MarkedPoint C F)} (h : SameRays s t) :
    MarkedPoint.pt '' t = MarkedPoint.pt '' s := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hpt, -⟩ := h.2 q hq
    exact ⟨p, hp, hpt⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpt, -⟩ := h.1 p hp
    exact ⟨q, hq, hpt⟩

/-- An end of an injective chart on a face lies over one marked point only. -/
theorem eq_of_isProductEnd {X : Type*} {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hinj : Function.Injective c) {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p p' : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) (h' : IsProductEnd c N φ top a p') : p.pt = p'.pt := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, hg, -, hq⟩ := h
  obtain ⟨-, -, g', k', U', δ', -, haU', hδ', hk', hk01', hlim', hg', -, hq'⟩ := h'
  obtain ⟨η, hη, hcov⟩ := CGP.exists_eq_height_near_face hδ hk hk01 top hlim
  obtain ⟨η', hη', hcov'⟩ := CGP.exists_eq_height_near_face hδ' hk' hk01' top hlim'
  have hm : 0 < min η η' := lt_min hη.1 hη'.1
  obtain ⟨u, hu, hku⟩ := hcov (min η η' / 2)
    ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _)⟩
  obtain ⟨u', hu', hku'⟩ := hcov' (min η η' / 2)
    ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩
  have e := (hq a.1 haU u hu).2.symm.trans
    ((congrArg (fun t => φ (a.1.1, a.1.2, t)) (hku.trans hku'.symm)).trans (hq' a.1 haU' u' hu').2)
  rw [← hg, ← hg']
  exact (Prod.ext_iff.1 (hinj e)).2

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S T : DecoratedSurface C}

/-- The surface with other marked points. -/
def withMarks (T : DecoratedSurface C) (m : Set (MarkedPoint C T.surface)) (hfin : m.Finite)
    (hinj : InjOn MarkedPoint.pt m) : DecoratedSurface C :=
  { T with marks := m, finite_marks := hfin, injOn_pt := hinj }

section Factor

variable {X : Type} {F : ClosedOrientedManifold 2} (c : EuclideanHalfSpace 1 × F.carrier → X)
  {N : Set (ℝ × ℝ × ℝ)} (φ : N.Nonempty → ℝ × ℝ × ℝ → X) (top : Bool) (B : Boundary C)
  (P m : Set (MarkedPoint C F))

/-- The factor at a position on a face: the ratio of the new framing to the old. -/
def rayFactor (x : ℝ × ℝ) : ℝ :=
  open scoped Classical in
  if hx : ∃ r > (0 : ℝ), ∃ a ∈ B.pts, a.1 = x ∧ ∃ p ∈ P, ∃ q ∈ m, ∃ hn,
      IsProductEnd c N (φ hn) top a p ∧ q.pt = p.pt ∧
      (q.vec : EuclideanSpace ℝ (Fin 2)) = r • (p.vec : EuclideanSpace ℝ (Fin 2))
    then hx.choose else 1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rayFactor_pos (x : ℝ × ℝ) : 0 < rayFactor c φ top B P m x := by
  unfold rayFactor
  split
  next hx => exact hx.choose_spec.1
  next => exact one_pos

variable {c φ top B P m}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The reframed end lies over the new marked point. -/
theorem isProductEnd_rayFactor (hc : Function.Injective c) (hP : InjOn MarkedPoint.pt P)
    (hm : InjOn MarkedPoint.pt m) {r : ℝ} (hr : 0 < r) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ B.pts) {p q : MarkedPoint C F} (hp : p ∈ P) (hq : q ∈ m) {hn : N.Nonempty}
    (he : IsProductEnd c N (φ hn) top a p) (hpt : q.pt = p.pt) (hpos : q.positive = p.positive)
    (hcol : q.colour = p.colour)
    (hv : (q.vec : EuclideanSpace ℝ (Fin 2)) = r • (p.vec : EuclideanSpace ℝ (Fin 2))) :
    IsProductEnd c N (φ hn) top (a.1, rayFactor c φ top B P m a.1 • a.2.1, a.2.2) q := by
  have hμ : rayFactor c φ top B P m a.1 = r := by
    have hx : ∃ r > (0 : ℝ), ∃ a' ∈ B.pts, a'.1 = a.1 ∧ ∃ p ∈ P, ∃ q ∈ m, ∃ hn,
        IsProductEnd c N (φ hn) top a' p ∧ q.pt = p.pt ∧
        (q.vec : EuclideanSpace ℝ (Fin 2)) = r • (p.vec : EuclideanSpace ℝ (Fin 2)) :=
      ⟨r, hr, a, ha, rfl, p, hp, q, hq, hn, he, hpt, hv⟩
    rw [rayFactor, dif_pos hx]
    obtain ⟨-, a', ha', ha1, p', hp', q', hq', hn', he', hpt', hv'⟩ := hx.choose_spec
    obtain rfl := B.position_injective a' ha' a ha ha1
    obtain rfl : p' = p := hP hp' hp (eq_of_isProductEnd hc he' he)
    obtain rfl : q' = q := hm hq' hq (hpt'.trans hpt.symm)
    exact smul_left_injective ℝ p'.vec_ne_zero (hv'.symm.trans hv)
  obtain ⟨h1, h2, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hqU⟩ := he
  refine ⟨h1.trans hcol.symm, h2.trans hpos.symm, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim,
    hg.trans hpt.symm, ?_, hqU⟩
  refine Eq.trans ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1).map_smul _ a.2.1) ?_
  rw [hdg, hμ]
  exact hv.symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends over the old marked points give those over the new ones. -/
theorem exists_reframed_end (hc : Function.Injective c) (hP : InjOn MarkedPoint.pt P)
    (hm : InjOn MarkedPoint.pt m) (h : SameRays P m)
    (hend : ∀ a ∈ B.pts, ∃ p ∈ P, ∃ hn, IsProductEnd c N (φ hn) top a p)
    (hmarks : ∀ p ∈ P, ∃ a ∈ B.pts, ∃ hn, IsProductEnd c N (φ hn) top a p) :
    (∀ a ∈ (B.reframe (rayFactor c φ top B P m) (rayFactor_pos c φ top B P m)).pts,
      ∃ q ∈ m, ∃ hn, IsProductEnd c N (φ hn) top a q) ∧
    ∀ q ∈ m, ∃ a ∈ (B.reframe (rayFactor c φ top B P m) (rayFactor_pos c φ top B P m)).pts,
      ∃ hn, IsProductEnd c N (φ hn) top a q := by
  refine ⟨?_, fun q hq => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, hn, he⟩ := hend a ha
    obtain ⟨q, hq, hpt, hpos, hcol, r, hr, hv⟩ := h.1 p hp
    exact ⟨q, hq, hn, isProductEnd_rayFactor hc hP hm hr ha hp hq he hpt hpos hcol hv⟩
  · obtain ⟨p, hp, hpt, hpos, hcol, r, hr, hv⟩ := h.2 q hq
    obtain ⟨a, ha, hn, he⟩ := hmarks p hp
    have hv' : (q.vec : EuclideanSpace ℝ (Fin 2)) = r⁻¹ • (p.vec : EuclideanSpace ℝ (Fin 2)) :=
      (inv_smul_smul₀ hr.ne' _).symm.trans (congrArg (r⁻¹ • ·) hv.symm)
    exact ⟨_, mem_image_of_mem _ ha, hn, isProductEnd_rayFactor hc hP hm (inv_pos.2 hr) ha hp hq
      he hpt.symm hpos.symm hcol.symm hv'⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An end with the factor `1` stays. -/
theorem isProductEnd_one_smul {hn : N.Nonempty} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p : MarkedPoint C F} (he : IsProductEnd c N (φ hn) top a p) :
    IsProductEnd c N (φ hn) top (a.1, (1 : ℝ) • a.2.1, a.2.2) p := by
  rwa [one_smul]

end Factor

variable (M : DecoratedCobordism S T)

section Out

variable {m : Set (MarkedPoint C T.surface)} (hfin : m.Finite) (hinj : InjOn MarkedPoint.pt m)
  (h : SameRays T.marks m)

/-- The factors of the cobordism into the new marked points. -/
def outFactor : Bool → ℝ × ℝ → ℝ
  | true => rayFactor M.toBordismB.outCollar M.graph.chart true M.graph.top T.marks m
  | false => 1

theorem outFactor_pos : ∀ top x, 0 < outFactor M (m := m) top x
  | true, _ => rayFactor_pos _ _ _ _ _ _ _
  | false, _ => one_pos

/-- **The cobordism into marked points with the same rays**: manifold, figure and weight stay. -/
def reframeOut : DecoratedCobordism S (withMarks T m hfin hinj) where
  toBordismB := M.toBordismB
  weight := M.weight
  graph :=
    { bottom := M.graph.bottom.reframe (outFactor M (m := m) false) (outFactor_pos M false)
      top := M.graph.top.reframe (outFactor M (m := m) true) (outFactor_pos M true)
      diagram := M.graph.diagram.reframe (outFactor M (m := m)) (outFactor_pos M)
      nhd := M.graph.nhd
      chart := M.graph.chart
      isOpen_nhd := M.graph.isOpen_nhd
      support_subset_nhd := M.graph.support_subset_nhd
      contMDiffOn_chart := M.graph.contMDiffOn_chart
      injOn_chart := M.graph.injOn_chart
      preservesAt_chart := M.graph.preservesAt_chart
      bottom_end := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨p, hp, hn, he⟩ := M.graph.bottom_end a ha
        exact ⟨p, hp, hn, isProductEnd_one_smul he⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, hn, he⟩ := M.graph.marks_bottom p hp
        exact ⟨_, mem_image_of_mem _ ha, hn, isProductEnd_one_smul he⟩
      top_end := (exists_reframed_end M.toBordismB.injective_outCollar T.injOn_pt hinj h
        M.graph.top_end M.graph.marks_top).1
      marks_top := (exists_reframed_end M.toBordismB.injective_outCollar T.injOn_pt hinj h
        M.graph.top_end M.graph.marks_top).2 }

/-- The figure stays. -/
theorem figure_reframeOut : (reframeOut M hfin hinj h).graph.figure = M.graph.figure := by
  show (⨆ hn, Figure.image (𝓡∂ (2 + 1)) (M.graph.chart hn) _) = _
  simp only [reframeOut, Diagram.figure_reframe]
  rfl

/-- The points of the graph stay. -/
theorem support_reframeOut : (reframeOut M hfin hinj h).graph.support = M.graph.support := by
  show _ ∪ _ ∪ M.toBordismB.outEnd '' (MarkedPoint.pt '' m) = _
  rw [h.image_pt]
  rfl

end Out

section In

variable {m : Set (MarkedPoint C S.surface)} (hfin : m.Finite) (hinj : InjOn MarkedPoint.pt m)
  (h : SameRays S.marks m)

/-- The factors of the cobordism out of the new marked points. -/
def inFactor : Bool → ℝ × ℝ → ℝ
  | true => 1
  | false => rayFactor M.toBordismB.inCollar M.graph.chart false M.graph.bottom S.marks m

theorem inFactor_pos : ∀ top x, 0 < inFactor M (m := m) top x
  | true, _ => one_pos
  | false, _ => rayFactor_pos _ _ _ _ _ _ _

/-- **The cobordism out of marked points with the same rays**: manifold, figure and weight stay. -/
def reframeIn : DecoratedCobordism (withMarks S m hfin hinj) T where
  toBordismB := M.toBordismB
  weight := M.weight
  graph :=
    { bottom := M.graph.bottom.reframe (inFactor M (m := m) false) (inFactor_pos M false)
      top := M.graph.top.reframe (inFactor M (m := m) true) (inFactor_pos M true)
      diagram := M.graph.diagram.reframe (inFactor M (m := m)) (inFactor_pos M)
      nhd := M.graph.nhd
      chart := M.graph.chart
      isOpen_nhd := M.graph.isOpen_nhd
      support_subset_nhd := M.graph.support_subset_nhd
      contMDiffOn_chart := M.graph.contMDiffOn_chart
      injOn_chart := M.graph.injOn_chart
      preservesAt_chart := M.graph.preservesAt_chart
      bottom_end := (exists_reframed_end M.toBordismB.injective_inCollar S.injOn_pt hinj h
        M.graph.bottom_end M.graph.marks_bottom).1
      marks_bottom := (exists_reframed_end M.toBordismB.injective_inCollar S.injOn_pt hinj h
        M.graph.bottom_end M.graph.marks_bottom).2
      top_end := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨p, hp, hn, he⟩ := M.graph.top_end a ha
        exact ⟨p, hp, hn, isProductEnd_one_smul he⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, hn, he⟩ := M.graph.marks_top p hp
        exact ⟨_, mem_image_of_mem _ ha, hn, isProductEnd_one_smul he⟩ }

/-- The figure stays. -/
theorem figure_reframeIn : (reframeIn M hfin hinj h).graph.figure = M.graph.figure := by
  show (⨆ hn, Figure.image (𝓡∂ (2 + 1)) (M.graph.chart hn) _) = _
  simp only [reframeIn, Diagram.figure_reframe]
  rfl

/-- The points of the graph stay. -/
theorem support_reframeIn : (reframeIn M hfin hinj h).graph.support = M.graph.support := by
  show _ ∪ M.toBordismB.inEnd '' (MarkedPoint.pt '' m) ∪ _ = _
  rw [h.image_pt]
  rfl

end In

section Vertical

variable {C : Type u} [Category.{v} C] {T : DecoratedSurface C}

/-- Vertical ribbons see rays only. -/
theorem verticalFigure_withMarks {m : Set (MarkedPoint C T.surface)} (hfin : m.Finite)
    (hinj : InjOn MarkedPoint.pt m) (h : SameRays T.marks m) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → T.surface.carrier → X) :
    verticalFigure (withMarks T m hfin hinj) j = verticalFigure T j := by
  have key : ∀ {s t : Set (MarkedPoint C T.surface)}, RaysInto s t →
      ∀ p ∈ s, ∀ (τ : ℝ) (a b c : ℝ), 0 < b → ∃ q ∈ t, ∃ b' > (0 : ℝ),
        ((⟨j τ p.pt, (a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) τ 1,
          b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j τ) p.pt p.vec +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) τ 1, p.colour⟩ :
          Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) =
        ⟨j τ q.pt, (a * if q.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s q.pt) τ 1,
          b' • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j τ) q.pt q.vec +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s q.pt) τ 1, q.colour⟩ := by
    intro s t hst p hp τ a b c hb
    obtain ⟨q, hq, hpt, hpos, hcol, d, hd, hv⟩ := hst p hp
    refine ⟨q, hq, b / d, div_pos hb hd, ?_⟩
    clear hq
    obtain ⟨qpt, qpos, qvec, qne, qcol⟩ := q
    dsimp only at hpt hpos hcol hv ⊢
    subst hpt hpos hcol
    obtain rfl : qvec = d • p.vec := hv
    rw [map_smul, smul_smul, div_mul_cancel₀ _ hd.ne']
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨p, hp, τ, hτ, a, ha, b, hb, c, rfl⟩
    obtain ⟨q, hq, b', hb', e⟩ := key h.2 p hp τ a b c hb
    exact ⟨q, hq, τ, hτ, a, ha, b', hb', c, e⟩
  · rintro ⟨p, hp, τ, hτ, a, ha, b, hb, c, rfl⟩
    obtain ⟨q, hq, b', hb', e⟩ := key h.1 p hp τ a b c hb
    exact ⟨q, hq, τ, hτ, a, ha, b', hb', c, e⟩

end Vertical

end DefectTQFT.MappingCylinder

end
