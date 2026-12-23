/-
Expressions placed in thin slabs of diagrams.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.OffSolid
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.RowSqueeze
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.GraphMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Juxtaposed

/-!
# Expressions in thin slabs

An expression in elementary graphs is drawn in a cube.  Between two levels of a diagram it can be
drawn in a strip of the square, as near the plane of the centre line as wanted, with straight
ribbons below it and slides above it.

## Main definitions

* `FieldTheoryResults.DGGPR.thin`: space squeezed towards the plane of the centre line.
* `FieldTheoryResults.DGGPR.slabPlace`: the place of an expression between two levels.

## Main results

* `FieldTheoryResults.DGGPR.exists_thinDiagram`: a part of a diagram is made thin, with the same value.
* `FieldTheoryResults.DGGPR.exists_stripDiagram`: a diagram is moved into a strip, with the same value.
* `FieldTheoryResults.DGGPR.exists_placedDiagram`: **the diagram of a placed expression**.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Topology
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open DefectTQFT.HandlebodyModel (layerMap differentiable_layerMap)
open scoped ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### Ribbons in the plane of the centre line -/

section

variable {C : Type u} [Category.{v} C]

/-- Ribbons in the plane of the centre line that do not see changes of the scale across it. -/
def IsMiddle (U : Figure C) : Prop :=
  U.2 = ∅ ∧ ∀ z ∈ U.1, z.1.1 = 1 / 2 ∧ ∀ c > (0 : ℝ),
    (z.1, (c * z.2.1.1, z.2.1.2), (c * z.2.2.1.1, z.2.2.1.2), z.2.2.2) ∈ U.1

/-- A map that only changes the scale across the plane of the centre line keeps the ribbons in
it. -/
theorem IsMiddle.map_eq {U : Figure C} (hU : IsMiddle U) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → G p = p ∧ ∃ c > (0 : ℝ), ∀ v, fderiv ℝ G p v =
      (c * v.1, v.2)) : U.map G = U := by
  refine Prod.ext (Subset.antisymm ?_ fun z hz => ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hU.2 z hz
    obtain ⟨e, c, hc, hv⟩ := hG z.1 h1
    simpa only [e, hv] using h2 c hc
  · obtain ⟨h1, h2⟩ := hU.2 z hz
    obtain ⟨e, c, hc, hv⟩ := hG z.1 h1
    refine ⟨_, h2 c⁻¹ (inv_pos.2 hc), ?_⟩
    simp only [e, hv, mul_inv_cancel_left₀ hc.ne', Prod.mk.eta]
  · simp [Figure.map, hU.1]

theorem IsMiddle.sup {U W : Figure C} (hU : IsMiddle U) (hW : IsMiddle W) : IsMiddle (U ⊔ W) :=
  ⟨by rw [Prod.snd_sup, hU.1, hW.1]; exact union_self _, fun z hz => by
    rcases hz with hz | hz
    · exact ⟨(hU.2 z hz).1, fun c hc => Or.inl ((hU.2 z hz).2 c hc)⟩
    · exact ⟨(hW.2 z hz).1, fun c hc => Or.inr ((hW.2 z hz).2 c hc)⟩⟩

theorem fderiv_layerMap (a b : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (layerMap a b) p v = (v.1, v.2.1, b * v.2.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => a + b * q.2.2) (b • (ContinuousLinearMap.snd ℝ ℝ
      ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_snd.snd.const_mul b).const_add a
  have h : HasFDerivAt (layerMap a b) _ p := hasFDerivAt_fst.prodMk (h1.prodMk h2)
  rw [h.fderiv]
  simp

theorem IsMiddle.map_layerMap {U : Figure C} (hU : IsMiddle U) (a b : ℝ) :
    IsMiddle (U.map (layerMap a b)) := by
  refine ⟨by simp [Figure.map, hU.1], ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(hU.2 z hz).1, fun c hc => ⟨_, (hU.2 z hz).2 c hc, ?_⟩⟩
  simp only [fderiv_layerMap]

/-- A curve in a plane has its velocity in it. -/
theorem deriv_fst_eq_zero {γ : ℝ → ℝ × ℝ × ℝ} {x : ℝ} (h : ∀ s, (γ s).1 = x) (s : ℝ) :
    (deriv γ s).1 = 0 := by
  by_cases hd : DifferentiableAt ℝ γ s
  · have e : Prod.fst ∘ γ = fun _ => x := funext h
    have h1 := hasFDerivAt_fst.comp_hasDerivAt s hd.hasDerivAt
    rw [e] at h1
    exact h1.unique (hasDerivAt_const s x)
  · rw [deriv_zero_of_not_differentiableAt hd]
    rfl

theorem isMiddle_slideFigure {ι : Type*} (l : List ι) (a b : ι → ℝ) (c : ι → C × Bool) :
    IsMiddle (slideFigure l a b c) := by
  refine ⟨snd_slideFigure l a b c, fun z hz => ?_⟩
  simp only [slideFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz ⊢
  obtain ⟨j, hj, s, hs, x, hx, y, hy, e, rfl⟩ := hz
  have hd : (deriv (slideCurve (a j) (b j)) s).1 = 0 :=
    deriv_fst_eq_zero (x := 1 / 2) (fun _ => rfl) s
  refine ⟨rfl, fun r hr => ⟨j, hj, s, hs, x, hx, r * y, mul_pos hr hy, e, ?_⟩⟩
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)) <;> simp [hd]

end

/-! ### Thin parts and strips -/

/-- Space squeezed towards the plane of the centre line. -/
def thin (δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + δ * (p.1 - 1 / 2), p.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A part of a diagram is made thin** between two levels; the rest is in the plane of the centre
line. -/
theorem exists_thinDiagram (hθ : TensorCat.IsRibbon θ) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) (D : Diagram A B) {U W : Figure C} (hD : D.figure = U ⊔ W)
    (hU : IsMiddle U) {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (hW : PointsSatisfy (fun p => p.2.2 ∈ Icc lo hi) W) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ D' : Diagram A B, D'.figure = U ⊔ W.map (thin δ) ∧
      D'.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  -- the distance of the diagram from the sides
  obtain ⟨ε, hε, hside⟩ : ∃ ε > (0 : ℝ), ∀ p ∈ D.support, p.1 ∈ Icc ε (1 - ε) ∧
      p.2.1 ∈ Icc ε (1 - ε) := by
    have hf : Continuous fun p : ℝ × ℝ × ℝ => min (min p.1 (1 - p.1)) (min p.2.1 (1 - p.2.1)) := by
      fun_prop
    obtain ⟨ε, hε, h⟩ := D.isCompact_support.exists_forall_le' hf.continuousOn (a := 0)
      fun p hp => by
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := D.mem_openSquare_and_mem_Icc_of_mem_support hp
        exact lt_min (lt_min h1 (by linarith)) (lt_min h3 (by linarith))
    refine ⟨ε, hε, fun p hp => ?_⟩
    have := h p hp
    simp only [le_min_iff] at this
    exact ⟨⟨this.1.1, by linarith [this.1.2]⟩, this.2.1, by linarith [this.2.2]⟩
  obtain ⟨r, hr, h0, h1, h2, h3⟩ :
      ∃ r > (0 : ℝ), 4 * r ≤ 1 / 2 ∧ 4 * r ≤ ε ∧ 4 * r ≤ lo ∧ 4 * r ≤ 1 - hi := by
    refine ⟨min (min (1 / 2) ε) (min lo (1 - hi)) / 4, by have := sub_pos.2 hhi; positivity, ?_⟩
    rw [mul_div_cancel₀ _ four_ne_zero]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set a : ℝ × ℝ × ℝ := (2 * r, 2 * r, 2 * r) with ha
  set b : ℝ × ℝ × ℝ := (1 - 2 * r, 1 - 2 * r, 1 - 2 * r) with hb
  set w : ℝ → ℝ := fun t => (1 - δ) * Real.smoothTransition t with hw
  have hw01 : ∀ t, w t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg t), by
      nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]⟩
  set f := plateau r (2 * r) (1 - 2 * r) with hf
  set W' : ℝ → ℝ × ℝ × ℝ → ℝ := fun t p => w t * f p.2.1 * f p.2.2 * f p.1 with hW'
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => squeezeFirst r a b (1 / 2, 1 / 2, 1 / 2) (w t)
    with hG
  have hGe : ∀ t p, G t p = (p.1 - W' t p * (p.1 - 1 / 2), p.2) := fun t p => rfl
  have hfs : ContDiff ℝ ∞ f := contDiff_plateau _ _ _
  have hWs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => W' z.1 z.2 :=
    (((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hfs.comp contDiff_snd.snd.fst)).mul (hfs.comp contDiff_snd.snd.snd)).mul
        (hfs.comp contDiff_snd.fst)
  have hGs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2 :=
    (contDiff_snd.fst.sub (hWs.mul (contDiff_snd.fst.sub contDiff_const))).prodMk contDiff_snd.snd
  have hf1 : ∀ {u : ℝ}, u ∈ Icc (2 * r) (1 - 2 * r) → f u = 1 := fun hu =>
    plateau_eq_one hr hu.1 hu.2
  have hf0 : ∀ {u : ℝ}, u ∉ Icc r (1 - r) → f u = 0 := fun {u} hu =>
    plateau_eq_zero hr (by
      by_contra! h
      exact hu ⟨by linarith [h.1], by linarith [h.2]⟩)
  -- the end of the motion
  have hend : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Ioo (2 * r) (1 - 2 * r) → p.2.1 ∈ Ioo (2 * r) (1 - 2 * r) →
      p.2.2 ∈ Ioo (2 * r) (1 - 2 * r) → G 1 =ᶠ[𝓝 p] thin δ := fun p hp1 hp2 hp3 => by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp1,
      (isOpen_Ioo.preimage continuous_snd.fst).mem_nhds hp2,
      (isOpen_Ioo.preimage continuous_snd.snd).mem_nhds hp3] with q hq1 hq2 hq3
    rw [hGe, thin]
    simp only [hW', hf1 (Ioo_subset_Icc_self hq1), hf1 (Ioo_subset_Icc_self hq2),
      hf1 (Ioo_subset_Icc_self hq3), hw, Real.smoothTransition.one]
    refine Prod.ext ?_ rfl
    ring
  have hWin : ∀ p ∈ D.support, p.2.2 ∈ Icc lo hi → G 1 =ᶠ[𝓝 p] thin δ := fun p hp hh => by
    obtain ⟨k1, k2⟩ := hside p hp
    exact hend p ⟨by linarith [k1.1], by linarith [k1.2]⟩ ⟨by linarith [k2.1], by linarith [k2.2]⟩
      ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hsup : ∀ z ∈ W.1, z.1 ∈ D.support := fun z hz => by
    rw [D.support_eq_figure, hD]
    exact Or.inl ⟨z, Or.inr hz, rfl⟩
  have hsup' : ∀ v ∈ W.2, ∀ q, v.1 q ∈ D.support := fun v hv q => by
    rw [D.support_eq_figure, hD]
    exact Or.inr (mem_iUnion₂.2 ⟨v, Or.inr hv, q, rfl⟩)
  have hWmap : W.map (G 1) = W.map (thin δ) := by
    refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun v hv => ?_)
    · have e := hWin z.1 (hsup z hz) (hW.1 z hz)
      rw [e.eq_of_nhds, e.fderiv_eq]
    · exact Prod.ext (funext fun q =>
        (hWin _ (hsup' v hv q) (hW.2 v hv q)).eq_of_nhds) rfl
  have hUmap : U.map (G 1) = U := hU.map_eq fun p hp => by
    refine ⟨?_, 1 - W' 1 p, ?_, fun v => ?_⟩
    · rw [hGe, hp, sub_self, mul_zero, sub_zero, ← hp]
    · have hW1 : W' 1 p ≤ w 1 := by
        have h01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun u =>
          ⟨plateau_nonneg _ _ _ _, plateau_le_one _ _ _ _⟩
        have m1 := mul_le_of_le_one_right (hw01 1).1 (h01 p.2.1).2
        have m2 := mul_le_of_le_one_right (mul_nonneg (hw01 1).1 (h01 p.2.1).1) (h01 p.2.2).2
        have m3 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hw01 1).1 (h01 p.2.1).1)
          (h01 p.2.2).1) (h01 p.1).2
        exact m3.trans (m2.trans m1)
      linarith [(hw01 1).2]
    · have hWd : HasFDerivAt (W' 1) (fderiv ℝ (W' 1) p) p :=
        ((hWs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p).hasFDerivAt
      have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1 - W' 1 q * (q.1 - 1 / 2), q.2)) _ p :=
        (hasFDerivAt_fst.sub (hWd.mul (hasFDerivAt_fst.sub_const (1 / 2)))).prodMk hasFDerivAt_snd
      rw [show G 1 = _ from funext (hGe 1), hd.fderiv]
      simp [hp]
      ring
  have hK : Icc r (1 - r) ×ˢ Icc r (1 - r) ×ˢ Icc r (1 - r) ⊆ openCube := fun p hp => by
    obtain ⟨k1, k2, k3⟩ := hp
    exact ⟨⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, by linarith [k2.1], by linarith [k2.2]⟩,
      by linarith [k3.1], by linarith [k3.2]⟩
  have hG0 : ∀ x, G 0 x = x := fun x => by
    rw [hGe]
    simp [hW', hw, Real.smoothTransition.zero]
  have hGid : ∀ t, ∀ x ∉ Icc r (1 - r) ×ˢ Icc r (1 - r) ×ˢ Icc r (1 - r), G t x = x :=
      fun t x hx => by
    have h0 : W' t x = 0 := by
      simp only [mem_prod, not_and_or] at hx
      rcases hx with h | h | h <;> simp [hW', hf0 h]
    rw [hGe, h0, zero_mul, sub_zero]
  have hc : a.1 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ b.1 := by
    simp only [ha, hb]
    constructor <;> linarith
  obtain ⟨D', hD', hv⟩ := FieldTheoryResults.Orbifold.exists_motionDiagram hθ hA hB D hGs
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hK hG0 hGid
    (fun t => squeezeFirst_injective hr (hw01 t) hc)
    (fun t x => det3_squeezeFirst_pos hr (hw01 t) hc x) fun c q hq => by
      have hd : ∀ p v, (fderiv ℝ (G 1) p v).2 = v.2 := fun p v => by
        have hG1 : DifferentiableAt ℝ (G 1) p :=
          (hGs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
        exact congrArg (· v) (hG1.hasFDerivAt.snd.unique hasFDerivAt_snd)
      rw [hd]
      exact D.plaque_upward c q hq
  exact ⟨D', by rw [hD', hD, Figure.map_sup, hUmap, hWmap], hv⟩

/-- **A diagram moved into a strip** keeps its value. -/
theorem exists_stripDiagram (hθ : TensorCat.IsRibbon θ) {A B A' B' : Boundary C}
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred)
    (F : Diagram A B) {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) (hbh : b + h ≤ 1)
    (eA : A'.pts = Boundary.movePt (Block.rect 0 1 b h) '' A.pts)
    (eB : B'.pts = Boundary.movePt (Block.rect 0 1 b h) '' B.pts) :
    ∃ (D : Diagram A' B')
      (wA : A'.pointList.map Boundary.ptObj = A.pointList.map Boundary.ptObj)
      (wB : B'.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj),
      D.figure = F.figure.map (Block.tube fun _ => Block.rect 0 1 b h) ∧
      D.presentedVal hθ hA' hB' ≫ eqToHom (congrArg RibbonGraphB.tensorList wB) =
        eqToHom (congrArg RibbonGraphB.tensorList wA) ≫ F.presentedVal hθ hA hB := by
  set m := Block.rect 0 1 b h with hm
  have hdet : 0 < m.det := by simp [hm, Block.det, Block.rect, hh]
  have hrect : m.IsRect := Block.isRect_rect one_pos hh le_rfl (by norm_num) hb hbh
  have htube : ∀ p : ℝ × ℝ × ℝ, Block.tube (fun _ => m) p = (p.1, b + h * p.2.1, p.2.2) :=
    fun p => by simp [Block.tube, hm, Block.app_rect]
  have hsq : ∀ p ∈ openSquare, m.app p ∈ openSquare := fun p hp => hrect.app_mem hp
  obtain rfl : A' = A.moveBy m hdet hsq := Boundary.eq_of_pts_eq eA
  obtain rfl : B' = B.moveBy m hdet hsq := Boundary.eq_of_pts_eq eB
  set D := F.moveBy m hdet hsq with hD
  have hfig : D.figure = F.figure.map (Block.tube fun _ => m) := F.figure_moveBy ..
  have hstrip : ∀ p ∈ D.support, p.2.1 ∈ Ioo b (b + h) := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := F.exists_of_mem_support_moveBy m hdet hsq hp
    obtain ⟨⟨-, h1, h2⟩, -⟩ := F.mem_openSquare_and_mem_Icc_of_mem_support hq
    rw [htube]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨A₁, B₁, hA₁, hB₁, F₁, wA, wB, hAp, hBp, hF₁, hv⟩ :=
    FieldTheoryResults.Orbifold.exists_unsqueezed hθ hA' hB' D hb hh hbh hstrip
  have hinj : Function.Injective (Boundary.movePt (C := C) m) :=
    RibbonDiagramB.movePt_injective hdet.ne'
  obtain rfl : A₁ = A := Boundary.eq_of_pts_eq (hinj.image_injective (hAp.symm.trans eA))
  obtain rfl : B₁ = B := Boundary.eq_of_pts_eq (hinj.image_injective (hBp.symm.trans eB))
  have hFF : F₁.figure = F.figure := by
    have hd : ∀ n : Block, Differentiable ℝ (Block.tube fun _ => n) := fun n =>
      (Block.contDiff_tube_const n).differentiable (by simp)
    have hid : (Block.tube fun _ => Block.rect 0 1 (-(b / h)) (1 / h)) ∘
        (Block.tube fun _ => m) = id := by
      funext p
      rw [Function.comp_apply, htube]
      simp only [Block.tube, Block.app_rect, id_eq]
      refine Prod.ext (by simp) (Prod.ext ?_ rfl)
      field_simp
      ring
    have e := congrArg (Figure.map (Block.tube fun _ => Block.rect 0 1 (-(b / h)) (1 / h)))
      (hF₁.symm.trans hfig)
    rwa [Figure.map_map (hd _) (hd _), Figure.map_map (hd _) (hd _), hid, Figure.map_id,
      Figure.map_id] at e
  refine ⟨D, wA, wB, hfig, ?_⟩
  rw [hv, (Diagram.isDeformableTo_of_figure_eq hFF).presentedVal_eq hθ hA hB]

/-! ### Placed expressions -/

/-- The place of an expression between two levels, in a strip and thin. -/
def slabPlace (b h δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + δ * (p.1 - 1 / 2), b + h * p.2.1, 1 / 2 + 1 / 4 * p.2.2)

open RibbonDiagramB in
/-- **An expression placed in a diagram** between straight ribbons and slides. -/
theorem exists_placedDiagram (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) {b h : ℝ} (hb : 0 ≤ b)
    (hh : 0 < h) (hbh : b + h ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {ι κ : Type} {k : List κ}
    {l : List ι} {a : κ → ℝ} {r q : ι → ℝ} {c : κ → C × Bool} {d : ι → C × Bool}
    (hX : (boundary X).pointList = k.map fun x => ((1 / 2, a x), (1, 0), c x))
    (hY : (boundary Y).pointList = l.map fun x => ((1 / 2, r x), (1, 0), d x))
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (eA : A.pointList = k.map fun x => ((1 / 2, b + h * a x), (1, 0), c x))
    (eB : B.pointList = l.map fun x => ((1 / 2, q x), (1, 0), d x)) :
    ∃ D : Diagram A B,
      D.figure = ((slideFigure k (fun x => b + h * a x) (fun x => b + h * a x) c).map
          (layerMap 0 (1 / 2)) ⊔
        (slideFigure l (fun x => b + h * r x) q d).map (layerMap (3 / 4) (1 / 4))) ⊔
          E.figure.map (slabPlace b h δ) ∧
      ∀ wA wB, D.presentedVal hθ hA hB =
        (rowComparison A X wA).hom ≫ eval θ E ≫ (rowComparison B Y wB).inv := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  set m := Block.rect 0 1 b h with hm
  have hdet : 0 < m.det := by simp [hm, Block.det, Block.rect, hh]
  have hrect : m.IsRect := Block.isRect_rect one_pos hh le_rfl (by norm_num) hb hbh
  have hsq : ∀ p ∈ openSquare, m.app p ∈ openSquare := fun p hp => hrect.app_mem hp
  have hlist : ∀ {ι : Type} {l : List ι} {a : ι → ℝ} {c : ι → C × Bool}
      {Z : FreeMonoidalCategory (C × Bool)},
      (boundary Z).pointList = l.map (fun x => ((1 / 2, a x), (1, 0), c x)) →
      ((boundary Z).moveBy m hdet hsq).pointList =
        l.map fun x => ((1 / 2, b + h * a x), (1, 0), c x) := fun {ι l a c Z} hZ => by
    rw [Boundary.pointList_moveBy _ hrect, hZ, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [Boundary.movePt, hm, Block.app_rect, Block.lin_rect]
  have hcen : ((boundary Y).moveBy m hdet hsq).IsCentred :=
    (isCentred_boundary Y).moveBy hdet hsq
      (fun p => by simp [hm, Block.app_rect]) (by simp [hm, Block.lin_rect])
  have hpts : A.pts = ((boundary X).moveBy m hdet hsq).pts := by
    ext z
    rw [← A.mem_pointList, ← Boundary.mem_pointList, eA, hlist hX]
  obtain ⟨W, w₁, w₂, hW, hWv⟩ := exists_stripDiagram hθ (isCentred_boundary X)
    (isCentred_boundary Y) hA hcen F hb hh hbh hpts rfl
  obtain ⟨S, hS, hSv⟩ := exists_slideDiagram hθ hA hA eA eA rfl
  obtain ⟨T, hT, hTv⟩ := exists_slideDiagram hθ hcen hB (hlist hY) eB
    (congrArg RibbonGraphB.tensorList (by rw [hlist hY, eB, map_ptObj_point, map_ptObj_point]))
  obtain ⟨V, hV⟩ := W.exists_isStack T
  obtain ⟨D, hD⟩ := S.exists_isStack V
  set U := (slideFigure k (fun x => b + h * a x) (fun x => b + h * a x) c).map
      (layerMap 0 (1 / 2)) ⊔
    (slideFigure l (fun x => b + h * r x) q d).map (layerMap (3 / 4) (1 / 4)) with hU
  have hfig : D.figure = U ⊔ W.figure.map (layerMap (1 / 2) (1 / 4)) := by
    rw [show D.figure = S.figure.map (squeeze false) ⊔ V.figure.map (squeeze true) from
      Prod.ext hD.1 hD.2, show V.figure = W.figure.map (squeeze false) ⊔ T.figure.map (squeeze true)
      from Prod.ext hV.1 hV.2, hS, hT, squeeze_eq_layerMap, squeeze_eq_layerMap, Figure.map_sup,
      map_layerMap_layerMap, map_layerMap_layerMap, hU]
    norm_num [level]
    exact (sup_left_comm _ _ _).trans (sup_comm _ _)
  have hmid : IsMiddle U := ((isMiddle_slideFigure _ _ _ _).map_layerMap _ _).sup
    ((isMiddle_slideFigure _ _ _ _).map_layerMap _ _)
  have hlev : ∀ p ∈ W.support, (layerMap (1 / 2) (1 / 4) p).2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) :=
      fun p hp => by
    obtain ⟨-, h0, h1⟩ := W.mem_openSquare_and_mem_Icc_of_mem_support hp
    simp only [layerMap]
    constructor <;> linarith
  obtain ⟨D', hD', hv'⟩ := exists_thinDiagram hθ hA hB D hfig hmid (lo := 1 / 2) (hi := 3 / 4)
    (by norm_num) (by norm_num) (pointsSatisfy_map
      (fun z hz => hlev _ (by rw [W.support_eq_figure]; exact Or.inl ⟨z, hz, rfl⟩))
      (fun w hw r => hlev _ (by
        rw [W.support_eq_figure]; exact Or.inr (mem_iUnion₂.2 ⟨w, hw, r, rfl⟩)))) hδ hδ'
  refine ⟨D', ?_, fun wA wB => ?_⟩
  · rw [hD', hW, hF]
    have ht : Differentiable ℝ (thin δ) := by unfold thin; fun_prop
    have hb : Differentiable ℝ (Block.tube fun _ => m) :=
      (Block.contDiff_tube_const m).differentiable (by simp)
    rw [Figure.map_map hb (differentiable_layerMap _ _),
      Figure.map_map ((differentiable_layerMap _ _).comp hb) ht]
    congr 2
    funext p
    simp [thin, layerMap, slabPlace, Block.tube, hm, Block.app_rect]
  · rw [hv', hD.presentedVal_eq hθ hA hA hB, hV.presentedVal_eq hθ hA hcen hB, hSv, hTv,
      (comp_eqToHom_iff _ _ _).1 hWv, show F.presentedVal hθ _ _ = _ from
        RibbonDiagramB.hasValue_presentedVal hθ E F hF]
    simp [rowComparison, rowEval]

end FieldTheoryResults.DGGPR

end
