/-
Drawings of one figure in the model cube have one value.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.DeformationTangle
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Canon.Lemmas.RibbonGraph.WidthMaps
import Canon.Lemmas.TensorCat.PointedExamples

/-!
# Drawings in the model cube

The cube of ribbon diagrams is taken onto the model cube of space by maps
`(x, y, t) ↦ (2x - 1, g y, 2t - 1)` with `g` increasing from `-1` to `1`.  A figure in the model
cube may be drawn over several of them; all its drawings without coupons have the same value.

## Main results

* `Export.exists_changeOfWidth`: two increasing functions differ between `0` and `1` by a change of
  width.
* `Export.figure_eq_map_widthMap`: two drawings of the same part differ by a change of width.
* `Export.eval_eq_of_image_eq`: their values agree.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace Export

/-- The differential of a map that changes the three coordinates separately. -/
theorem hasFDerivAt_separate {a b e : ℝ → ℝ} {a' b' e' : ℝ} {p : ℝ × ℝ × ℝ}
    (ha : HasDerivAt a a' p.1) (hb : HasDerivAt b b' p.2.1) (he : HasDerivAt e e' p.2.2) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ × ℝ => (a q.1, b q.2.1, e q.2.2)) L p ∧
        ∀ v, L v = (a' * v.1, b' * v.2.1, e' * v.2.2) :=
  ⟨_, (ha.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
    ((hb.comp_hasFDerivAt p (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
      (he.comp_hasFDerivAt p (hasFDerivAt_snd.comp p hasFDerivAt_snd))), fun _ => rfl⟩

/-- Two increasing smooth functions with the same values at `0` and `1` differ between these points
by an increasing smooth change of the line. -/
theorem exists_changeOfWidth {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ y, 0 < deriv g y)
    (hg' : ContDiff ℝ ∞ g') (hd' : ∀ y, 0 < deriv g' y) (h0 : g 0 = g' 0) (h1 : g 1 = g' 1) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ y, 0 < deriv w y) ∧ w 0 = 0 ∧ w 1 = 1 ∧
      ∀ y ∈ Icc (0 : ℝ) 1, g' (w y) = g y ∧ deriv g' (w y) * deriv w y = deriv g y := by
  have ha : ∀ K : ℝ, ContDiff ℝ ∞ (fun t : ℝ => t + K) ∧ ∀ t : ℝ, 0 < deriv (fun t => t + K) t :=
    fun K => ⟨contDiff_id.add contDiff_const, fun t => by
      rw [((hasDerivAt_id' t).add_const K).deriv]
      exact one_pos⟩
  obtain ⟨f, hf, hfd, hfl, hfr⟩ := exists_smooth_increasing_glue hg' (ha |g' 2|).1 hd' (ha |g' 2|).2
    (show (2 : ℝ) < 3 by norm_num) (by linarith [le_abs_self (g' 2)])
  obtain ⟨G, hG, hGd, hGl, hGr⟩ := exists_smooth_increasing_glue (ha (-|f (-1)|)).1 hf
    (ha (-|f (-1)|)).2 hfd (show (-2 : ℝ) < -1 by norm_num) (by linarith [neg_abs_le (f (-1))])
  have htop : Tendsto G atTop atTop := SmoothReparam.tendsto_atTop_of_eq_affine (b := 3)
    (α := 1) (β := |g' 2|) one_pos fun t ht => by
      rw [hGr t (by linarith), hfr t ht, one_mul]
  have hbot : Tendsto G atBot atBot := SmoothReparam.tendsto_atBot_of_eq_affine (a := -2)
    (α := 1) (β := -|f (-1)|) one_pos fun t ht => by
      rw [hGl t ht, one_mul]
  have hGg : ∀ t, -1 ≤ t → t ≤ 2 → G t = g' t := fun t ht ht' => (hGr t ht).trans (hfl t ht')
  set e := SmoothReparam.homeomorph G hG hGd htop hbot
  have he : ∀ t, G (e.symm t) = t := e.apply_symm_apply
  have hw : ContDiff ℝ ∞ (e.symm ∘ g) :=
    (SmoothReparam.contDiff_homeomorph_symm hG hGd htop hbot).comp hg
  have hwd : ∀ y, deriv G (e.symm (g y)) * deriv (e.symm ∘ g) y = deriv g y := fun y => by
    have h2 := ((hG.differentiable (by simp) (e.symm (g y))).hasDerivAt.comp y
      (hw.differentiable (by simp) y).hasDerivAt).deriv
    rw [← h2]
    exact congrArg (fun f => deriv f y) (funext fun t => he (g t))
  have hG0 : e.symm (g 0) = 0 := e.symm_apply_eq.2
    (h0.trans (hGg 0 (by norm_num) (by norm_num)).symm)
  have hG1 : e.symm (g 1) = 1 := e.symm_apply_eq.2
    (h1.trans (hGg 1 (by norm_num) (by norm_num)).symm)
  have hpos : ∀ y, 0 < deriv (e.symm ∘ g) y := fun y =>
    pos_of_mul_pos_right ((hwd y).symm ▸ hd y) (hGd _).le
  refine ⟨e.symm ∘ g, hw, hpos, hG0, hG1, fun y hy => ?_⟩
  have hm := (strictMono_of_deriv_pos hpos).monotone
  have hy0 : 0 ≤ e.symm (g y) := hG0 ▸ hm hy.1
  have hy1 : e.symm (g y) ≤ 1 := hG1 ▸ hm hy.2
  refine ⟨(hGg (e.symm (g y)) (by linarith) (by linarith)).symm.trans (he _), ?_⟩
  rw [← hwd y]
  refine congrArg (· * deriv (e.symm ∘ g) y) (Filter.EventuallyEq.deriv_eq ?_)
  filter_upwards [Ioo_mem_nhds (show -1 < e.symm (g y) by linarith)
    (show e.symm (g y) < 2 by linarith)] with t ht
  exact (hGg t ht.1.le ht.2.le).symm

/-- A map of the cube onto the model cube in coordinates. -/
theorem eq_ofCoords3 {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ p, f p = !₂[2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1]) :
    f = fun p => ofCoords3 (2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1) :=
  funext fun p => by rw [ofCoords3_apply, hf]

/-- The differential of a map of the cube onto the model cube. -/
theorem mfderiv_cube_apply {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ p, f p = !₂[2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1]) {p : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p.2.1) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f p v : EuclideanSpace ℝ (Fin 3)) =
      ofCoords3 (2 * v.1, deriv g p.2.1 * v.2.1, 2 * v.2.2) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_separate (p := p) (a := fun x => 2 * x - 1)
    (b := g) (e := fun t => 2 * t - 1) (((hasDerivAt_id' p.1).const_mul (2 : ℝ)).sub_const 1)
    hg.hasDerivAt (((hasDerivAt_id' p.2.2).const_mul (2 : ℝ)).sub_const 1)
  rw [mfderiv_eq_fderiv, eq_ofCoords3 hf]
  refine (DFunLike.congr_fun
    ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] _).hasFDerivAt.comp p hL).fderiv v).trans ?_
  refine congrArg ofCoords3 ((hLv v).trans ?_)
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The squares of an image of a figure without squares. -/
theorem map_snd_eq_empty (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {F : Figure C} (hF : F.2 = ∅) :
    (F.map h).2 = ∅ := by
  simp [Figure.map, hF]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Arcs have no squares. -/
theorem arcsFigure_snd (top : Bool) (c : ℝ) (A : Boundary C) :
    (Boundary.arcsFigure top c A).2 = ∅ := by
  simp [Boundary.arcsFigure, Prod.snd_iSup, arcFigure]

/-- A rebracketing has no coupons. -/
theorem struct_figure_snd {A B : FreeMonoidalCategory (C × Bool)} (s : A ⟶ B) :
    (RibbonDiagramB.struct s : RibbonDiagramB C A B).figure.2 = ∅ := by
  simp only [RibbonDiagramB.figure, Prod.snd_iSup, Boundary.tubeFigure_snd, iSup_eq_iUnion,
    iUnion_empty]

/-- A stack of expressions without coupons has no coupons. -/
theorem comp_figure_snd {A B D : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C A B}
    {g : RibbonDiagramB C B D} (hf : f.figure.2 = ∅) (hg : g.figure.2 = ∅) :
    (f.comp g).figure.2 = ∅ :=
  union_empty_iff.2 ⟨map_snd_eq_empty _ hf, map_snd_eq_empty _ hg⟩

/-- A juxtaposition of expressions without coupons has no coupons. -/
theorem tensor_figure_snd {A B A' B' : FreeMonoidalCategory (C × Bool)}
    {f : RibbonDiagramB C A B} {g : RibbonDiagramB C A' B'} (hf : f.figure.2 = ∅)
    (hg : g.figure.2 = ∅) : (f.tensor g).figure.2 = ∅ :=
  union_empty_iff.2 ⟨map_snd_eq_empty _ hf, map_snd_eq_empty _ hg⟩

/-- A crossing has no coupons. -/
theorem crossing_figure_snd (A B : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.crossing A B : RibbonDiagramB C _ _).figure.2 = ∅ ∧
      (RibbonDiagramB.crossingInv A B : RibbonDiagramB C _ _).figure.2 = ∅ :=
  ⟨union_empty_iff.2 ⟨Boundary.tubeFigure_snd _ _, Boundary.tubeFigure_snd _ _⟩,
    union_empty_iff.2 ⟨Boundary.tubeFigure_snd _ _, Boundary.tubeFigure_snd _ _⟩⟩

/-- A point of the strands of a diagram at the height of a face is a point of that face. -/
theorem exists_mem_pts_of_height {A B : Boundary C} (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) {top : Bool}
    (h : z.1.2.2 = level top) :
    ∃ a ∈ (if top then B else A).pts, z.1 = (a.1.1, a.1.2, level top) := by
  obtain ⟨r, s, hs, _, _, _, _, _, rfl⟩ := hz
  have hne : D.strand r s ∉ openCube := fun hc => by
    have h1 := hc.2
    rw [show (D.strand r s).2.2 = level top from h] at h1
    cases top <;> simp [level] at h1
  by_contra hcon
  refine hne (D.strand_mem_openCube r s hs fun e he hse => hcon ?_)
  obtain ⟨t, a, ha, -, -, hv, -⟩ := D.free_end (r, e) he
  subst hse
  have ht : t = top := by
    have h1 : level t = level top := by
      rw [← h]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv).symm
    cases t <;> cases top <;> simp [level] at h1 ⊢
  exact ⟨a, ht ▸ ha, hv.trans (by rw [ht])⟩

/-- Two diagrams without coupons whose images in the model cube agree differ by a change of
width. -/
theorem figure_eq_map_widthMap {A B : Boundary C} {E E' : Diagram A B} (hE : E'.figure.2 = ∅)
    {g g' w : ℝ → ℝ} {f f' : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ p, f p = !₂[2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1])
    (hf' : ∀ p, f' p = !₂[2 * p.1 - 1, g' p.2.1, 2 * p.2.2 - 1]) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ g') (hd' : ∀ y, 0 < deriv g' y) (hw : Differentiable ℝ w)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, g' (w y) = g y ∧ deriv g' (w y) * deriv w y = deriv g y)
    (hi : Figure.image (𝓡 3) f E.figure =
      Figure.image (𝓡 3) (f') E'.figure) :
    E'.figure = E.figure.map (widthMap w) := by
  have hE0 : E.figure.2 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    have h1 : (f ∘ q.1, q.2) ∈ (Figure.image (𝓡 3) f E.figure).2 :=
      ⟨q, hq, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩
    rw [hi] at h1
    obtain ⟨q', hq', -⟩ := h1
    exact (hE ▸ hq' : q' ∈ (∅ : Set _)).elim
  let flat : (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × C :=
    fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2)
  have key : ∀ z ∈ E.figure.1, ∀ z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      (⟨f z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨f' z'.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (f') z'.1 z'.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (f') z'.1 z'.2.2.1, z'.2.2.2⟩ →
      (widthMap w z.1, fderiv ℝ (widthMap w) z.1 z.2.1, fderiv ℝ (widthMap w) z.1 z.2.2.1,
        z.2.2.2) = z' := by
    intro z hz z' hzz
    have h1 := congrArg flat hzz
    simp only [flat, Prod.mk.injEq, mfderiv_cube_apply hf (hg _),
      mfderiv_cube_apply hf' (hg' _)] at h1
    obtain ⟨h1, h2, h3, h4⟩ := h1
    have h1 := injective_ofCoords3 ((congrFun (eq_ofCoords3 hf) z.1).symm.trans
      (h1.trans (congrFun (eq_ofCoords3 hf') z'.1)))
    have h2 := injective_ofCoords3 h2
    have h3 := injective_ofCoords3 h3
    simp only [Prod.mk.injEq] at h1 h2 h3
    have hy : z.1.2.1 ∈ Icc (0 : ℝ) 1 := by
      rcases E.mem_openCube_or_vertical_of_mem_figure hz with h | ⟨h, -⟩
      exacts [Ioo_subset_Icc_self h.1.2, Ioo_subset_Icc_self h.2]
    obtain ⟨h5, h6⟩ := h _ hy
    have h7 : w z.1.2.1 = z'.1.2.1 :=
      (strictMono_of_deriv_pos hd').injective (h5.trans h1.2.1)
    have h8 : ∀ a b : ℝ, deriv g z.1.2.1 * a = deriv g' z'.1.2.1 * b →
        deriv w z.1.2.1 * a = b := fun a b hab => by
      rw [← h6, h7, mul_assoc] at hab
      exact mul_left_cancel₀ (hd' _).ne' hab
    rw [fderiv_widthMap (hw _), fderiv_widthMap (hw _)]
    have h9 : z.1.1 = z'.1.1 ∧ z.1.2.2 = z'.1.2.2 := ⟨by linarith [h1.1], by linarith [h1.2.2]⟩
    refine Prod.ext (Prod.ext h9.1 (Prod.ext h7 h9.2)) (Prod.ext
      (Prod.ext (by linarith [h2.1]) (Prod.ext (h8 _ _ h2.2.1) (by linarith [h2.2.2]))) (Prod.ext
        (Prod.ext (by linarith [h3.1]) (Prod.ext (h8 _ _ h3.2.1) (by linarith [h3.2.2]))) h4))
  have hi1 := Set.ext_iff.1 (congrArg Prod.fst hi)
  refine Prod.ext (Set.ext fun z' => ⟨fun hz' => ?_, ?_⟩)
    (hE.trans (map_snd_eq_empty _ hE0).symm)
  · obtain ⟨z, hz, hzz⟩ := (hi1 _).2 ⟨z', hz', rfl⟩
    exact ⟨z, hz, key z hz z' hzz⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', hzz⟩ := (hi1 _).1 ⟨z, hz, rfl⟩
    exact (congrArg (· ∈ E'.figure.1) (key z hz z' hzz.symm)).mpr hz'

/-- A change of width which takes a diagram to a diagram with the same bottom and top fixes the
points of these. -/
theorem eq_of_figure_eq_map_widthMap {A B : Boundary C} {E E' : Diagram A B} {w : ℝ → ℝ}
    (hw : StrictMono w) (h : E'.figure = E.figure.map (widthMap w)) (top : Bool) :
    ∀ a ∈ (if top then B else A).pts, w a.1.2 = a.1.2 := by
  set Y : Set ℝ := (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => a.1.2) '' (if top then B else A).pts
  have : Finite Y := ((if top then B else A).finite.image _).to_subtype
  have hY : ∀ y ∈ Y, w y ∈ Y := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, -, hb⟩ := E.boundary_covered top a ha
    have hz : (E.strand b.1 (level b.2), (1 * outward (E.graph.dir b.1)) •
        deriv (E.strand b.1) (level b.2), (1 : ℝ) • E.framing b.1 (level b.2) +
          (0 : ℝ) • deriv (E.strand b.1) (level b.2), E.colouring.ribbon b.1) ∈ E.figure.1 :=
      ⟨b.1, level b.2, level_mem_Icc b.2, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨a', ha', h'⟩ := exists_mem_pts_of_height E' (top := top)
      ((congrArg Prod.fst h).ge ⟨_, hz, rfl⟩) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hb)
    rw [hb] at h'
    exact ⟨a', ha', (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h').symm⟩
  have hf : StrictMono fun y : Y => (⟨w y, hY y y.2⟩ : Y) := fun _ _ hy => hw hy
  intro a ha
  exact congrArg Subtype.val (le_antisymm (hf.apply_le (x := ⟨a.1.2, a, ha, rfl⟩)) hf.le_apply)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Drawings of one figure in the model cube have one value.**  If the diagrams `E` and `E₁` draw
the same figure in the model cube and deform into expressions, the second without coupons, then the
two expressions have the same value. -/
theorem eval_eq_of_image_eq (hθ : TensorCat.IsRibbon θ) {g g₁ : ℝ → ℝ}
    {f f₁ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ p, f p = !₂[2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1])
    (hf₁ : ∀ p, f₁ p = !₂[2 * p.1 - 1, g₁ p.2.1, 2 * p.2.2 - 1]) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ y, 0 < deriv g y) (hg₁ : ContDiff ℝ ∞ g₁) (hd₁ : ∀ y, 0 < deriv g₁ y)
    (h0 : g 0 = g₁ 0) (h1 : g 1 = g₁ 1) {A : FreeMonoidalCategory (C × Bool)}
    (D D₁ : RibbonDiagramB C A A) (hD₁ : D₁.figure.2 = ∅)
    {E E' E₁ E₂ : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary A)}
    (hE : E.IsDeformableTo E') (hE' : E'.figure = D.figure) (hdef : E₁.IsDeformableTo E₂)
    (hE₂ : E₂.figure = D₁.figure)
    (h : Figure.image (𝓡 3) f E.figure = Figure.image (𝓡 3) f₁ E₁.figure) :
    RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D₁ := by
  have hcA := RibbonDiagramB.isCentred_boundary A
  have hE₁ : E₁.figure.2 = ∅ := by
    rwa [← Diagram.coupons_eq_zero_iff_figure, hdef.coupons_eq_zero_iff,
      Diagram.coupons_eq_zero_iff_figure, hE₂]
  obtain ⟨w, hw, hwd, hw0, hw1, hwg⟩ := exists_changeOfWidth hg hd hg₁ hd₁ h0 h1
  have hfig := figure_eq_map_widthMap hE₁ hf hf₁ (hg.differentiable (by simp))
    (hg₁.differentiable (by simp)) hd₁ (hw.differentiable (by simp)) hwg h
  have hfix := eq_of_figure_eq_map_widthMap (strictMono_of_deriv_pos hwd) hfig
  have hdef' : E.IsDeformableTo E₂ :=
    ((E.isDeformableTo_mapWidth hcA hcA hw hwd hw0 hw1 hfix).trans (.rel _ _
      (Or.inl ((E.figure_mapWidth hcA hcA hw hwd hw0 hw1 hfix).trans hfig.symm)))).trans hdef
  have hv := (RibbonDiagramB.hasValue_presentedVal hθ D E' hE').symm.trans
    (((hE.symm.trans hdef').presentedVal_eq hθ hcA hcA).trans
      (RibbonDiagramB.hasValue_presentedVal hθ D₁ E₂ hE₂))
  rwa [cancel_epi, cancel_mono] at hv

end Export

end
