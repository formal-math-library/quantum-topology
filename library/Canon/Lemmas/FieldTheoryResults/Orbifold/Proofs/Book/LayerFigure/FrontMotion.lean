/-
Motions of pictures seen from the front.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Basic
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.GraphMotion

/-!
# Motions that keep the side of the viewer

A map of space whose differential carries the direction of the viewer to a positive multiple of
itself keeps framings on the side of the viewer.  A motion of the open cube that ends upward gives
a diagram with the moved strands, framings and coupons and the same value.

## Main results

* `FieldTheoryResults.Orbifold.viewerPart_pos_map`: such differentials keep the side of the viewer.
* `FieldTheoryResults.Orbifold.isFramedToViewer_map`: such maps keep it for a whole diagram.
* `FieldTheoryResults.Orbifold.keepsViewer_frontMap`, `FieldTheoryResults.Orbifold.keepsViewer_heightMap`: maps of the
  picture with a shear of the depth, and changes of the height alone, are such maps.
* `FieldTheoryResults.Orbifold.exists_motionShape`: the moved diagram with its data.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A linear map of space that carries the direction of the viewer to a positive multiple of
itself and has no kernel. -/
structure KeepsViewer (M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : Prop where
  /-- The direction of the viewer is seen as a point. -/
  axis : (M (1, 0, 0)).2 = 0
  /-- It stays on the same side. -/
  pos : 0 < (M (1, 0, 0)).1
  /-- There is no kernel. -/
  injective : Function.Injective M

/-- **The side of the viewer is kept**, where the framing is seen along the ribbon. -/
theorem viewerPart_pos_map {M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hM : KeepsViewer M)
    {τ w : ℝ × ℝ × ℝ} (h : w.2.1 * τ.2.2 = w.2.2 * τ.2.1 → 0 < viewerPart τ w)
    (hMw : (M w).2.1 * (M τ).2.2 = (M w).2.2 * (M τ).2.1) : 0 < viewerPart (M τ) (M w) := by
  -- the picture of a vector that is seen is seen
  have hseen : ∀ x : ℝ × ℝ × ℝ, (M x).2 = 0 → x.2 = 0 := fun x hx => by
    have e : M x = ((M x).1 / (M (1, 0, 0)).1) • M (1, 0, 0) :=
      Prod.ext (by simp [hM.pos.ne']) (by simp [hx, hM.axis])
    rw [← map_smul] at e
    exact (by simpa using congrArg Prod.snd (hM.injective e) : x.2 = (0, 0))
  have hτ : τ.2 ≠ 0 := fun h0 => by
    have := h (by simp [h0])
    simp [viewerPart, h0] at this
  have hMτ : (M τ).2 ≠ 0 := fun h0 => hτ (hseen τ h0)
  set l : ℝ := ((M w).2.1 * (M τ).2.1 + (M w).2.2 * (M τ).2.2) /
    ((M τ).2.1 ^ 2 + (M τ).2.2 ^ 2)
  have hsq : 0 < (M τ).2.1 ^ 2 + (M τ).2.2 ^ 2 := by
    by_contra hle
    exact hMτ (Prod.ext (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
      (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))))
  have hlin : (M (w - l • τ)).2 = 0 := by
    rw [map_sub, map_smul]
    refine Prod.ext ?_ ?_ <;>
      simp only [l, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Prod.snd_zero,
        Prod.fst_zero, smul_eq_mul] <;> field_simp
    · linear_combination (M τ).2.2 * hMw
    · linear_combination -(M τ).2.1 * hMw
  have hw2 : w.2 = l • τ.2 := sub_eq_zero.1 (by simpa using hseen _ hlin)
  have hw : w = l • τ + (w.1 - l * τ.1) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    Prod.ext (by simp) (by simp [hw2])
  have hc : 0 < (w.1 - l * τ.1) * (τ.2.1 ^ 2 + τ.2.2 ^ 2) := by
    have := h (by rw [hw2]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    rw [hw, viewerPart_add_smul, viewerPart_self] at this
    simpa [viewerPart] using this
  have hc1 : 0 < w.1 - l * τ.1 := pos_of_mul_pos_left hc (by positivity)
  rw [hw, map_add, map_smul, map_smul, viewerPart_add_smul, viewerPart_self, mul_zero, zero_add]
  refine mul_pos hc1 ?_
  obtain ⟨h1, h2⟩ : (M (1, 0, 0)).2.1 = 0 ∧ (M (1, 0, 0)).2.2 = 0 := by simp [hM.axis]
  simp only [viewerPart, h1, h2, zero_mul, add_zero, mul_zero, sub_zero]
  exact mul_pos hM.pos hsq

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- **Maps that keep the viewer keep a diagram framed to the viewer.** -/
theorem isFramedToViewer_map {D : Diagram A B} (hD : D.IsFramedToViewer) {E : Diagram A' B'}
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hE : E.shape = Shape.mk D.graph D.colouring (fun r s => G (D.strand r s))
      (fun r s => fderiv ℝ G (D.strand r s) (D.framing r s)) (fun c q => G (D.plaque c q)))
    (hG : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ G (D.strand r s) ∧ KeepsViewer (fderiv ℝ G (D.strand r s))) :
    (E.ofShape _ hE).IsFramedToViewer := fun r s hs hseen => by
  obtain ⟨hd, hk⟩ := hG r s hs
  have hvel : deriv (fun t => G (D.strand r t)) s =
      fderiv ℝ G (D.strand r s) (deriv (D.strand r) s) :=
    (hd.hasFDerivAt.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).deriv
  change (fderiv ℝ G (D.strand r s) (D.framing r s)).2.1 *
      (deriv (fun t => G (D.strand r t)) s).2.2 =
    (fderiv ℝ G (D.strand r s) (D.framing r s)).2.2 *
      (deriv (fun t => G (D.strand r t)) s).2.1 at hseen
  show 0 < viewerPart (deriv (fun t => G (D.strand r t)) s) _
  rw [hvel] at hseen ⊢
  exact viewerPart_pos_map hk (hD r s hs) hseen

/-- A map of the picture, with the depth scaled and sheared over it, keeps the viewer. -/
theorem keepsViewer_frontMap {a : ℝ} (ha : 0 < a) {β : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ × ℝ} (hβ : DifferentiableAt ℝ β p.2) (hψ : DifferentiableAt ℝ ψ p.2)
    (hinj : Function.Injective (fderiv ℝ ψ p.2)) :
    KeepsViewer (fderiv ℝ (fun x : ℝ × ℝ × ℝ => (a * x.1 + β x.2, ψ x.2)) p) := by
  have hd : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (a * x.1 + β x.2, ψ x.2)) _ p :=
    (((hasFDerivAt_fst (p := p)).const_mul a).add (hβ.hasFDerivAt.comp p hasFDerivAt_snd)).prodMk
      (hψ.hasFDerivAt.comp p hasFDerivAt_snd)
  rw [hd.fderiv]
  have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  refine ⟨by simp [h0], by simpa [h0] using ha, (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Prod.mk_eq_zero] at hx
  obtain ⟨h1, h2⟩ := hx
  have hx2 : x.2 = 0 := hinj (h2.trans (map_zero _).symm)
  rw [hx2, map_zero, add_zero] at h1
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left ha.ne') hx2

/-- A change of the height alone, with no change along the depth, keeps the viewer. -/
theorem keepsViewer_heightMap {S : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hS : DifferentiableAt ℝ S p)
    (hdepth : fderiv ℝ S p (1, 0, 0) = 0) (hup : fderiv ℝ S p (0, 0, 1) ≠ 0) :
    KeepsViewer (fderiv ℝ (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, S x)) p) := by
  have hd : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, S x)) _ p :=
    (hasFDerivAt_fst (p := p)).prodMk
      ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk hS.hasFDerivAt)
  rw [hd.fderiv]
  refine ⟨by simp [hdepth], by simp, (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [show x = x.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) from
    Prod.ext (by simp [h1]) (Prod.ext (by simp [h2]) (by simp)), map_smul, smul_eq_mul] at h3
  exact Prod.ext h1 (Prod.ext h2 ((mul_eq_zero.1 h3).resolve_right hup))

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

/-- **The diagram moved by a motion that ends upward**, with its data: it has the same value. -/
theorem exists_motionShape {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hKc : IsCompact K) (hK : K ⊆ openCube)
    (h0 : ∀ x, G 0 x = x) (hid : ∀ t, ∀ x ∉ K, G t x = x) (hinj : ∀ t, Function.Injective (G t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (G 1) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    ∃ E : Diagram A B,
      E.shape = Shape.mk D.graph D.colouring (fun r s => G 1 (D.strand r s))
        (fun r s => fderiv ℝ (G 1) (D.strand r s) (D.framing r s))
        (fun c q => G 1 (D.plaque c q)) ∧
      E.figure = D.figure.map (G 1) ∧ E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  obtain ⟨E₀, hfig₀, hval⟩ := exists_motionDiagram hθ hA hB D hG hKc hK h0 hid hinj hdet hup
  have hs : ContDiff ℝ ∞ (G 1) := hG.comp (contDiff_const.prodMk contDiff_id)
  have hcube : ∀ q ∈ D.support, q ∈ openCube → G 1 q ∈ openCube := fun q _ hq => by
    by_contra h
    exact h ((hinj 1 (hid 1 _ fun hh => h (hK hh))).symm ▸ hq)
  have hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), G 1 q = q := fun top a _ => by
    have hn : ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ) ∉ K := fun h => by
      have h' := (hK h).2
      cases top <;> simp [level] at h'
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hn] with q hq using hid 1 q hq
  have hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ (G 1) (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ (G 1) (D.strand r s) (D.framing r s)] := fun r s hs => by
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    rw [← map_smul, ← map_smul, ← map_add] at h
    exact LinearIndependent.pair_iff.1 (D.framing_independent r s hs) a b
      (injective_of_det3_pos _ (hdet 1 _) (h.trans (map_zero _).symm))
  refine ⟨D.mapSpace hs (hinj 1).injOn hcube hface hstrand (fun c q _ => hdet 1 _) hup, rfl,
    D.figure_mapSpace _ _ _ _ _ _ _, ?_⟩
  exact (presentedVal_eq_of_figure_eq hθ hA hB
    ((D.figure_mapSpace _ _ _ _ _ _ _).trans hfig₀.symm)).trans hval

end FieldTheoryResults.Orbifold

end
