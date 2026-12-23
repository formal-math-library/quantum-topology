import Canon.Bridge.Proofs.Skein.Ribbon.FigureRows
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# Figures of arcs with normals

A figure may consist of arcs with given directions and given normals, the normals up to positive
factors and multiples of the directions. This is kept by retracting into a box of heights and
places, by changes of parameters and by joining.

## Main definitions

* `RibbonSkein.OtherBridge.placeBox`: the retraction into a box.
* `RibbonSkein.OtherBridge.IsPieces`: a figure consists of arcs with normals.
-/

noncomputable section

open Set Function RibbonGraphB CategoryTheory
open scoped ContDiff

namespace RibbonSkein.OtherBridge

universe u v

/-- The retraction onto the second coordinates from `y` to `y + k` and the heights from `h` to
`h + w`. -/
def placeBox (y k h w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, y + k * p.2.1, h + w * p.2.2)

theorem hasFDerivAt_placeBox (y k h w : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (placeBox y k h w) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((k • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (w • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
  hasFDerivAt_fst.prodMk
    (((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_mul k |>.const_add y).prodMk
      ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul w |>.const_add h))

theorem differentiable_placeBox (y k h w : ℝ) : Differentiable ℝ (placeBox y k h w) := fun p =>
  (hasFDerivAt_placeBox y k h w p).differentiableAt

@[simp]
theorem fderiv_placeBox (y k h w : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (placeBox y k h w) p v = (v.1, k * v.2.1, w * v.2.2) := by
  rw [(hasFDerivAt_placeBox y k h w p).fderiv]
  rfl

theorem squeeze_false_eq_placeBox : squeeze false = placeBox 0 1 0 (1 / 2) := by
  funext p
  simp [squeeze, placeBox, level]
  ring

theorem squeeze_true_eq_placeBox : squeeze true = placeBox 0 1 (1 / 2) (1 / 2) := by
  funext p
  simp [squeeze, placeBox, level]
  ring

theorem tube_rect_eq_placeBox (y k : ℝ) :
    (Block.tube fun _ => Block.rect 0 1 y k) = placeBox y k 0 1 := by
  funext p
  simp [Block.tube, placeBox, Block.app_rect]

variable {C : Type u} [Category.{v} C]

/-- Two retractions make one. -/
theorem map_placeBox_placeBox (y k h w y' k' h' w' : ℝ) (F : Figure C) :
    (F.map (placeBox y k h w)).map (placeBox y' k' h' w') =
      F.map (placeBox (y' + k' * y) (k' * k) (h' + w' * h) (w' * w)) := by
  have e : ∀ p, placeBox y' k' h' w' (placeBox y k h w p) =
      placeBox (y' + k' * y) (k' * k) (h' + w' * h) (w' * w) p := fun p => by
    simp only [placeBox]
    ring_nf
  simp only [Figure.map, image_image]
  refine Prod.ext (image_congr fun z _ => ?_) (image_congr fun z _ => ?_)
  · simp only [e, fderiv_placeBox, mul_assoc]
  · exact Prod.ext (funext fun q => e (z.1 q)) rfl

/-- The figure consists of the arcs `γ i` over `J i` with the signs `σ i` and the colours `k i`,
with normals along `n i`, and has no coupon. -/
structure IsPieces {ι : Type*} (F : Figure C) (γ n : ι → ℝ → ℝ × ℝ × ℝ) (J : ι → Set ℝ) (σ : ι → ℝ)
    (k : ι → C) : Prop where
  cores : figureCores F = ⋃ i, arcCores (γ i) (J i) (σ i) (k i)
  normal : ∀ z ∈ F.1, ∃ i, ∃ t ∈ J i, z.1 = γ i t ∧
    ∃ b > (0 : ℝ), ∃ w : ℝ, z.2.2.1 = b • n i t + w • z.2.1
  coupons : F.2 = ∅

variable {ι : Type*} {F G : Figure C} {γ n : ι → ℝ → ℝ × ℝ × ℝ} {J J' : ι → Set ℝ} {σ : ι → ℝ}
  {k : ι → C}

/-- Graphs framed along the first coordinate are such arcs. -/
theorem HasGraphs.isPieces {m : ℕ} {e : Fin m → C × Bool} {X Y : Fin m → ℝ → ℝ}
    (h : HasGraphs F e X Y) :
    IsPieces F (fun i => graphCurve (X i) (Y i)) (fun _ _ => (1, 0, 0)) (fun _ => Icc 0 1)
      (fun i => outward (e i).2) fun i => (e i).1 where
  cores := h.cores
  normal z hz := by
    obtain ⟨i, t, ht, r, -, he⟩ := mem_iUnion.1 (h.cores.subset (mem_image_of_mem _ hz))
    exact ⟨i, t, ht, congrArg Prod.fst he, h.framed z hz⟩
  coupons := h.coupons

theorem IsPieces.sup (h : IsPieces F γ n J σ k) (h' : IsPieces G γ n J' σ k) :
    IsPieces (F ⊔ G) γ n (fun i => J i ∪ J' i) σ k where
  cores := by
    rw [figureCores_sup, h.cores, h'.cores, ← iUnion_union_distrib]
    exact iUnion_congr fun i => (arcCores_union _ _ _ _ _).symm
  normal z hz := hz.elim
    (fun hz => let ⟨i, t, ht, h⟩ := h.normal z hz; ⟨i, t, Or.inl ht, h⟩)
    fun hz => let ⟨i, t, ht, h⟩ := h'.normal z hz; ⟨i, t, Or.inr ht, h⟩
  coupons := by
    show F.2 ∪ G.2 = ∅
    rw [h.coupons, h'.coupons, union_empty]

/-- A retracted figure consists of the retracted arcs. -/
theorem IsPieces.place (h : IsPieces F γ n J σ k) (hγ : ∀ i, Differentiable ℝ (γ i))
    (y κ h₀ w : ℝ) :
    IsPieces (F.map (placeBox y κ h₀ w)) (fun i => placeBox y κ h₀ w ∘ γ i)
      (fun i t => ((n i t).1, κ * (n i t).2.1, w * (n i t).2.2)) J σ k where
  cores := by
    rw [figureCores_map, h.cores, image_iUnion]
    exact iUnion_congr fun i =>
      image_mapCore_arcCores (differentiable_placeBox y κ h₀ w) (hγ i) _ _ _
  normal := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, t, ht, hp, b, hb, c, hn⟩ := h.normal z hz
    refine ⟨i, t, ht, congrArg (placeBox y κ h₀ w) hp, b, hb, c, ?_⟩
    show fderiv ℝ (placeBox y κ h₀ w) z.1 z.2.2.1 = _ + c • fderiv ℝ (placeBox y κ h₀ w) z.1 z.2.1
    rw [hn, map_add, map_smul, map_smul, fderiv_placeBox]
  coupons := by simp [Figure.map, h.coupons]

/-- Arcs followed by other arcs in other parameters over intervals. -/
theorem IsPieces.reparam {lo hi ε : ι → ℝ} {τ : ι → C}
    (h : IsPieces F γ n (fun i => Icc (lo i) (hi i)) σ k) (hlh : ∀ i, lo i < hi i)
    {η m : ι → ℝ → ℝ × ℝ × ℝ} {φ φ' : ι → ℝ → ℝ} {ρ : ι → ℝ}
    (hγ : ∀ i, Differentiable ℝ (γ i)) (hη : ∀ i, Differentiable ℝ (η i))
    (hφ : ∀ i, ∀ t ∈ Icc (lo i) (hi i), HasDerivAt (φ i) (φ' i t) t)
    (he : ∀ i, EqOn (γ i) (η i ∘ φ i) (Icc (lo i) (hi i)))
    (hε : ∀ i, ∀ t ∈ Icc (lo i) (hi i), ∃ c > (0 : ℝ), φ' i t = c * ε i)
    (hn : ∀ i, ∀ t ∈ Icc (lo i) (hi i), ∃ c > (0 : ℝ), n i t = c • m i (φ i t))
    (hρ : ∀ i, σ i * ε i = ρ i) (hk : ∀ i, k i = τ i) :
    IsPieces F η m (fun i => φ i '' Icc (lo i) (hi i)) ρ τ where
  cores := by
    rw [h.cores]
    refine iUnion_congr fun i => ?_
    rw [← hρ i, ← hk i]
    refine arcCores_reparam (η := η i) (φ := φ i) (fun t ht => ⟨he i ht, ?_⟩) _ _
    obtain ⟨c, hc, hc'⟩ := hε i t ht
    refine ⟨c, hc, ?_⟩
    have hcomp := HasDerivAt.scomp (g₁ := η i) t (hη i _).hasDerivAt (hφ i t ht)
    rw [← hc']
    exact (uniqueDiffOn_Icc (hlh i) t ht).eq_deriv _ (hγ i t).hasDerivAt.hasDerivWithinAt
      (hcomp.hasDerivWithinAt.congr (he i) (he i ht))
  normal z hz := by
    obtain ⟨i, t, ht, hp, b, hb, w, hn'⟩ := h.normal z hz
    obtain ⟨c, hc, hc'⟩ := hn i t ht
    exact ⟨i, φ i t, mem_image_of_mem _ ht, hp.trans (he i ht), b * c, mul_pos hb hc, w,
      by rw [hn', hc', smul_smul]⟩
  coupons := h.coupons

/-- Pieces of one arc make that arc. -/
theorem IsPieces.merge {δ m : ℝ → ℝ × ℝ × ℝ} {ρ : ℝ} {V : C}
    (h : IsPieces F (fun _ : ι => δ) (fun _ => m) J (fun _ => ρ) fun _ => V) :
    IsPieces F (fun _ : Unit => δ) (fun _ => m) (fun _ => ⋃ i, J i) (fun _ => ρ) fun _ => V where
  cores := by
    rw [h.cores, iUnion_const]
    ext w
    simp only [arcCores, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨i, t, ht, r⟩ => ⟨t, ⟨i, ht⟩, r⟩, fun ⟨t, ⟨i, ht⟩, r⟩ => ⟨i, t, ht, r⟩⟩
  normal z hz := let ⟨i, t, ht, h⟩ := h.normal z hz; ⟨(), t, mem_iUnion.2 ⟨i, ht⟩, h⟩
  coupons := h.coupons

/-- Equal parameters, arcs and normals. -/
theorem IsPieces.congr_params (h : IsPieces F γ n J σ k) (hJ : ∀ i, J i = J' i) :
    IsPieces F γ n J' σ k := by
  obtain rfl : J = J' := funext hJ
  exact h

/-- The tube of a point at the centre is one arc with the turned first direction as normal. -/
theorem isPieces_tube_point [MonoidalCategory C] [RightRigidCategory C] (a : C × Bool)
    {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) {X Y : ℝ → ℝ}
    (hpos : ∀ t, (P t).app (1 / 2, 1 / 2) = (X t, Y t)) :
    IsPieces ((RibbonDiagramB.point a).tubeFigure P) (fun _ : Fin 1 => graphCurve X Y)
      (fun _ t => (((P t).lin (1, 0)).1, ((P t).lin (1, 0)).2, 0)) (fun _ => Icc 0 1)
      (fun _ => outward a.2) fun _ => a.1 where
  cores := by
    have hγ : (fun s => Block.tube P (1 / 2, 1 / 2, s)) = graphCurve X Y := by
      funext s
      show (((P s).app (1 / 2, 1 / 2)).1, ((P s).app (1 / 2, 1 / 2)).2, s) = _
      rw [hpos]
      rfl
    rw [iUnion_const]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, x, hx, y, hy, c, rfl⟩ := (Boundary.mem_tubeFigure_single rfl hP z).1 hz
      exact ⟨t, ht, x, hx, Prod.ext (congrFun hγ t) (Prod.ext (by rw [← hγ]) rfl)⟩
    · rintro ⟨t, ht, r, hr, rfl⟩
      refine ⟨_, (Boundary.mem_tubeFigure_single rfl hP _).2
        ⟨t, ht, r, hr, 1, one_pos, 0, rfl⟩, ?_⟩
      exact Prod.ext (congrFun hγ t) (Prod.ext (by rw [← hγ]) rfl)
  normal z hz := by
    obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (Boundary.mem_tubeFigure_single rfl hP z).1 hz
    refine ⟨0, t, ht, ?_, y, hy, w / (x * outward a.2), ?_⟩
    · show (((P t).app (1 / 2, 1 / 2)).1, ((P t).app (1 / 2, 1 / 2)).2, t) = _
      rw [hpos]
      rfl
    · have hσ : x * outward a.2 ≠ 0 := mul_ne_zero hx.ne' (by cases a.2 <;> simp [outward])
      simp only [smul_smul, div_mul_cancel₀ _ hσ]
  coupons := Boundary.tubeFigure_snd _ _

end RibbonSkein.OtherBridge
