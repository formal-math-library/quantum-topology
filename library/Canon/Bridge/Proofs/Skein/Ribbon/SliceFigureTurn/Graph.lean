import Canon.Bridge.Proofs.Skein.Ribbon.ArcShown
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.MovedPicture
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Space

/-!
# Turning the middle of a slab

A graph that shows the plain middle of a turned cup or cap and the strands beside it is moved in
the column to one that shows the turned middle and the same strands. Along it the turned normals
complete directions and framings to positive frames: the frames change continuously during the
move and never degenerate.

## Main results

* `RibbonSkein.OtherBridge.det_pos_of_family`: positive frames stay positive.
* `RibbonSkein.OtherBridge.exists_turned`: the moved graph.
-/

noncomputable section

open Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint IsPositiveEmbedding columnBox)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)

universe u v w

/-- The determinant of three vectors of space. -/
def frameDet (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det (Matrix.of ![u.ofLp, v.ofLp, w.ofLp])

/-- An injective linear map keeps frames. -/
theorem frameDet_map_ne_zero (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : Injective L) {u v w : EuclideanSpace ℝ (Fin 3)}
    (h : frameDet u v w ≠ 0) : frameDet (L u) (L v) (L w) ≠ 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := e.toLinearMap ∘ₗ L.toLinearMap ∘ₗ e.symm.toLinearMap
  have hf : f.ker = ⊥ :=
    LinearMap.ker_eq_bot.2 (e.injective.comp (hL.comp e.symm.injective))
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero h).map' f hf
  have he : (f ∘ fun i => Matrix.of ![u.ofLp, v.ofLp, w.ofLp] i) =
      (Matrix.of ![(L u).ofLp, (L v).ofLp, (L w).ofLp]).row := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hli
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero

/-- **Positive frames stay positive** along a continuous family of injective linear maps. -/
theorem det_pos_of_family (L : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hc : ∀ u, Continuous fun s => L s u)
    (hinj : ∀ s, Injective (L s)) (h0 : ∀ u, L 0 u = u)
    {u v w : EuclideanSpace ℝ (Fin 3)} (h : 0 < frameDet u v w) :
    0 < frameDet (L 1 u) (L 1 v) (L 1 w) := by
  set f := fun s => frameDet (L s u) (L s v) (L s w)
  have hf : Continuous f := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hc _)
  by_contra hneg
  have hzero : (0 : ℝ) ∈ f '' Icc 0 1 :=
    intermediate_value_Icc' zero_le_one hf.continuousOn
      ⟨not_lt.1 hneg, by simp only [f, h0]; exact h.le⟩
  obtain ⟨s, -, hs⟩ := hzero
  exact frameDet_map_ne_zero (L s) (hinj s) h.ne' hs

/-- Multiples of the direction and positive factors keep a frame positive. -/
theorem frameDet_add_pos {u v w : EuclideanSpace ℝ (Fin 3)} (h : 0 < frameDet u v w) {c : ℝ}
    (hc : 0 < c) (r : ℝ) :
    0 < frameDet u v (c • w + r • u) := by
  have e : frameDet u v (c • w + r • u) = c * frameDet u v w := by
    simp [frameDet, Matrix.det_fin_three]
    ring
  rw [e]
  exact mul_pos hc h

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {x : SlicedTangle.Slice κ Coupon}

variable (x) in
/-- The normals along a turned middle and the strands beside it. -/
def turnedNormals (top : Bool) :
    (Fin x.left.length ⊕ Unit) ⊕ Fin x.right.length → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (Sum.elim (fun _ _ => (1, 0, 0)) fun _ => turnNormal top) fun _ _ => (1, 0, 0)

/-- The coordinates of the arcs of a plain middle and its sides avoid all other points of the
box. -/
theorem turnCoord_sliceCurves {top : Bool} {a b : ℝ} (hab : a < b)
    (i : (Fin x.left.length ⊕ Unit) ⊕ Fin x.right.length) (t : ℝ) :
    turnCoord top a b (slabChart a b
      (sliceCurves x (fun _ => turnPlain top x.left.length) i t)) ∈ range plainArc ∪ turnBoxᶜ := by
  rcases i with (i | u) | i
  · exact Or.inr (turnCoord_sideCurve hab (Or.inl (by linarith [(rowPos_mem i).2])) t)
  · exact turnCoord_turnPlain_mem hab _ t
  · exact Or.inr (turnCoord_sideCurve hab (Or.inr (by linarith [(rowPos_mem i).1])) t)

/-- The move carries the plain arcs to the turned ones. -/
theorem turnSpace_sliceCurves {top : Bool} {a b : ℝ} (hab : a < b)
    (i : (Fin x.left.length ⊕ Unit) ⊕ Fin x.right.length) (t : ℝ) :
    turnSpace top a b 1 (slabChart a b (sliceCurves x (fun _ => turnPlain top x.left.length) i t)) =
      slabChart a b (sliceCurves x (fun _ => turnMoved top x.left.length) i t) := by
  rcases i with (i | u) | i
  · exact turnSpace_of_notMem hab 1
      (turnCoord_sideCurve hab (Or.inl (by linarith [(rowPos_mem i).2])) t)
  · exact turnSpace_turnPlain hab _ t
  · exact turnSpace_of_notMem hab 1
      (turnCoord_sideCurve hab (Or.inr (by linarith [(rowPos_mem i).1])) t)

/-- Where the normals of the plain arcs go. -/
theorem fderiv_turnSpace_sliceCurves {top : Bool} {a b : ℝ} (hab : a < b)
    (i : (Fin x.left.length ⊕ Unit) ⊕ Fin x.right.length) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ (turnSpace top a b 1)
      (slabChart a b (sliceCurves x (fun _ => turnPlain top x.left.length) i t))
        (slabLinear a b (1, 0, 0)) = c • slabLinear a b (turnedNormals x top i t) := by
  have hside : ∀ z : EuclideanSpace ℝ (Fin 3), turnCoord top a b z ∉ turnBox →
      fderiv ℝ (turnSpace top a b 1) z (slabLinear a b (1, 0, 0)) =
        (1 : ℝ) • slabLinear a b (1, 0, 0) := fun z hz => by
    have he : turnSpace top a b 1 =ᶠ[𝓝 z] id :=
      eventually_of_mem (contDiff_turnCoord.continuous.continuousAt.preimage_mem_nhds
        (isCompact_turnBox.isClosed.isOpen_compl.mem_nhds hz)) fun q hq =>
        turnSpace_of_notMem hab 1 hq
    rw [he.fderiv_eq, fderiv_id, one_smul]
    rfl
  rcases i with (i | u) | i
  · exact ⟨1, one_pos, hside _
      (turnCoord_sideCurve hab (Or.inl (by linarith [(rowPos_mem i).2])) t)⟩
  · exact fderiv_turnSpace_turnPlain hab _ t
  · exact ⟨1, one_pos, hside _
      (turnCoord_sideCurve hab (Or.inr (by linarith [(rowPos_mem i).1])) t)⟩

theorem differentiable_sliceCurves {c : Unit → ℝ → ℝ × ℝ × ℝ} (hc : ∀ u, Differentiable ℝ (c u))
    (i : (Fin x.left.length ⊕ Unit) ⊕ Fin x.right.length) :
    Differentiable ℝ (sliceCurves x c i) := by
  rcases i with (i | u) | i
  exacts [(contDiff_sideCurve ..).differentiable (by simp), hc u,
    (contDiff_sideCurve ..).differentiable (by simp)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- **The moved graph.** -/
theorem exists_turned [T2Space M] (hab : a < b) (hφ : IsPositiveEmbedding o φ) (top : Bool)
    (k : κ) (hc : CouponsShown φ T (columnBox a b))
    (hcoupons : (slabPicture φ T a b).coupons = ∅)
    (hset : ((spacePicture φ T).restrict (columnBox a b)).ribbonSet =
      ⋃ i, (slabChart a b ∘ sliceCurves x (fun _ => turnPlain top x.left.length) i) ''
        sliceParams x (fun _ : Unit => Icc (-11) 12) i)
    (hshow : ShowsArcs φ T
      (fun i => slabChart a b ∘ sliceCurves x (fun _ => turnPlain top x.left.length) i)
      (sliceParams x fun _ : Unit => Icc (-11) 12) (sliceSigns x fun _ => outward top)
      (sliceColours x fun _ => k))
    (hdet : ∀ d ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbons, 0 < planeDet d) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
      ((spacePicture φ T').restrict (columnBox a b)).ribbonSet =
        ⋃ i, (slabChart a b ∘ sliceCurves x (fun _ => turnMoved top x.left.length) i) ''
          sliceParams x (fun _ : Unit => Icc (-11) 12) i ∧
      ((spacePicture φ T').restrict (columnBox a b)).coupons = ∅ ∧
      ShowsArcs φ T'
        (fun i => slabChart a b ∘ sliceCurves x (fun _ => turnMoved top x.left.length) i)
        (sliceParams x fun _ : Unit => Icc (-11) 12) (sliceSigns x fun _ => outward top)
        (sliceColours x fun _ => k) ∧
      ∀ d ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbons, ∀ i,
        ∀ t ∈ sliceParams x (fun _ : Unit => Icc (-11) 12) i,
        d.framed.proj = slabChart a b (sliceCurves x (fun _ => turnMoved top x.left.length) i t) →
          ∀ c r : ℝ, 0 < c → 0 < frameDet (d.direction.2 : EuclideanSpace ℝ (Fin 3))
            (d.framed.2 : EuclideanSpace ℝ (Fin 3)) (c • slabLinear a b (turnedNormals x top i t) +
              r • (show EuclideanSpace ℝ (Fin 3) from d.direction.2)) := by
  set P := sliceParams x fun _ : Unit => Icc (-11 : ℝ) 12
  set γ₀ := fun i => slabChart a b ∘ sliceCurves x (fun _ => turnPlain top x.left.length) i
  set γ₁ := fun i => slabChart a b ∘ sliceCurves x (fun _ => turnMoved top x.left.length) i
  set g := turnSpace top a b
  have hbox : ∀ q, turnCoord top a b q ∈ turnBox → q ∈ columnBox a b := fun q hq => by
    rw [← turnPlace_turnCoord (top := top) hab q]
    exact turnPlace_mem_columnBox hab hq
  have hgood : ∀ q ∈ strandSet φ T, turnCoord top a b q ∈ range plainArc ∪ turnBoxᶜ :=
      fun q hq => by
    by_cases hb : q ∈ columnBox a b
    · have hmem : q ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbonSet := by
        rw [restrict_ribbonSet, ribbonSet_spacePicture hφ]
        exact ⟨hq, hb⟩
      rw [hset] at hmem
      obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hmem
      exact turnCoord_sliceCurves hab i t
    · exact Or.inr fun h => hb (hbox q h)
  have hnone : ∀ q ∈ couponSet φ T, q ∉ columnBox a b := fun q hq hb => by
    obtain ⟨c, hc', -⟩ := hc.exists_coupon hφ.1.injective hq hb
    exact notMem_empty c (hcoupons.subset hc')
  have hkeep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T,
      turnCoord top a b q ∈ turnBox → g s q ∈ columnBox a b := fun s hs q hq hb => by
    obtain ⟨σ, hσ⟩ := (hgood q hq).resolve_right fun h => h hb
    show turnPlace top a b (turnMove s (turnCoord top a b q)) ∈ _
    rw [← hσ, turnMove_plainArc]
    rw [← hσ] at hb
    exact turnPlace_mem_columnBox hab (levelTurn_mem_box hs hb.2.2)
  have hclosed : IsClosed (turnPlace top a b '' turnBox) :=
    (isCompact_turnBox.image contDiff_turnPlace.continuous).isClosed
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (g s) (strandSet φ T) := fun s hs q hq q' hq' he => by
    have := injOn_turnMove hs (hgood q hq) (hgood q' hq')
      (LeftInverse.injective (turnCoord_turnPlace hab) he)
    exact LeftInverse.injective (turnPlace_turnCoord hab) this
  let m : SpaceMove φ T :=
    { strandFamily := g
      couponFamily := fun _ q => q
      supp := turnPlace top a b '' turnBox
      isCompact_supp := isCompact_turnBox.image contDiff_turnPlace.continuous
      smooth_strandFamily := contDiff_turnSpace
      smooth_couponFamily := contDiff_snd
      strandFamily_zero := turnSpace_zero hab
      couponFamily_zero := fun _ => rfl
      strandFamily_of_notMem := fun s q hq => turnSpace_of_notMem_image hab s hq
      couponFamily_of_notMem := fun _ _ _ => rfl
      immersed_strand := fun s _ q hq => injective_fderiv_turnSpace hab s (hgood q hq)
      immersed_coupon := fun s _ q _ => by
        show Injective (fderiv ℝ id q)
        rw [fderiv_id]
        exact injective_id
      injOn_strand := hinj
      injOn_coupon := fun s _ => injOn_id _
      eq_of_eq := fun s hs q hq q' hq' he => by
        by_cases hb : turnCoord top a b q ∈ turnBox
        · exact absurd (he ▸ hkeep s hs q hq hb) (hnone q' hq')
        · exact (turnSpace_of_notMem hab s hb).symm.trans he
      agree := fun s _ q c p hq => by
        have hnot : q ∉ turnPlace top a b '' turnBox := fun h => by
          obtain ⟨ξ, hξ, rfl⟩ := h
          exact hnone _ (mem_iUnion.2 ⟨c, _, Canon.CouponLabel.portPoint_mem _ p, hq.symm⟩)
            (turnPlace_mem_columnBox hab hξ)
        refine ⟨turnSpace_of_notMem_image hab s hnot, fun w _ => ⟨1, one_pos, ?_⟩⟩
        have he : g s =ᶠ[𝓝 q] id := eventually_of_mem (hclosed.isOpen_compl.mem_nhds hnot)
          fun z hz => turnSpace_of_notMem_image hab s hz
        rw [he.fderiv_eq, one_smul]
        rfl }
  have hsupp : m.supp ⊆ columnBox a b := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact turnPlace_mem_columnBox hab hξ
  obtain ⟨T', hmove, -, hpic⟩ := m.exists_isMovedIn hφ hsupp
    (fun q hq hb => by
      by_cases h : turnCoord top a b q ∈ turnBox
      · exact hkeep 1 (right_mem_Icc.2 zero_le_one) q hq h
      · show g 1 q ∈ _
        rwa [show g 1 q = q from turnSpace_of_notMem hab 1 h])
    fun c ⟨p, hp, q, hq, he⟩ => absurd hq (hnone q (mem_iUnion.2 ⟨c, p, hp, he.symm⟩))
  have hribbons : ((spacePicture φ T').restrict (columnBox a b)).ribbons =
      movePoint (g 1) '' ((spacePicture φ T).restrict (columnBox a b)).ribbons :=
    congrArg Prod.fst hpic
  have hmap : ∀ i, g 1 ∘ γ₀ i = γ₁ i := fun i => funext (turnSpace_sliceCurves hab i)
  have hset' : ((spacePicture φ T').restrict (columnBox a b)).ribbonSet = ⋃ i, γ₁ i '' P i := by
    rw [RibbonPicture.ribbonSet, hribbons, image_image]
    show (fun d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => g 1 d.framed.proj) '' _ = _
    rw [← image_image (g 1) (fun d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
      d.framed.proj)]
    show g 1 '' ((spacePicture φ T).restrict (columnBox a b)).ribbonSet = _
    rw [hset, image_iUnion]
    exact iUnion_congr fun i => (image_comp ..).symm.trans (by rw [hmap i])
  have hdir : ∀ d ∈ (spacePicture φ T).ribbons, d.direction.proj = d.framed.proj := fun d hd =>
    hφ.1.injective (RibbonPicture.direction_proj T.1 _ hd)
  have hfind : ∀ d ∈ (spacePicture φ T').ribbons, ∀ i, ∀ t ∈ P i, d.framed.proj = γ₁ i t →
      ∃ d₀ ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbons,
        d = movePoint (g 1) d₀ ∧ d₀.framed.proj = γ₀ i t := fun d hd i t ht he => by
    have hdC : d ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbons := by
      refine ⟨hd, ?_⟩
      have : γ₁ i t ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbonSet :=
        hset'.symm ▸ mem_iUnion.2 ⟨i, t, ht, rfl⟩
      rw [restrict_ribbonSet] at this
      exact he ▸ this.2
    rw [hribbons] at hdC
    obtain ⟨d₀, hd₀, rfl⟩ := hdC
    have hγ : γ₀ i t ∈ strandSet φ T := by
      have : γ₀ i t ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbonSet :=
        hset.symm ▸ mem_iUnion.2 ⟨i, t, ht, rfl⟩
      rw [restrict_ribbonSet, ribbonSet_spacePicture hφ] at this
      exact this.1
    exact ⟨d₀, hd₀, rfl, hinj 1 (right_mem_Icc.2 zero_le_one)
      (ribbonSet_spacePicture hφ ▸ mem_image_of_mem _ hd₀.1) hγ
      (he.trans (congrFun (hmap i) t).symm)⟩
  have hg : Differentiable ℝ (g 1) :=
    ((contDiff_turnSpace (top := top) (a := a) (b := b)).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine ⟨T', hmove, hset', ?_, ?_, ?_⟩
  · rw [show ((spacePicture φ T').restrict (columnBox a b)).coupons = _ from congrArg Prod.snd hpic,
      show ((spacePicture φ T).restrict (columnBox a b)).coupons = ∅ from hcoupons, image_empty]
  · intro d hd i t ht he
    obtain ⟨d₀, hd₀, rfl, hq⟩ := hfind d hd i t ht he
    obtain ⟨hcol, r, hr, hdr⟩ := hshow d₀ hd₀.1 i t ht hq
    refine ⟨hcol, r, hr, ?_⟩
    show (mfderiv (𝓡 3) (𝓡 3) (g 1) d₀.direction.proj d₀.direction.2 :
        EuclideanSpace ℝ (Fin 3)) = _
    rw [mfderiv_eq_fderiv, hdir d₀ hd₀.1, hq]
    have hγd : DifferentiableAt ℝ (γ₀ i) t :=
      (contDiff_slabChart.differentiable (by simp) _).comp t
        (differentiable_sliceCurves (fun _ =>
            (contDiff_turnPlain _ _).differentiable (by simp)) i t)
    show fderiv ℝ (g 1) (γ₀ i t) (d₀.direction.2 : EuclideanSpace ℝ (Fin 3)) = _
    rw [hdr, map_smul, ← hmap i, fderiv_comp_deriv t (hg _) hγd]
  · intro d hd i t ht he c r hcpos
    obtain ⟨d₀, hd₀, rfl, hq⟩ := hfind d hd.1 i t ht he
    obtain ⟨c₀, hc₀, hn⟩ := fderiv_turnSpace_sliceCurves (x := x) (top := top) hab i t
    have hplane : 0 < frameDet (d₀.direction.2 : EuclideanSpace ℝ (Fin 3))
        (d₀.framed.2 : EuclideanSpace ℝ (Fin 3))
        (slabLinear a b (1, 0, 0)) :=
      det_pos_of_planeDet (hdet d₀ hd₀) one_pos (w := 0) (v := 0) (r := 0) (n := (1, 0, 0))
          (by simp)
        (by rw [map_zero, zero_smul]; rfl)
    set L := fun s => fderiv ℝ (g s) (γ₀ i t)
    have hpos := det_pos_of_family L (fun u => continuous_fderiv_turnSpace _ u)
      (fun s => injective_fderiv_turnSpace hab s (turnCoord_sliceCurves hab i t))
      (fun u => fderiv_turnSpace_zero hab _ u) hplane
    rw [show L 1 (slabLinear a b (1, 0, 0)) = c₀ • slabLinear a b (turnedNormals x top i t) from hn]
      at hpos
    have e1 : ((movePoint (g 1) d₀).direction.2 : EuclideanSpace ℝ (Fin 3)) = L 1
        (d₀.direction.2 : EuclideanSpace ℝ (Fin 3)) := by
      show (mfderiv (𝓡 3) (𝓡 3) (g 1) d₀.direction.proj d₀.direction.2 :
        EuclideanSpace ℝ (Fin 3)) = _
      rw [mfderiv_eq_fderiv, hdir d₀ hd₀.1, hq]
      rfl
    have e2 : ((movePoint (g 1) d₀).framed.2 : EuclideanSpace ℝ (Fin 3)) = L 1
        (d₀.framed.2 : EuclideanSpace ℝ (Fin 3)) := by
      show (mfderiv (𝓡 3) (𝓡 3) (g 1) d₀.framed.proj d₀.framed.2 : EuclideanSpace ℝ (Fin 3)) = _
      rw [mfderiv_eq_fderiv, hq]
      rfl
    have := frameDet_add_pos hpos (div_pos hcpos hc₀) r
    rw [smul_smul, div_mul_cancel₀ _ hc₀.ne', ← e1, ← e2] at this
    exact this

end RibbonSkein.OtherBridge
