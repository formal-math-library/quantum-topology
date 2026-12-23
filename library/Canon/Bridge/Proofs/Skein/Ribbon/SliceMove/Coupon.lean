import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Graphs
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.CouponPorts
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement
import Canon.Bridge.Proofs.Skein.Ribbon.HeightMaps

/-!
# Moving a coupon

A graph that shows a coupon between straight ends is moved to every picture of the same coupon
with the same ends: an affine change of height on the band of the coupon and the identity near the
ends takes the strands to those of the target, and the rectangle is shifted and scaled along.

## Main definitions

* `RibbonSkein.OtherBridge.IsBoxAt`: strands that run to the places of one flat coupon.
* `RibbonSkein.OtherBridge.boxShift`: the displacement of a rectangle onto another one.

## Main results

* `RibbonSkein.OtherBridge.SliceTarget.exists_isMovedIn_coupon`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle differential
  CouponLabel)
open Canon.Skein (RibbonPoint SpacePicture IsPositiveEmbedding IsElementary IsStrands columnBox
  openColumn flatCoupon coord)
open Canon.Skein.RibbonExamples (flatCoupon_apply flatCoupon_injective contDiff_flatCoupon)
open SliceIndex

universe u v w

/-- The displacement that takes the rectangle at `c` of width `r` and height `h` to the one at `c'`
of width `r'` and height `h'`, continued affinely. -/
def boxShift (c c' : (EuclideanSpace ℝ (Fin 3))) (r r' h h' : ℝ) (q : (EuclideanSpace ℝ (Fin 3))) :
    (EuclideanSpace ℝ (Fin 3)) :=
  c' - c + (((r' / r - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) +
    ((h' / h - 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
    ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3))))) (q - c)

variable {c c' : (EuclideanSpace ℝ (Fin 3))} {r r' h h' : ℝ}

/-- The displacement is smooth. -/
theorem contDiff_boxShift : ContDiff ℝ ∞ (boxShift c c' r r' h h') := by
  unfold boxShift
  fun_prop

/-- The derivative of the displacement. -/
theorem fderiv_boxShift (q : (EuclideanSpace ℝ (Fin 3))) : fderiv ℝ (boxShift c c' r r' h h') q =
    ((r' / r - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
    ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) +
      ((h' / h - 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) :=
  (((ContinuousLinearMap.hasFDerivAt _).comp q ((hasFDerivAt_id q).sub_const c)).const_add
    (c' - c)).fderiv

/-- The displacement takes each point of the rectangle to the corresponding one, and a part of it
to the rectangle between them. -/
theorem add_smul_boxShift (hr : r ≠ 0) (hh : h ≠ 0) (p : ℝ × ℝ) (s : ℝ) :
    flatCoupon c r h p + s • boxShift c c' r r' h h' (flatCoupon c r h p) =
      flatCoupon (c + s • (c' - c)) (r + s * (r' - r)) (h + s * (h' - h)) p := by
  ext k
  fin_cases k <;>
    simp [boxShift, flatCoupon] <;> field_simp <;> ring

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The strands `γ` run between the heights `a` and `b` to the places of one flat coupon with the
label `l`, on each side in their order. -/
structure IsBoxAt (l : CouponLabel κ Coupon) (a b : ℝ) (c : (EuclideanSpace ℝ (Fin 3))) (r h : ℝ)
    (C : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × CouponLabel κ Coupon))
    (lo hi : Fin (l.bottom.length + l.top.length) → ℝ)
    (γ : Fin (l.bottom.length + l.top.length) → ℝ → (EuclideanSpace ℝ (Fin 3))) : Prop where
  width_pos : 0 < r
  height_pos : 0 < h
  above : a < c 1
  below : c 1 + h < b
  coupons : C = {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, l)}
  lo_eq : lo = Fin.append (fun _ => a) fun _ => c 1 + h
  hi_eq : hi = Fin.append (fun _ => c 1) fun _ => b
  bottom : ∀ i, γ (Fin.castAdd _ i) (c 1) = flatCoupon c r h (l.portPoint (.inl i))
  top : ∀ j, γ (Fin.natAdd _ j) (c 1 + h) = flatCoupon c r h (l.portPoint (.inr j))
  bottom_lt : ∀ i i', i < i' → ∀ y ∈ Icc a (c 1),
    γ (Fin.castAdd _ i) y 0 < γ (Fin.castAdd _ i') y 0
  top_lt : ∀ j j', j < j' → ∀ y ∈ Icc (c 1 + h) b,
    γ (Fin.natAdd _ j) y 0 < γ (Fin.natAdd _ j') y 0

namespace IsBoxAt

variable {l : CouponLabel κ Coupon} {a b : ℝ}
  {C C' : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × CouponLabel κ Coupon)}
  {lo hi lo' hi' : Fin (l.bottom.length + l.top.length) → ℝ}
  {γ δ : Fin (l.bottom.length + l.top.length) → ℝ → (EuclideanSpace ℝ (Fin 3))}

/-- A strand reaches the band of the coupon only at its place. -/
theorem eq_port (H : IsBoxAt l a b c r h C lo hi γ) (u : Fin (l.bottom.length + l.top.length))
    {y : ℝ} (hy : y ∈ Icc (lo u) (hi u)) (hy' : y ∈ Icc (c 1) (c 1 + h)) :
    γ u y = flatCoupon c r h (l.portPoint (finSumFinEquiv.symm u)) ∧
      (y = c 1 ∨ y = c 1 + h) := by
  rw [H.lo_eq, H.hi_eq] at hy
  induction u using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left] at hy
    obtain rfl : y = c 1 := le_antisymm hy.2 hy'.1
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact ⟨H.bottom i, Or.inl rfl⟩
  | right j =>
    rw [Fin.append_right, Fin.append_right] at hy
    obtain rfl : y = c 1 + h := le_antisymm hy'.2 hy.1
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact ⟨H.top j, Or.inr rfl⟩

/-- Two strands at one height are on one side, ordered alike in every such picture. -/
theorem apart (H : IsBoxAt l a b c r h C lo hi γ) (H' : IsBoxAt l a b c' r' h' C' lo' hi' δ)
    {u v : Fin (l.bottom.length + l.top.length)} (huv : u ≠ v) {y y' : ℝ}
    (hu : y ∈ Icc (lo u) (hi u)) (hv : y ∈ Icc (lo v) (hi v))
    (hu' : y' ∈ Icc (lo' u) (hi' u)) :
    0 < (γ u y 0 - γ v y 0) * (δ u y' 0 - δ v y' 0) := by
  rw [H.lo_eq, H.hi_eq] at hu hv
  rw [H'.lo_eq, H'.hi_eq] at hu'
  induction u using Fin.addCases with
  | left i =>
    induction v using Fin.addCases with
    | left i' =>
      simp only [Fin.append_left] at hu hu'
      rcases lt_or_gt_of_ne (show i ≠ i' from fun e => huv (by rw [e])) with hlt | hlt
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (H.bottom_lt i i' hlt y hu))
          (sub_neg.2 (H'.bottom_lt i i' hlt y' hu'))
      · exact mul_pos (sub_pos.2 (H.bottom_lt i' i hlt y hu))
          (sub_pos.2 (H'.bottom_lt i' i hlt y' hu'))
    | right j' =>
      simp only [Fin.append_left, Fin.append_right] at hu hv
      linarith [hu.2, hv.1, H.height_pos]
  | right j =>
    induction v using Fin.addCases with
    | left i' =>
      simp only [Fin.append_left, Fin.append_right] at hu hv
      linarith [hu.1, hv.2, H.height_pos]
    | right j' =>
      simp only [Fin.append_right] at hu hu'
      rcases lt_or_gt_of_ne (show j ≠ j' from fun e => huv (by rw [e])) with hlt | hlt
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (H.top_lt j j' hlt y hu))
          (sub_neg.2 (H'.top_lt j j' hlt y' hu'))
      · exact mul_pos (sub_pos.2 (H.top_lt j' j hlt y hu))
          (sub_pos.2 (H'.top_lt j' j hlt y' hu'))

end IsBoxAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph
      κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

/-- **Coupons.** A straight coupon is moved onto every target of the same coupon. -/
theorem SliceTarget.exists_isMovedIn_coupon [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (S : SliceTarget φ T x a b η Q) {s t : List (TangleEnd κ)} {box : Coupon s t}
    (hgen : x.gen = .coupon box) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  set l : CouponLabel κ Coupon := ⟨s, t, box⟩
  have hmid : ∀ R : SpacePicture κ Coupon, IsElementary R a b x.gen →
      ∃ lo hi γ, IsStrands R (Fin.append s.get t.get) lo hi γ ∧
        ∃ c r h, IsBoxAt l a b c r h R.coupons lo hi γ := by
    intro R hR
    rw [hgen] at hR
    obtain ⟨c, r, h, γ, hr, hh, hac, hcb, hC, hγ, hbot, htop, hblt, htlt⟩ := hR
    exact ⟨_, _, γ, hγ, c, r, h, hr, hh, hac, hcb, hC, rfl, rfl, hbot, htop, hblt, htlt⟩
  obtain ⟨lo, hi, γ, ⟨c, r, h, B⟩, hγ⟩ := exists_isSliceCurves
    (S := fun C lo hi γ => ∃ c r h, IsBoxAt l a b c r h C lo hi γ)
    S.shown.slice (fun z hz => (S.shown.inside z hz).2.2) hmid
  obtain ⟨lo', hi', δ, ⟨c', r', h', B'⟩, hδ⟩ := exists_isSliceCurves
    (S := fun C lo hi γ => ∃ c r h, IsBoxAt l a b c r h C lo hi γ)
    S.slice (fun z hz => (S.inside z hz).2.2) hmid
  have hr := B.width_pos
  have hh := B.height_pos
  -- the coupon of the graph
  have hmemc : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, l) :
      (Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × _) ∈ (slabPicture φ T a b).coupons :=
    B.coupons ▸ mem_singleton _
  have hmemc' : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c' r' h' p, l) :
      (Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × _) ∈ Q.coupons := B'.coupons ▸
          mem_singleton _
  obtain ⟨k, hk⟩ := hmemc.1
  obtain ⟨hkp, hkl⟩ := Prod.mk.inj hk
  have hflat : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon k p = φ (flatCoupon c r h p) := fun p hp =>
    congrFun hkp ⟨p, hp⟩
  set body : Set (EuclideanSpace ℝ (Fin 3)) := flatCoupon c r h '' Icc (0 : ℝ × ℝ) 1
  have hcov : couponSet φ T ∩ columnBox a b ⊆ body := fun q hq => by
    obtain ⟨c₀, hc₀, p, hp⟩ := S.coupons_shown.exists_coupon hφ.1.injective hq.1 hq.2
    have e : c₀ = (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, l) := by
      have hc₁ : c₀ ∈ (slabPicture φ T a b).coupons := hc₀
      rwa [B.coupons] at hc₁
    exact ⟨p, p.2, by rw [← hp, e]⟩
  -- the change of height
  obtain ⟨g, η₁, β, hg, hg', hη₁, -, hgl, hgr, hband, hgc, hgh⟩ := exists_height B.above
    (le_add_of_nonneg_right hh.le) B.below B'.above (le_add_of_nonneg_right B'.height_pos.le)
    B'.below (iff_of_false (by linarith [hh]) (by linarith [B'.height_pos]))
  obtain rfl : β = h' / h := by
    have := hband (show c 1 + h ∈ Ioo (c 1 - η₁) (c 1 + h + η₁) from
      ⟨by linarith, by linarith⟩)
    rw [hgh] at this
    rw [eq_div_iff hh.ne']
    linarith
  have hga : g a = a := hgl (show a ≤ a + η₁ by linarith)
  have hgb : g b = b := hgr (show b - η₁ ≤ b by linarith)
  have hgband : ∀ y ∈ Icc (c 1) (c 1 + h),
      g y = c' 1 + h' / h * (y - c 1) ∧ deriv g y = h' / h := fun y hy => by
    have hy' : y ∈ Ioo (c 1 - η₁) (c 1 + h + η₁) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨hband hy', ?_⟩
    rw [(eventuallyEq_of_mem (Ioo_mem_nhds hy'.1 hy'.2) hband).deriv_eq]
    exact ((((hasDerivAt_id y).sub_const (c 1)).const_mul (h' / h)).const_add (c' 1)).deriv.trans
      (mul_one _)
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hlo : ∀ u, g (lo u) = lo' u := by
    rw [B.lo_eq, B'.lo_eq]
    intro u
    induction u using Fin.addCases <;> simp [hga, hgh]
  have hhi : ∀ u, g (hi u) = hi' u := by
    rw [B.hi_eq, B'.hi_eq]
    intro u
    induction u using Fin.addCases <;> simp [hgb, hgc]
  have hmap : ∀ u, ∀ y ∈ Icc (lo u) (hi u), g y ∈ Icc (lo' u) (hi' u) := fun u y hy =>
    ⟨hlo u ▸ hmono.monotone hy.1, hhi u ▸ hmono.monotone hy.2⟩
  have hmapB : ∀ y ∈ Icc (c 1) (c 1 + h), g y ∈ Icc (c' 1) (c' 1 + h') := fun y hy =>
    ⟨hgc ▸ hmono.monotone hy.1, hgh ▸ hmono.monotone hy.2⟩
  have hwide : ∀ p : ℝ × ℝ, flatCoupon c r h p + boxShift c c' r r' h h' (flatCoupon c r h p) =
      flatCoupon c' r' h' p := fun p => by
    simpa using add_smul_boxShift (c' := c') (r' := r') (h' := h') hr.ne' hh.ne' p 1
  have hheight : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, flatCoupon c r h p 1 ∈ Icc (c 1) (c 1 + h) ∧
      flatCoupon c' r' h' p 1 = g (flatCoupon c r h p 1) := fun p hp => by
    have h0 : (0 : ℝ) ≤ p.2 := hp.1.2
    have h1 : p.2 ≤ (1 : ℝ) := hp.2.2
    have hI : flatCoupon c r h p 1 ∈ Icc (c 1) (c 1 + h) := by
      simp only [flatCoupon_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> nlinarith
    refine ⟨hI, ?_⟩
    rw [(hgband _ hI).1]
    simp only [flatCoupon_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring
  obtain ⟨η', hη', hle, hle₁, hηc, hηh⟩ : ∃ η' > 0, η' ≤ η ∧ η' ≤ η₁ ∧ η' < c 1 - a ∧
      η' < b - (c 1 + h) := by
    refine ⟨min (min η η₁) (min ((c 1 - a) / 2) ((b - (c 1 + h)) / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min S.eta_pos hη₁)
        (lt_min (by linarith [B.above]) (by linarith [B.below]))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [B.above])
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [B.below])
  have S' := S.mono hη' hle
  have hInner : ∀ y ∈ Icc (c 1) (c 1 + h), y ∈ Ioo (a + η') (b - η') := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the ribbons at the places
  have hvT : ∀ (p : ℝ × ℝ), p ∈ Icc (0 : ℝ × ℝ) 1 → ∀ d ∈ (slabPicture φ T a b).ribbons,
      d.framed.proj = flatCoupon c r h p → coord 0 d.direction = 0 ∧ coord 2 d.direction = 0 := by
    rintro p hp _ ⟨d, hd, rfl⟩ hdp
    obtain ⟨m, hm⟩ := exists_direction_eq_at_coupon hφ hflat hp hd.1 hdp
    show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) (show (EuclideanSpace ℝ (Fin 3)) from
        d.direction.2) = 0 ∧
      EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (show (EuclideanSpace ℝ (Fin 3)) from d.direction.2)
          = 0
    rw [show (show (EuclideanSpace ℝ (Fin 3)) from d.direction.2) = _ from hm]
    simp
  have hvQ : ∀ (p : l.Port), ∀ d ∈ Q.ribbons, d.framed.proj = flatCoupon c' r' h' (l.portPoint p) →
      coord 0 d.direction = 0 ∧ coord 2 d.direction = 0 := fun p d hd hdp =>
    S.upright _ hmemc' p d hd (l.portPoint_mem p) hdp
  have hne : ∀ {W : SpacePicture κ Coupon}, HasArcs W univ → ∀ d ∈ W.ribbons,
      coord 0 d.direction = 0 ∧ coord 2 d.direction = 0 → coord 1 d.direction ≠ 0 := by
    intro W hW d hd h02 h1
    refine hW.direction_ne_zero hd (show (show (EuclideanSpace ℝ (Fin 3)) from d.direction.2) = 0
        from ?_)
    ext j
    fin_cases j
    exacts [h02.1, h1, h02.2]
  refine S'.exists_isMovedIn_graphs hφ hγ hδ hg hg'
    (fun y hy => hgl (show y ≤ a + η₁ by linarith [mem_Iic.1 hy]))
    (fun y hy => hgr (show b - η₁ ≤ y by linarith [mem_Ici.1 hy]))
    (fun u => ?_) hlo hhi (fun u => ?_) (fun u y hy hy' => ?_)
    (fun u v huv y hu hv => ⟨0, B.apart B' huv hu hv (hmap u y hu)⟩)
    (fun u v huv y hy hu hv => ?_)
    (body := body) (bodyDisp := boxShift c c' r r' h h') (widen := r' / r - 1)
    (heighten := h' / h - 1) (isCompact_Icc.image (contDiff_flatCoupon c r h).continuous) ?_
    contDiff_boxShift hcov (fun q _ => fderiv_boxShift q)
    (by linarith [div_pos B'.width_pos hr]) (by linarith [div_pos B'.height_pos hh]) ?_ ?_ ?_
    (fun k₁ p q hq hb => ?_) ?_
  · rw [B.lo_eq, B.hi_eq]
    induction u using Fin.addCases <;> simp [B.above, B.below]
  · rw [B.lo_eq, B.hi_eq]
    induction u using Fin.addCases <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
        | linarith [B.above, B.below]
        | exact Or.inr (by linarith [B.above, B.below])
  · -- the ends inside the slab
    have hmemI : y ∈ Icc (lo u) (hi u) := by
      have hlt : lo u ≤ hi u := by
        rw [B.lo_eq, B.hi_eq]
        induction u using Fin.addCases <;> simp [B.above.le, B.below.le]
      rcases hy with rfl | rfl
      exacts [left_mem_Icc.2 hlt, right_mem_Icc.2 hlt]
    have hband' : y ∈ Icc (c 1) (c 1 + h) := by
      rw [B.lo_eq, B.hi_eq] at hy
      induction u using Fin.addCases with
      | left i =>
        simp only [Fin.append_left] at hy
        rcases hy with rfl | rfl
        exacts [absurd hy'.1 (lt_irrefl _), left_mem_Icc.2 (by linarith)]
      | right j =>
        simp only [Fin.append_right] at hy
        rcases hy with rfl | rfl
        exacts [right_mem_Icc.2 (by linarith), absurd hy'.2 (lt_irrefl _)]
    have e := (B.eq_port u hmemI hband').1
    have e' := (B'.eq_port u (hmap u y hmemI) (hmapB y hband')).1
    refine ⟨fun d hd hdp => ?_, fun d hd hdp => ?_, _, hmemc', ?_⟩
    · exact hne S.arcs_graph d ((slabPicture_eq_restrict (φ := φ) (T := T) (a := a) (b := b)) ▸ hd :
          d ∈ ((flatten (spacePicture φ T)).restrict (columnBox a b)).ribbons).1
        (hvT _ (l.portPoint_mem _) d hd (hdp.trans e))
    · exact hne S.arcs d hd (hvQ _ d hd (hdp.trans e'))
    · exact ⟨⟨_, l.portPoint_mem _⟩, e'.symm⟩
  · have hfix : g y = y := by
      rcases hy with hy | hy
      exacts [hgl (show y ≤ a + η₁ by linarith [hy.2]), hgr (show b - η₁ ≤ y by linarith [hy.1])]
    have := B.apart B' huv hu hv (hmap u y hu)
    rwa [hfix] at this
  · -- the coupon lies in the open column
    rintro _ ⟨p, hp, rfl⟩
    have hz := S.shown.inside _ (Or.inr (mem_iUnion₂.2 ⟨_, hmemc, ⟨p, hp⟩, rfl⟩))
    exact ⟨hz.1, hz.2.1, by linarith [(hheight p hp).1.1, B.above],
      by linarith [(hheight p hp).1.2, B.below]⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hwide]
    have hz := S.inside _ (Or.inr (mem_iUnion₂.2 ⟨_, hmemc', ⟨p, hp⟩, rfl⟩))
    obtain ⟨hI, e⟩ := hheight p hp
    refine ⟨hz.1, hz.2.1, ?_⟩
    rw [e]
    exact ⟨by linarith [(hmapB _ hI).1, B'.above], by linarith [(hmapB _ hI).2, B'.below]⟩
  · -- injective along the segments
    rintro s' hs _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
    simp only [add_smul_boxShift hr.ne' hh.ne'] at he
    have key : ∀ {v v' : ℝ}, 0 < v → 0 < v' → v + s' * (v' - v) ≠ 0 := fun {v v'} hv hv' => by
      have := one_add_mul_pos hs (show -1 < v' / v - 1 by linarith [div_pos hv' hv])
      have : 0 < v * (1 + s' * (v' / v - 1)) := mul_pos hv this
      rw [mul_add, mul_sub, mul_one, mul_sub, mul_one, mul_left_comm v s' (v' / v),
        mul_div_cancel₀ _ hv.ne'] at this
      linarith
    rw [flatCoupon_injective _ (key hr B'.width_pos) (key hh B'.height_pos) he]
  · -- apart from the strands
    rintro i y hy _ ⟨p, hp, rfl⟩ hne'
    rw [hwide]
    obtain ⟨hI, e⟩ := hheight p hp
    by_cases hyq : y = flatCoupon c r h p 1
    swap
    · refine ⟨1, ?_⟩
      rw [hγ.height i y hy, hδ.height i (g y) ?_, e]
      · rcases lt_or_gt_of_ne hyq with hlt | hlt
        · exact mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 (hmono hlt))
        · exact mul_pos (sub_pos.2 hlt) (sub_pos.2 (hmono hlt))
      · rcases i with i | u | i
        exacts [⟨hga ▸ hmono.monotone hy.1, hgb ▸ hmono.monotone hy.2⟩, hmap u y hy,
          ⟨hga ▸ hmono.monotone hy.1, hgb ▸ hmono.monotone hy.2⟩]
    refine ⟨0, ?_⟩
    rcases i with i | u | i
    · have h1 := (hγ.left_lt_coupon _ hmemc ⟨p, hp⟩ i).2
      have h2 := (hδ.left_lt_coupon _ hmemc' ⟨p, hp⟩ i).2
      simp only at h1 h2
      rw [← hyq] at h1
      rw [e, ← hyq] at h2
      exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 h2)
    · have hyI : y ∈ Icc (c 1) (c 1 + h) := hyq ▸ hI
      have e1 := (B.eq_port u hy hyI).1
      have e2 := (B'.eq_port u (hmap u y hy) (hmapB y hyI)).1
      set P := l.portPoint (finSumFinEquiv.symm u)
      have hy2 : h * P.2 = h * p.2 := by
        have := (hγ.height _ y hy).symm.trans (congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1)
            e1)
        rw [hyq] at this
        simp only [flatCoupon_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
        linarith
      rw [e1, e2]
      rw [e1] at hne'
      have hne₀ : P.1 - p.1 ≠ 0 := fun he => hne' (congrArg _
        (Prod.ext (sub_eq_zero.1 he) (mul_left_cancel₀ hh.ne' hy2)))
      simp only [flatCoupon_apply, Matrix.cons_val_zero]
      rw [show (c 0 + r * P.1 - (c 0 + r * p.1)) * (c' 0 + r' * P.1 - (c' 0 + r' * p.1)) =
        r * r' * ((P.1 - p.1) * (P.1 - p.1)) by ring]
      exact mul_pos (mul_pos hr B'.width_pos) (mul_self_pos.2 hne₀)
    · have h1 := (hγ.coupon_lt_right _ hmemc ⟨p, hp⟩ i).2
      have h2 := (hδ.coupon_lt_right _ hmemc' ⟨p, hp⟩ i).2
      simp only at h1 h2
      rw [← hyq] at h1
      rw [e, ← hyq] at h2
      exact mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
  · -- the places
    obtain ⟨p₀, hp₀, hp₀q⟩ :=
      hcov ⟨mem_iUnion.2 ⟨k₁, _, (T.1.label k₁).portPoint_mem p, hq.symm⟩, hb⟩
    obtain ⟨rfl, hP⟩ : k₁ = k ∧ (T.1.label k₁).portPoint p = p₀ :=
      Prod.mk.inj (T.1.injOn_coupon (x₁ := (k₁, (T.1.label k₁).portPoint p)) (x₂ := (k, p₀))
        ((T.1.label k₁).portPoint_mem p) hp₀
        (show T.1.coupon k₁ _ = T.1.coupon k p₀ by rw [← hq, ← hp₀q, hflat p₀ hp₀]))
    refine ⟨fun i y hy he => ?_, fun v => ?_⟩
    · have hyq : y = q 1 := by rw [← he, hγ.height i y hy]
      have hI : y ∈ Icc (c 1) (c 1 + h) := hyq ▸ hp₀q ▸ (hheight p₀ hp₀).1
      rcases i with i | u | i
      · have h1 := (hγ.left_lt_coupon _ hmemc ⟨p₀, hp₀⟩ i).2
        simp only [hp₀q] at h1
        rw [← hyq, he] at h1
        exact absurd h1 (lt_irrefl _)
      · have e1 := (B.eq_port u hy hI).1
        have e2 := (B'.eq_port u (hmap u y hy) (hmapB y hI)).1
        have hqe : q = flatCoupon c r h (l.portPoint (finSumFinEquiv.symm u)) := he.symm.trans e1
        refine ⟨hInner y hI, ?_, by rw [(hgband y hI).2]; ring,
          hqe ▸ hvT _ (l.portPoint_mem _), fun d hd hdp => hvQ _ d hd (hdp.trans e2)⟩
        rw [e2, hqe, hwide]
      · have h1 := (hγ.coupon_lt_right _ hmemc ⟨p₀, hp₀⟩ i).2
        simp only [hp₀q] at h1
        rw [← hyq, he] at h1
        exact absurd h1 (lt_irrefl _)
    · rw [hP, differential_coupon_of_flat hφ hflat hp₀, differential_coupon_of_flat hφ hflat hp₀,
        ← hp₀q]
      constructor <;> intro hv <;> rw [(hφ.bijective_mfderiv _).1 hv] <;> simp
  · have hCT : (slabPicture φ T a b).coupons = _ := B.coupons
    rw [hCT, B'.coupons, image_singleton]
    exact congrArg (fun z => ({z} : Set _)) (Prod.ext (funext fun p => hwide p) rfl)

end RibbonSkein.OtherBridge
