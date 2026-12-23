import Canon.Bridge.Proofs.Skein.Ribbon.BendPaths
import Canon.Bridge.Proofs.Skein.Ribbon.CrossingPaths
import Canon.Bridge.Proofs.Skein.Ribbon.SliceCores
import Canon.Lemmas.RibbonGraph.ArcsPush

/-!
# The figure of a slice with a cup or a cap

An arc and two arms together make the bend, which shows a cup or a cap of either direction between
the walls. It is the middle part of the figure where the figure has a plain arc.

## Main results

* `RibbonSkein.OtherBridge.isMiddle_bend`: the bend is a middle part.
* `RibbonSkein.OtherBridge.figureCores_placed_cup`, `figureCores_placed_cap`: it has the cores of
  the placed plain arc and its slides.
* `RibbonSkein.OtherBridge.figureCores_middle_cup`, `figureCores_middle_cap`: for a cup or a cap
  directed against its arc this is the middle part of the figure.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle CouponColour)
open Canon.Skein (SpacePicture coord IsStrands IsElementary)
open RibbonGraphB (Figure Block outward arcHeight squeeze level)
open RibbonDiagramB.OtherBridge (generatorExpression nestPair)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {a b : ℝ}
  {top d : Bool} {L : ℕ} {k : κ}

/-- The bend seen in the slab is an arc. -/
theorem isArcFamily_bend (hab : a < b) (top d : Bool) (L : ℕ) :
    IsArcFamily (fun _ : Unit => slabChart a b ∘ bendCurve top L)
      (fun _ => Icc (-bendWidth top) (1 + bendWidth top)) fun _ => bendSign top d := by
  refine ⟨fun _ => contDiff_slabChart.comp (contDiff_bendCurve top L),
    fun _ => ⟨_, _, by linarith [bendWidth_nonneg top], rfl⟩, fun _ => bendSign_ne_zero top d,
    fun _ s _ => ?_, fun _ _ s _ t _ e =>
      ⟨rfl, bendCurve_injective top L (slabChart_injective hab e)⟩⟩
  rw [deriv_slabChart_comp a b ((contDiff_bendCurve top L).differentiable (by simp) s),
    slabLinear_apply]
  refine (deriv_bendCurve_ne_zero top L s).imp (fun h => ?_) fun h => ?_ <;>
    simp [h, (sub_pos.2 hab).ne']

/-- **The bend shows two strands that meet once.** -/
theorem exists_bend_strands (hab : a < b) (top d : Bool) (L : ℕ) (k : κ) :
    ∃ γ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3)),
      IsStrands (arcPicture (Coupon := Coupon) (fun _ : Unit => slabChart a b ∘ bendCurve top L)
          (fun _ => Icc (-bendWidth top) (1 + bendWidth top)) (fun _ => bendSign top d) (fun _ => k)
          ∅)
        ![(k, d), (k, !d)] (fun _ => bif top then a + 21 / 32 * (b - a) else a)
        (fun _ => bif top then b else a + 21 / 32 * (b - a)) γ ∧
      γ 0 (a + 21 / 32 * (b - a)) = γ 1 (a + 21 / 32 * (b - a)) ∧
      ∀ y ∈ Icc (bif top then a + 21 / 32 * (b - a) else a)
          (bif top then b else a + 21 / 32 * (b - a)),
        y ≠ a + 21 / 32 * (b - a) → γ 0 y 0 < γ 1 y 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hbij := bijOn_bendHeight top
  set lo := bif top then a + 21 / 32 * (b - a) else a with hlo
  set hi := bif top then b else a + 21 / 32 * (b - a) with hhi
  set K := Icc (-bendWidth top) (1 / 2 : ℝ)
  set g := invFunOn (bendHeight top) K
  set T := fun y : ℝ => (y - a) / (b - a)
  have hT : ∀ y, a + T y * (b - a) = y := fun y => by
    simp only [T, div_mul_cancel₀ _ hba.ne']; ring
  have hTR : ∀ y, y ∈ Icc lo hi ↔ T y ∈ bendRange top := fun y => by
    have := hT y
    cases top <;> simp only [hlo, hhi, bendRange, cond_true, cond_false, mem_Icc] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hg : ∀ y ∈ Icc lo hi, g (T y) ∈ K ∧ bendHeight top (g (T y)) = T y := fun y hy =>
    invFunOn_pos (hbij.surjOn ((hTR y).1 hy))
  have hgc : ContinuousOn g (bendRange top) := hbij.image_eq ▸
    Jordan.continuousOn_invFunOn isCompact_Icc (contDiff_bendHeight top).continuous.continuousOn
      hbij.injOn
  refine ⟨fun i y => slabChart a b (bendCurve top L (armParam i (g (T y)))),
    ⟨fun i => ?_, fun i y hy => ?_, ?_, fun pt hd => ?_⟩, ?_, fun y hy hne => ?_⟩
  · have harm : Continuous (armParam i) := by
      show Continuous fun u => if i = 0 then u else 1 - u
      split_ifs <;> fun_prop
    exact ((contDiff_slabChart (a := a) (b := b)).continuous.comp
      ((contDiff_bendCurve top L).continuous.comp harm)).comp_continuousOn
        (hgc.comp (by fun_prop) fun y hy => (hTR y).1 hy)
  · rw [slabChart_height]
    show a + bendHeight top (armParam i (g (T y))) * (b - a) = y
    rw [bendHeight_armParam, (hg y hy).2, hT]
  · rw [ribbonSet_arcPicture, iUnion_const]
    ext q
    simp only [mem_iUnion, mem_image, comp_apply]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, u, hu, rfl⟩ := exists_armParam hs
      have hTu : T (a + bendHeight top u * (b - a)) = bendHeight top u := by
        simp [T, hba.ne']
      refine ⟨i, a + bendHeight top u * (b - a), (hTR _).2 (by rw [hTu]; exact hbij.mapsTo hu), ?_⟩
      simp only [g, hTu, hbij.injOn.leftInvOn_invFunOn hu]
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨_, armParam_mem i (hg y hy).1, rfl⟩
  · refine ⟨(isArcFamily_bend hab top d L).isFramedLeft hd, fun i y hy he => ?_⟩
    obtain ⟨u', s, hs, r, hr, rfl⟩ := hd
    have hse : s = armParam i (g (T y)) :=
      bendCurve_injective top L (slabChart_injective hab he)
    subst hse
    obtain ⟨⟨-, hu⟩, hh⟩ := hg y (Ioo_subset_Icc_self hy)
    have hne : g (T y) ≠ 1 / 2 := fun h => by
      rw [h, bendHeight_half] at hh
      have := hT y
      rw [← hh] at this
      cases top <;> simp only [hlo, hhi, cond_true, cond_false, mem_Ioo] at hy <;>
        linarith [hy.1, hy.2]
    have hlt : g (T y) < 1 / 2 := lt_of_le_of_ne hu hne
    refine ⟨by fin_cases i <;> rfl, ?_⟩
    have hd : coord 1 (leftPoint ((slabChart a b ∘ bendCurve top L) (armParam i (g (T y))))
        ((r * bendSign top d) • deriv (slabChart a b ∘ bendCurve top L) (armParam i (g (T y))))
        k).direction =
        r * (b - a) * (outward d * deriv arcHeight (armParam i (g (T y)))) / 16 := by
      show ((r * bendSign top d) • deriv (slabChart a b ∘ bendCurve top L) (armParam i (g (T y))) :
          (EuclideanSpace ℝ (Fin 3))) 1 = _
      rw [deriv_slabChart_comp a b ((contDiff_bendCurve top L).differentiable (by simp) _),
        (hasDerivAt_bendCurve top L _).deriv, slabLinear_apply]
      cases top <;> cases d <;> simp [bendSign, outward] <;> ring
    simp only [Function.comp_apply] at hd ⊢
    rw [hd]
    fin_cases i
    · have hp := mul_pos (mul_pos hr hba) (RibbonGraphB.deriv_arcHeight_pos hlt)
      cases d <;> simp [armParam, outward] <;> linarith
    · have hp := mul_neg_of_pos_of_neg (mul_pos hr hba)
        (RibbonGraphB.deriv_arcHeight_neg (show 1 / 2 < 1 - g (T y) by linarith))
      cases d <;> simp [armParam, outward] <;> linarith
  · have hm : a + 21 / 32 * (b - a) ∈ Icc lo hi := by
      cases top <;> simp only [hlo, hhi, cond_true, cond_false, mem_Icc] <;>
        constructor <;> nlinarith
    have h2 : g (T (a + 21 / 32 * (b - a))) = 1 / 2 := by
      obtain ⟨hu, hh⟩ := hg _ hm
      refine hbij.injOn hu ⟨by linarith [bendWidth_nonneg top], le_rfl⟩ (hh.trans ?_)
      rw [bendHeight_half]
      simp [T, hba.ne']
    simp only [h2]
    congr 2
    norm_num [armParam]
  · obtain ⟨⟨-, hu⟩, hh⟩ := hg y hy
    have hlt : g (T y) < 1 / 2 := lt_of_le_of_ne hu fun h => hne <| by
      rw [h, bendHeight_half] at hh
      rw [← hT y, ← hh]
    have h1 := bendY_one_sub_sub top L (g (T y))
    have h2 := mul_pos (show 0 < 1 - 2 * RibbonGraphB.smoothStep (1 / 3) (2 / 3) (g (T y)) by
        linarith [RibbonGraphB.smoothStep_third_lt_half hlt])
      (sub_pos.2 (armY_lt L (bendHeight top (g (T y)))))
    show 2 * bendY top L (g (T y)) - 1 < 2 * bendY top L (1 - g (T y)) - 1
    linarith

/-- Near the face of its ends the bend consists of its two vertical ends. -/
theorem isRowBand_bend (top d : Bool) (L : ℕ) (k : κ) :
    IsRowBand (fun _ : Unit => bendCurve top L)
      (fun _ => Icc (-bendWidth top) (1 + bendWidth top)) (fun _ => bendSign top d) (fun _ => k) L
      [(k, d), (k, !d)] (bif top then Icc (11 / 12) 1 else Icc 0 (1 / 12)) := by
  set I := (bif top then Icc (11 / 12 : ℝ) 1 else Icc 0 (1 / 12)) with hI
  have hU : UniqueDiffOn ℝ I := by
    cases top <;> exact uniqueDiffOn_Icc (by norm_num)
  have hsub : I ⊆ bif top then Icc (11 / 16) 1 else Icc 0 (5 / 8) := by
    cases top <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  have hY : ∀ i, EqOn (armY L i) (fun _ => rowPos (L + i)) I := fun i t ht => by
    cases top <;> simp only [hI, cond_true, cond_false] at ht
    exacts [armY_eq_of_le L i ht.2, armY_eq_of_ge L i ht.1]
  have hget : ∀ i : Fin 2, [(k, d), (k, !d)][(i : ℕ)]? = some (k, armUp d i) := fun i => by
    fin_cases i <;> rfl
  refine ⟨fun _ s hs hsI => ?_, fun j e hj t ht => ?_⟩
  · have hh : bendHeight top s ∈ I := hsI
    obtain ⟨i, u, hu, rfl⟩ := exists_arm_of_band hs (by
      cases top <;> simp only [hI, cond_true, cond_false] at hh
      exacts [Or.inl hh.2, Or.inr hh.1])
    obtain ⟨hc, hd⟩ := bendCurve_arm top L i hu.2
    rw [bendHeight_armParam] at hh
    refine ⟨i, _, hget i, rfl, ?_, -(outward (armUp top i)) / 16, ?_, ?_⟩
    · rw [hc]
      simp only [graphCurve, hY i hh]
    · rw [hd, deriv_graphCurve_of_eqOn (differentiable_const _)
        ((isFlatPath_armY L i).contDiff.differentiable (by simp)) (fun _ _ => rfl) (hY i)
        (hU _ hh) hh]
      simp
    · fin_cases i <;> cases top <;> cases d <;> norm_num [bendSign, armUp, outward]
  · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hj
    obtain ⟨u, hu, rfl⟩ : t ∈ bendHeight top '' Icc (-bendWidth top) 0 :=
      image_bendHeight_arm top ▸ hsub ht
    refine ⟨(), armParam ⟨j, hlt⟩ u, armParam_mem _ ⟨hu.1, by linarith [hu.2]⟩, ?_⟩
    rw [(bendCurve_arm top L _ hu.2).1]
    simp only [graphCurve, hY _ ht]

variable {x : SlicedTangle.Slice κ Coupon}

/-- **The middle part of a cup or a cap.** -/
theorem isMiddle_bend (hab : a < b) (top d : Bool) (k : κ)
    (hx : x.gen = bif top then .cup (k, d) else .cap (k, d)) :
    IsMiddle x a b (fun _ : Unit => bendCurve top x.left.length)
      (fun _ => Icc (-bendWidth top) (1 + bendWidth top)) (fun _ => bendSign top d) (fun _ => k)
      ∅ := by
  set L := x.left.length
  have hba : 0 < b - a := sub_pos.2 hab
  refine
    { contDiff := fun _ => contDiff_bendCurve top L
      interval := fun _ => ⟨_, _, by linarith [bendWidth_nonneg top], rfl⟩
      sign_ne_zero := fun _ => bendSign_ne_zero top d
      regular := fun _ s _ => deriv_bendCurve_ne_zero top L s
      injective := fun _ _ s _ t _ e => ⟨rfl, bendCurve_injective top L e⟩
      height := fun _ s hs => ?_
      between := fun _ s hs => ?_
      coupons := fun e he => absurd he (notMem_empty e)
      elementary := ?_
      bottom := ?_
      top := ?_
      face := fun _ => ⟨-bendWidth top, ⟨le_rfl, by linarith [bendWidth_nonneg top]⟩, ?_⟩ }
  · have h := bendHeight_mem top hs
    cases top <;> simp only [bendRange, cond_true, cond_false, mem_Icc] at h <;>
      exact ⟨by show 0 ≤ bendHeight _ s; linarith [h.1], by show bendHeight _ s ≤ 1; linarith [h.2]⟩
  · obtain ⟨h0, h1⟩ := bendY_mem top L s
    obtain ⟨ha0, ha1, -⟩ := armY_between L 0 (bendHeight top s)
    obtain ⟨-, -, hb2⟩ := armY_between L 1 (bendHeight top s)
    have hh := bendHeight_mem top hs
    refine ⟨by norm_num [bendCurve], ha0.trans_le h0, ha1.trans_le h0, h1.trans_lt ?_⟩
    cases top <;>
      simp only [bendRange, cond_true, cond_false, mem_Icc] at hh hx <;>
      rw [hx]
    · exact hb2.trans_eq (wallRight_congr_of_le (by linarith [hh.2]) _ _ _)
    · exact hb2.trans_eq (wallRight_congr_of_ge (by linarith [hh.1]) _ _ _)
  · rw [hx]
    obtain ⟨γ, hγ, hm, hlt⟩ :=
        exists_bend_strands (Coupon := Coupon) (a := a) (b := b) hab top d L k
    cases top <;> simp only [cond_true, cond_false] at hγ hlt ⊢
    · refine ⟨rfl, γ, a + 21 / 32 * (b - a), ⟨by linarith, by linarith⟩, hγ, hm, fun y hy => ?_⟩
      exact hlt y (Ico_subset_Icc_self hy) hy.2.ne
    · refine ⟨rfl, γ, a + 21 / 32 * (b - a), ⟨by linarith, by linarith⟩, hγ, hm, fun y hy => ?_⟩
      exact hlt y (Ioc_subset_Icc_self hy) hy.1.ne'
  · rw [hx]
    cases top
    · exact isRowBand_bend false d L k
    · refine isRowBand_nil fun _ s hs h => ?_
      have := bendHeight_mem true hs
      simp only [bendRange, cond_true, mem_Icc] at this
      have h2 : bendHeight true s ≤ 1 / 12 := h.2
      linarith [this.1]
  · rw [hx]
    cases top
    · refine isRowBand_nil fun _ s hs h => ?_
      have := bendHeight_mem false hs
      simp only [bendRange, cond_false, mem_Icc] at this
      have h1 : 11 / 12 ≤ bendHeight false s := h.1
      linarith [this.2]
    · exact isRowBand_bend true d L k
  · show bendHeight top (-bendWidth top) = 0 ∨ bendHeight top (-bendWidth top) = 1
    rw [bendHeight_of_le top (by linarith [bendWidth_nonneg top])]
    cases top
    · left; norm_num [bendWidth, outward]
    · right; norm_num [bendWidth, outward]

/-! ### Cores -/

/-- The cores of the bend: those of its arc and those of its arms. -/
theorem arcCores_bendCurve (top d : Bool) (L : ℕ) (k : κ) :
    arcCores (bendCurve top L) (Icc (-bendWidth top) (1 + bendWidth top)) (bendSign top d) k =
      arcCores (bendCurve top L) (Icc 0 1) (bendSign top d) k ∪
        ⋃ i, arcCores (graphCurve (fun _ => 1 / 2) (armY L i))
          (bif top then Icc (11 / 16) 1 else Icc 0 (5 / 8)) (outward (armUp d i)) k := by
  have hw := bendWidth_nonneg top
  have harm : ∀ i, arcCores (bendCurve top L) (armParam i '' Icc (-bendWidth top) 0)
      (bendSign top d) k = arcCores (graphCurve (fun _ => 1 / 2) (armY L i))
        (bif top then Icc (11 / 16) 1 else Icc 0 (5 / 8)) (outward (armUp d i)) k := fun i => by
    rw [arcCores_reparam (η := graphCurve (fun _ => 1 / 2) (armY L i)) (φ := bendHeight top)
      (ε := -outward (armUp top i)) ?_, image_image]
    · simp only [bendHeight_armParam, image_bendHeight_arm, bendSign_mul_arm]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hc, hd⟩ := bendCurve_arm top L i hu.2
      rw [bendHeight_armParam]
      exact ⟨hc, 1 / 16, by norm_num, by rw [hd]; ring_nf⟩
  have hJ : Icc (-bendWidth top) (1 + bendWidth top) = Icc 0 1 ∪
      (armParam 0 '' Icc (-bendWidth top) 0 ∪ armParam 1 '' Icc (-bendWidth top) 0) := by
    rw [show armParam 0 = id from rfl, show armParam 1 = fun u => 1 - u from rfl, image_id,
      image_const_sub_Icc, sub_zero, sub_neg_eq_add, ← union_assoc,
      union_comm (Icc (0 : ℝ) 1) (Icc _ 0), Icc_union_Icc_eq_Icc (by linarith) zero_le_one,
      Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  rw [hJ, arcCores_union, arcCores_union, harm, harm]
  congr 1
  ext w
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two]

/-- Graphs in the middle plane in the lower half of a stack. -/
theorem image_squeeze_false_plane {Y Y' : ℝ → ℝ} (hY : IsFlatPath Y) (hY' : IsFlatPath Y')
    (hy : Y' 0 = Y 1) {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) (σ : ℝ) (V : κ) :
    mapCore (squeeze false) '' arcCores (graphCurve (fun _ => 1 / 2) Y) (Icc p q) σ V =
      arcCores (graphCurve (fun _ => 1 / 2) (gluePath Y Y')) (Icc (p / 2) (q / 2)) σ V := by
  rw [image_squeeze_false_graph (isFlatPath_const _) (isFlatPath_const _) hY hY' rfl hy
    (fun _ h => h.2.trans hq), gluePath_const,
    show (fun t : ℝ => t / 2) = fun t => (1 / 2) * t from funext fun t => by ring,
    image_mul_left_Icc (by norm_num) hpq, div_eq_mul_one_div p, div_eq_mul_one_div q,
    mul_comm p, mul_comm q]

/-- Graphs in the middle plane in the upper half of a stack. -/
theorem image_squeeze_true_plane {Y Y' : ℝ → ℝ} (hY : IsFlatPath Y) (hY' : IsFlatPath Y')
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (σ : ℝ) (V : κ) :
    mapCore (squeeze true) '' arcCores (graphCurve (fun _ => 1 / 2) Y') (Icc p q) σ V =
      arcCores (graphCurve (fun _ => 1 / 2) (gluePath Y Y')) (Icc ((1 + p) / 2) ((1 + q) / 2))
        σ V := by
  rw [image_squeeze_true_graph (isFlatPath_const _) (isFlatPath_const _) hY hY'
    (fun _ h => hp.trans h.1), gluePath_const,
    show (fun t : ℝ => (1 + t) / 2) = (fun t => (1 / 2) * t) ∘ fun t => 1 + t from
      funext fun t => by simp only [comp_apply]; ring, image_comp,
    image_const_add_Icc, image_mul_left_Icc (by norm_num) (by linarith),
    show (1 + p) / 2 = 1 / 2 * (1 + p) by ring, show (1 + q) / 2 = 1 / 2 * (1 + q) by ring]

/-- An arm as glued from its pieces, read from the top and from the bottom. -/
theorem armY_eq_glue (L : ℕ) (i : Fin 2) :
    armY L i = gluePath (slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * armInner i 0))
        (gluePath (fun u => 1 / 2 + 1 / 4 * armInner i u)
          (slidePath (1 / 2 + 1 / 4 * rowPos i) (rowPos (L + i)))) ∧
      armY L i = gluePath (slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * rowPos i))
        (gluePath (fun u => 1 / 2 + 1 / 4 * armInner i u)
          (slidePath (1 / 2 + 1 / 4 * armInner i 1) (rowPos (L + i)))) := by
  constructor
  · rw [← show armInner i 1 = rowPos i from wrapPath_one (isFlatPath_const _) _ _]; rfl
  · rw [← show armInner i 0 = rowPos i from wrapPath_zero (isFlatPath_const _) _ _]; rfl

/-- The retraction of the middle of a slice in which the arc of a cup or a cap is drawn. -/
def arcPlace : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  squeeze true ∘ squeeze false ∘ (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4)) ∘
    squeeze true ∘ squeeze false

/-- The retracted arc is the middle of the bend. -/
theorem arcCores_arc_placed (top : Bool) (L : ℕ) (σ : ℝ) (k : κ) :
    arcCores (arcPlace ∘ RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) (Icc 0 1) σ k =
      arcCores (bendCurve top L) (Icc 0 1) σ k := by
  have hd : Differentiable ℝ (arcPlace ∘ RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) := by
    have hs : ∀ t, Differentiable ℝ (squeeze t) := fun t => by unfold squeeze; fun_prop
    have ht : Differentiable ℝ (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4)) :=
      (Block.contDiff_tube contDiff_const).differentiable (by simp)
    exact ((hs _).comp ((hs _).comp (ht.comp ((hs _).comp (hs _))))).comp
      ((RibbonGraphB.contDiff_arc top 0 _).differentiable (by simp))
  have he : EqOn (arcPlace ∘ RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) (bendCurve top L) (Icc 0 1) :=
      by
    intro s hs
    have h0 := RibbonGraphB.arcHeight_nonneg hs
    have h1 := RibbonGraphB.arcHeight_le_half s
    have hh : bendHeight top s ∈ Icc (5 / 8 : ℝ) (11 / 16) := by
      cases top <;> simp [bendHeight, outward] <;> constructor <;> linarith
    simp only [comp_apply, arcPlace, RibbonGraphB.arc, squeeze, Block.tube, Block.app_rect,
      bendCurve, bendY, armY_eq_of_mem L _ hh, Prod.mk.injEq]
    refine ⟨by ring, by norm_num [armEnd]; ring, ?_⟩
    cases top <;> simp [bendHeight, level, outward] <;> ring
  rw [arcCores_reparam (γ := arcPlace ∘ RibbonGraphB.arc top 0 (1 / 2, 1 / 2))
    (η := bendCurve top L) (φ := id) (ε := 1) fun s hs => ⟨he hs, 1, one_pos, ?_⟩,
    image_id, mul_one]
  rw [one_mul, one_smul]
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ (hd s).hasDerivAt.hasDerivWithinAt
    ((((contDiff_bendCurve top L).differentiable (by simp)) s).hasDerivAt.hasDerivWithinAt.congr
      he (he hs))

section Figure

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]

omit [BraidedCategory V] [Canon.RibbonCategory V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The cores of the arc over a point. -/
theorem figureCores_arc (top d : Bool) (k : V) :
    figureCores (RibbonGraphB.Boundary.arcsFigure top 0 (RibbonDiagramB.point (k, d))) =
        arcCores (RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) (Icc 0 1) (-outward d) k ∧
      IsFramedByFirst (RibbonGraphB.Boundary.arcsFigure top 0 (RibbonDiagramB.point (k, d))) := by
  have h := RibbonGraphB.Boundary.arcsFigure_fst top 0 (RibbonDiagramB.point (k, d))
  constructor
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨_, rfl, s, hs, α, hα, c, hc, e, rfl⟩ := h.subset hz
      exact ⟨s, hs, α, hα, rfl⟩
    · rintro ⟨s, hs, r, hr, rfl⟩
      refine ⟨(RibbonGraphB.arc top 0 (1 / 2, 1 / 2) s,
        (r * -outward d) • deriv (RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) s,
        (1 : ℝ) • RibbonGraphB.arcFraming (1, 0) s +
          (0 : ℝ) • deriv (RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) s, k), h.symm.subset ?_, rfl⟩
      exact ⟨_, rfl, s, hs, r, hr, 1, one_pos, 0, rfl⟩
  · intro z hz
    obtain ⟨_, rfl, s, hs, α, hα, c, hc, e, rfl⟩ := h.subset hz
    have hne : α * -outward d ≠ 0 :=
      mul_ne_zero hα.ne' (by cases d <;> norm_num [outward])
    refine ⟨c, hc, e / (α * -outward d), ?_⟩
    simp only [RibbonGraphB.arcFraming_one_zero, smul_smul]
    rw [div_mul_cancel₀ e hne]

variable {x : SlicedTangle.Slice V (CouponColour V)} {k : V}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Canon.RibbonCategory V] in
/-- The cores of the placed arc and its arms. -/
theorem arcCores_bend_of_parts (top d : Bool) (L : ℕ) (k : V) {S O : Fin 2 → Set (Core V)}
    {p m q : ℝ} (hS : ∀ i, S i = arcCores (graphCurve (fun _ => 1 / 2) (armY L i)) (Icc p m)
      (outward (armUp d i)) k)
    (hO : ∀ i, O i = arcCores (graphCurve (fun _ => 1 / 2) (armY L i)) (Icc m q)
      (outward (armUp d i)) k)
    (hpm : p ≤ m) (hmq : m ≤ q) (hr : Icc p q = bif top then Icc (11 / 16) 1 else Icc 0 (5 / 8)) :
    mapCore arcPlace '' arcCores (RibbonGraphB.arc top 0 (1 / 2, 1 / 2)) (Icc 0 1)
          (bendSign top d) k ∪ ((⋃ i, S i) ∪ ⋃ i, O i) =
      ⋃ _ : Unit, arcCores (bendCurve top L) (Icc (-bendWidth top) (1 + bendWidth top))
        (bendSign top d) k := by
  have hd : Differentiable ℝ arcPlace := by
    have hs : ∀ t, Differentiable ℝ (squeeze t) := fun t => by unfold squeeze; fun_prop
    exact (hs _).comp ((hs _).comp (((Block.contDiff_tube contDiff_const).differentiable
      (by simp)).comp ((hs _).comp (hs _))))
  rw [image_mapCore_arcCores hd ((RibbonGraphB.contDiff_arc top 0 _).differentiable (by simp)),
    arcCores_arc_placed top L _ k, iUnion_const, arcCores_bendCurve, ← iUnion_union_distrib]
  congr 1
  refine iUnion_congr fun i => ?_
  rw [hS, hO, ← arcCores_union, Icc_union_Icc_eq_Icc hpm hmq, hr]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Canon.RibbonCategory V] in
/-- Retracting step by step retracts onto the place of the arc. -/
theorem mapCore_arcPlace (A : Set (Core V)) :
    mapCore (squeeze true) '' (mapCore (squeeze false) ''
      (mapCore (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4)) '' (mapCore (squeeze true) ''
        (mapCore (squeeze false) '' A)))) = mapCore arcPlace '' A := by
  have hs : ∀ t, Differentiable ℝ (squeeze t) := fun t => by unfold squeeze; fun_prop
  have ht : Differentiable ℝ (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4)) :=
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  simp only [image_image]
  refine image_congr fun w _ => ?_
  simp only [mapCore, arcPlace, comp_apply]
  rw [fderiv_comp w.1 ((hs _) _) (((hs _).comp (ht.comp ((hs _).comp (hs _)))) _),
    fderiv_comp w.1 ((hs _) _) ((ht.comp ((hs _).comp (hs _))) _),
    fderiv_comp w.1 (ht _) (((hs _).comp (hs _)) _), fderiv_comp w.1 ((hs _) _) ((hs _) _)]
  rfl

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- A rebracketing of no ends has no strand. -/
theorem figure_struct_unit :
    (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit) :
      RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun _ hz => absurd hz (List.not_mem_nil))

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- The figure of a plain arc with the slides of its ends in the place of a cup is the bend. -/
theorem figureCores_placed_cup (L : ℕ) (k : V) (d : Bool) :
    let F : Figure V := placedFigure (1 / 2) (1 / 4) L L [] [(k, d), (k, !d)]
      ((RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit) :
          RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure.map
            (squeeze false) ⊔
        ((RibbonGraphB.Boundary.arcsFigure true 0 (RibbonDiagramB.point (k, d))).map
            (squeeze false) ⊔
          (RibbonDiagramB.struct (nestPair (k, d) (k, !d)).inv :
            RibbonDiagramB V _ _).figure.map (squeeze true)).map (squeeze true))
    figureCores F = (⋃ _ : Unit, arcCores (bendCurve true L)
        (Icc (-bendWidth true) (1 + bendWidth true)) (bendSign true d) k) ∧
      IsFramedByFirst F ∧ F.2 = ∅ := by
  intro F
  have hS : HasGraphs (RibbonDiagramB.struct (nestPair (k, d) (k, !d)).inv :
        RibbonDiagramB V _ _).figure [((k, d) : V × Bool), (k, !d)].get (fun _ _ => 1 / 2)
      fun i => slidePath (armEnd i) (rowPos i) :=
    hasGraphs_nestPair_inv ((k, d) : V × Bool) (k, !d)
  have hO : HasGraphs (rowSlide ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
      (nestBlocks L 2) [((k, d) : V × Bool), (k, !d)]) [((k, d) : V × Bool), (k,
          !d)].get
      (fun _ _ => 1 / 2) fun i => slidePath (1 / 2 + 1 / 4 * rowPos i) (rowPos (L + i)) :=
    hasGraphs_slide_out (1 / 2) (1 / 4) L [((k, d) : V × Bool), (k, !d)]
  obtain ⟨hA, hAf⟩ := figureCores_arc true d k
  rw [show -outward d = bendSign true d by simp [bendSign, outward]] at hA
  have hG : F = (⊥ : Figure V).map (squeeze false) ⊔
      ((((⊥ : Figure V).map (squeeze false) ⊔
          ((RibbonGraphB.Boundary.arcsFigure true 0 (RibbonDiagramB.point (k, d))).map
              (squeeze false) ⊔
            (RibbonDiagramB.struct (nestPair (k, d) (k, !d)).inv :
              RibbonDiagramB V _ _).figure.map (squeeze true)).map (squeeze true)).map
            (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4))).map (squeeze false) ⊔
        (rowSlide ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp) (nestBlocks L 2)
          [(k, d), (k, !d)]).map (squeeze true)).map (squeeze true) := by
    simp only [F]
    rw [placedFigure, figure_struct_unit, ← figure_struct_unit]
    rfl
  rw [hG]
  refine ⟨?_, ?_, ?_⟩
  · simp only [figureCores_sup, figureCores_map, figureCores_bot, image_empty, empty_union,
      image_union, hA, hS.cores, hO.cores, image_iUnion, mapCore_arcPlace, union_assoc]
    refine arcCores_bend_of_parts true d L k (p := 11 / 16) (m := 3 / 4) (q := 1) (fun i => ?_)
      (fun i => ?_) (by norm_num) (by norm_num) rfl
    · rw [image_squeeze_true_plane (Y := fun _ => armEnd i) (isFlatPath_const _)
          (isFlatPath_slidePath _ _) le_rfl zero_le_one,
        image_squeeze_true_plane (Y := slidePath (rowPos i) (armEnd i)) (isFlatPath_slidePath _ _)
          ((isFlatPath_const _).glue (isFlatPath_slidePath _ _)) (by norm_num) (by norm_num),
        image_tube_rect_graph (differentiable_const _) (((isFlatPath_slidePath _ _).glue
          ((isFlatPath_const _).glue (isFlatPath_slidePath _ _))).contDiff.differentiable (by
              simp)),
        show gluePath (slidePath (rowPos i) (armEnd i))
          (gluePath (fun _ => armEnd i) (slidePath (armEnd i) (rowPos i))) = armInner i from rfl,
        image_squeeze_false_plane (Y' := slidePath (1 / 2 + 1 / 4 * rowPos i) (rowPos (L + i)))
          ((isFlatPath_armInner i).comp_affine _ _) (isFlatPath_slidePath _ _)
          (by rw [slidePath_zero]; exact (congrArg (1 / 2 + 1 / 4 * ·)
            (wrapPath_one (isFlatPath_const _) _ _)).symm) (by norm_num) (by norm_num),
        image_squeeze_true_plane
          (Y := slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * armInner i 0)) (isFlatPath_slidePath _
              _)
          (((isFlatPath_armInner i).comp_affine _ _).glue (isFlatPath_slidePath _ _))
          (by norm_num) (by norm_num)]
      rw [(armY_eq_glue L i).1]
      fin_cases i <;> norm_num <;> rfl
    · rw [image_squeeze_true_plane (Y := fun u => 1 / 2 + 1 / 4 * armInner i u)
          ((isFlatPath_armInner i).comp_affine _ _) (isFlatPath_slidePath _ _) le_rfl zero_le_one,
        image_squeeze_true_plane
          (Y := slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * armInner i 0)) (isFlatPath_slidePath _
              _)
          (((isFlatPath_armInner i).comp_affine _ _).glue (isFlatPath_slidePath _ _))
          (by norm_num) (by norm_num)]
      rw [(armY_eq_glue L i).1]
      fin_cases i <;> norm_num <;> rfl
  · exact (isFramedByFirst_bot.squeeze _).sup (((((isFramedByFirst_bot.squeeze _).sup
      (((hAf.squeeze _).sup (hS.framed.squeeze _)).squeeze _)).map fun p =>
        ⟨1, one_pos, by rw [fderiv_tube_rect_first, one_smul]⟩).squeeze _).sup
          (hO.framed.squeeze _) |>.squeeze _)
  · show (_ '' ∅) ∪ _ '' (_ '' (_ '' ((_ '' ∅) ∪ _ '' ((_ '' _) ∪ _ '' _))) ∪ _ '' _) = ∅
    rw [RibbonGraphB.Boundary.arcsFigure_snd, hS.coupons]
    simp only [image_empty, empty_union]
    rw [hO.coupons, image_empty, image_empty]

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- The figure of a plain arc with the slides of its ends in the place of a cap is the bend. -/
theorem figureCores_placed_cap (L : ℕ) (k : V) (d : Bool) :
    let F : Figure V := placedFigure (1 / 2) (1 / 4) L L [(k, d), (k, !d)] []
      ((RibbonDiagramB.struct (nestPair (k, d) (k, !d)).hom :
          RibbonDiagramB V _ _).figure.map (squeeze false) ⊔
        ((RibbonGraphB.Boundary.arcsFigure false 0 (RibbonDiagramB.point (k, !d))).map
            (squeeze false) ⊔
          (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit) :
            RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure.map
              (squeeze true)).map (squeeze true))
    figureCores F = (⋃ _ : Unit, arcCores (bendCurve false L)
        (Icc (-bendWidth false) (1 + bendWidth false)) (bendSign false d) k) ∧
      IsFramedByFirst F ∧ F.2 = ∅ := by
  intro F
  have hS : HasGraphs (RibbonDiagramB.struct (nestPair (k, d) (k, !d)).hom :
        RibbonDiagramB V _ _).figure [((k, d) : V × Bool), (k, !d)].get (fun _ _ => 1 / 2)
      fun i => slidePath (rowPos i) (armEnd i) :=
    hasGraphs_nestPair_hom ((k, d) : V × Bool) (k, !d)
  have hI : HasGraphs (rowSlide (nestBlocks L 2)
      ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
      [((k, d) : V × Bool), (k, !d)]) [((k, d) : V × Bool), (k, !d)].get
      (fun _ _ => 1 / 2) fun i => slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * rowPos i) :=
    hasGraphs_slide_in (1 / 2) (1 / 4) L [((k, d) : V × Bool), (k, !d)]
  obtain ⟨hA, hAf⟩ := figureCores_arc false (!d) k
  rw [show -outward (!d) = bendSign false d by cases d <;> simp [bendSign, outward]] at hA
  have hG : F = (rowSlide (nestBlocks L 2)
        ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
        [(k, d), (k, !d)]).map (squeeze false) ⊔
      ((((RibbonDiagramB.struct (nestPair (k, d) (k, !d)).hom :
            RibbonDiagramB V _ _).figure.map (squeeze false) ⊔
          ((RibbonGraphB.Boundary.arcsFigure false 0 (RibbonDiagramB.point (k, !d))).map
              (squeeze false) ⊔ (⊥ : Figure V).map (squeeze true)).map (squeeze true)).map
            (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4))).map (squeeze false) ⊔
        (⊥ : Figure V).map (squeeze true)).map (squeeze true) := by
    simp only [F]
    rw [placedFigure, figure_struct_unit, ← figure_struct_unit]
    rfl
  rw [hG]
  refine ⟨?_, ?_, ?_⟩
  · simp only [figureCores_sup, figureCores_map, figureCores_bot, image_empty, union_empty,
      image_union, hA, hS.cores, hI.cores, image_iUnion, mapCore_arcPlace]
    rw [← union_assoc, union_comm _ (mapCore arcPlace '' _)]
    refine arcCores_bend_of_parts false d L k (p := 0) (m := 1 / 2) (q := 5 / 8) (fun i => ?_)
      (fun i => ?_) (by norm_num) (by norm_num) rfl
    · rw [image_squeeze_false_plane
          (Y' := gluePath (fun u => 1 / 2 + 1 / 4 * armInner i u)
            (slidePath (1 / 2 + 1 / 4 * armInner i 1) (rowPos (L + i))))
          (isFlatPath_slidePath _ _)
          (((isFlatPath_armInner i).comp_affine _ _).glue (isFlatPath_slidePath _ _))
          (by rw [gluePath_zero (isFlatPath_slidePath _ _) (slidePath_zero _ _), slidePath_one,
            show armInner i 0 = rowPos i from wrapPath_zero (isFlatPath_const _) _ _])
          zero_le_one le_rfl]
      rw [(armY_eq_glue L i).2]
      fin_cases i <;> norm_num <;> rfl
    · rw [image_squeeze_false_plane
          (Y' := gluePath (fun _ => armEnd i) (slidePath (armEnd i) (rowPos i)))
          (isFlatPath_slidePath _ _) ((isFlatPath_const _).glue (isFlatPath_slidePath _ _))
          (by rw [gluePath_zero (isFlatPath_slidePath _ _) (slidePath_zero _ _), slidePath_one])
          zero_le_one le_rfl,
        image_tube_rect_graph (differentiable_const _) (((isFlatPath_slidePath _ _).glue
          ((isFlatPath_const _).glue (isFlatPath_slidePath _ _))).contDiff.differentiable (by
              simp)),
        show gluePath (slidePath (rowPos i) (armEnd i))
          (gluePath (fun _ => armEnd i) (slidePath (armEnd i) (rowPos i))) = armInner i from rfl,
        image_squeeze_false_plane
          (Y' := slidePath (1 / 2 + 1 / 4 * armInner i 1) (rowPos (L + i)))
          ((isFlatPath_armInner i).comp_affine _ _) (isFlatPath_slidePath _ _)
          (slidePath_zero _ _) (by norm_num) (by norm_num),
        image_squeeze_true_plane
          (Y := slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * armInner i 0)) (isFlatPath_slidePath _
              _)
          (((isFlatPath_armInner i).comp_affine _ _).glue (isFlatPath_slidePath _ _))
          (by norm_num) (by norm_num)]
      fin_cases i <;> norm_num <;> rfl
  · exact (hI.framed.squeeze _).sup (((((hS.framed.squeeze _).sup
      (((hAf.squeeze _).sup (isFramedByFirst_bot.squeeze _)).squeeze _)).map fun p =>
        ⟨1, one_pos, by rw [fderiv_tube_rect_first, one_smul]⟩).squeeze _).sup
          (isFramedByFirst_bot.squeeze _) |>.squeeze _)
  · show (_ '' _) ∪ _ '' (_ '' (_ '' ((_ '' _) ∪ _ '' ((_ '' _) ∪ _ '' ∅))) ∪ _ '' ∅) = ∅
    rw [RibbonGraphB.Boundary.arcsFigure_snd, hS.coupons]
    simp only [image_empty, union_empty]
    rw [hI.coupons, image_empty]

/-- The middle part of the figure of a slice with a cup directed against its arc is the bend. -/
theorem figureCores_middle_cup (hx : x.gen = .cup (k, true)) :
    figureCores (middleFigure x) = (⋃ _ : Unit, arcCores (bendCurve true x.left.length)
        (Icc (-bendWidth true) (1 + bendWidth true)) (bendSign true true) k) ∧
      IsFramedByFirst (middleFigure x) ∧ (middleFigure x).2 = ∅ := by
  rw [middleFigure, hx]
  exact figureCores_placed_cup x.left.length k true

/-- The middle part of the figure of a slice with a cap directed against its arc is the bend. -/
theorem figureCores_middle_cap (hx : x.gen = .cap (k, false)) :
    figureCores (middleFigure x) = (⋃ _ : Unit, arcCores (bendCurve false x.left.length)
        (Icc (-bendWidth false) (1 + bendWidth false)) (bendSign false false) k) ∧
      IsFramedByFirst (middleFigure x) ∧ (middleFigure x).2 = ∅ := by
  rw [middleFigure, hx]
  exact figureCores_placed_cap x.left.length k false

end Figure

end RibbonSkein.OtherBridge
