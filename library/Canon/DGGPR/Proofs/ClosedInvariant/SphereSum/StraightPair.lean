/-
Two flat coupons joined by straight vertical ribbons.
-/
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Faces
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Two coupons joined straight

Two flat squares, one above the other, whose places are joined by vertical segments framed to the
left in the plane, are a closed ribbon graph.

## Main results

* `Canon.Skein.exists_straightPair`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space framedPoint contMDiff_framedPoint)
open RibbonLevel (lineRibbons lineFraming)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The height on the segment of the end `e` from `lo` to `hi`, in the direction of the end. -/
private def segmentHeight (e : TangleEnd κ) (lo hi t : ℝ) : ℝ :=
  bif e.2 then lo + (hi - lo) * t else hi - (hi - lo) * t

private theorem contDiff_segmentHeight (e : TangleEnd κ) (lo hi : ℝ) :
    ContDiff ℝ ∞ (segmentHeight e lo hi) := by
  unfold segmentHeight
  cases e.2 <;> simp <;> fun_prop

private theorem hasDerivAt_segment (e : TangleEnd κ) (p lo hi t : ℝ) :
    HasDerivAt (fun u => (!₂[p, segmentHeight e lo hi u, 0] : Space))
      ((bif e.2 then hi - lo else -(hi - lo)) • EuclideanSpace.single 1 1) t := by
  have hh : HasDerivAt (segmentHeight e lo hi) (bif e.2 then hi - lo else -(hi - lo)) t := by
    unfold segmentHeight
    cases e.2
    · simpa using ((hasDerivAt_id' t).const_mul (hi - lo)).const_sub hi
    · simpa using ((hasDerivAt_id' t).const_mul (hi - lo)).const_add lo
  refine ((hh.smul_const (EuclideanSpace.single 1 1 : Space)).const_add
    (!₂[p, 0, 0] : Space)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  ext i
  fin_cases i <;> simp

private theorem segmentHeight_mem {e : TangleEnd κ} {lo hi t : ℝ} (h : lo < hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : segmentHeight e lo hi t ∈ Icc lo hi := by
  obtain ⟨h0, h1⟩ := ht
  unfold segmentHeight
  cases e.2 <;> simp <;> constructor <;> nlinarith

private theorem segmentHeight_mem_Ioo {e : TangleEnd κ} {lo hi t : ℝ} (h : lo < hi)
    (ht : t ∈ Ioo (0 : ℝ) 1) : segmentHeight e lo hi t ∈ Ioo lo hi := by
  obtain ⟨h0, h1⟩ := ht
  unfold segmentHeight
  cases e.2 <;> simp <;> constructor <;> nlinarith

private theorem segmentHeight_injective (e : TangleEnd κ) {lo hi : ℝ} (h : lo < hi) :
    Injective (segmentHeight e lo hi) := fun s t he => by
  unfold segmentHeight at he
  have : hi - lo ≠ 0 := (sub_pos.2 h).ne'
  cases hb : e.2 <;> simpa [hb, this] using he

/-- The end of a segment at its lower point. -/
private def lowerEnd (e : TangleEnd κ) : Fin 2 := bif e.2 then 0 else 1

/-- The end of a segment at its upper point. -/
private def upperEnd (e : TangleEnd κ) : Fin 2 := bif e.2 then 1 else 0

private theorem eq_lowerEnd_or (e : TangleEnd κ) (b : Fin 2) :
    b = lowerEnd e ∨ b = upperEnd e := by
  unfold lowerEnd upperEnd
  cases e.2 <;> fin_cases b <;> simp

private theorem lowerEnd_ne_upperEnd (e : TangleEnd κ) : lowerEnd e ≠ upperEnd e := by
  unfold lowerEnd upperEnd
  cases e.2 <;> simp

private theorem segmentHeight_lowerEnd (e : TangleEnd κ) (lo hi : ℝ) :
    segmentHeight e lo hi ((lowerEnd e : ℕ) : ℝ) = lo := by
  unfold segmentHeight lowerEnd
  cases e.2 <;> simp

private theorem segmentHeight_upperEnd (e : TangleEnd κ) (lo hi : ℝ) :
    segmentHeight e lo hi ((upperEnd e : ℕ) : ℝ) = hi := by
  unfold segmentHeight upperEnd
  cases e.2 <;> simp

private theorem fderiv_flatCoupon (c : Space) (r h : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (flatCoupon c r h) q v =
      (r * v.1) • EuclideanSpace.single 0 1 + (h * v.2) • EuclideanSpace.single 1 1 := by
  let L : ℝ × ℝ →L[ℝ] Space :=
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (h • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hL : HasFDerivAt (flatCoupon c r h) L q := by
    refine (L.hasFDerivAt.const_add c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => ?_)
    simp [flatCoupon, L, add_assoc]
  rw [hL.fderiv]
  simp [L]

private theorem smul_cond_smul (b : Bool) (ρ l : ℝ) (v : Space) :
    ρ • ((bif b then l else -l) • v) = (bif b then ρ * l else -(ρ * l)) • v := by
  cases b <;> simp [smul_smul]

/-- **Two coupons joined straight.** The squares with the lower left corners `(c, a, 0)` and
`(c, a', 0)`, both of width `r`, carry a coupon into the ends `s` and a coupon out of them; the
segments between the places are framed to the left in the plane. -/
theorem exists_straightPair {s : List (TangleEnd κ)} (g : Coupon [] s) (f : Coupon s [])
    {c a a' r h h' : ℝ} (hr : 0 < r) (hh : 0 < h) (hh' : 0 < h') (haa : a + h < a') :
    ∃ S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      (RibbonPicture.ofGraph S.1).coupons =
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a, 0] r h p, ⟨[], s, g⟩),
          (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a', 0] r h' p, ⟨s, [], f⟩)} ∧
      (RibbonPicture.ofGraph S.1).ribbons = lineRibbons s
        (fun j => c + r * (((j : ℕ) + 1 : ℝ) / (s.length + 1))) (Icc (a + h) a') := by
  classical
  let x : Fin s.length → ℝ := fun j => c + r * (((j : ℕ) + 1 : ℝ) / (s.length + 1))
  have hxinj : Injective x := fun i j e => by
    have e' : ((i : ℕ) + 1 : ℝ) / (s.length + 1) = ((j : ℕ) + 1 : ℝ) / (s.length + 1) :=
      mul_left_cancel₀ hr.ne' (add_left_cancel e)
    have : ((i : ℕ) : ℝ) = (j : ℕ) := by
      linarith [(div_left_inj' (by positivity : ((s.length : ℝ) + 1) ≠ 0)).1 e']
    exact Fin.ext (by exact_mod_cast this)
  let lab : Fin 2 → CouponLabel κ Coupon := ![⟨[], s, g⟩, ⟨s, [], f⟩]
  let sq : Fin 2 → ℝ × ℝ → Space := ![flatCoupon !₂[c, a, 0] r h, flatCoupon !₂[c, a', 0] r h']
  let y : Fin s.length → ℝ → ℝ := fun j => segmentHeight (s.get j) (a + h) a'
  let band : Fin s.length → ℝ → TangentBundle (𝓡 3) Space := fun j t =>
    framedPoint !₂[x j, y j t, 0] (lineFraming (s.get j).2)
  -- the heights of the squares
  have hsq : ∀ d, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (d = 0 → sq d q 1 ∈ Icc a (a + h)) ∧ (d = 1 → sq d q 1 ∈ Icc a' (a' + h')) := fun d q hq => by
    obtain ⟨h0, h1⟩ := hq
    have p0 : ∀ {l : ℝ}, 0 ≤ l → 0 ≤ l * q.2 ∧ l * q.2 ≤ l := fun hl =>
      ⟨mul_nonneg hl h0.2, mul_le_of_le_one_right hl h1.2⟩
    constructor <;> rintro rfl <;> simp [sq, flatCoupon] <;>
      constructor <;> linarith [p0 hh.le, p0 hh'.le]
  -- the ends
  let toPort : Fin s.length × Fin 2 → (Σ d, (lab d).Port) ⊕ Fin 0 := fun p =>
    if p.2 = lowerEnd (s.get p.1) then Sum.inl ⟨0, Sum.inr p.1⟩ else Sum.inl ⟨1, Sum.inl p.1⟩
  have htoL : ∀ j, toPort (j, lowerEnd (s.get j)) = Sum.inl ⟨0, Sum.inr j⟩ := fun j => if_pos rfl
  have htoU : ∀ j, toPort (j, upperEnd (s.get j)) = Sum.inl ⟨1, Sum.inl j⟩ := fun j =>
    if_neg (lowerEnd_ne_upperEnd _).symm
  have hport : ∀ x, ∃! p, toPort p = x := by
    rintro (⟨d, q⟩ | e)
    · fin_cases d
      · rcases q with q | q
        · exact Fin.elim0 q
        refine ⟨(q, lowerEnd (s.get q)), htoL q, fun p hp => ?_⟩
        obtain ⟨j, b⟩ := p
        rcases eq_lowerEnd_or (s.get j) b with rfl | rfl
        · rw [htoL] at hp
          cases hp
          rfl
        · rw [htoU] at hp
          exact absurd (congrArg Sigma.fst (Sum.inl.inj hp)) (by simp)
      · rcases q with q | q
        · refine ⟨(q, upperEnd (s.get q)), htoU q, fun p hp => ?_⟩
          obtain ⟨j, b⟩ := p
          rcases eq_lowerEnd_or (s.get j) b with rfl | rfl
          · rw [htoL] at hp
            exact absurd (congrArg Sigma.fst (Sum.inl.inj hp)) (by simp)
          · rw [htoU] at hp
            cases hp
            rfl
        · exact Fin.elim0 q
    · exact e.elim0
  have hbij : Bijective toPort := Function.bijective_iff_existsUnique toPort |>.2 hport
  have hd : ∀ j t, deriv (fun u => (!₂[x j, y j u, 0] : Space)) t =
      (bif (s.get j).2 then a' - (a + h) else -(a' - (a + h))) • EuclideanSpace.single 1 1 :=
    fun j t => (hasDerivAt_segment _ _ _ _ t).deriv
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (band j u).proj) (Icc 0 1) t (1 : ℝ) : Space) =
        (bif (s.get j).2 then a' - (a + h) else -(a' - (a + h))) • EuclideanSpace.single 1 1 :=
    fun j t ht => (RibbonGraphExamples.mfderivWithin_eq_deriv
      (fun u => (hasDerivAt_segment _ _ _ _ u).differentiableAt)
      (uniqueDiffOn_Icc one_pos t ht)).trans (hd j t)
  let G : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
    { numLoops := 0
      numEdges := s.length
      numCoupons := 2
      numEnds := 0
      loop := fun i => i.elim0
      edge := band
      coupon := sq
      loopColour := fun i => i.elim0
      edgeColour := fun j => (s.get j).1
      label := lab
      endpoint := Equiv.ofBijective toPort hbij
      isFramedLinkBand :=
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      smooth_edge := fun j => by
        refine (contMDiff_framedPoint ?_ contDiff_const).contMDiffOn
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i <;> simp [y, contDiff_const, contDiff_segmentHeight]
      independent_edge := fun j t ht => by
        rw [hvel j t ht]
        refine (LinearIndependent.pair_iff (R := ℝ) (M := Space)).2 fun u w e => ?_
        have e' : u • ((bif (s.get j).2 then a' - (a + h) else -(a' - (a + h))) •
            (EuclideanSpace.single 1 1 : Space)) + w • lineFraming (s.get j).2 = 0 := e
        have e0 := congrArg (fun z : Space => z 0) e'
        have e1 := congrArg (fun z : Space => z 1) e'
        have : a' - (a + h) ≠ 0 := (sub_pos.2 haa).ne'
        cases hc : (s.get j).2 <;> simp only [hc] at e0 e1 <;> simp [lineFraming] at e0 e1 <;>
          exact ⟨e1.resolve_right (fun h => this (by linarith)), e0⟩
      smooth_coupon := fun d => by
        refine contMDiff_iff_contDiff.2 ?_
        fin_cases d <;> simp [sq] <;> unfold flatCoupon <;> fun_prop
      immersed_coupon := fun d q _ u w e => by
        change differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sq d) q u = _ at e
        rw [RibbonGraphExamples.differential_eq_fderiv] at e
        fin_cases d <;> simp [sq, fderiv_flatCoupon] at e <;>
          [skip; skip] <;>
        · have e0 := congrArg (fun z : Space => z 0) e
          have e1 := congrArg (fun z : Space => z 1) e
          simp [hr.ne', hh.ne', hh'.ne'] at e0 e1
          exact Prod.ext e0 e1
      injOn_edge := by
        rintro ⟨i, t⟩ ht ⟨j, u⟩ hu e
        have e0 : x i = x j := by simpa [band] using congrArg (fun z : Space => z 0) e
        obtain rfl := hxinj e0
        have e1 : y i t = y i u := by simpa [band] using congrArg (fun z : Space => z 1) e
        exact Prod.ext rfl (segmentHeight_injective _ haa e1)
      injOn_coupon := by
        rintro ⟨d, q⟩ hq ⟨d', q'⟩ hq' e
        have key : d = d' := by
          have h1 : sq d q 1 = sq d' q' 1 := congrArg (fun z : Space => z 1) e
          by_contra hne
          rcases (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩ : ∀ d : Fin 2, d = 0 ∨ d = 1) d
              with rfl | rfl <;>
            rcases (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩ : ∀ d : Fin 2, d = 0 ∨ d = 1) d'
              with rfl | rfl
          · exact hne rfl
          · linarith [((hsq 0 q hq).1 rfl).2, ((hsq 1 q' hq').2 rfl).1]
          · linarith [((hsq 1 q hq).2 rfl).1, ((hsq 0 q' hq').1 rfl).2]
          · exact hne rfl
        subst key
        refine Prod.ext rfl ?_
        have e0 := congrArg (fun z : Space => z 0) e
        have e1 := congrArg (fun z : Space => z 1) e
        fin_cases d <;> simp [sq, flatCoupon] at e0 e1 <;>
          exact Prod.ext (e0.resolve_right hr.ne') (e1.resolve_right (by positivity))
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun j t ht d => by
        rintro ⟨q, hq, e⟩
        have e1 : sq d q 1 = y j t := by simpa [band] using congrArg (fun z : Space => z 1) e
        have hy := segmentHeight_mem_Ioo (e := s.get j) haa ht
        rcases (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩ : ∀ d : Fin 2, d = 0 ∨ d = 1) d
          with rfl | rfl
        · linarith [((hsq 0 q hq).1 rfl).2, hy.1, show y j t > a + h from hy.1]
        · linarith [((hsq 1 q hq).2 rfl).1, show y j t < a' from hy.2]
      end_notMem_coupon := fun i b e => e.elim0
      attached := fun j b d q hq => by
        have hl : 0 < a' - (a + h) := sub_pos.2 haa
        rcases eq_lowerEnd_or (s.get j) b with rfl | rfl
        · have e : (⟨0, Sum.inr j⟩ : Σ d, (lab d).Port) = ⟨d, q⟩ :=
            Sum.inl.inj ((htoL j).symm.trans hq)
          cases e
          refine ⟨rfl, ?_, ?_, ?_⟩
          · show decide (lowerEnd (s.get j) = 1) = !(s.get j).2
            unfold lowerEnd
            cases (s.get j).2 <;> simp
          · show (!₂[x j, y j _, 0] : Space) = flatCoupon !₂[c, a, 0] r h _
            rw [show y j ((lowerEnd (s.get j) : ℕ) : ℝ) = a + h from segmentHeight_lowerEnd _ _ _]
            ext i
            fin_cases i <;> simp [flatCoupon, CouponLabel.portPoint, lab, x]
          · refine ⟨(bif (s.get j).2 then 1 else -1) * ((a' - (a + h)) / h),
              (bif (s.get j).2 then -1 else 1) / r, ?_, ?_, ?_, ?_⟩
            · show 0 < if (s.get j).2 then _ else _
              cases (s.get j).2 <;> simp <;> positivity
            · cases (s.get j).2 <;> simp <;>
                first
                  | exact mul_pos (div_pos hl hh) (inv_pos.2 hr)
                  | exact mul_neg_of_pos_of_neg (div_pos hl hh)
                      (div_neg_of_neg_of_pos neg_one_lt_zero hr)
            · rw [hvel j _ ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 (lowerEnd _).2⟩]
              show _ = _ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon !₂[c, a, 0] r h) _ _
              rw [RibbonGraphExamples.differential_eq_fderiv, fderiv_flatCoupon]
              cases (s.get j).2 <;> simp [smul_smul, hh.ne'] <;> rfl
            · show lineFraming (s.get j).2 =
                _ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon !₂[c, a, 0] r h) _ _
              rw [RibbonGraphExamples.differential_eq_fderiv, fderiv_flatCoupon]
              cases (s.get j).2 <;> simp [lineFraming, smul_smul, hr.ne']
        · have e : (⟨1, Sum.inl j⟩ : Σ d, (lab d).Port) = ⟨d, q⟩ :=
            Sum.inl.inj ((htoU j).symm.trans hq)
          cases e
          refine ⟨rfl, ?_, ?_, ?_⟩
          · show decide (upperEnd (s.get j) = 1) = (s.get j).2
            unfold upperEnd
            cases (s.get j).2 <;> simp
          · show (!₂[x j, y j _, 0] : Space) = flatCoupon !₂[c, a', 0] r h' _
            rw [show y j ((upperEnd (s.get j) : ℕ) : ℝ) = a' from segmentHeight_upperEnd _ _ _]
            ext i
            fin_cases i <;> simp [flatCoupon, CouponLabel.portPoint, lab, x]
          · refine ⟨(bif (s.get j).2 then 1 else -1) * ((a' - (a + h)) / h'),
              (bif (s.get j).2 then -1 else 1) / r, ?_, ?_, ?_, ?_⟩
            · show 0 < if (s.get j).2 then _ else _
              cases (s.get j).2 <;> simp <;> positivity
            · cases (s.get j).2 <;> simp <;>
                first
                  | exact mul_pos (div_pos hl hh') (inv_pos.2 hr)
                  | exact mul_neg_of_pos_of_neg (div_pos hl hh')
                      (div_neg_of_neg_of_pos neg_one_lt_zero hr)
            · rw [hvel j _ ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 (upperEnd _).2⟩]
              show _ = _ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon !₂[c, a', 0] r h') _ _
              rw [RibbonGraphExamples.differential_eq_fderiv, fderiv_flatCoupon]
              cases (s.get j).2 <;> simp [smul_smul, hh'.ne'] <;> rfl
            · show lineFraming (s.get j).2 =
                _ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon !₂[c, a', 0] r h') _ _
              rw [RibbonGraphExamples.differential_eq_fderiv, fderiv_flatCoupon]
              cases (s.get j).2 <;> simp [lineFraming, smul_smul, hr.ne'] }
  refine ⟨⟨G, rfl⟩, ?_, ?_⟩
  · show range (fun d : Fin 2 => ((fun p : Icc (0 : ℝ × ℝ) 1 => sq d p), lab d)) = _
    ext z
    simp [Fin.exists_fin_two, sq, lab, eq_comm]
  · ext d
    constructor
    · rintro ⟨e | j, t, ht, ρ, hρ, rfl⟩
      · exact Fin.elim0 e
      · refine ⟨j, y j t, segmentHeight_mem haa ht, ρ * (a' - (a + h)),
          mul_pos hρ (sub_pos.2 haa), ?_⟩
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        show (⟨_, ρ • G.velocity (.inr j) t⟩ : TangentBundle (𝓡 3) Space) = _
        rw [show (G.velocity (.inr j) t : Space) = _ from hvel j t ht]
        unfold framedPoint
        congr 1
        exact smul_cond_smul _ _ _ _
    · rintro ⟨j, u, hu, ρ, hρ, rfl⟩
      have hl : 0 < a' - (a + h) := sub_pos.2 haa
      set t := bif (s.get j).2 then (u - (a + h)) / (a' - (a + h)) else (a' - u) / (a' - (a + h))
        with ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        rw [ht]
        cases (s.get j).2 <;>
          exact ⟨div_nonneg (by linarith [hu.1, hu.2]) hl.le,
            (div_le_one hl).2 (by linarith [hu.1, hu.2])⟩
      have hy : y j t = u := by
        simp only [y, segmentHeight, ht]
        cases (s.get j).2 <;> simp [mul_div_cancel₀, hl.ne']
      rw [← hy]
      refine ⟨.inr j, t, ht01, ρ / (a' - (a + h)), div_pos hρ hl, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show _ = band j t
        rfl
      · show _ = (⟨(band j t).proj, (ρ / (a' - (a + h))) • G.velocity (.inr j) t⟩ :
          TangentBundle (𝓡 3) Space)
        rw [show (G.velocity (.inr j) t : Space) = _ from hvel j t ht01]
        simp only [band]
        unfold framedPoint
        congr 1
        refine Eq.trans ?_ (smul_cond_smul _ _ _ _).symm
        rw [div_mul_cancel₀ _ hl.ne']

end Canon.Skein

end
