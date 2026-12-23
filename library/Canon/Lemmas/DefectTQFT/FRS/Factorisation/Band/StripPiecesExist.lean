/-
The pieces and segments of the straight picture exist.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.ChordFoot
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.ChordMiddle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.ChordSegments
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPieces

/-!
# Pieces across the cut interval exist

Where a set near the interval is the boundary and what the collar moves onto the edge, there are
the pieces at the two ends and in the middle and the two segments between them.

## Main results

* `DefectTQFT.FRS.IsChordCollar.exists_stripPieces`: the pieces and segments.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar)

/-- The middle slot towards an end. -/
def middleSlot (right : Bool) : Fin 2 := if right then 0 else 1

theorem middleSlot_injective : Function.Injective middleSlot := by
  intro r r' h
  cases r <;> cases r' <;> simp_all [middleSlot]

theorem side_mul_left_cancel {right right' : Bool} {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (h : side right * t = side right' * t') : right = right' ∧ t = t' := by
  cases right <;> cases right' <;> simp [side] at h ⊢ <;> linarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ b : ℝ}

omit [RightRigidCategory C] in
/-- **The pieces and segments across the interval.** -/
theorem IsChordCollar.exists_stripPieces (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r)
    (hφ₁ : φ₁ ∈ Ioo 0 ε) (hf : IsIntervalCollar X f ε M N) {e : ℝ → ℝ} (he : IsEdgeHeight e)
    (hb : b ∈ Ioc 0 (φ₁ / 100)) {G : Set X.carrier}
    (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      f z ∈ edgeArc f c b e))
    (hins : ∀ β, ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → X.bdryPt β ≠ f z) :
    Nonempty (StripPieces f c b φ₁ e G) := by
  classical
  have hG' : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      ∃ u ∈ Icc (10 : ℝ) 30, c.push (f z) = f (stripPoint b (u, e u))) := fun z hz hz2 => by
    rw [hG z hz hz2]
    simp [edgeArc, eq_comm]
  choose Wf Pf hfc hfR hfcen hfS hfU _ hfI hfa hfout hfpl hfpush using
    fun right => hc.exists_chordFoot hr hφ₁ hf hb hG' he hins right
  obtain ⟨Wm, Pm, hmc, hmR, hmS, hmcen, hmU, -, hmI, hma, hmout, hmpl, hmpush⟩ :=
    hc.exists_chordMiddle hr hφ₁ hf hb hG' he
  set σ := edgeCurve f c b e with hσ
  have hfball : ∀ r', ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      polar (Wf r').centre ρ (footAngle j) ∈
        closedBall (!₂[0, 0] : Plane) (5 / 2) ∩ Net.upper := fun r' j ρ hρ => by
    refine ⟨by rw [mem_closedBall, ← hfc r', Net.dist_polar, abs_of_nonneg hρ.1]; exact hρ.2, ?_⟩
    show (0 : ℝ) ≤ polar (Wf r').centre ρ (footAngle j) 0
    fin_cases j <;> simp [hfc, polar, footAngle, hρ.1]
  -- the rays at an end
  have hline : ∀ r', ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      c.push ((Wf r').rayCurve (fun j (_ : ℝ) => footAngle j) 0 ρ) =
          stripDraw f b r' !₂[10, 20 * ρ] ∧
        c.push ((Wf r').rayCurve (fun j (_ : ℝ) => footAngle j) 1 ρ) =
          stripDraw f b r' !₂[10, -(20 * ρ)] := fun r' ρ hρ => by
    have h10 := he.from_ten r'
    constructor <;>
    · refine (hfpush r' _ (hfball r' _ ρ hρ)).trans (congrArg _ ?_)
      ext i
      fin_cases i <;> simp [hfc, edgeShear, polar, footAngle, h10]
  have harm : ∀ r', ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      (Wf r').rayCurve (fun j (_ : ℝ) => footAngle j) 2 ρ = σ r' (10 - ρ) := fun r' ρ hρ => by
    refine c.injective_push ((hfpush r' _ (hfball r' 2 ρ hρ)).trans ?_)
    rw [hσ, hc.push_edgeCurve hr hφ₁ hf hb he r' ⟨by linarith [hρ.2], by linarith [hρ.1]⟩]
    congr 1
    ext i
    fin_cases i <;> simp [hfc, edgeShear, polar, footAngle, sub_eq_add_neg]
  -- the rays in the middle
  have hmid : ∀ r', ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      Wm.rayCurve (fun j (_ : ℝ) => middleAngle j) (middleSlot r') ρ = σ r' ρ := fun r' ρ hρ => by
    have hmem : polar Wm.centre ρ (middleAngle (middleSlot r')) ∈
        closedBall (!₂[10, 0] : Plane) (5 / 2) ∩ Net.upper := by
      refine ⟨by rw [mem_closedBall, ← hmc, Net.dist_polar, abs_of_nonneg hρ.1]; exact hρ.2, ?_⟩
      show (0 : ℝ) ≤ polar Wm.centre ρ (middleAngle (middleSlot r')) 0
      cases r' <;> simp [hmc, polar, middleAngle, middleSlot] <;> linarith [hρ.1, hρ.2]
    refine c.injective_push ((hmpush _ hmem).trans ?_)
    rw [hσ, hc.push_edgeCurve hr hφ₁ hf hb he r' ⟨by linarith [hρ.1], by linarith [hρ.2]⟩,
      stripDraw_eq_true f b r']
    congr 1
    ext i
    fin_cases i <;>
      cases r' <;> simp [hmc, edgeShear, polar, middleAngle, middleSlot, edgeHeightFrom, side]
  have hfzero : ∀ r', σ r' 10 = f (side r', 0) := fun r' => by
    rw [show σ r' 10 = σ r' (10 - 0) by rw [sub_zero], ← harm r' 0 ⟨le_rfl, by norm_num⟩,
      ← hfcen r']
    simp [Disc.rayCurve, Disc.centrePt]
  have hmzero : ∀ r', σ r' 0 = Wm.centrePt := fun r' => by
    rw [← hmid r' 0 ⟨le_rfl, by norm_num⟩]
    simp [Disc.rayCurve, Disc.centrePt]
  -- the coordinates of the discs
  have hfcar : ∀ r', ∀ x ∈ (Wf r').carrier, ∃ t ∈ Icc (15 / 2 : ℝ) 10, ∃ y : ℝ,
      !₂[t, y] ∈ stripWindow ∧ c.push x = stripDraw f b r' !₂[t, y] := by
    intro r' x hx
    rw [(Wf r').carrier_eq_image, hfc, hfR] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hd := mem_closedBall.1 hz.1
    have h0 := (PiLp.dist_apply_le (p := 2) z (!₂[0, 0] : Plane) 0).trans hd
    have h1 := (PiLp.dist_apply_le (p := 2) z (!₂[0, 0] : Plane) 1).trans hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero] at h0 h1
    have hz0 : (0 : ℝ) ≤ z 0 := hz.2
    have hh := abs_lt.1 (he.abs_from_lt r' (10 + -1 * z 0))
    refine ⟨10 + -1 * z 0, ⟨by linarith [(abs_le.1 h0).2], by linarith⟩, _, ⟨?_, ?_⟩,
      hfpush r' z hz⟩
    · show |10 + -1 * z 0| < 13
      rw [abs_lt]; constructor <;> linarith [(abs_le.1 h0).1, (abs_le.1 h0).2]
    · show |_ + 20 * z 1| < 81
      rw [abs_lt]; constructor <;> linarith [hh.1, hh.2, (abs_le.1 h1).1, (abs_le.1 h1).2]
  have hmcar : ∀ x ∈ Wm.carrier, ∃ t ∈ Icc (-(5 / 2) : ℝ) (5 / 2), ∃ y : ℝ,
      !₂[t, y] ∈ stripWindow ∧ c.push x = stripDraw f b true !₂[t, y] := by
    intro x hx
    rw [Wm.carrier_eq_image, hmc, hmR] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hd := mem_closedBall.1 hz.1
    have h0 := (PiLp.dist_apply_le (p := 2) z (!₂[10, 0] : Plane) 0).trans hd
    have h1 := (PiLp.dist_apply_le (p := 2) z (!₂[10, 0] : Plane) 1).trans hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero] at h0 h1
    have hh := abs_lt.1 (he.abs_from_lt true (-10 + 1 * z 0))
    refine ⟨-10 + 1 * z 0, ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩, _,
      ⟨?_, ?_⟩, hmpush z hz⟩
    · show |-10 + 1 * z 0| < 13
      rw [abs_lt]; constructor <;> linarith [(abs_le.1 h0).1, (abs_le.1 h0).2]
    · show |_ + 20 * z 1| < 81
      rw [abs_lt]; constructor <;> linarith [hh.1, hh.2, (abs_le.1 h1).1, (abs_le.1 h1).2]
  -- the segments
  set w₁ : Bool → ℝ := fun r' => 10 - footWidth r' / 3 with hw₁
  have hw₁m : ∀ r', w₁ r' ∈ Icc (8 : ℝ) 9 := fun r' => by
    obtain ⟨h1, h2⟩ := footWidth_mem r'
    simp only [hw₁]
    constructor <;> linarith
  set p : Bool → ℝ → ℝ := fun r' s => -(w₁ r' - 1 / 2) * s + w₁ r' with hp
  have hpI : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, p r' s ∈ Icc (1 / 2 : ℝ) (w₁ r') := fun r' s hs => by
    have := hw₁m r'
    simp only [hp]
    constructor <;> nlinarith [hs.1, hs.2, this.1]
  have hpI' : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, p r' s ∈ Icc (-10 : ℝ) 10 := fun r' s hs =>
    ⟨by linarith [(hpI r' s hs).1], by linarith [(hpI r' s hs).2, (hw₁m r').2]⟩
  have hwit : ∀ r', ∀ t ∈ Icc (1 / 2 : ℝ) (w₁ r'), ∃ s ∈ Icc (0 : ℝ) 1, p r' s = t := by
    intro r' t ht
    have h0 : 0 < w₁ r' - 1 / 2 := by linarith [(hw₁m r').1]
    refine ⟨(w₁ r' - t) / (w₁ r' - 1 / 2), ⟨div_nonneg (by linarith [ht.2]) h0.le, ?_⟩, ?_⟩
    · rw [div_le_one h0]; linarith [ht.1]
    · simp only [hp]
      rw [neg_mul, mul_div_cancel₀ _ h0.ne']
      ring
  set S : Bool → ℝ → X.carrier := fun r' s => σ r' (p r' s) with hS
  have hvel : ∀ r', ∀ (γ : ℝ → X.carrier) (I : Set ℝ) (m n x : ℝ), x ∈ I →
      UniqueDiffWithinAt ℝ I x →
      (∀ y ∈ I, m * y + n ∈ Icc (-10 : ℝ) 10 ∧ γ y = σ r' (m * y + n)) →
      ∀ t₀, m * x + n = t₀ →
      ∀ D, HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (σ r') (Icc (-10) 10) t₀ D →
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ I x (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
          m • (D (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    intro r' γ I m n x hx hu hγ t₀ ht₀ D hD
    subst ht₀
    have hA : HasDerivAt (fun y : ℝ => m * y + n) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).add_const n
    have hd := (HasMFDerivWithinAt.comp (f := fun y : ℝ => m * y + n) (s := I)
      (u := Icc (-10 : ℝ) 10) x hD hA.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      fun y hy => (hγ y hy).1).congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun y hy => (hγ y hy).2) (hγ x hx).2
    rw [hd.mfderivWithin hu.uniqueMDiffWithinAt]
    show D ((ContinuousLinearMap.toSpanSingleton ℝ m) 1) = m • D 1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    conv_lhs => rw [show m = m • (1 : ℝ) by simp]
    exact map_smul D m 1
  have hu01 : ∀ s ∈ Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s :=
    uniqueDiffOn_Icc one_pos
  have hseg : ∀ r', ∀ y ∈ Icc (0 : ℝ) 1,
      -(w₁ r' - 1 / 2) * y + w₁ r' ∈ Icc (-10 : ℝ) 10 ∧
        S r' y = σ r' (-(w₁ r' - 1 / 2) * y + w₁ r') := fun r' y hy => ⟨hpI' r' y hy, rfl⟩
  have harm_mem : ∀ r', footWidth r' / 3 ∈ Icc (0 : ℝ) (5 / 2) := fun r' => by
    obtain ⟨h1, h2⟩ := footWidth_mem r'
    constructor <;> linarith
  have hboth : ∀ (r' : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 10 →
      (∃ i, σ r' t = (match i with | none => Wm.centrePt | some q => f (side q, 0) :
        X.carrier)) ∨
      (∃ ρ ∈ Ioo (0 : ℝ) (footWidth r' / 3),
        σ r' t = (Wf r').rayCurve (fun j (_ : ℝ) => footAngle j) 2 ρ) ∨
      (∃ ρ ∈ Ioo (0 : ℝ) (1 / 2),
        σ r' t = Wm.rayCurve (fun j (_ : ℝ) => middleAngle j) (middleSlot r') ρ) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, S r' s = σ r' t := by
    intro r' t ht
    have hw := hw₁m r'
    rcases lt_or_ge (w₁ r') t with h1 | h1
    · rcases ht.2.lt_or_eq with h2 | rfl
      · refine .inr (.inl ⟨10 - t, ⟨by linarith, by simp only [hw₁] at h1; linarith⟩, ?_⟩)
        rw [harm r' _ ⟨by linarith, by linarith [hw.1]⟩, sub_sub_cancel]
      · exact .inl ⟨some r', hfzero r'⟩
    rcases le_or_gt (1 / 2) t with h2 | h2
    · obtain ⟨s, hs, hst⟩ := hwit r' t ⟨h2, h1⟩
      exact .inr (.inr (.inr ⟨s, hs, by simp only [hS]; rw [hst]⟩))
    · rcases ht.1.lt_or_eq with h3 | rfl
      · exact .inr (.inr (.inl ⟨t, ⟨h3, h2⟩, (hmid r' t ⟨h3.le, by linarith⟩).symm⟩))
      · exact .inl ⟨none, hmzero r'⟩
  refine ⟨{
    size := fun | none => 2 | some _ => 3
    point := fun | none => Wm.centrePt | some q => f (side q, 0)
    disc := fun | none => Wm | some q => Wf q
    angle := fun | none => fun j _ => middleAngle j | some _ => fun j _ => footAngle j
    region := fun
      | none => stripRegion c f b true (-3) 3
      | some q => stripRegion c f b q (11 / 2) 10
    piece := fun | none => Pm | some q => Pf q
    size_end := fun _ => rfl
    size_middle := rfl
    point_end := fun _ => rfl
    push_middle := hmcen
    centre := by rintro (_ | q); exacts [rfl, hfcen q]
    star := by rintro (_ | q); exacts [hmS, hfS q]
    disc_subset := by rintro (_ | q); exacts [hmU, hfU q]
    region_subset := by
      rintro (_ | q)
      exacts [hc.stripRegion_subset hr hφ₁ hf hb true (by norm_num) (by norm_num),
        hc.stripRegion_subset hr hφ₁ hf hb q (by norm_num) le_rfl]
    isEmpty_inner := by rintro (_ | q); exacts [hmI, hfI q]
    middle_interior := ?_
    apart := ?_
    plaque_end := ?_
    plaque_middle := ?_
    up := fun q => if q then (0 : Fin 3) else (1 : Fin 3)
    down := fun q => if q then (1 : Fin 3) else (0 : Fin 3)
    arm := fun _ => (2 : Fin 3)
    mid := middleSlot
    push_up := ?_
    push_down := ?_
    push_arm := ?_
    out_arm := fun q => ⟨(hfout q 2).trans (by decide), hmout _⟩
    mid_injective := middleSlot_injective
    seg := S
    seg_smooth := ?_
    seg_regular := ?_
    seg_mem := ?_
    seg_injOn := ?_
    seg_zero := ?_
    seg_one := ?_
    seg_velocity := ?_
    seg_tail_end := ?_
    seg_tail_middle := ?_
    push_seg := ?_
    covered := ?_ }⟩
  · intro x hx
    obtain ⟨t, ht, y, hw, he'⟩ := hmcar x hx
    rw [← ModelWithCorners.compl_boundary]
    intro hb'
    have h1 : |t| ≤ 5 / 2 := abs_le.2 ht
    by_cases hy : |y| ≤ 80
    · have h := (hc.mem_iff hr hφ₁ hf hb hG' he he' (h1.trans (by norm_num)) hy).2.1 hb'
      simp only [Matrix.cons_val_zero] at h
      linarith
    · obtain ⟨x', hx', hxe⟩ := hmU hx
      have he'' : c.push x = stripDraw f b true x' := by
        rw [← hxe]
        exact c.push_unpush (hc.depth_stripDraw hr hφ₁ hf hb true
          (abs_le.2 ⟨by linarith [hx'.1.1], by linarith [hx'.1.2]⟩) hx'.2).1
      have h := (hc.mem_iff hr hφ₁ hf hb hG' he he''
        (abs_le.2 ⟨by linarith [hx'.1.1], by linarith [hx'.1.2]⟩) hx'.2).2.1 hb'
      rcases (abs_eq (by norm_num)).1 h with h | h <;> linarith [hx'.1.1, hx'.1.2]
  · rintro (_ | q) (_ | q') hne
    · exact absurd rfl hne
    · refine hc.disjoint_stripRegion hr hφ₁ hf hb (by norm_num) (by norm_num) (by norm_num)
        le_rfl fun t ht t' ht' h => ?_
      have := congrArg abs h
      rw [abs_mul, abs_mul, abs_side, abs_side, _root_.one_mul, _root_.one_mul,
        abs_of_pos (show 0 < t' by linarith [ht'.1])] at this
      linarith [abs_le.2 (⟨ht.1, ht.2⟩ : -3 ≤ t ∧ t ≤ 3), ht'.1]
    · refine hc.disjoint_stripRegion hr hφ₁ hf hb (by norm_num) le_rfl (by norm_num)
        (by norm_num) fun t ht t' ht' h => ?_
      have := congrArg abs h
      rw [abs_mul, abs_mul, abs_side, abs_side, _root_.one_mul, _root_.one_mul,
        abs_of_pos (show 0 < t by linarith [ht.1])] at this
      linarith [abs_le.2 (⟨ht'.1, ht'.2⟩ : -3 ≤ t' ∧ t' ≤ 3), ht.1]
    · refine hc.disjoint_stripRegion hr hφ₁ hf hb (by norm_num) le_rfl (by norm_num) le_rfl
        fun t ht t' ht' h => hne ?_
      rw [(side_mul_left_cancel (by linarith [ht.1]) (by linarith [ht'.1]) h).1]
  · intro q d x hx
    show (Pf q).part.plaque d x = _
    rw [hfpl q d]
    obtain ⟨e0, e1⟩ := footSquare_apply q x
    simp only [Function.comp_apply, stripDraw, e0, e1]
    cases q <;> simp [footWidth, side] <;> ring_nf
  · intro d x hx
    refine (hmpl d x hx).trans ?_
    simp [stripDraw, side]
    ring_nf
  · intro q
    have h : (1 / 20 : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := by constructor <;> norm_num
    show c.push ((Wf q).rayCurve _ _ ((Pf q).a _)) = _
    rw [hfa q]
    cases q
    · refine Eq.trans ?_ ((hline false _ h).2.trans ?_)
      · rfl
      · simp [stripDraw, side]
        norm_num
    · refine Eq.trans ?_ ((hline true _ h).1.trans ?_)
      · rfl
      · simp [stripDraw, side]
        norm_num
  · intro q
    have h : (1 / 20 : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := by constructor <;> norm_num
    show c.push ((Wf q).rayCurve _ _ ((Pf q).a _)) = _
    rw [hfa q]
    cases q
    · refine Eq.trans ?_ ((hline false _ h).1.trans ?_)
      · rfl
      · simp [stripDraw, side]
        norm_num
    · refine Eq.trans ?_ ((hline true _ h).2.trans ?_)
      · rfl
      · simp [stripDraw, side]
        norm_num
  · intro q
    show c.push ((Wf q).rayCurve _ 2 ((Pf q).a _)) = _
    rw [hfa q]
    show c.push ((Wf q).rayCurve _ 2 (footWidth q / 3)) = _
    rw [harm q _ (harm_mem q), hσ, hc.push_edgeCurve hr hφ₁ hf hb he q
      ⟨by linarith [(harm_mem q).2], by linarith [(harm_mem q).1]⟩, stripDraw_graph]
    cases q <;> simp [footWidth, side] <;> norm_num [he.atM.1, he.atN.1]
  · intro q
    refine (hc.contMDiffOn_edgeCurve hr hφ₁ hf hb he q).comp ?_ (hpI' q)
    exact (by fun_prop : ContDiff ℝ ∞ (p q)).contMDiff.contMDiffOn
  · intro q s hs
    obtain ⟨D, hinj, hD⟩ := hc.exists_hasMFDerivWithinAt_edgeCurve hr hφ₁ hf hb he q (hpI' q s hs)
    intro hzero
    have hsm := (hvel q (S q) _ _ _ s hs (hu01 s hs) (hseg q) _ rfl D hD).symm.trans hzero
    rcases smul_eq_zero.1 hsm with h0 | h0
    · linarith [(hw₁m q).1]
    · exact one_ne_zero (hinj (h0.trans (map_zero D).symm))
  · intro q s hs
    obtain ⟨h1, h2⟩ := hc.edgeCurve_mem hr hφ₁ hf hb he q hG' (hpI' q s hs)
    refine ⟨h1, ?_⟩
    rw [← ModelWithCorners.compl_boundary]
    intro hb'
    have := h2.1 hb'
    rw [abs_of_pos (by linarith [(hpI q s hs).1])] at this
    linarith [(hpI q s hs).2, (hw₁m q).2]
  · intro q s hs s' hs' h
    have := hc.injOn_edgeCurve hr hφ₁ hf hb he q (hpI' q s hs) (hpI' q s' hs') h
    simp only [hp] at this
    exact mul_left_cancel₀ (by linarith [(hw₁m q).1] : -(w₁ q - 1 / 2) ≠ 0) (by linarith)
  · intro q
    show σ q (p q 0) = (Wf q).rayCurve _ 2 ((Pf q).a _)
    rw [hfa q]
    show σ q (p q 0) = (Wf q).rayCurve _ 2 (footWidth q / 3)
    rw [harm q _ (harm_mem q)]
    simp [hp, hw₁]
  · intro q
    show σ q (p q 1) = Wm.rayCurve _ (middleSlot q) (Pm.a _)
    rw [hma, hmid q _ ⟨by norm_num, by norm_num⟩]
    simp [hp]
  · intro q
    have hw := hw₁m q
    refine ⟨⟨w₁ q - 1 / 2, by linarith [hw.1], ?_⟩,
      ⟨w₁ q - 1 / 2, by linarith [hw.1], ?_⟩⟩
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      obtain ⟨D, -, hD⟩ := hc.exists_hasMFDerivWithinAt_edgeCurve hr hφ₁ hf hb he q (hpI' q 0 h0)
      refine (hvel q (S q) _ _ _ 0 h0 (hu01 0 h0) (hseg q) _ rfl D hD).trans ?_
      have ha : (Pf q).a 2 = footWidth q / 3 := congrFun (hfa q) 2
      show _ = (w₁ q - 1 / 2) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        ((Wf q).rayCurve (fun j (_ : ℝ) => footAngle j) 2) (Icc 0 (Wf q).radius) ((Pf q).a 2)
          (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      rw [hfR]
      refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (w₁ q - 1 / 2) • v)
        (hvel q ((Wf q).rayCurve (fun j (_ : ℝ) => footAngle j) 2) (Icc 0 (5 / 2)) (-1) 10
          ((Pf q).a 2) (ha ▸ harm_mem q)
        (uniqueDiffOn_Icc (by norm_num) _ (ha ▸ harm_mem q))
        (fun y hy => ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, by
          rw [harm q y hy]; ring_nf⟩) (p q 0) (by rw [ha]; simp [hp, hw₁]; ring) D hD).symm)
      generalize D 1 = v
      show -(w₁ q - 1 / 2) • (v : EuclideanSpace ℝ (Fin 2)) = (w₁ q - 1 / 2) • (-1 : ℝ) • v
      module
    · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      obtain ⟨D, -, hD⟩ := hc.exists_hasMFDerivWithinAt_edgeCurve hr hφ₁ hf hb he q (hpI' q 1 h1)
      refine (congrArg Neg.neg (hvel q (S q) _ _ _ 1 h1 (hu01 1 h1) (hseg q) _ rfl D hD)).trans ?_
      have ha : Pm.a (middleSlot q) = 1 / 2 := hma _
      show _ = (w₁ q - 1 / 2) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (Wm.rayCurve (fun j (_ : ℝ) => middleAngle j) (middleSlot q)) (Icc 0 Wm.radius)
          (Pm.a (middleSlot q)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := by constructor <;> norm_num
      rw [hmR]
      refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (w₁ q - 1 / 2) • v)
        (hvel q (Wm.rayCurve (fun j (_ : ℝ) => middleAngle j) (middleSlot q)) (Icc 0 (5 / 2)) 1 0
          (Pm.a (middleSlot q)) (ha ▸ hI)
        (uniqueDiffOn_Icc (by norm_num) _ (ha ▸ hI))
        (fun y hy => ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by
          rw [hmid q y hy]; simp⟩) (p q 1) (by rw [ha]; simp [hp]) D hD).symm)
      generalize D 1 = v
      show -(-(w₁ q - 1 / 2) • (v : EuclideanSpace ℝ (Fin 2))) = (w₁ q - 1 / 2) • (1 : ℝ) • v
      module
  · intro q q' s hs hmem
    obtain ⟨t, ht, y, hw, he'⟩ := hfcar q' _ hmem
    have h := hc.side_mul_eq_of_edgeCurve hr hφ₁ hf hb he q (hpI' q s hs) hw he'
    simp only [Matrix.cons_val_zero] at h
    obtain ⟨hqq, hpt⟩ := side_mul_left_cancel (by linarith [(hpI q s hs).1])
      (by linarith [ht.1]) h
    refine ⟨hqq.symm, fun s' hs' => ⟨10 - p q s', ?_, ?_⟩⟩
    · have hw := hw₁m q
      show _ ∈ Icc ((Pf q).a 2) (Wf q).radius
      rw [hfR, show (Pf q).a 2 = footWidth q / 3 from congrFun (hfa q) 2]
      simp only [hp, hw₁] at hpt hw ⊢
      constructor <;> nlinarith [hs'.1, hs'.2, ht.1, ht.2, hw.1]
    · have hI : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans hs.2⟩
      have hw := hw₁m q
      show σ q (p q s') = (Wf q).rayCurve _ 2 (10 - p q s')
      rw [harm q _ ⟨by linarith [(hpI q s' hI).2, hw.2], ?_⟩, sub_sub_cancel]
      simp only [hp] at hpt ⊢
      nlinarith [hs'.1, hs'.2, ht.1, hw.1]
  · intro q s hs hmem s' hs'
    obtain ⟨t, ht, y, hwin, he'⟩ := hmcar _ hmem
    have h := hc.side_mul_eq_of_edgeCurve hr hφ₁ hf hb he q (hpI' q s hs) hwin he'
    simp only [Matrix.cons_val_zero, show side true = 1 from rfl, _root_.one_mul] at h
    have hps : p q s ≤ 5 / 2 := by
      have := congrArg abs h
      rw [abs_mul, abs_side, _root_.one_mul, abs_of_pos (by linarith [(hpI q s hs).1])] at this
      rw [this]
      exact abs_le.2 ht
    have hI : s' ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hs'.1, hs'.2⟩
    have hle : p q s' ≤ p q s := by
      have hw := hw₁m q
      simp only [hp]
      nlinarith [hs'.1, hw.1]
    refine ⟨p q s', ?_, ?_⟩
    · show _ ∈ Icc (Pm.a (middleSlot q)) Wm.radius
      rw [hmR, hma]
      exact ⟨(hpI q s' hI).1, hle.trans hps⟩
    · exact (hmid q _ ⟨by linarith [(hpI q s' hI).1], hle.trans hps⟩).symm
  · intro q
    have hu : ∀ t ∈ Icc (1 / 2 : ℝ) (w₁ q), 20 + side q * t ∈
        (if q then Icc (41 / 2 : ℝ) 28 else Icc 11 (39 / 2)) := fun t ht => by
      cases q <;> simp [hw₁, footWidth, side] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, hu _ (hpI q s hs), ?_⟩
      show _ = c.push (σ q (p q s))
      rw [hσ, hc.push_edgeCurve hr hφ₁ hf hb he q (hpI' q s hs), stripDraw_graph]
    · rintro ⟨u, hu', rfl⟩
      have hmem : side q * (u - 20) ∈ Icc (1 / 2 : ℝ) (w₁ q) := by
        cases q <;> simp [hw₁, footWidth, side] at hu' ⊢ <;>
          constructor <;> linarith [hu'.1, hu'.2]
      obtain ⟨s, hs, hst⟩ := hwit q _ hmem
      refine ⟨s, hs, ?_⟩
      show c.push (σ q (p q s)) = _
      rw [hσ, hc.push_edgeCurve hr hφ₁ hf hb he q (hpI' q s hs), stripDraw_graph, hst,
        ← _root_.mul_assoc, CapModel.side_mul_self, _root_.one_mul, add_sub_cancel]
  · rintro x ⟨_, (⟨u, hu, rfl⟩ | ⟨hu, hv⟩), hxe⟩
    · set q := decide (20 ≤ u) with hq
      have ht : side q * (u - 20) ∈ Icc (0 : ℝ) 10 := by
        rcases le_or_gt 20 u with h | h
        · simp [hq, h, side]; linarith [hu.2]
        · simp [hq, not_le.2 h, side]; constructor <;> linarith [hu.1]
      have hx : x = σ q (side q * (u - 20)) := by
        refine c.injective_push (hxe.symm.trans ?_)
        rw [hσ, hc.push_edgeCurve hr hφ₁ hf hb he q ⟨by linarith [ht.1], ht.2⟩, stripDraw_graph,
          ← _root_.mul_assoc, CapModel.side_mul_self, _root_.one_mul, add_sub_cancel]
      rcases hboth q _ ht with ⟨i, h⟩ | ⟨ρ, hρ, h⟩ | ⟨ρ, hρ, h⟩ | ⟨s, hs, h⟩
      · exact .inl ⟨i, hx.trans h⟩
      · exact .inr (.inl ⟨some q, (2 : Fin 3), ρ,
          (congrFun (hfa q) 2).symm ▸ hρ, hx.trans h⟩)
      · exact .inr (.inl ⟨none, middleSlot q, ρ, (hma (middleSlot q)).symm ▸ hρ, hx.trans h⟩)
      · exact .inr (.inr ⟨q, s, hs, h.trans hx.symm⟩)
    · rename_i p₀
      obtain ⟨q, hq⟩ : ∃ q : Bool, p₀.1 = 20 + side q * 10 := by
        rcases hu with h | h
        · exact ⟨false, by rw [h]; norm_num [side]⟩
        · exact ⟨true, by rw [mem_singleton_iff.1 h]; norm_num [side]⟩
      set y := side q * (p₀.2 - 20) with hy
      have hy1 : |y| < 1 := by
        rw [hy, abs_mul, abs_side, _root_.one_mul, abs_lt]
        constructor <;> linarith [hv.1, hv.2]
      have hpush : c.push x = stripDraw f b q !₂[10, y] := by
        rw [← hxe]
        simp [stripDraw, hy, ← _root_.mul_assoc, CapModel.side_mul_self, ← hq]
      obtain ⟨hya, hyb⟩ := abs_lt.1 hy1
      rcases lt_trichotomy y 0 with hs | hs | hs
      · refine .inr (.inl ⟨some q, (1 : Fin 3), -y / 20, ?_, c.injective_push ?_⟩)
        · show -y / 20 ∈ Ioo 0 ((Pf q).a 1)
          rw [hfa q]
          show -y / 20 ∈ Ioo (0 : ℝ) (1 / 20)
          constructor <;> linarith
        · refine hpush.trans (Eq.trans ?_ (hline q _ ⟨by linarith, by linarith⟩).2.symm)
          ring_nf
      · refine .inl ⟨some q, c.injective_push (hpush.trans ?_)⟩
        show _ = c.push (f (side q, 0))
        rw [← hfzero, hσ, hc.push_edgeCurve hr hφ₁ hf hb he q ⟨by norm_num, le_rfl⟩,
          he.from_ten, hs]
      · refine .inr (.inl ⟨some q, (0 : Fin 3), y / 20, ?_, c.injective_push ?_⟩)
        · show y / 20 ∈ Ioo 0 ((Pf q).a 0)
          rw [hfa q]
          show y / 20 ∈ Ioo (0 : ℝ) (1 / 20)
          constructor <;> linarith
        · refine hpush.trans (Eq.trans ?_ (hline q _ ⟨by linarith, by linarith⟩).1.symm)
          ring_nf

end DefectTQFT.FRS

end
