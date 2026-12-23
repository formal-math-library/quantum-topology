import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Picture
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Places
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Coloured.Product

/-!
# The boundary places of the arcs of a presented tangle

A diagram that presents a framed tangle lets each arc enter and leave on the side on which the
arc of the tangle begins and ends, at the number of ends on the left there.

## Main definitions and results

* `FiniteTypeFoundations.endRank`: the number of ends on the left on the same line.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.entryPlace_eq`, `exitPlace_eq`: the places.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set Filter TangleB
open scoped Topology

variable {a c : ℕ}

/-- The number of end points on the left of an end point on the same boundary line. -/
def endRank (T : TangleB a c) (e : Fin a × Bool) : ℕ :=
  {e' | (T.IsTopEnd e' ↔ T.IsTopEnd e) ∧ (T.endPoint e').1 < (T.endPoint e).1}.ncard

/-- Matched end points have as many ends on their left. -/
theorem endRank_eq_of_endsMatch {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (e : Fin a × Bool) : endRank T' (σ e.1, e.2) = endRank T e := by
  set f : Fin a × Bool → Fin a × Bool := fun e => (σ e.1, e.2)
  have hf : Function.Injective f := fun x y e => by
    simp only [f, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    exact Prod.ext e.1 e.2
  rw [endRank, endRank]
  conv_rhs => rw [← ncard_image_of_injective _ hf]
  congr 1
  ext d
  constructor
  · rintro ⟨hs, hx⟩
    have hd : f (σ.symm d.1, d.2) = d := by simp [f]
    rw [← hd] at hs hx
    have hs' := (h.1 (σ.symm d.1, d.2)).symm.trans (hs.trans (h.1 e))
    exact ⟨_, ⟨hs', (h.lt_iff hs').1 hx⟩, hd⟩
  · rintro ⟨d, ⟨hs, hx⟩, rfl⟩
    exact ⟨((h.1 d).trans hs).trans (h.1 e).symm, h.2 d e hs hx⟩

/-- A numbered change of parametrisation keeps the end points. -/
theorem endsMatch_of_isNumberedReparam {T T' : FramedTangleB a c} (h : IsNumberedReparam T T') :
    T.toTangleB.EndsMatch T'.toTangleB (Equiv.refl _) := by
  obtain ⟨φ, ψ, hV, -, -⟩ := h
  refine endsMatch_of_endPoint_eq hV.height_eq ?_
  rintro ⟨i, b⟩
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = T.arc i (φ i t) := fun t ht => hV.arc_eq i ht
  cases b
  · show T'.arc i 0 = T.arc i 0
    rw [hA 0 (left_mem_Icc.2 zero_le_one), hV.arc_zero]
  · show T'.arc i 1 = T.arc i 1
    rw [hA 1 (right_mem_Icc.2 zero_le_one), hV.arc_one]

/-- A function that leaves `t` upwards towards `u` and is lower at `u` has a critical point in
between, where it is higher than at `t`. -/
theorem exists_critical_above {f : ℝ → ℝ} (hf : Differentiable ℝ f) {t u : ℝ}
    (hd : 0 < deriv f t * (u - t)) (hu : f u < f t) :
    ∃ r ∈ uIcc t u, r ≠ t ∧ r ≠ u ∧ f t < f r ∧ deriv f r = 0 := by
  have hne : u ≠ t := fun e => by simp [e] at hd
  obtain ⟨r, hr, hmax⟩ :=
    (isCompact_uIcc (a := t) (b := u)).exists_isMaxOn nonempty_uIcc hf.continuous.continuousOn
  obtain ⟨w, hw, hwt⟩ : ∃ w ∈ uIcc t u, f t < f w := by
    have hev := eventually_mul_pos_of_hasDerivAt (hf t).hasDerivAt (fun e => by simp [e] at hd)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨w, h1, h2⟩ := ((hev.filter_mono
        (nhdsWithin_mono _ fun _ (h : _ ∈ Iio t) => ne_of_lt h)).and
        (Ioo_mem_nhdsLT hlt)).exists
      refine ⟨w, mem_uIcc.2 (Or.inr ⟨h2.1.le, h2.2.le⟩), ?_⟩
      have hd' : deriv f t < 0 := by nlinarith
      nlinarith [mul_pos (neg_pos.2 hd') (sub_pos.2 h2.2)]
    · obtain ⟨w, h1, h2⟩ := ((hev.filter_mono
        (nhdsWithin_mono _ fun _ (h : _ ∈ Ioi t) => ne_of_gt h)).and
        (Ioo_mem_nhdsGT hlt)).exists
      refine ⟨w, mem_uIcc.2 (Or.inl ⟨h2.1.le, h2.2.le⟩), ?_⟩
      have hd' : 0 < deriv f t := by nlinarith
      nlinarith [mul_pos hd' (sub_pos.2 h2.1)]
  have hfr : f t < f r := hwt.trans_le (hmax hw)
  have hrt : r ≠ t := fun e => hfr.ne (congrArg f e).symm
  have hru : r ≠ u := fun e => (hu.trans hfr).ne (congrArg f e).symm
  refine ⟨r, hr, hrt, hru, hfr, (hmax.isLocalMax ?_).deriv_eq_zero⟩
  rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [uIcc_of_le (h1.trans h2)]
    exact Icc_mem_nhds (lt_of_le_of_ne h1 hrt.symm) (lt_of_le_of_ne h2 hru)
  · rw [uIcc_of_ge (h1.trans h2)]
    exact Icc_mem_nhds (lt_of_le_of_ne h1 hru.symm) (lt_of_le_of_ne h2 hrt)

namespace QTangleDecomposition

variable {X : Type} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- Where the walk of an arc meets a boundary line, the drawn arc goes on to an end on that line,
with as many ends on its left. -/
theorem IsPictureAt.isTopEnd_iff_endRank {T : TangleB a c} {z : ℕ → ℝ}
    (h : D.IsPictureAt e T z) {x : X} {i : Fin a} (hx : e x = Sum.inl i) {b top : Bool}
    {j k : ℕ} (hj : j = if top then 0 else D.levels.length) (hs : (j, k) ∈ D.walk x)
    (hu : D.isUp (j, k) = (if top then b else !b)) :
    (T.IsTopEnd (i, b) ↔ top = true) ∧ endRank T (i, b) = k := by
  have hp := mem_points_iff.mp ((D.walk_nodup x).2 _ hs)
  obtain ⟨hlev, hcut⟩ := h.cut ⟨j, Nat.lt_succ_of_le hp.1⟩
  obtain ⟨t, ht, hz, hk⟩ := hcut x k hs
  rw [hx] at ht hz hk
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  set g : ℝ → ℝ := fun τ => (T.comp (Sum.inl i) τ).2.2
  have hgd : Differentiable ℝ g := (T.contDiff_comp_height _).differentiable (by simp)
  have hderiv : ∀ τ, deriv g τ = (deriv (T.comp (Sum.inl i)) τ).2.2 := fun τ =>
    T.deriv_comp_height _ τ
  have hzI := h.mem_Ioo hp.1
  have hgz : g t = z j := hz
  have hend : ∀ d : Bool, g (if d then 1 else 0) = 0 ∨ g (if d then 1 else 0) = T.height :=
    fun d => (T.endPoint_mem_endLines (i, d)).2.2.2
  have hint : interior (familyDomain (a := a) (c := c) (Sum.inl i)) = Ioo 0 1 := interior_Icc
  have hti : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht'.1 fun e0 => ?_, lt_of_le_of_ne ht'.2 fun e1 => ?_⟩
    · have := hend false
      simp only [Bool.false_eq_true, if_false] at this
      rw [← e0] at hgz
      rw [hgz] at this
      rcases this with h' | h' <;> linarith [hzI.1, hzI.2]
    · have := hend true
      simp only [if_true] at this
      rw [e1] at hgz
      rw [hgz] at this
      rcases this with h' | h' <;> linarith [hzI.1, hzI.2]
  -- the place and the direction at the cut
  have hplace : DrawnTangle.place T (Sum.inl i) t = k := by
    rw [DrawnTangle.place_eq_ncard_carrier, hz]
    exact hk
  obtain ⟨-, hklt, hkd, hne⟩ := DrawnTangle.eventually_place (T := T) (κ := Sum.inl i)
    (hz.symm ▸ hlev) (hint ▸ hti)
  rw [hplace] at hklt hkd
  rw [List.length_map] at hklt
  rw [List.getD_eq_getElem _ _ (by simpa using hklt), List.getElem_map,
    ← List.getD_eq_getElem _ false hklt] at hkd
  have hdir : decide (deriv g t < 0) = !(if top then b else !b) := by
    rw [hderiv, ← hu, ← hkd]
    rfl
  set u : ℝ := if b then 1 else 0
  have huI : u ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [u]
  have hne' : deriv g t ≠ 0 := hderiv t ▸ hne
  have hlean : 0 < (if top then deriv g t else -deriv g t) * (u - t) := by
    cases b <;> cases top <;> simp [u] at hdir ⊢ <;>
      first
        | nlinarith [hti.1, hti.2, lt_of_le_of_ne hdir hne'.symm]
        | nlinarith [hti.1, hti.2]
  -- the arc stays beyond the outer cut
  have hS : ∀ τ ∈ uIcc t u, τ ∈ Icc (0 : ℝ) 1 ∧ (τ ≠ t → τ ≠ u → τ ∈ Ioo (0 : ℝ) 1) := by
    intro τ hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht' huI hτ
    refine ⟨hτI, fun h1 h2 => ?_⟩
    rcases mem_uIcc.1 hτ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨hti.1.trans_le h3, (lt_of_le_of_ne h4 h2).trans_le huI.2⟩
    · exact ⟨huI.1.trans_lt (lt_of_le_of_ne h3 (Ne.symm h2)), h4.trans_lt hti.2⟩
  set lo : ℝ := if top then z 0 else 0
  set hi : ℝ := if top then T.height else z D.levels.length
  have hreg : ∀ y ∈ Icc lo hi, ∃ l, T.IsLevelWord 0 T.width y l := by
    cases top
    · exact fun y hy => h.below.forall_isLevelWord_of_nil y hy
    · exact fun y hy => h.above.forall_isLevelWord_of_nil y hy
  have hbox : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ∈ Icc 0 T.height := fun τ hτ => T.arc_snd_snd_mem_Icc i hτ
  have hcrit : ∀ r ∈ Ioo (0 : ℝ) 1, g r ∈ Icc lo hi → deriv g r ≠ 0 := fun r hr hgr => by
    obtain ⟨l, hl⟩ := hreg _ hgr
    rw [hderiv]
    exact (DrawnTangle.eventually_place (T := T) (κ := Sum.inl i) hl (hint ▸ hr)).2.2.2
  have hin : ∀ τ ∈ uIcc t u, g τ ∈ Icc lo hi := by
    intro τ hτ
    obtain ⟨hτI, -⟩ := hS τ hτ
    have hb' := hbox τ hτI
    by_contra hout
    have hτt : τ ≠ t := by
      rintro rfl
      refine hout ⟨?_, ?_⟩ <;> cases top <;> simp_all [lo, hi]
    have hsub : uIcc t τ ⊆ uIcc t u := uIcc_subset_uIcc left_mem_uIcc hτ
    have hpos : 0 < (if top then deriv g t else -deriv g t) * (τ - t) := by
      rcases mem_uIcc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 : 0 < τ - t := sub_pos.2 (lt_of_le_of_ne h1 hτt.symm)
        exact mul_pos (pos_of_mul_pos_left hlean (by linarith)) h3
      · have h3 : τ - t < 0 := sub_neg.2 (lt_of_le_of_ne h2 hτt)
        refine mul_pos_of_neg_of_neg ?_ h3
        by_contra hge
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hge) (show u - t ≤ 0 by linarith)]
    cases top
    · simp only [Bool.false_eq_true, if_false, lo, hi] at hout hpos hj hcrit
      subst hj
      obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ := exists_critical_above (f := fun s => -g s) hgd.neg
        (by rwa [deriv.fun_neg]) (neg_lt_neg (lt_of_not_ge fun hle => hout ⟨hb'.1, by linarith⟩))
      obtain ⟨hrI, hrIoo⟩ := hS r (hsub hr)
      rw [deriv.fun_neg, neg_eq_zero] at hr4
      have hru : r ≠ u := fun e => by
        subst e
        rcases mem_uIcc.1 hτ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          rcases mem_uIcc.1 hr with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> exact hr2 (by linarith)
      exact hcrit r (hrIoo hr1 hru) ⟨(hbox r hrI).1, by linarith⟩ hr4
    · simp only [if_true, lo, hi] at hout hpos hj hcrit
      subst hj
      obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ := exists_critical_above hgd hpos
        (lt_of_not_ge fun hle => hout ⟨by linarith, hb'.2⟩)
      obtain ⟨hrI, hrIoo⟩ := hS r (hsub hr)
      have hru : r ≠ u := fun e => by
        subst e
        rcases mem_uIcc.1 hτ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          rcases mem_uIcc.1 hr with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> exact hr2 (by linarith)
      exact hcrit r (hrIoo hr1 hru) ⟨by linarith, (hbox r hrI).2⟩ hr4
  have hu' := hin u right_mem_uIcc
  have htop : T.IsTopEnd (i, b) ↔ top = true := by
    have h0 : g u = 0 ∨ g u = T.height := hend b
    have hn := h.mem_Ioo (le_refl D.levels.length)
    have h00 := h.mem_Ioo (Nat.zero_le D.levels.length)
    show g u = T.height ↔ _
    cases top <;> simp only [lo, hi, if_true, Bool.false_eq_true, if_false] at hu' ⊢
    · exact iff_false_intro fun e => by linarith [hu'.2, hn.2]
    · exact iff_true_intro (h0.resolve_left fun e => by linarith [hu'.1, h00.1])
  refine ⟨htop, ?_⟩
  -- the place does not change up to the end
  have hconst : DrawnTangle.place T (Sum.inl i) u = DrawnTangle.place T (Sum.inl i) t := by
    refine isPreconnected_uIcc.constant (f := DrawnTangle.place T (Sum.inl i)) (fun τ hτ => ?_)
      right_mem_uIcc left_mem_uIcc
    obtain ⟨l, hl⟩ := hreg _ (hin τ hτ)
    have hev := (DrawnTangle.eventually_place_within (T := T) (κ := Sum.inl i) hl
      (hS τ hτ).1).filter_mono (nhdsWithin_mono τ fun s hs => (hS s hs).1)
    exact (continuousWithinAt_const (b := DrawnTangle.place T (Sum.inl i) τ)).congr_of_eventuallyEq
      hev rfl
  rw [← hplace, ← hconst, DrawnTangle.place_eq_ncard_carrier, endRank]
  rw [← ncard_image_of_injective _ T.endPoint_injective]
  congr 1
  ext q
  constructor
  · rintro ⟨d, ⟨hd, hdx⟩, rfl⟩
    refine ⟨T.endPoint_mem_carrier' d, ?_, hdx⟩
    show (T.endPoint d).2.2 = (T.endPoint (i, b)).2.2
    by_cases ht : T.IsTopEnd (i, b)
    · exact (hd.2 ht).trans ht.symm
    · exact ((T.not_isTopEnd_iff d).1 fun h' => ht (hd.1 h')).trans
        ((T.not_isTopEnd_iff _).1 ht).symm
  · rintro ⟨hq, hqz, hqx⟩
    have hzu : q.2.2 = 0 ∨ q.2.2 = T.height := hqz ▸ hend b
    obtain ⟨d, hd⟩ : ∃ d, T.endPoint d = q := by
      obtain ⟨i', e' | e'⟩ := T.exists_arc_eq_of_mem_carrier hq hzu
      · exact ⟨(i', false), e'⟩
      · exact ⟨(i', true), e'⟩
    subst hd
    exact ⟨d, ⟨by rw [IsTopEnd, IsTopEnd, hqz]; rfl, hqx⟩, rfl⟩

variable {L : FramedTangleB a c}

/-- A presented tangle has the ends of a picture. -/
theorem Presents.exists_endsMatch (hD : D.Presents e L) :
    ∃ (T : TangleB a c) (z : ℕ → ℝ), D.IsPictureAt e T z ∧
      T.EndsMatch L.toTangleB (Equiv.refl _) := by
  obtain ⟨T, T₁, -, hdr, ⟨f, g, hR, -⟩, F, hF, h0, h1⟩ := hD
  obtain ⟨z, hz⟩ := hdr.exists_isPictureAt
  exact ⟨_, z, hz, (((IsRescaling.endsMatch ⟨f, g, hR⟩).trans
    (endsMatch_of_isNumberedReparam h0)).trans (hF.1.endsMatch 1)).trans
      (endsMatch_of_isNumberedReparam h1)⟩

variable {x : X} {i : Fin a}

/-- An arc enters where the arc of the presented tangle begins. -/
theorem Presents.entryPlace_eq (hD : D.Presents e L) (hx : e x = Sum.inl i) :
    ((D.entryPlace x).1 = true ↔ L.toTangleB.IsTopEnd (i, false)) ∧
      (D.entryPlace x).2 = endRank L.toTangleB (i, false) := by
  obtain ⟨T, z, hT, hm⟩ := hD.exists_endsMatch
  have hcl : D.closed x = false := by rw [hT.closed, hx]; rfl
  have hhead := D.head_eq_of_entryPlace hcl
  obtain ⟨htop, hrank⟩ := hT.isTopEnd_iff_endRank hx (b := false) (top := (D.entryPlace x).1) rfl
    (k := (D.entryPlace x).2) (hhead ▸ D.walk_head_mem x) (by
      rw [← hhead]
      simp [entryPlace])
  exact ⟨htop.symm.trans (hm.1 (i, false)).symm,
    hrank.symm.trans (endRank_eq_of_endsMatch hm (i, false)).symm⟩

/-- An arc leaves where the arc of the presented tangle ends. -/
theorem Presents.exitPlace_eq (hD : D.Presents e L) (hx : e x = Sum.inl i) :
    ((D.exitPlace x).1 = true ↔ L.toTangleB.IsTopEnd (i, true)) ∧
      (D.exitPlace x).2 = endRank L.toTangleB (i, true) := by
  obtain ⟨T, z, hT, hm⟩ := hD.exists_endsMatch
  have hcl : D.closed x = false := by rw [hT.closed, hx]; rfl
  have hlast := D.last_eq_of_exitPlace hcl
  obtain ⟨htop, hrank⟩ := hT.isTopEnd_iff_endRank hx (b := true) (top := (D.exitPlace x).1) rfl
    (k := (D.exitPlace x).2) (hlast ▸ D.walk_last_mem x) (by
      rw [← hlast]
      simp [exitPlace])
  exact ⟨htop.symm.trans (hm.1 (i, true)).symm,
    hrank.symm.trans (endRank_eq_of_endsMatch hm (i, true)).symm⟩

end QTangleDecomposition

end FiniteTypeFoundations

end
