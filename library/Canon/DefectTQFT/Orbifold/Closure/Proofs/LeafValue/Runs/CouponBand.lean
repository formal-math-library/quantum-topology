/-
A band of lines with one coupon.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.TurnGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingBand

/-!
# A band of lines with one coupon

Where all ribbons of a band of heights are lines in an order across and four legs from an upright
coupon to the edges, straight or with one turn, between them, the band has the coupon of a
crossing, no double point, and no ribbon in front of the coupon but at its ends.

## Main results

* `FurtherProofs.Orbifold.exists_bandLeg`: a leg on its ribbon, followed beyond the band.
* `FurtherProofs.Orbifold.exists_couponBand`: the band.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The times of a leg are times of its ribbon. -/
theorem legSpan_mem_unit (k : Bool × Bool) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) :
    legSpan k e ⊆ Icc (0 : ℝ) 1 := by
  obtain ⟨_ | _, d⟩ := k <;> simp only [legSpan, Bool.false_eq_true, if_false, if_true]
  exacts [Icc_subset_Icc he.1 le_rfl, Icc_subset_Icc le_rfl he.2]

/-- **The legs of a band do not meet in front.** -/
theorem legs_apart {X : C} {bent : Bool × Bool → Bool} {γ : Bool × Bool → ℝ → ℝ × ℝ × ℝ}
    {el er blo bhi : ℝ} (hb : blo < bhi)
    (hγ : ∀ k, ShowsPath D.figure X k.1 (γ k) (Icc 0 1))
    (hstraight : ∀ k, bent k = false → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward k.1 * (deriv (γ k) t).2.2)
    (t₀ : ∀ k, bent k = true → ℝ) (ht₀ : ∀ k hk, t₀ k hk ∈ Ioo (0 : ℝ) 1)
    (hrise : ∀ k hk, ∀ t ∈ Ico 0 (t₀ k hk), 0 < outward k.1 * (deriv (γ k) t).2.2)
    (hfall : ∀ k hk, ∀ t ∈ Ioc (t₀ k hk) 1, outward k.1 * (deriv (γ k) t).2.2 < 0)
    (hfar : ∀ k hk, ∀ k', k'.2 = k.2 → ∀ t ∈ Ioc (t₀ k hk) 1,
      ∀ t' ∈ Icc 0 (if k' = k then t₀ k hk else 1), (γ k' t').2.2 = (γ k t).2.2 →
        outward k.2 * (γ k' t').2.1 < outward k.2 * (γ k t).2.1)
    (hacross : ∀ k k', k.2 = false → k'.2 = true → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (γ k t).2.2 = (γ k' t').2.2 → (γ k t).2.1 < (γ k' t').2.1)
    (hbase : ∀ k, ∃ x ∈ Ioo el er, γ k 0 = (1 / 2, x, bif k.1 then bhi else blo))
    {k k' : Bool × Bool} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : (γ k t).2 = (γ k' t').2) : k = k' ∧ t = t' := by
  have ey := congrArg Prod.fst e
  have ez := congrArg Prod.snd e
  -- a leg before its turn stays on its side of the coupon and keeps rising
  have hup : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (∀ hk : bent k = true, u ≤ t₀ k hk) →
      StrictMonoOn (fun t => outward k.1 * (γ k t).2.2) (Icc 0 u) := fun k u hu h => by
    refine ((hγ k).mono (Icc_subset_Icc le_rfl hu.2)).strictMonoOn_height fun v hv => ?_
    cases hk : bent k
    · exact hstraight k hk v ⟨hv.1.le, hv.2.le.trans hu.2⟩
    · exact hrise k hk v ⟨hv.1.le, hv.2.trans_le (h hk)⟩
  by_cases hs : k.2 = k'.2
  swap
  · exfalso
    cases hk : k.2
    · exact (hacross k k' hk (by rw [hk] at hs; simpa using (Ne.symm hs)) t ht t' ht' ez).ne ey
    · exact (hacross k' k (by rw [hk] at hs; simpa using hs) hk t' ht' t ht ez.symm).ne ey.symm
  by_cases hkk : k = k'
  · subst hkk
    refine ⟨rfl, ?_⟩
    cases hk : bent k
    · exact (hup k 1 (right_mem_Icc.2 zero_le_one) fun h => by simp [hk] at h).injOn ht ht'
        (congrArg (outward k.1 * ·) ez)
    rcases le_or_gt t (t₀ k hk) with hle | hgt <;> rcases le_or_gt t' (t₀ k hk) with hle' | hgt'
    · exact (hup k _ (Ioo_subset_Icc_self (ht₀ k hk)) fun _ => le_rfl).injOn ⟨ht.1, hle⟩
        ⟨ht'.1, hle'⟩ (congrArg (outward k.1 * ·) ez)
    · exact absurd (congrArg (outward k.2 * ·) ey)
        (hfar k hk k rfl t' ⟨hgt', ht'.2⟩ t ⟨ht.1, by rw [if_pos rfl]; exact hle⟩ ez).ne
    · exact absurd (congrArg (outward k.2 * ·) ey).symm
        (hfar k hk k rfl t ⟨hgt, ht.2⟩ t' ⟨ht'.1, by rw [if_pos rfl]; exact hle'⟩ ez.symm).ne
    · have hm : StrictMonoOn (fun t => outward (!k.1) * (γ k t).2.2) (Icc (t₀ k hk) 1) :=
        ((hγ k).mono (Icc_subset_Icc (ht₀ k hk).1.le le_rfl)).strictMonoOn_height fun v hv => by
          have h := hfall k hk v ⟨hv.1, hv.2.le⟩
          cases hk1 : k.1 <;> simp [hk1, outward] at h ⊢ <;> linarith
      exact hm.injOn ⟨hgt.le, ht.2⟩ ⟨hgt'.le, ht'.2⟩ (congrArg (outward (!k.1) * ·) ez)
  exfalso
  by_cases hk : ∃ hk : bent k = true, t₀ k hk < t
  · obtain ⟨hk, hgt⟩ := hk
    exact (hfar k hk k' hs.symm t ⟨hgt, ht.2⟩ t'
      ⟨ht'.1, by rw [if_neg (Ne.symm hkk)]; exact ht'.2⟩ ez.symm).ne
      (congrArg (outward k.2 * ·) ey).symm
  by_cases hk' : ∃ hk : bent k' = true, t₀ k' hk < t'
  · obtain ⟨hk', hgt⟩ := hk'
    exact (hfar k' hk' k hs t' ⟨hgt, ht'.2⟩ t ⟨ht.1, by rw [if_neg hkk]; exact ht.2⟩ ez).ne
      (congrArg (outward k'.2 * ·) ey)
  push Not at hk hk'
  have hk1 : k.1 ≠ k'.1 := fun h => hkk (Prod.ext h hs)
  have h₁ := (hup k t ht hk).monotoneOn (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
  have h₂ := (hup k' t' ht' hk').monotoneOn (left_mem_Icc.2 ht'.1) (right_mem_Icc.2 ht'.1) ht'.1
  obtain ⟨x, -, e₁⟩ := hbase k
  obtain ⟨x', -, e₂⟩ := hbase k'
  simp only [e₁, e₂] at h₁ h₂
  cases hk1' : k.1 <;> cases hk2' : k'.1 <;> simp [hk1', hk2', outward] at h₁ h₂ hk1 <;> linarith

/-- **A leg on its ribbon, followed beyond the band**: its times, and beyond its end the ribbon is
outside the band with the direction `!b` in height. -/
theorem exists_bandLeg {lo up : ℝ} (hdir : ∀ r, D.graph.dir r = true) {X : C} {d b : Bool}
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ShowsPath D.figure X d γ (Icc 0 1))
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc lo up → D.graph.annular r = false)
    (hin : (γ 0).2.2 ∈ Icc lo up) (hbase : ∃ c, ∃ q ∈ unitSquare, D.plaque c q = γ 0)
    (hend : (γ 1).2.2 = if d == b then lo else up)
    (hout : 0 < outward d * outward (!b) * (deriv γ 1).2.2)
    (hsteep : IsSteepLevel D ((γ 1).2.2)) :
    ∃ (R : Fin D.graph.ribbons) (τ : ℝ → ℝ) (e : ℝ), D.colouring.ribbon R = X ∧
      D.graph.annular R = false ∧ e ∈ Icc (0 : ℝ) 1 ∧
      (if d == b then (D.strand R e).2.2 < lo else up < (D.strand R e).2.2) ∧
      τ 0 = level (!d) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ τ t ∧ D.strand R (τ t) = γ t ∧
        deriv γ t = deriv τ t • deriv (D.strand R) (τ t) ∧ deriv τ t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ legSpan (d, false) e) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < outward d * deriv τ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (τ t' ∈ legSpan (d, false) (τ t) ↔ t' ≤ t)) ∧
      ∀ s ∈ legSpan (d, false) e, (∃ t ∈ Icc (0 : ℝ) 1, τ t = s) ∨
        (D.strand R s).2.2 ∉ Icc lo up ∧ 0 < outward (!b) * (deriv (D.strand R) s).2.2 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, s ∉ legSpan (d, false) (τ t) := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨R, hX, hR⟩ := exists_pathRibbon zero_le_one hγ
  obtain ⟨s₀, hs₀, e₀⟩ := hR 0 h0m
  have hRann := hann R s₀ hs₀ (by rw [e₀]; exact hin)
  obtain ⟨τ, hτ⟩ := exists_pathTimes zero_lt_one hγ hRann hR
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < outward d * deriv τ t := fun t ht => by
    have := (hτ t ht).2.2.2.2.2.1
    simpa [hdir R, outward] using this
  have hτne : ∀ t ∈ Icc (0 : ℝ) 1, deriv τ t ≠ 0 := fun t ht h0 => by
    have := hd t ht
    simp [h0] at this
  have hc : ContinuousOn τ (Icc 0 1) := fun t ht => (hτ t ht).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn (fun t => outward d * τ t) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul hc) fun t ht => by
      rw [interior_Icc] at ht
      rw [deriv_const_mul_field]
      exact hd t (Ioo_subset_Icc_self ht)
  have hτ0 : τ 0 = level (!d) := by
    obtain ⟨c, q, hq, eq⟩ := hbase
    obtain ⟨e, top, -, he, -⟩ := D.strand_plaque R c (τ 0) q (hτ 0 h0m).2.1 hq
      ((hτ 0 h0m).2.2.1.trans eq.symm)
    have hlt := hm h0m h1m zero_lt_one
    obtain ⟨hl, hu⟩ := (hτ 1 h1m).2.1
    rw [he]
    cases d <;> cases e <;>
      simp only [outward, level, he, Bool.false_eq_true, if_false, if_true, Bool.not_false,
        Bool.not_true] at hlt ⊢ <;> linarith
  obtain ⟨hinner, hsteep'⟩ := hsteep R (τ 1) (hτ 1 h1m).2.1 (by rw [(hτ 1 h1m).2.2.1])
  set w := fun s => outward (!b) * (deriv (D.strand R) s).2.2
  have hw : Continuous w := continuous_const.mul
    ((D.strand_contDiff R).continuous_deriv (by simp)).snd.snd
  have hwpos : 0 < w (τ 1) := by
    rw [(hτ 1 h1m).2.2.2.2.1, Prod.smul_snd, Prod.smul_snd, smul_eq_mul] at hout
    refine (pos_iff_pos_of_mul_pos ?_).1 (hd 1 h1m)
    calc (0 : ℝ) < _ := hout
      _ = outward d * deriv τ 1 * w (τ 1) := by simp only [w]; ring
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (((hw.continuousAt.eventually (eventually_gt_nhds hwpos)).and
      (Ioo_mem_nhds hinner.1 hinner.2)))
  set e := τ 1 + outward d * (ε / 2) with he
  have hseg : ∀ s, s ∈ uIcc (τ 1) e ↔
      outward d * τ 1 ≤ outward d * s ∧ outward d * s ≤ outward d * τ 1 + ε / 2 := fun s => by
    rw [he]
    cases d
    · rw [uIcc_of_ge (by simp [outward]; linarith)]
      simp [outward, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    · rw [uIcc_of_le (by simp [outward]; linarith)]
      simp [outward, mem_Icc]
  have hmemball : ∀ s ∈ uIcc (τ 1) e, 0 < w s ∧ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    refine hball (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq]
    rw [hseg] at hs
    cases d <;> simp [outward] at hs <;> rw [abs_lt] <;>
      constructor <;> linarith [hs.1, hs.2]
  have hmono : StrictMonoOn (fun s => outward (!b) * (D.strand R s).2.2) (uIcc (τ 1) e) :=
    strictMonoOn_of_deriv_pos (convex_uIcc _ _)
      (continuous_const.mul (D.strand_contDiff R).continuous.snd.snd).continuousOn fun s hs => by
        rw [((D.hasDerivAt_strand_height R s).const_mul _).deriv]
        exact (hmemball s (interior_subset hs)).1
  have hbeyond : ∀ s ∈ uIcc (τ 1) e, s ≠ τ 1 →
      if d == b then (D.strand R s).2.2 < lo else up < (D.strand R s).2.2 := fun s hs hne => by
    have h1 : (D.strand R (τ 1)).2.2 = if d == b then lo else up := by
      rw [(hτ 1 h1m).2.2.1]
      exact hend
    have hlt : outward d * τ 1 < outward d * s := ((hseg s).1 hs).1.lt_of_ne fun h =>
      hne (mul_left_cancel₀ (by cases d <;> simp [outward]) h.symm)
    cases d <;> simp [outward] at hlt
    · have h := hmono hs left_mem_uIcc hlt
      cases b <;> simp [outward] at h h1 ⊢ <;> linarith
    · have h := hmono left_mem_uIcc hs hlt
      cases b <;> simp [outward] at h h1 ⊢ <;> linarith
  have hene : e ≠ τ 1 := by cases d <;> simp [he, outward] <;> linarith
  have hspan : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, s ∈ legSpan (d, false) (τ t) ↔
      outward d * τ 0 ≤ outward d * s ∧ outward d * s ≤ outward d * τ t := fun t _ s => by
    cases d <;> simp [legSpan, hτ0, outward, level, and_comm]
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (τ t' ∈ legSpan (d, false) (τ t) ↔ t' ≤ t) := fun t ht t' ht' => by
    rw [hspan t ht]
    exact ⟨fun h => (hm.le_iff_le ht' ht).1 h.2,
      fun h => ⟨hm.monotoneOn h0m ht' ht'.1, hm.monotoneOn ht' ht h⟩⟩
  refine ⟨R, τ, e, hX, hRann, Ioo_subset_Icc_self (hmemball e right_mem_uIcc).2,
    hbeyond e right_mem_uIcc hene, hτ0,
    fun t ht => ⟨(hτ t ht).1, (hτ t ht).2.2.1, (hτ t ht).2.2.2.2.1, hτne t ht⟩, ?_, hd, hle, ?_⟩
  · intro t ht
    have h₁ := hm.monotoneOn h0m ht ht.1
    have h₂ := hm.monotoneOn ht h1m ht.2
    cases d <;> simp [legSpan, hτ0, outward, level, he] at h₁ h₂ ⊢ <;> constructor <;>
      linarith [(hτ t ht).2.1.1, (hτ t ht).2.1.2]
  · intro s hs
    by_cases hs' : outward d * s ≤ outward d * τ 1
    · left
      have hs0 : outward d * τ 0 ≤ outward d * s := by
        cases d <;> simp [legSpan, hτ0, outward, level] at hs ⊢ <;> linarith [hs.1, hs.2]
      obtain ⟨t, ht, et⟩ := intermediate_value_Icc zero_le_one (continuousOn_const.mul hc)
        (show outward d * s ∈ _ from ⟨hs0, hs'⟩)
      exact ⟨t, ht, mul_left_cancel₀ (by cases d <;> simp [outward]) et⟩
    · right
      have hu : s ∈ uIcc (τ 1) e ∧ s ≠ τ 1 := by
        refine ⟨?_, fun h => hs' (by rw [h])⟩
        rw [hseg]
        cases d <;> simp [legSpan, he, outward] at hs hs' ⊢ <;> constructor <;>
          linarith [hs.1, hs.2]
      refine ⟨fun h => ?_, (hmemball s hu.1).1, fun t ht h => ?_⟩
      · have := hbeyond s hu.1 hu.2
        cases hdb : d == b <;> rw [hdb] at this
        · exact h.2.not_gt this
        · exact h.1.not_gt this
      · exact hs' (((hspan t ht s).1 h).2.trans (hm.monotoneOn ht h1m ht.2))

/-- **The lines of a band as branches going on beyond it.** -/
theorem exists_lineSpectators {lo up : ℝ} (hlo : 0 < lo) (hlu : lo < up) (hup : up < 1)
    {L : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ))} (hL : IsRowLines D.figure (Icc lo up) L)
    (hedge : IsSteepLevel D lo ∧ IsSteepLevel D up)
    (hann : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Icc lo up → D.graph.annular i = false) :
    ∃ β₀ β : Fin L.length → Branch D, (∀ n, IsLineBranch (β₀ n) L[n].1 L[n].2 lo up) ∧
      (∀ n, (β n).ribbon = (β₀ n).ribbon) ∧ (∀ n, (β n).letter = (β₀ n).letter) ∧
      (∀ n, Icc (β₀ n).start (β₀ n).stop ⊆ Icc (β n).start (β n).stop) ∧
      (∀ n, (β n).bottom < (β₀ n).bottom) ∧ (∀ n, (β₀ n).top < (β n).top) ∧
      (∀ n, ∀ s ∈ Icc (β n).start (β n).stop, (β n).height s ∈ Icc lo up →
        D.strand (β n).ribbon s = L[n].2 ((β n).height s)) ∧
      ∀ n n', n < n' → (β n).LeftOn (Icc lo up) (β n') := by
  have h01 : Icc lo up ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hlo.trans_le hz.1, hz.2.trans_lt hup⟩
  have hI : Icc lo up ∩ Ioo (0 : ℝ) 1 = Icc lo up := inter_eq_left.2 h01
  choose β₀ hβ₀ using fun n : Fin L.length => exists_lineBranch hlu hlo.le hup.le
    (c := L[n].1) (γ := L[n].2) (hI.symm ▸ hL.1 _ (List.getElem_mem n.2)) hann
  have key : ∀ n, ∀ s ∈ Icc (β₀ n).start (β₀ n).stop, s = (β₀ n).start ∨ s = (β₀ n).stop →
      s ∈ Ioo (0 : ℝ) 1 := fun n s hs he => by
    have hh : (β₀ n).height s = lo ∨ (β₀ n).height s = up := by
      rw [← (hβ₀ n).bottom, ← (hβ₀ n).top]
      unfold Branch.bottom Branch.top
      rcases he with rfl | rfl <;> cases (β₀ n).up <;> simp
    rcases hh with hh | hh
    exacts [(hedge.1 _ s ((β₀ n).subset hs) hh).1, (hedge.2 _ s ((β₀ n).subset hs) hh).1]
  choose β hβr hβl hβsub hβb hβt using fun n => exists_branchBeyond (β₀ n)
    (key n _ (left_mem_Icc.2 (β₀ n).start_lt_stop.le) (Or.inl rfl))
    (key n _ (right_mem_Icc.2 (β₀ n).start_lt_stop.le) (Or.inr rfl))
    ((hβ₀ n).steep _ (left_mem_Icc.2 (β₀ n).start_lt_stop.le))
    ((hβ₀ n).steep _ (right_mem_Icc.2 (β₀ n).start_lt_stop.le))
  have hpoint : ∀ n, ∀ s ∈ Icc (β n).start (β n).stop, (β n).height s ∈ Icc lo up →
      D.strand (β n).ribbon s = L[n].2 ((β n).height s) := fun n s hs hz => by
    have hG : (β n).height = (β₀ n).height := by
      funext v
      simp only [Branch.height, hβr]
    obtain ⟨g, -, hg⟩ := (β₀ n).exists_inverse (z := lo) (z' := up)
      (by rw [(hβ₀ n).bottom, (hβ₀ n).top])
    obtain ⟨hg₁, hg₂⟩ := hg _ hz
    have e := (β n).injOn (hβsub n hg₁) hs (by rw [hG] at hg₂ ⊢; exact hg₂)
    have h := (hβ₀ n).strand_eq _ hg₁ (by rw [hg₂]; exact h01 hz)
    rw [hg₂, e, ← hβr n] at h
    exact h
  refine ⟨β₀, β, hβ₀, hβr, hβl, hβsub, hβb, hβt, hpoint, fun n n' hn t ht t' ht' hz e => ?_⟩
  rw [hpoint n t ht hz, hpoint n' t' ht' (e ▸ hz), e]
  exact List.pairwise_iff_getElem.1 (hL.2 _ hz) n n' n.2 n'.2 hn

/-- Levels close about a coupon, with given heights beyond them. -/
theorem exists_couponLevels {lo up blo bhi : ℝ} (hb : blo < bhi) (hbox : Icc blo bhi ⊆ Ioo lo up)
    (P : Bool × Bool → Prop) (T : Bool × Bool → ℝ)
    (hT : ∀ k, P k → if k.1 then bhi < T k else T k < blo) :
    ∃ below above, (lo < below ∧ below < blo) ∧ (bhi < above ∧ above < up) ∧
      ∀ k, P k → if k.1 then above < T k else T k < below := by
  have h₀ : ∀ᶠ x in 𝓝[<] blo, (lo < x ∧ x < blo) ∧ ∀ k, P k → k.1 = false → T k < x := by
    refine (((eventually_gt_nhds (hbox (left_mem_Icc.2 hb.le)).1).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin).and (eventually_all.2 fun k => ?_)
    by_cases hk : P k ∧ k.1 = false
    · have h := hT k hk.1
      rw [hk.2] at h
      filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with x hx _ _ using hx
    · exact Eventually.of_forall fun x h₁ h₂ => absurd ⟨h₁, h₂⟩ hk
  have h₁ : ∀ᶠ x in 𝓝[>] bhi, (bhi < x ∧ x < up) ∧ ∀ k, P k → k.1 = true → x < T k := by
    refine (Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds
      (hbox (right_mem_Icc.2 hb.le)).2).filter_mono nhdsWithin_le_nhds)).and
      (eventually_all.2 fun k => ?_)
    by_cases hk : P k ∧ k.1 = true
    · have h := hT k hk.1
      rw [hk.2] at h
      filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with x hx _ _ using hx
    · exact Eventually.of_forall fun x h₁ h₂ => absurd ⟨h₁, h₂⟩ hk
  obtain ⟨x, hx, hxT⟩ := h₀.exists
  obtain ⟨y, hy, hyT⟩ := h₁.exists
  refine ⟨x, y, hx, hy, fun k hk => ?_⟩
  cases hk1 : k.1 <;> simp only [Bool.false_eq_true, if_false, if_true]
  exacts [hxT k hk hk1, hyT k hk hk1]

/-- **Two legs at a base of an upright coupon** are its list there. -/
theorem legs_eq_pair {c₀ : Fin D.graph.coupons} {el er blo bhi : ℝ} (hel : el < er)
    (hplaque : ∀ a ∈ unitSquare,
      D.plaque c₀ a = (1 / 2, el + (er - el) * a.1, blo + (bhi - blo) * a.2))
    (top : Bool) {R : Bool → Fin D.graph.ribbons}
    (hends : ∀ d, ∃ x ∈ Icc (0 : ℝ) 1,
      D.strand (R d) (level (!top)) = D.plaque c₀ (x, level top))
    (hlt : (D.strand (R false) (level (!top))).2.1 < (D.strand (R true) (level (!top))).2.1)
    (honly : ∀ e : Fin D.graph.ribbons × Bool, ∀ x ∈ Ioo (0 : ℝ) 1,
      D.strand e.1 (level e.2) = D.plaque c₀ (x, level top) → ∃ d, e = (R d, !top)) :
    D.graph.legs c₀ top = [(R false, !top), (R true, !top)] := by
  have hmemleg : ∀ d, (R d, !top) ∈ D.graph.legs c₀ top := fun d => by
    obtain ⟨x, hx, e⟩ := hends d
    obtain ⟨e', top', hm, hs, hq⟩ := D.strand_plaque (R d) c₀ _ (x, level top) (level_mem_Icc _)
      ⟨hx, level_mem_Icc top⟩ e
    obtain rfl : top' = top := level_injective hq.symm
    obtain rfl : e' = !top' := level_injective hs.symm
    exact hm
  obtain ⟨xs, hxl, hxs, hl⟩ := D.legs_attached c₀ top
  have hat : ∀ n (hn : n < (D.graph.legs c₀ top).length),
      ∃ hn' : n < xs.length, D.strand ((D.graph.legs c₀ top)[n]).1
        (level ((D.graph.legs c₀ top)[n]).2) = D.plaque c₀ (xs[n], level top) := fun n hn => by
    refine ⟨hl.length_eq ▸ hn, ?_⟩
    have h := (List.Forall₂.get hl hn (hl.length_eq ▸ hn)).1
    simpa only [List.get_eq_getElem] using h
  set key : Fin D.graph.ribbons × Bool → ℝ := fun p => (D.strand p.1 (level p.2)).2.1
  have hsorted : (D.graph.legs c₀ top).Pairwise fun p p' => key p < key p' := by
    refine List.pairwise_iff_getElem.2 fun m n hm hn hmn => ?_
    obtain ⟨hm', e₁⟩ := hat m hm
    obtain ⟨hn', e₂⟩ := hat n hn
    have hx₁ := hxs _ (List.getElem_mem hm')
    have hx₂ := hxs _ (List.getElem_mem hn')
    simp only [key]
    rw [e₁, e₂, hplaque _ ⟨⟨hx₁.1.le, hx₁.2.le⟩, level_mem_Icc top⟩,
      hplaque _ ⟨⟨hx₂.1.le, hx₂.2.le⟩, level_mem_Icc top⟩]
    have : xs[m] < xs[n] := List.pairwise_iff_getElem.1 hxl.pairwise m n hm' hn' hmn
    simp only
    nlinarith
  have hpw : [(R false, !top), (R true, !top)].Pairwise fun p p' => key p < key p' := by
    simpa [key] using hlt
  refine List.Perm.eq_of_pairwise (le := fun p p' => key p < key p')
    (fun a b _ _ h h' => absurd h' h.not_gt) hsorted hpw
    ((List.perm_ext_iff_of_nodup (hsorted.imp fun h => ne_of_apply_ne key h.ne)
      (hpw.imp fun h => ne_of_apply_ne key h.ne)).2 fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hn', e⟩ := hat n hn
    obtain ⟨d, hd⟩ := honly _ _ (hxs _ (List.getElem_mem hn')) e
    rw [hd]
    cases d <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [hmemleg false, hmemleg true]

/-- **A band of lines with one coupon.** -/
theorem exists_couponBand {lo up : ℝ} (hlo : 0 < lo) (hlu : lo < up) (hup : up < 1)
    (hdir : ∀ r, D.graph.dir r = true) {l r : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ))}
    (hlr : IsRowLines D.figure (Icc lo up) (l ++ r)) {X : C} {bent : Bool × Bool → Bool}
    {γ : Bool × Bool → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ k, ShowsPath D.figure X k.1 (γ k) (Icc 0 1))
    (hin : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      (γ k t).2.2 ∈ Icc lo up ∧ (t < 1 → (γ k t).2.2 ∈ Ioo lo up))
    (hend : ∀ k, (γ k 1).2.2 = if k.1 == bent k then lo else up)
    (hstraight : ∀ k, bent k = false → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward k.1 * (deriv (γ k) t).2.2)
    (hbent : ∀ k, bent k = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      (∀ t ∈ Ico 0 t₀, 0 < outward k.1 * (deriv (γ k) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward k.1 * (deriv (γ k) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (γ k t).2.2) t₀ ≠ 0 ∧
      ∀ k', k'.2 = k.2 → ∀ t ∈ Ioc t₀ 1, ∀ t' ∈ Icc 0 (if k' = k then t₀ else 1),
        (γ k' t').2.2 = (γ k t).2.2 → outward k.2 * (γ k' t').2.1 < outward k.2 * (γ k t).2.1)
    (hacross : ∀ k k', k.2 = false → k'.2 = true → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (γ k t).2.2 = (γ k' t').2.2 → (γ k t).2.1 < (γ k' t').2.1)
    (hl : ∀ c ∈ l, ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (c.2 (γ k t).2.2).2.1 < (γ k t).2.1)
    (hr : ∀ c ∈ r, ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (γ k t).2.1 < (c.2 (γ k t).2.2).2.1)
    {c₀ : Fin D.graph.coupons} {el er blo bhi : ℝ} (hel : el < er) (hb : blo < bhi)
    (hbox : Icc blo bhi ⊆ Ioo lo up)
    (hplaque : ∀ a ∈ unitSquare,
      D.plaque c₀ a = (1 / 2, el + (er - el) * a.1, blo + (bhi - blo) * a.2))
    (honly : ∀ c, ∀ a ∈ unitSquare, (D.plaque c a).2.2 ∈ Icc lo up → c = c₀)
    (hbase : ∀ k, ∃ x ∈ Ioo el er, γ k 0 = (1 / 2, x, bif k.1 then bhi else blo))
    (hoff : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, (γ k t).2 ∉ Icc el er ×ˢ Icc blo bhi)
    (hlines : ∀ c ∈ l ++ r, ∀ z ∈ Icc blo bhi, (c.2 z).2.1 ∉ Icc el er)
    (hedge : IsSteepLevel D lo ∧ IsSteepLevel D up)
    (hann : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Icc lo up → D.graph.annular i = false)
    (hopen : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Ioo lo up →
      (∃ c ∈ l ++ r, D.strand i s = c.2 (D.strand i s).2.2) ∨
        ∃ k, D.strand i s ∈ γ k '' Icc 0 1) :
    ∃ S : CrossingBand D lo up bent, (∀ k, S.colour k = X) ∧ S.leftWord = l.map Prod.fst ∧
      S.rightWord = r.map Prod.fst ∧ S.coupon = c₀ ∧
      (∀ i i', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand i s).2 = (D.strand i' s').2 →
        (D.strand i s).2.2 ∈ Icc lo up → (i, s) = (i', s')) ∧
      ∀ i c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ unitSquare, (D.strand i s).2.2 ∈ Icc lo up →
        (D.strand i s).2 = (D.plaque c a).2 →
          ∃ e top, (i, e) ∈ D.graph.legs c top ∧ s = level e ∧ a.2 = level top := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h01 : Icc lo up ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hlo.trans_le hz.1, hz.2.trans_lt hup⟩
  have hI : Icc lo up ∩ Ioo (0 : ℝ) 1 = Icc lo up := inter_eq_left.2 h01
  -- the bases on the coupon
  have hbasepl : ∀ k, ∃ x ∈ Icc (0 : ℝ) 1, (γ k 0).2.1 = el + (er - el) * x ∧
      (x, level k.1) ∈ unitSquare ∧ D.plaque c₀ (x, level k.1) = γ k 0 := fun k => by
    obtain ⟨x, hx, e⟩ := hbase k
    have hx' : (x - el) / (er - el) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩
    have hu : ((x - el) / (er - el), level k.1) ∈ unitSquare := ⟨hx', level_mem_Icc k.1⟩
    have hxe : el + (er - el) * ((x - el) / (er - el)) = x := by
      rw [mul_div_cancel₀ _ (by linarith : er - el ≠ 0)]
      ring
    refine ⟨_, hx', by rw [e, hxe], hu, ?_⟩
    rw [hplaque _ hu, e]
    simp only [hxe]
    cases k.1 <;> simp [level]
  choose t₀ ht₀ hrise hfall hsec hfar using hbent
  have hout : ∀ k, 0 < outward k.1 * outward (!bent k) * (deriv (γ k) 1).2.2 := fun k => by
    cases hbk : bent k
    · simpa [outward] using hstraight k hbk 1 (right_mem_Icc.2 zero_le_one)
    · have := hfall k hbk 1 ⟨(ht₀ k hbk).2, le_rfl⟩
      simp [outward] at this ⊢
      linarith
  choose R τ reach hX hRann hreach hreach_out hτ0 hτ hτspan hτd hle hcases using fun k =>
    exists_bandLeg (b := bent k) hdir (hγ k) hann (hin k 0 h0m).1
      (by obtain ⟨x, -, -, hu, e⟩ := hbasepl k; exact ⟨c₀, _, hu, e⟩) (hend k) (hout k)
      (by rw [hend k]; split <;> [exact hedge.1; exact hedge.2])
  -- a time of a leg with height in the band
  have hleg : ∀ k, ∀ s ∈ legSpan k (reach k), (D.strand (R k) s).2.2 ∈ Icc lo up →
      ∃ t ∈ Icc (0 : ℝ) 1, τ k t = s ∧ D.strand (R k) s = γ k t := fun k s hs hz => by
    rcases hcases k s hs with ⟨t, ht, rfl⟩ | ⟨hn, -, -⟩
    · exact ⟨t, ht, rfl, (hτ k t ht).2.1⟩
    · exact absurd hz hn
  -- the signs along the legs
  have hsgn : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, 0 < e * (outward k.1 * (deriv (γ k) t).2.2) →
      0 < e * (deriv (D.strand (R k)) (τ k t)).2.2 := fun k t ht e h => by
    rw [(hτ k t ht).2.2.1, Prod.smul_snd, Prod.smul_snd, smul_eq_mul] at h
    refine (pos_iff_pos_of_mul_pos ?_).1 (hτd k t ht)
    calc (0 : ℝ) < _ := h
      _ = _ := by ring
  -- the spectators
  obtain ⟨β₀, β, hβ₀, hβr, hβl, hβsub, hβb, hβt, hpoint, hord⟩ :=
    exists_lineSpectators hlo hlu hup hlr hedge hann
  -- the points of the band
  have hclosed : IsClosed ((⋃ n, D.strand (β₀ n).ribbon '' Icc (β₀ n).start (β₀ n).stop) ∪
      ⋃ k, γ k '' Icc 0 1) :=
    (isClosed_iUnion_of_finite fun n =>
      (isCompact_Icc.image (D.strand_contDiff _).continuous).isClosed).union
    (isClosed_iUnion_of_finite fun k => (isCompact_Icc.image_of_continuousOn fun t ht =>
      (hγ k t ht).1.continuousAt.continuousWithinAt).isClosed)
  have hpts : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Icc lo up →
      (∃ n, (β n).ribbon = i ∧ s ∈ Icc (β n).start (β n).stop) ∨
        ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, R k = i ∧ τ k t = s := by
    intro i s hs hz
    have hmem : D.strand i s ∈ (⋃ n, D.strand (β₀ n).ribbon '' Icc (β₀ n).start (β₀ n).stop) ∪
        ⋃ k, γ k '' Icc 0 1 := by
      have hopen' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Ioo lo up →
          D.strand i s ∈ (⋃ n, D.strand (β₀ n).ribbon '' Icc (β₀ n).start (β₀ n).stop) ∪
            ⋃ k, γ k '' Icc 0 1 := fun i s hs hz => by
        rcases hopen i s hs hz with ⟨c, hc, e⟩ | ⟨k, hk⟩
        · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
          obtain ⟨s', hs', e'⟩ := (hβ₀ ⟨n, hn⟩).exists_time _
            (hI.symm ▸ Ioo_subset_Icc_self hz)
          exact Or.inl (mem_iUnion.2 ⟨⟨n, hn⟩, s', hs', e'.trans e.symm⟩)
        · exact Or.inr (mem_iUnion.2 ⟨k, hk⟩)
      by_cases ho : (D.strand i s).2.2 ∈ Ioo lo up
      · exact hopen' i s hs ho
      simp only [mem_Ioo, not_and_or, not_lt] at ho
      rcases ho with ho | ho
      · have e := le_antisymm ho hz.1
        exact edge_point_mem hlu hclosed hopen' hs (Or.inl e) (Or.inl (hedge.1 i s hs e))
      · have e := le_antisymm hz.2 ho
        exact edge_point_mem hlu hclosed hopen' hs (Or.inr e) (Or.inl (hedge.2 i s hs e))
    rcases hmem with h | h
    · obtain ⟨n, s', hs', e⟩ := mem_iUnion.1 h
      obtain ⟨h₁, h₂⟩ :=
        strand_eq_of_not_annular (hann i s hs hz) ((β₀ n).subset hs') hs e
      exact Or.inl ⟨n, (hβr n).trans h₁, h₂ ▸ hβsub n hs'⟩
    · obtain ⟨k, t, ht, e⟩ := mem_iUnion.1 h
      obtain ⟨h₁, h₂⟩ := strand_eq_of_not_annular (hann i s hs hz)
        ((legSpan_mem_unit k (hreach k)) (hτspan k t ht)) hs ((hτ k t ht).2.1.trans e)
      exact Or.inr ⟨k, t, ht, h₁, h₂⟩
  -- levels about the coupon
  have hrot : ∀ k (hk : bent k = true),
      outward k.1 * (γ k 0).2.2 < outward k.1 * (γ k (t₀ k hk)).2.2 := fun k hk =>
    ((hγ k).mono (Icc_subset_Icc le_rfl (ht₀ k hk).2.le)).strictMonoOn_height
      (fun t ht => hrise k hk t ⟨ht.1.le, ht.2⟩) (left_mem_Icc.2 (ht₀ k hk).1.le)
      (right_mem_Icc.2 (ht₀ k hk).1.le) (ht₀ k hk).1
  obtain ⟨below, above, hbelow, habove, hturns⟩ := exists_couponLevels hb hbox
    (fun k => ∃ _ : bent k = true, True) (fun k => if hk : bent k = true then
      (γ k (t₀ k hk)).2.2 else 0) fun k ⟨hk, _⟩ => by
    obtain ⟨x, -, e⟩ := hbase k
    have h := hrot k hk
    simp only [dif_pos hk]
    rw [e] at h
    cases hk1 : k.1 <;> simp [hk1, outward] at h ⊢ <;> exact h
  have hbox' : ∀ a ∈ unitSquare, (D.plaque c₀ a).2.2 ∈ Icc blo bhi := fun a ha => by
    rw [hplaque a ha]
    constructor <;> nlinarith [ha.2.1, ha.2.2]
  set turn : Bool × Bool → ℝ := fun k => if h : bent k = true then τ k (t₀ k h) else 0 with hturn
  have hturn' : ∀ k (h : bent k = true), turn k = τ k (t₀ k h) := fun k h => by simp [hturn, h]
  set L : List (Branch D) :=
    (List.finRange l.length).map fun n => β ⟨n.1, by simp; omega⟩ with hL
  set Rt : List (Branch D) :=
    (List.finRange r.length).map fun n => β ⟨l.length + n.1, by simp⟩ with hRt
  have hLR : L ++ Rt = (List.finRange (l ++ r).length).map β := by
    refine List.ext_getElem (by simp [hL, hRt]) fun n h₁ h₂ => ?_
    simp only [List.getElem_append, hL, hRt, List.getElem_map, List.getElem_finRange,
      List.length_map, List.length_finRange]
    split <;> refine congrArg β (Fin.ext ?_) <;> simp
    omega
  have hmemLR : ∀ b ∈ L ++ Rt, ∃ n, β n = b := fun b hb => by
    rw [hLR] at hb
    obtain ⟨n, -, e⟩ := List.mem_map.1 hb
    exact ⟨n, e⟩
  have hplines : ∀ {n : Fin (l ++ r).length} {k : Bool × Bool} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      if n.1 < l.length then ((l ++ r)[n].2 (γ k t).2.2).2.1 < (γ k t).2.1
      else (γ k t).2.1 < ((l ++ r)[n].2 (γ k t).2.2).2.1 := fun {n k t} ht => by
    split
    · next h => exact hl _ (by simp [h]) k t ht
    · next h => exact hr _ (by simp [List.getElem_append, h]) k t ht
  refine ⟨{
    ribbon := R
    reach := reach
    turn := turn
    below := below
    above := above
    lo_lt_below := hbelow.1
    below_lt_above := hbelow.2.trans (hb.trans habove.1)
    above_lt_up := habove.2
    reach_mem := hreach
    start_mem := fun k => by
      rw [← hτ0 k, (hτ k 0 h0m).2.1]
      obtain ⟨x, -, e⟩ := hbase k
      rw [e]
      cases k.1 <;> simp <;> constructor <;> linarith [hbelow.2, habove.1]
    reach_out := fun k => hreach_out k
    straight := fun k hk s hs => by
      rcases hcases k s hs with ⟨t, ht, rfl⟩ | ⟨-, h, -⟩
      · simpa using hsgn k t ht 1 (by simpa using hstraight k hk t ht)
      · simpa [hk, outward] using h
    turn_mem := fun k hk => by
      rw [hturn' k hk]
      exact hτspan k _ (Ioo_subset_Icc_self (ht₀ k hk))
    turn_level := fun k hk => by
      rw [hturn' k hk, (hτ k _ (Ioo_subset_Icc_self (ht₀ k hk))).2.1]
      have h := (hin k _ (Ioo_subset_Icc_self (ht₀ k hk))).2 (ht₀ k hk).2
      cases hk1 : k.1
      · have h' := hturns k ⟨hk, trivial⟩
        simp only [dif_pos hk, hk1, Bool.false_eq_true, if_false] at h'
        exact ⟨h.1, h'⟩
      · have h' := hturns k ⟨hk, trivial⟩
        simp only [dif_pos hk, hk1, if_true] at h'
        exact ⟨h', h.2⟩
    rises := fun k hk s hs hne => by
      rw [hturn' k hk] at hs hne
      have ht' := Ioo_subset_Icc_self (ht₀ k hk)
      rcases hcases k s (legSpan_subset (k := k) (hτspan k _ ht') hs) with ⟨t, ht, rfl⟩ | ⟨-, -, h⟩
      · have hlt : t < t₀ k hk :=
          ((hle k _ ht' t ht).1 hs).lt_of_ne fun e => hne (by rw [e])
        simpa using hsgn k t ht 1 (by simpa using hrise k hk t ⟨ht.1, hlt⟩)
      · exact absurd hs (h _ ht')
    falls := fun k hk s hs hnot => by
      rw [hturn' k hk] at hnot
      have ht' := Ioo_subset_Icc_self (ht₀ k hk)
      rcases hcases k s hs with ⟨t, ht, rfl⟩ | ⟨-, h, -⟩
      · have hlt : t₀ k hk < t := not_le.1 fun h => hnot ((hle k _ ht' t ht).2 h)
        have := hsgn k t ht (-1) (by linarith [hfall k hk t ⟨hlt, ht.2⟩])
        linarith
      · simpa [hk, outward] using h
    turn_second := fun k hk => by
      rw [hturn' k hk]
      exact (height_turn (ht₀ k hk) (fun t ht => (hγ k t ht).1) (hrise k hk) (hfall k hk)
        (hsec k hk) (hτ k)).2.2
    across := fun k k' hk hk' s hs s' hs' hz e => by
      obtain ⟨t, ht, -, et⟩ := hleg k s hs hz
      obtain ⟨t', ht', -, et'⟩ := hleg k' s' hs' (e ▸ hz)
      rw [et, et'] at e ⊢
      exact hacross k k' hk hk' t ht t' ht' e.symm
    farther := fun k hk s hs hnot k' hk' s' hs' hz e => by
      rw [hturn' k hk] at hnot
      have ht' := Ioo_subset_Icc_self (ht₀ k hk)
      obtain ⟨t, ht, rfl, et⟩ := hleg k s hs hz
      have hlt : t₀ k hk < t := not_le.1 fun h => hnot ((hle k _ ht' t ht).2 h)
      obtain ⟨t', ht'', et', hb'⟩ : ∃ t' ∈ Icc (0 : ℝ) 1, D.strand (R k') s' = γ k' t' ∧
          t' ≤ if k' = k then t₀ k hk else 1 := by
        by_cases hkk : k' = k
        · subst hkk
          rw [if_pos rfl, hturn' k' hk] at hs'
          obtain ⟨t', ht'', rfl, et'⟩ :=
            hleg k' s' (legSpan_subset (hτspan k' _ ht') hs') (e ▸ hz)
          exact ⟨t', ht'', et', by rw [if_pos rfl]; exact (hle k' _ ht' t' ht'').1 hs'⟩
        · rw [if_neg hkk] at hs'
          obtain ⟨t', ht'', -, et'⟩ := hleg k' s' hs' (e ▸ hz)
          exact ⟨t', ht'', et', by rw [if_neg hkk]; exact ht''.2⟩
      rw [et, et'] at e ⊢
      exact hfar k hk k' hk' t ⟨hlt, ht.2⟩ t' ⟨ht''.1, hb'⟩ e
    left := L
    right := Rt
    through := fun b hb => by
      obtain ⟨n, rfl⟩ := hmemLR b hb
      exact ⟨(hβb n).trans_eq (hβ₀ n).bottom, (hβ₀ n).top.symm.trans_lt (hβt n)⟩
    ordered := by
      rw [hLR, List.pairwise_map]
      exact (List.pairwise_lt_finRange _).imp (fun h => hord _ _ h)
    covered := fun i s hs hz => by
      rcases hpts i s hs hz with ⟨n, hn, hn'⟩ | ⟨k, t, ht, hk, rfl⟩
      · exact Or.inl ⟨β n, by rw [hLR]; exact List.mem_map.2 ⟨n, List.mem_finRange _, rfl⟩, hn, hn'⟩
      · exact Or.inr ⟨k, hk, hτspan k t ht⟩
    left_lt := fun b hb k t ht hz s hs e => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨t', ht', -, et⟩ := hleg k s hs (e ▸ hz)
      rw [et] at e ⊢
      rw [hpoint _ t ht hz, ← e]
      have := hplines (n := ⟨n.1, by simp; omega⟩) (k := k) ht'
      simpa [n.2] using this
    lt_right := fun b hb k t ht hz s hs e => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨t', ht', -, et⟩ := hleg k s hs (e ▸ hz)
      rw [et] at e ⊢
      rw [hpoint _ t ht hz, ← e]
      have := hplines (n := ⟨l.length + n.1, by simp⟩) (k := k) ht'
      simpa using this
    coupon := c₀
    legs_eq := fun top => ?_
    dir_eq := fun k => hdir _
    plaque_mem := fun a ha => ⟨hbelow.2.trans_le (hbox' a ha).1,
      (hbox' a ha).2.trans_lt habove.1⟩
    only := honly }, fun k => hX k, ?_, ?_, rfl, ?_, ?_⟩
  · -- the legs at the coupon
    refine legs_eq_pair (R := fun d => R (top, d)) hel hplaque top (fun d => ?_) ?_
      fun e => ?_
    · obtain ⟨x, hx, -, hu, ep⟩ := hbasepl (top, d)
      exact ⟨x, hx, by
        show D.strand (R (top, d)) (level (!top)) = _
        rw [← hτ0 (top, d), (hτ (top, d) 0 h0m).2.1, ep]⟩
    · show (D.strand (R (top, false)) (level (!top))).2.1 <
        (D.strand (R (top, true)) (level (!top))).2.1
      have e₀ : ∀ d, D.strand (R (top, d)) (level (!top)) = γ (top, d) 0 := fun d => by
        rw [← (hτ (top, d) 0 h0m).2.1, hτ0 (top, d)]
      rw [e₀, e₀]
      refine hacross _ _ rfl rfl 0 h0m 0 h0m ?_
      obtain ⟨x, -, e₁⟩ := hbase (top, false)
      obtain ⟨x', -, e₂⟩ := hbase (top, true)
      rw [e₁, e₂]
    · intro x hx ex
      have hq : (x, level top) ∈ unitSquare :=
        ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩
      have hz : (D.strand e.1 (level e.2)).2.2 ∈ Icc blo bhi := by rw [ex]; exact hbox' _ hq
      have hy : (D.strand e.1 (level e.2)).2.1 ∈ Icc el er := by
        rw [ex, hplaque _ hq]
        constructor <;> simp only <;> nlinarith [hx.1, hx.2]
      rcases hpts e.1 (level e.2) (level_mem_Icc _) (Ioo_subset_Icc_self (hbox hz)) with
        ⟨m, hm, hm'⟩ | ⟨k, t, ht, hk, hkt⟩
      · refine absurd hy ?_
        rw [← hm] at hz ⊢
        rw [hpoint m _ hm' (Ioo_subset_Icc_self (hbox hz))]
        exact hlines _ (List.getElem_mem m.2) _ hz
      · rw [← hk, ← hkt, (hτ k t ht).2.1] at hy hz ex
        obtain rfl : t = 0 := by
          by_contra hne
          exact hoff k t ⟨ht.1.lt_of_ne (Ne.symm hne), ht.2⟩ ⟨hy, hz⟩
        obtain ⟨x', -, e'⟩ := hbase k
        have h' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ex
        rw [e', hplaque _ hq] at h'
        have hk1 : k.1 = top := by
          cases hk' : k.1 <;> cases top <;> simp [hk', level] at h' ⊢ <;> linarith
        refine ⟨k.2, ?_⟩
        show e = (R (top, k.2), !top)
        rw [show (top, k.2) = k from Prod.ext hk1.symm rfl]
        refine Prod.ext hk.symm (level_injective ?_)
        rw [← hkt, hτ0 k, hk1]
  · simp only [CrossingBand.leftWord, hL, List.map_map]
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, hβl, (hβ₀ _).letter]
    simp at h₂
    simp [h₂]
  · simp only [CrossingBand.rightWord, hRt, List.map_map]
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, hβl, (hβ₀ _).letter]
    simp
  · intro i i' s hs s' hs' e hz
    have hz' : (D.strand i' s').2.2 ∈ Icc lo up := by rw [← e]; exact hz
    have hsame : D.strand i s = D.strand i' s' → (i, s) = (i', s') := fun he => by
      obtain ⟨h₁, h₂⟩ := strand_eq_of_not_annular (hann i' s' hs' hz') hs hs' he
      rw [h₁, h₂]
    have hnl : ∀ (n : Fin (l ++ r).length) k, ∀ t ∈ Icc (0 : ℝ) 1,
        ((l ++ r)[n].2 (γ k t).2.2).2.1 ≠ (γ k t).2.1 := fun n k t ht => by
      have := hplines (n := n) (k := k) ht
      split at this
      exacts [this.ne, this.ne']
    rcases hpts i s hs hz with ⟨n, rfl, hn⟩ | ⟨k, t, ht, rfl, rfl⟩ <;>
      rcases hpts i' s' hs' hz' with ⟨n', rfl, hn'⟩ | ⟨k', t', ht', rfl, rfl⟩
    · rcases lt_trichotomy n n' with h | rfl | h
      · exact absurd (congrArg Prod.fst e)
          (hord n n' h s hn s' hn' hz (congrArg Prod.snd e).symm).ne
      · rw [(β n).injOn hn hn' (congrArg Prod.snd e)]
      · exact absurd (congrArg Prod.fst e).symm
          (hord n' n h s' hn' s hn hz' (congrArg Prod.snd e)).ne
    · rw [(hτ k' t' ht').2.1] at e
      have hzs := congrArg Prod.snd e
      rw [hpoint n s hn hz] at e
      rw [show (β n).height s = (γ k' t').2.2 from hzs] at e
      exact absurd (congrArg Prod.fst e) (hnl n k' t' ht')
    · rw [(hτ k t ht).2.1] at e
      have hzs := congrArg Prod.snd e
      rw [hpoint n' s' hn' hz'] at e
      rw [show (β n').height s' = (γ k t).2.2 from hzs.symm] at e
      exact absurd (congrArg Prod.fst e).symm (hnl n' k t ht)
    · rw [(hτ k t ht).2.1, (hτ k' t' ht').2.1] at e
      refine hsame ?_
      rw [(hτ k t ht).2.1, (hτ k' t' ht').2.1]
      obtain ⟨rfl, rfl⟩ : k = k' ∧ t = t' :=
        legs_apart hb hγ hstraight t₀ ht₀ hrise hfall hfar hacross hbase ht ht' e
      rfl
  · intro i c s hs a ha hz e
    obtain rfl : c = c₀ := honly c a ha (by rw [← e]; exact hz)
    have hrect : (D.strand i s).2 ∈ Icc el er ×ˢ Icc blo bhi := by
      rw [e]
      refine ⟨?_, hbox' a ha⟩
      rw [hplaque a ha]
      constructor <;> simp only <;> nlinarith [ha.1.1, ha.1.2]
    rcases hpts i s hs hz with ⟨n, rfl, hn⟩ | ⟨k, t, ht, rfl, rfl⟩
    · refine absurd hrect.1 ?_
      rw [hpoint n s hn hz]
      exact hlines _ (List.getElem_mem n.2) _ hrect.2
    · rw [(hτ k t ht).2.1] at hrect e
      obtain rfl : t = 0 := by
        by_contra hne
        exact hoff k t ⟨ht.1.lt_of_ne (Ne.symm hne), ht.2⟩ hrect
      obtain ⟨x, hx, hy', hu, ep⟩ := hbasepl k
      rw [← ep, hplaque _ hu, hplaque a ha] at e
      simp only [Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_eq_zero, hel.ne', hb.ne',
        or_false] at e
      obtain rfl : a = (x, level k.1) := Prod.ext e.1.symm e.2.symm
      exact D.strand_plaque (R k) c _ _ hs ha ((hτ k 0 h0m).2.1.trans ep.symm)

end FurtherProofs.Orbifold

end
