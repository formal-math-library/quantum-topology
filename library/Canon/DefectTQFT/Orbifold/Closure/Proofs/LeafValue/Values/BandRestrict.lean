/-
A band with a coupon on narrower heights.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingTurn

/-!
# Narrower bands

A band with a coupon gives one on any narrower heights about its turns and its coupon, whose legs
are followed just to the edges of the old band.  So the legs of the new band stay in the old one.

## Main results

* `FurtherProofs.Orbifold.exists_edgeTime`: where a leg leaves a band.
* `FurtherProofs.Orbifold.exists_narrowBand`: the narrower band.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- An increasing stretch that ends over a height passes it once. -/
theorem exists_time_of_deriv_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x y c : ℝ} (hxy : x ≤ y)
    (hd : ∀ s ∈ Ioo x y, 0 < deriv f s) (hc : c ∈ Icc (f x) (f y)) :
    ∃ r ∈ Icc x y, f r = c ∧ ∀ s ∈ Icc x y, (f s < c ↔ s < r) ∧ (c < f s ↔ r < s) := by
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hxy hf.continuous.continuousOn hc
  have hm : StrictMonoOn f (Icc x y) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
      (by rwa [interior_Icc])
  exact ⟨r, hr, e, fun s hs => e ▸ ⟨hm.lt_iff_lt hs hr, hm.lt_iff_lt hr hs⟩⟩

/-- A decreasing stretch that ends under a height passes it once. -/
theorem exists_time_of_deriv_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x y c : ℝ} (hxy : x ≤ y)
    (hd : ∀ s ∈ Ioo x y, deriv f s < 0) (hc : c ∈ Icc (f y) (f x)) :
    ∃ r ∈ Icc x y, f r = c ∧ ∀ s ∈ Icc x y, (f s < c ↔ r < s) ∧ (c < f s ↔ s < r) := by
  obtain ⟨r, hr, e, h⟩ := exists_time_of_deriv_pos (f := fun s => -f s) hf.neg hxy
    (fun s hs => by rw [deriv.fun_neg]; linarith [hd s hs]) (c := -c)
    ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩
  exact ⟨r, hr, neg_inj.1 e, fun s hs => ⟨by simpa using (h s hs).2, by simpa using (h s hs).1⟩⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {lo up : ℝ} {bent : Bool × Bool → Bool}

/-- **Where a leg leaves a band**: up to there it is in the band, beyond it outside. -/
theorem exists_edgeTime (S : CrossingBand D lo up bent) (k : Bool × Bool) :
    ∃ r ∈ legSpan k (S.reach k), (bent k = true → S.turn k ∈ legSpan k r) ∧
      (D.strand (S.ribbon k) r).2.2 = (if k.1 == bent k then lo else up) ∧
      (∀ s ∈ legSpan k r, (D.strand (S.ribbon k) s).2.2 ∈ Icc lo up) ∧
      ∀ s ∈ legSpan k (S.reach k), s ∉ legSpan k r →
        (D.strand (S.ribbon k) s).2.2 ∉ Icc lo up := by
  set f := fun s => (D.strand (S.ribbon k) s).2.2 with hf
  have hfd : Differentiable ℝ f :=
    ((D.strand_contDiff (S.ribbon k)).differentiable (by simp)).snd.snd
  have hderiv : ∀ s, deriv f s = (deriv (D.strand (S.ribbon k)) s).2.2 := fun s =>
    (TangleB.Curve.deriv_snd_snd ((D.strand_contDiff (S.ribbon k)).differentiable (by simp) s)).symm
  have hst := S.start_mem k
  have hlb := S.lo_lt_below
  have hau := S.above_lt_up
  have hba := S.below_lt_above
  obtain ⟨hr₀, hr₁⟩ := S.reach_mem k
  have ho := S.reach_out k
  obtain ⟨t, d⟩ := k
  cases hb : bent (t, d)
  · -- no turn
    have hpos := S.straight _ hb
    simp only [hb] at ho
    cases t <;> simp [legSpan, level] at hst ho hpos ⊢
    · have hmono := fun s (hs : s ∈ Ioo (S.reach (false, d)) 1) =>
        (hderiv s).symm ▸ hpos s hs.1.le hs.2.le
      obtain ⟨r, hr, e, h⟩ := exists_time_of_deriv_pos hfd hr₁ hmono (c := lo)
        ⟨ho.le, (hlb.trans hst.1).le⟩
      refine ⟨r, hr, e, fun s h₀ h₁ => ⟨?_, ?_⟩, fun s h₀ h₁ hs hm => ?_⟩
      · exact not_lt.1 fun hl => ((h s ⟨hr.1.trans h₀, h₁⟩).1.1 hl).not_ge h₀
      · have hm := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hfd.continuous.continuousOn
          (by rwa [interior_Icc])).monotoneOn ⟨hr.1.trans h₀, h₁⟩ (right_mem_Icc.2 hr₁) h₁
        exact (hm.trans_lt (hst.2.trans hau)).le
      · exact absurd ((h s ⟨h₀, h₁⟩).1.2 (by by_contra hc; exact (hs (not_lt.1 hc)).not_ge h₁))
          hm.not_gt
    · have hmono := fun s (hs : s ∈ Ioo 0 (S.reach (true, d))) =>
        (hderiv s).symm ▸ hpos s hs.1.le hs.2.le
      obtain ⟨r, hr, e, h⟩ := exists_time_of_deriv_pos hfd hr₀ hmono (c := up)
        ⟨(hst.2.trans hau).le, ho.le⟩
      refine ⟨r, hr, e, fun s h₀ h₁ => ⟨?_, ?_⟩, fun s h₀ h₁ hs hm => ?_⟩
      · have hm := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hfd.continuous.continuousOn
          (by rwa [interior_Icc])).monotoneOn (left_mem_Icc.2 hr₀) ⟨h₀, h₁.trans hr.2⟩ h₀
        exact ((hlb.trans hst.1).trans_le hm).le
      · exact not_lt.1 fun hl => ((h s ⟨h₀, h₁.trans hr.2⟩).2.1 hl).not_ge h₁
      · exact ((h s ⟨h₀, h₁⟩).2.2 (hs h₀)).trans_le le_rfl
  · -- one turn
    have hrise := S.rises _ hb
    have hfall := S.falls _ hb
    have htl := S.turn_level _ hb
    have htm := S.turn_mem _ hb
    simp only [hb] at ho
    cases t <;> simp [legSpan, level] at hst ho hrise hfall htl htm ⊢
    · have hinc := fun s (hs : s ∈ Ioo (S.turn (false, d)) 1) =>
        (hderiv s).symm ▸ hrise s hs.1.le hs.2.le hs.1.ne'
      have hdec := fun s (hs : s ∈ Ioo (S.reach (false, d)) (S.turn (false, d))) =>
        (hderiv s).symm ▸ hfall s hs.1.le (hs.2.le.trans htm.2) (fun h => absurd h hs.2.not_ge)
      obtain ⟨r, hr, e, h⟩ := exists_time_of_deriv_neg hfd htm.1 hdec (c := up)
        ⟨(htl.2.trans (hba.trans hau)).le, ho.le⟩
      refine ⟨r, ⟨hr.1, hr.2.trans htm.2⟩, ⟨hr.2, htm.2⟩, e, fun s h₀ h₁ => ?_,
        fun s h₀ h₁ hs hm => ?_⟩
      · rcases le_total s (S.turn (false, d)) with hst' | hst'
        · have hs' : s ∈ Icc (S.reach (false, d)) (S.turn (false, d)) := ⟨hr.1.trans h₀, hst'⟩
          have hge := (strictAntiOn_of_deriv_neg (convex_Icc _ _) hfd.continuous.continuousOn
            (by rwa [interior_Icc])).antitoneOn hs' (right_mem_Icc.2 htm.1) hst'
          exact ⟨(htl.1.trans_le hge).le, not_lt.1 fun hl => ((h s hs').2.1 hl).not_ge h₀⟩
        · have hm := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hfd.continuous.continuousOn
            (by rwa [interior_Icc])).monotoneOn
          have h₂ := hm (left_mem_Icc.2 htm.2) ⟨hst', h₁⟩ hst'
          have h₃ := hm ⟨hst', h₁⟩ (right_mem_Icc.2 htm.2) h₁
          exact ⟨(htl.1.trans_le h₂).le, (h₃.trans_lt (hst.2.trans hau)).le⟩
      · have hsr : s < r := lt_of_not_ge fun hc => (hs hc).not_ge h₁
        exact (h s ⟨h₀, (hsr.trans_le hr.2).le⟩).2.2 hsr |>.trans_le le_rfl
    · have hinc := fun s (hs : s ∈ Ioo 0 (S.turn (true, d))) =>
        (hderiv s).symm ▸ hrise s hs.1.le hs.2.le hs.2.ne
      have hdec := fun s (hs : s ∈ Ioo (S.turn (true, d)) (S.reach (true, d))) =>
        (hderiv s).symm ▸ hfall s (htm.1.trans hs.1.le) hs.2.le (fun _ => hs.1)
      obtain ⟨r, hr, e, h⟩ := exists_time_of_deriv_neg hfd htm.2 hdec (c := lo)
        ⟨ho.le, ((hlb.trans hba).trans htl.1).le⟩
      refine ⟨r, ⟨htm.1.trans hr.1, hr.2⟩, ⟨htm.1, hr.1⟩, e, fun s h₀ h₁ => ?_,
        fun s h₀ h₁ hs hm => ?_⟩
      · rcases le_total (S.turn (true, d)) s with hst' | hst'
        · have hs' : s ∈ Icc (S.turn (true, d)) (S.reach (true, d)) := ⟨hst', h₁.trans hr.2⟩
          have hle := (strictAntiOn_of_deriv_neg (convex_Icc _ _) hfd.continuous.continuousOn
            (by rwa [interior_Icc])).antitoneOn (left_mem_Icc.2 htm.2) hs' hst'
          exact ⟨not_lt.1 fun hl => ((h s hs').1.1 hl).not_ge h₁, (hle.trans_lt htl.2).le⟩
        · have hm := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hfd.continuous.continuousOn
            (by rwa [interior_Icc])).monotoneOn
          have h₂ := hm (left_mem_Icc.2 htm.1) ⟨h₀, hst'⟩ h₀
          have h₃ := hm ⟨h₀, hst'⟩ (right_mem_Icc.2 htm.1) hst'
          exact ⟨((hlb.trans hst.1).trans_le h₂).le, (h₃.trans_lt htl.2).le⟩
      · exact absurd ((h s ⟨(hr.1.trans_lt (hs h₀)).le, h₁⟩).1.2 (hs h₀)) hm.not_gt

/-- **A band on narrower heights**, its legs followed to the edges of the old one. -/
theorem exists_narrowBand (S : CrossingBand D lo up bent) {p q : ℝ} (hp : lo < p)
    (hp' : p < S.below) (hq' : S.above < q) (hq : q < up)
    (hturn : ∀ k, bent k = true → (D.strand (S.ribbon k) (S.turn k)).2.2 ∈ Ioo p q) :
    ∃ S' : CrossingBand D p q bent, S'.below = S.below ∧ S'.above = S.above ∧
      S'.ribbon = S.ribbon ∧ S'.coupon = S.coupon ∧ S'.left = S.left ∧ S'.right = S.right ∧
      ∀ k, ∀ s ∈ legSpan k (S'.reach k), (D.strand (S'.ribbon k) s).2.2 ∈ Icc lo up := by
  choose r hr hturn' hedge hin hout using fun k => exists_edgeTime S k
  have hsub : ∀ k, legSpan k (r k) ⊆ legSpan k (S.reach k) := fun k => legSpan_subset (hr k)
  have hIcc : Icc p q ⊆ Icc lo up := Icc_subset_Icc hp.le hq.le
  refine ⟨{
      ribbon := S.ribbon
      reach := r
      turn := S.turn
      below := S.below
      above := S.above
      lo_lt_below := hp'
      below_lt_above := S.below_lt_above
      above_lt_up := hq'
      reach_mem := fun k => ?_
      start_mem := S.start_mem
      reach_out := fun k => ?_
      straight := fun k hk s hs => S.straight k hk s (hsub k hs)
      turn_mem := hturn'
      turn_level := fun k hk => ?_
      rises := S.rises
      falls := fun k hk s hs => S.falls k hk s (hsub k hs)
      turn_second := S.turn_second
      across := fun k k' hk hk' s hs s' hs' hm =>
        S.across k k' hk hk' s (hsub k hs) s' (hsub k' hs') (hIcc hm)
      farther := fun k hk s hs hn k' hk' s' hs' hm =>
        S.farther k hk s (hsub k hs) hn k' hk' s' (by split_ifs at hs' ⊢; exacts [hs', hsub k' hs'])
          (hIcc hm)
      left := S.left
      right := S.right
      through := fun β hβ => ⟨(S.through β hβ).1.trans hp, hq.trans (S.through β hβ).2⟩
      ordered := S.ordered.imp fun h => h.mono hIcc
      covered := fun r' s hs hm => ?_
      left_lt := fun β hβ k t ht hm s hs => S.left_lt β hβ k t ht (hIcc hm) s (hsub k hs)
      lt_right := fun β hβ k t ht hm s hs => S.lt_right β hβ k t ht (hIcc hm) s (hsub k hs)
      coupon := S.coupon
      legs_eq := S.legs_eq
      dir_eq := S.dir_eq
      plaque_mem := S.plaque_mem
      only := fun c x hx hm => S.only c x hx (hIcc hm) }, rfl, rfl, rfl, rfl, rfl, rfl, hin⟩
  · obtain ⟨h₀, h₁⟩ := S.reach_mem k
    have := hr k
    obtain ⟨_ | _, d⟩ := k <;> simp [legSpan] at this
    exacts [⟨h₀.trans this.1, this.2⟩, ⟨this.1, this.2.trans h₁⟩]
  · have := hedge k
    cases hk : k.1 == bent k <;> simp [hk] at this ⊢ <;> rw [this]
    exacts [hq, hp]
  · have h₁ := S.turn_level k hk
    have h₂ := hturn k hk
    cases h : k.1 <;> simp [h] at h₁ ⊢
    exacts [⟨h₂.1, h₁.2⟩, ⟨h₁.1, h₂.2⟩]
  · rcases S.covered r' s hs (hIcc hm) with h | ⟨k, hk, hks⟩
    · exact Or.inl h
    · refine Or.inr ⟨k, hk, ?_⟩
      by_contra hn
      exact hout k s hks hn (hk ▸ hIcc hm)

end FurtherProofs.Orbifold

end
