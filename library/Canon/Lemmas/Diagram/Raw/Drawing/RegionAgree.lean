/-
The regions of two drawings whose curves agree outside a compact set.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.RegionMap

/-!
# Regions across a change in a compact set

Two drawings with the same curves, in the same parameters, outside a compact set that does not
separate the plane and meets the first drawing in a connected set.  The regions of the first go to
those of the second: the winding numbers at a point outside the set are carried to those at the
same point.

## Main results

* `Diagram.RawPD.ComplexDrawing.PartData.curve_mem_partSet`: the parts cover the curves.
* `Diagram.RawPD.ComplexDrawing.PartData.eventually_eq_sideValue_of_isSimple`: the right side of a
  dart along a simple stretch of its curve.
* `Diagram.RawPD.ComplexDrawing.PartData.exists_regionMap_of_agree`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'}

theorem opp_out_edge {d : P.Dart} (hd : o.out d = true) : o.out (P.opp (P.edge d)) = true := by
  rw [o.out_opp, o.out_edge, hd]
  rfl

/-- The points of the curves near a point off a compact set have equal velocities when the
curves agree off the set. -/
theorem velocity_eq_of_agree {K : Set ℂ} (hK : IsClosed K) {i : Fin k} {i' : Fin k'}
    (hag : ∀ t, A.curve i t ∉ K → B.curve i' t = A.curve i t) {t : ℝ} (ht : A.curve i t ∉ K) :
    B.velocity i' t = A.velocity i t := by
  refine ((B.hasDerivAt i' t).congr_of_eventuallyEq ?_).unique (A.hasDerivAt i t)
  filter_upwards [(hK.isOpen_compl.preimage (A.continuous_curve i)).mem_nhds ht] with u hu
  exact (hag u hu).symm

namespace PartData

variable {ι ι' : Type} {L L' : ℕ} (M : A.PartData ι L) (M' : B.PartData ι' L')

/-- **The parts cover the curves**, when every curve is free or carries a dart. -/
theorem curve_mem_partSet (hcov : ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, M.free j = i) (i : Fin k)
    (t : ℝ) : ∃ p, A.curve i t ∈ M.partSet p := by
  obtain ⟨d₀, rfl⟩ | ⟨j, rfl⟩ := hcov i
  swap
  · exact ⟨.inr j, t, rfl⟩
  obtain ⟨d, hd, hc, hp⟩ : ∃ d, o.out d = true ∧ A.comp d = A.comp d₀ ∧ A.par d = A.par d₀ := by
    by_cases h : o.out d₀ = true
    · exact ⟨d₀, h, rfl, rfl⟩
    · exact ⟨P.opp d₀, by rw [o.out_opp]; simp [h], A.comp_opp _, A.par_opp _⟩
  let next : P.Dart → P.Dart := fun e => P.opp (P.edge e)
  let D : ℕ → P.Dart := fun n => next^[n] d
  let S : ℕ → ℝ := fun n => A.par d + ∑ m ∈ Finset.range n, A.step (D m)
  have hD : ∀ n, o.out (D n) = true := fun n => by
    induction n with
    | zero => exact hd
    | succ n ih =>
      show o.out (next^[n + 1] d) = true
      rw [Function.iterate_succ_apply']
      exact opp_out_edge ih
  have hS : ∀ n, SameParam (A.comp (D n)) (A.comp d) (A.par (D n)) (S n) := fun n => by
    induction n with
    | zero => exact ⟨rfl, 0, by simp [D, S]⟩
    | succ n ih =>
      have h := A.sameParam_edge (D n) (hD n)
      have e : D (n + 1) = P.opp (P.edge (D n)) := Function.iterate_succ_apply' _ _ _
      rw [e, A.comp_opp, A.par_opp]
      obtain ⟨m, hm⟩ := h.2
      obtain ⟨l, hl⟩ := ih.2
      refine ⟨h.1.trans ih.1, m + l, ?_⟩
      simp only [S, Finset.sum_range_succ]
      push_cast
      simp only [S] at hl
      linarith
  obtain ⟨e₀, he₀, hmin⟩ := (Finset.univ.filter fun e : P.Dart => o.out e = true).exists_min_image
    A.step ⟨d, by simp [hd]⟩
  have hgrow : ∀ n : ℕ, A.par d + n * A.step e₀ ≤ S n := fun n => by
    have : (n : ℝ) * A.step e₀ ≤ ∑ m ∈ Finset.range n, A.step (D m) := by
      simpa using Finset.card_nsmul_le_sum (Finset.range n) (fun m => A.step (D m)) (A.step e₀)
        fun m _ => hmin _ (by simp [hD m])
    simp only [S]
    linarith
  have hpos : 0 < A.step e₀ := A.step_pos _ (Finset.mem_filter.1 he₀).2
  -- shift the parameter past the first dart
  obtain ⟨q, hq⟩ := exists_int_gt ((A.par d - t) / (2 * Real.pi))
  set u := t + q * (2 * Real.pi)
  have hu : A.par d ≤ u := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 hq
    simp only [u]; linarith
  have hex : ∃ n, u ≤ S n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - A.par d) / A.step e₀)
    exact ⟨n, by have := (div_lt_iff₀ hpos).1 hn; linarith [hgrow n]⟩
  have hu' : A.curve (A.comp d₀) t = A.curve (A.comp d) u := by
    rw [hc]
    exact ((A.periodic _).int_mul q t).symm
  rw [hu']
  obtain ⟨n, hn, hn'⟩ : ∃ n, S n ≤ u ∧ u ≤ S (n + 1) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ n, S n ≤ u := fun n => by
      induction n with
      | zero => simpa [S] using hu
      | succ n ih => exact (hno n ih).le
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - A.par d) / A.step e₀)
    have := (div_lt_iff₀ hpos).1 hn
    linarith [hgrow n, hlt n]
  refine ⟨.inl (M.piece (D n).1), ?_⟩
  obtain ⟨hcn, l, hl⟩ := hS n
  have hcurve : A.curve (A.comp d) u = A.curve (A.comp (D n)) (A.par (D n) + (u - S n)) :=
    A.curve_eq_of_sameParam ⟨hcn.symm, -l, by push_cast; linarith⟩
  rw [hcurve]
  have hmem := curve_mem_pieceSet (A := A) M.isPieceMap (D n) (τ := u - S n) ?_
  · show A.curve _ _ ∈ A.pieceSet M.piece _
    simpa [o.sgn_of_out (hD n)] using hmem
  · have : S (n + 1) = S n + A.step (D n) := by simp [S, Finset.sum_range_succ, add_assoc]
    rw [len, if_pos (hD n)]
    exact ⟨by linarith, by linarith⟩

variable [DecidableEq ι]

/-- **The right side of a dart along a simple stretch.** -/
theorem eventually_eq_sideValue_of_isSimple [Finite ι] (d : P.Dart) {θ Θ : ℝ}
    (hθ : θ ∈ Ioo 0 Θ)
    (hs : ∀ u ∈ Ioo 0 Θ, A.IsSimple (A.comp d) (A.par d + o.sgn d * u)) {w : ℂ}
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ i, A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w ∉ M.partSet i) ∧
      (fun i => M.partWinding i (A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w)) =
        M.sideValue d := by
  set s : Set ℂ := {q | (∀ i, q ∉ M.partSet i) ∧ (fun i => M.partWinding i q) = M.sideValue d}
  have hcomp : ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ →
      ∀ x ∈ S, ∀ y ∈ S, x ∈ s → y ∈ s := by
    intro S hS hsub x hx y hy hxs
    have hdj : ∀ i, Disjoint S (M.partSet i) := fun i =>
      disjoint_left.2 fun q hq hq' => hsub hq (M.partSet_subset_support i hq')
    exact ⟨fun i h => (hdj i).le_bot ⟨hy, h⟩,
      (M.partWinding_eq_of_isPreconnected hS hdj hy hx).trans hxs.2⟩
  have hΘ : 0 < Θ := hθ.1.trans hθ.2
  have hlen := A.len_pos d
  set θ₀ := min (A.len d) Θ / 2
  have hθ₀ : θ₀ ∈ Ioo 0 (A.len d) ∧ θ₀ ∈ Ioo 0 Θ := by
    have : 0 < min (A.len d) Θ := lt_min hlen hΘ
    have := min_le_left (A.len d) Θ
    have := min_le_right (A.len d) Θ
    exact ⟨⟨by simp only [θ₀]; linarith, by simp only [θ₀]; linarith⟩,
      ⟨by simp only [θ₀]; linarith, by simp only [θ₀]; linarith⟩⟩
  set v := o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ₀)
  have hv : (v : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => by
    rcases o.sgn_eq_or d with h | h <;> rw [h] at h0 <;> norm_num at h0) (A.velocity_ne_zero _ _)
  have hw₀ : cross v (-(v * Complex.I)) < 0 := by
    rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
    exact Complex.normSq_pos.2 hv
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A.curve (A.comp d) (A.par d + o.sgn d * θ₀) + ε * (-(v * Complex.I)) ∈ s :=
    (M.eventually_partWinding_eq_sideValue hθ₀.1 hw₀).mono fun ε h => ⟨h.1, funext h.2⟩
  rw [cross_real_mul_left] at hw
  simp only [v, cross_real_mul_left] at hw₀
  rcases o.sgn_eq_or d with h1 | h1 <;> rw [h1] at hw hw₀ hs ⊢ <;> simp only [v, h1] at h0
  · refine eventually_mem_iff_of_simple (a := A.par d) (b := A.par d + Θ)
      (fun u hu => ?_) hcomp (σ := -1) (t' := A.par d + 1 * θ)
      ⟨by linarith [hθ₀.2.1], by linarith [hθ₀.2.2]⟩
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith) (by linarith) h0
    simpa using hs (u - A.par d) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · refine eventually_mem_iff_of_simple (a := A.par d - Θ) (b := A.par d)
      (fun u hu => ?_) hcomp (σ := 1) (t' := A.par d + -1 * θ)
      ⟨by linarith [hθ₀.2.2], by linarith [hθ₀.2.1]⟩
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (by linarith) (by linarith) h0
    simpa using hs (A.par d - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

variable [DecidableEq ι'] [Finite ι] [Finite ι']

open Classical in
/-- **The map of the regions across a change in a compact set.** -/
theorem exists_regionMap_of_agree {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    (hconn : IsPreconnected ((⋃ p, M.partSet p) ∩ K))
    (hcov : ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, M.free j = i) (e : Fin k ≃ Fin k')
    (hag : ∀ i t, A.curve i t ∉ K ∨ B.curve (e i) t ∉ K → B.curve (e i) t = A.curve i t) :
    ∃ g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ),
      g 0 = 0 ∧
      (∀ x, (∀ p, x ∉ M.partSet p) → x ∉ K → (∀ p, x ∉ M'.partSet p) ∧
        g (fun p => M.partWinding p x) = fun p => M'.partWinding p x) ∧
      (∀ d d', A.point d ∉ K → SameParam (B.comp d') (e (A.comp d)) (B.par d') (A.par d) →
        o'.out d' = o.out d → g (M.sideValue d) = M'.sideValue d') ∧
      ∀ j j', M'.free j' = e (M.free j) → (∀ t, A.curve (M.free j) t ∉ K) →
        g (M.innerValue j) = M'.innerValue j' ∧ g (M.outerValue j) = M'.outerValue j' ∧
        M'.loopSet j' = M.loopSet j ∧ B.curve (M'.free j') 0 = A.curve (M.free j) 0 ∧
        B.velocity (M'.free j') 0 = A.velocity (M.free j) 0 := by
  have hmaps : ∀ x, (∀ p, x ∉ M.partSet p) → x ∉ K → ∀ p, x ∉ M'.partSet p := by
    intro x hx hxK p hp
    obtain ⟨i', t, rfl⟩ := M'.partSet_subset_support p hp
    obtain ⟨i, rfl⟩ := e.surjective i'
    rw [hag i t (.inr hxK)] at hx
    obtain ⟨q, hq⟩ := M.curve_mem_partSet hcov i t
    exact hx q hq
  obtain ⟨g, hg⟩ := M.exists_valueMap M' hK hKc hconn id continuousOn_id hmaps
  have hspec : ∀ x, (∀ p, x ∉ M.partSet p) → x ∉ K → (∀ p, x ∉ M'.partSet p) ∧
      g (fun p => M.partWinding p x) = fun p => M'.partWinding p x :=
    fun x hx hxK => ⟨hmaps x hx hxK, hg x hx hxK⟩
  have hcl := hK.isClosed
  refine ⟨g, ?_, hspec, fun d d' hd hsame hout => ?_, fun j j' hj hoff => ?_⟩
  · have hfar : ∀ᶠ x in Bornology.cobounded ℂ, x ∉ K ∧ (∀ p, x ∉ M.partSet p) ∧
        (fun p => M.partWinding p x) = 0 ∧ (fun p => M'.partWinding p x) = 0 :=
      (show ∀ᶠ x in Bornology.cobounded ℂ, x ∉ K from hK.isBounded).and <|
          (eventually_all.2 fun p => (M.isPieceFamily.isCompact p).isBounded).and
        (((eventually_all.2 fun p => M.isPieceFamily.eventually_eq_zero p).mono
          fun x hx => funext hx).and
        ((eventually_all.2 fun p => M'.isPieceFamily.eventually_eq_zero p).mono
          fun x hx => funext hx))
    obtain ⟨x, hxK, hx, h0, h0'⟩ := hfar.exists
    have := hg x hx hxK
    rw [h0] at this
    exact this.trans h0'
  · -- a point next to the dart outside the set
    set i := A.comp d
    set s := o.sgn d
    have hs' : o'.sgn d' = s := by simp only [s, Orientation.sgn, hout]
    have hcont : ContinuousAt (fun θ : ℝ => A.curve i (A.par d + s * θ)) 0 :=
      ((A.continuous_curve i).comp (by fun_prop)).continuousAt
    obtain ⟨θ, ⟨⟨hθ, hθ'⟩, hθK⟩⟩ : ∃ θ, (θ ∈ Ioo 0 (A.len d) ∧ θ ∈ Ioo 0 (B.len d')) ∧
        A.curve i (A.par d + s * θ) ∉ K := by
      have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 (A.len d) ∧ θ ∈ Ioo 0 (B.len d') :=
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (A.len_pos d)) fun _ h => h).and
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT (B.len_pos d')) fun _ h => h)
      exact (h1.and (nhdsWithin_le_nhds (hcont.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds (by simp only [mul_zero, add_zero]; exact hd))))).exists
    set t := A.par d + s * θ
    have hsp : SameParam (B.comp d') (e i) (B.par d' + o'.sgn d' * θ) t := by
      obtain ⟨hc, m, hm⟩ := hsame
      exact ⟨hc, m, by rw [hs']; linarith⟩
    set v : ℂ := s * A.velocity i t
    have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => by
      rcases o.sgn_eq_or d with h | h <;> simp only [s, h] at h0 <;> norm_num at h0)
      (A.velocity_ne_zero _ _)
    have hw : cross v (-(v * Complex.I)) < 0 := by
      rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
      exact Complex.normSq_pos.2 hv
    have hcurve : B.curve (B.comp d') (B.par d' + o'.sgn d' * θ) = A.curve i t :=
      (B.curve_eq_of_sameParam hsp).trans (hag i t (.inl hθK))
    have hw' : cross (o'.sgn d' * B.velocity (B.comp d') (B.par d' + o'.sgn d' * θ))
        (-(v * Complex.I)) < 0 := by
      rw [B.velocity_eq_of_sameParam hsp, hs',
        velocity_eq_of_agree hcl (fun u hu => hag i u (.inl hu)) hθK]
      exact hw
    have hK' : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * (-(v * Complex.I)) ∉ K :=
      ((by fun_prop : Continuous fun ε : ℝ => A.curve i t + ε * (-(v * Complex.I))).tendsto'
        0 _ (by simp)).mono_left nhdsWithin_le_nhds |>.eventually
        (hcl.isOpen_compl.mem_nhds hθK)
    obtain ⟨ε, ⟨hoff, hA⟩, ⟨-, hB⟩, hεK⟩ := ((M.eventually_partWinding_eq_sideValue hθ hw).and
      ((M'.eventually_partWinding_eq_sideValue hθ' hw').and hK')).exists
    rw [hcurve] at hB
    rw [← funext hA, ← funext hB]
    exact hg _ hoff hεK
  · have hloop : M'.loopSet j' = M.loopSet j := by
      unfold loopSet
      rw [hj]
      exact congrArg range (funext fun t => hag _ t (.inl (hoff t)))
    have hpt : ∀ t, B.curve (M'.free j') t = A.curve (M.free j) t := fun t => by
      rw [hj]; exact hag _ t (.inl (hoff t))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (((M.eventually_nhds_partWinding_eq_ite j 0).and (hcl.isOpen_compl.eventually_mem
          (hoff 0))).and
        (hpt 0 ▸ M'.eventually_nhds_partWinding_eq_ite j' 0))
    refine ⟨?_, ?_, hloop, hpt 0, by
      rw [hj]; exact velocity_eq_of_agree hcl (fun u hu => hag _ u (.inl hu)) (hoff 0)⟩
    · obtain ⟨q, hd, hin, hoffq, hv⟩ := M.exists_dist_lt_partWinding_eq_innerValue j 0 hδ
      obtain ⟨⟨-, hqK⟩, hB⟩ := hball hd
      rw [← funext hv, hg q hoffq hqK]
      exact (hB (hmaps q hoffq hqK)).trans (if_pos (hloop ▸ hin))
    · obtain ⟨q, hd, hout', hoffq, hv⟩ := M.exists_dist_lt_partWinding_eq_outerValue j 0 hδ
      obtain ⟨⟨-, hqK⟩, hB⟩ := hball hd
      rw [← funext hv, hg q hoffq hqK]
      exact (hB (hmaps q hoffq hqK)).trans (if_neg fun h =>
        (Jordan.disjoint_inside_outside _).le_bot ⟨hloop ▸ h, hout'⟩)

end PartData

end Diagram.RawPD.ComplexDrawing

end
