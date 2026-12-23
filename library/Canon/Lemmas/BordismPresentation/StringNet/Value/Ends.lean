import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut

/-!
# The arrangement of the legs at a cut is unique

A line through the interior of a piece has just two points on the frontier.  So the legs in the
rule for cuts are arranged in one way only: the lower side from the upper end to the lower one,
the upper side back, and the line upwards.

## Main results

* `BordismPresentation.StringNets.IsCutLegs.of_isCcwList`: the order seen from one point suffices.
* `BordismPresentation.StringNets.IsCutLegs.eq`: the arrangement is unique.
* `BordismPresentation.StringNets.IsCutLegs.neg`: the line read in the opposite direction.
-/

namespace BordismPresentation.StringNets

open Set
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate

universe u

variable {C : Type u}
  {Q : Set ℂ} {n : ℂ} {b : ℝ} {V X W V' X' W' : List (Leg C)}

/-- A frontier point of the line is one of its two ends. -/
theorem IsMarkedLine.eq_or_eq {m s t : ℂ} (hQ : IsPiece Q) (H : IsMarkedLine Q n b m s t) {z : ℂ}
    (hz : z ∈ frontier Q) (hzb : (conj n * z).re = b) : z = s ∨ z = t := by
  have hn : conj n ≠ 0 := by simpa using H.ne_zero
  have main : ∀ e ∈ frontier Q, (conj n * e).re = b →
      0 < ((conj n * z).im - (conj n * m).im) * ((conj n * e).im - (conj n * m).im) → z = e := by
    intro e he heb hpos
    refine eq_of_sameRay hQ.convex H.mem_interior hz he ?_
    set p := (conj n * z).im - (conj n * m).im
    set q := (conj n * e).im - (conj n * m).im
    have hp : p ≠ 0 := (mul_ne_zero_iff.1 hpos.ne').1
    have heq : e - m = (q / p) • (z - m) := by
      refine mul_left_cancel₀ hn ?_
      rw [Complex.real_smul, mul_left_comm]
      apply Complex.ext <;>
        simp only [mul_sub, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re,
          Complex.sub_im, hzb, heb, H.mem_line]
      · ring
      · field_simp
        simp only [p, q]
    rw [heq]
    refine SameRay.sameRay_nonneg_smul_right _ ?_
    rw [show q / p = p * q / (p * p) by field_simp]
    exact div_nonneg hpos.le (mul_self_nonneg p)
  have hne : (conj n * z).im ≠ (conj n * m).im := fun e => hz.2
    (mul_left_cancel₀ hn (Complex.ext (hzb.trans H.mem_line.symm) e) ▸ H.mem_interior)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact .inr (main t H.lower_mem H.lower_line (by nlinarith [H.lower_lt]))
  · exact .inl (main s H.upper_mem H.upper_line (by nlinarith [H.lt_upper]))

/-- The ends in the order condition are those of the line. -/
theorem IsMarkedLine.eq_ends {m s t s' t' : ℂ} (hQ : IsPiece Q) (H : IsMarkedLine Q n b m s t)
    (hs : s' ∈ frontier Q) (ht : t' ∈ frontier Q) (hsb : (conj n * s').re = b)
    (htb : (conj n * t').re = b) (hts : (conj n * t').im < (conj n * s').im) :
    s' = s ∧ t' = t := by
  have := H.lower_lt.trans H.lt_upper
  rcases H.eq_or_eq hQ hs hsb with rfl | rfl <;> rcases H.eq_or_eq hQ ht htb with rfl | rfl
  · exact absurd hts (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · linarith
  · exact absurd hts (lt_irrefl _)

/-- The rule's order condition from the order seen from one interior point. -/
theorem IsCutLegs.of_isCcwList (hQ : IsPiece Q) (hn : n ≠ 0) {z s t : ℂ} (hz : z ∈ interior Q)
    (hs : s ∈ frontier Q) (ht : t ∈ frontier Q) (hsb : (conj n * s).re = b)
    (htb : (conj n * t).re = b) (hts : (conj n * t).im < (conj n * s).im)
    (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q ∧ (conj n * x.point).re ≠ b)
    (hasc : X.Pairwise fun x y => (conj n * x.point).im < (conj n * y.point).im)
    (hord : IsCcwList z id (s :: (V.map Leg.point ++ t :: W.map Leg.point))) :
    IsCutLegs Q n b V X W := by
  refine ⟨hn, hX, fun x hx => (hfr x hx).2, hasc, z, hz, s, hs, t, ht, hsb, htb, hts,
    List.pairwise_map.2 ((List.triplewise_cons.1 hord).1.imp_of_mem fun {x y} hx hy h => ?_)⟩
  have hmem : ∀ w ∈ V.map Leg.point ++ t :: W.map Leg.point,
      ¬ SameRay ℝ (s - z) (w - z) := by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩
    · exact not_sameRay hQ.convex hz hs (hfr x (List.mem_append_left _ hx)).1
        fun e => (hfr x (List.mem_append_left _ hx)).2 (e ▸ hsb)
    · exact not_sameRay hQ.convex hz hs ht fun e => hts.ne (e ▸ rfl)
    · exact not_sameRay hQ.convex hz hs (hfr x (List.mem_append_right _ hx)).1
        fun e => (hfr x (List.mem_append_right _ hx)).2 (e ▸ hsb)
  exact (key_lt_iff (hmem x hx) (hmem y hy)).2 h

/-- Seen from every interior point, the legs follow each other from the upper end over the lower
side to the lower end and back. -/
theorem IsCutLegs.isCcwList (hQ : IsPiece Q) (hc : IsCutLegs Q n b V X W)
    (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q) (hnd : ((V ++ W).map Leg.point).Nodup) {m s t : ℂ}
    (H : IsMarkedLine Q n b m s t) {z : ℂ} (hz : z ∈ interior Q) :
    IsCcwList z id (s :: (V.map Leg.point ++ t :: W.map Leg.point)) := by
  obtain ⟨m', hm', s', hs', t', ht', hsb, htb, hts, hkeys⟩ := hc.order
  obtain ⟨rfl, rfl⟩ := H.eq_ends hQ hs' ht' hsb htb hts
  have hoff : ∀ w ∈ (V ++ W).map Leg.point, w ∈ frontier Q ∧ (conj n * w).re ≠ b :=
    List.forall_mem_map.2 fun x hx => ⟨hfr x hx, hc.off_line x hx⟩
  have hall : ∀ w ∈ V.map Leg.point ++ t' :: W.map Leg.point,
      w ∈ frontier Q ∧ s' ≠ w := by
    intro w hw
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | hw
    · obtain ⟨h1, h2⟩ := hoff w (by rw [List.map_append]; exact List.mem_append_left _ hw)
      exact ⟨h1, fun e => h2 (e ▸ hsb)⟩
    · exact ⟨ht', H.ne⟩
    · obtain ⟨h1, h2⟩ := hoff w (by rw [List.map_append]; exact List.mem_append_right _ hw)
      exact ⟨h1, fun e => h2 (e ▸ hsb)⟩
  have hlist : IsCcwList m' id (s' :: (V.map Leg.point ++ t' :: W.map Leg.point)) :=
    IsCcwList.of_pairwise ((List.pairwise_map.1 hkeys).imp_of_mem fun {x y} hx hy hxy =>
      (key_lt_iff (not_sameRay hQ.convex hm' hs' (hall x hx).1 (hall x hx).2)
        (not_sameRay hQ.convex hm' hs' (hall y hy).1 (hall y hy).2)).1 hxy)
  refine hlist.of_interior hQ.convex hm' hz ?_ ?_
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hs'
    · exact (hall w hw).1
  · rw [List.map_id, List.nodup_cons]
    refine ⟨fun h => (hall s' h).2 rfl, List.nodup_middle.2 (List.nodup_cons.2 ⟨fun h => ?_, ?_⟩)⟩
    · exact (hoff t' (by rwa [List.map_append])).2 htb
    · rwa [← List.map_append]

/-- **The arrangement of the legs at a cut is unique.** -/
theorem IsCutLegs.eq (hQ : IsPiece Q) (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hc : IsCutLegs Q n b V X W) (hc' : IsCutLegs Q n b V' X' W')
    (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q) (hnd : ((V ++ W).map Leg.point).Nodup)
    (hV : V.Perm V') (hXp : X.Perm X') (hW : W.Perm W') :
    V = V' ∧ X = X' ∧ W = W' := by
  obtain ⟨m, s, t, H⟩ := exists_markedLine hQ hc.ne_zero hl
  have hp : ((V ++ W).map Leg.point).Perm ((V' ++ W').map Leg.point) := (hV.append hW).map _
  have h1 := (List.triplewise_cons.1 (hc.isCcwList hQ hfr hnd H H.mem_interior)).1
  have h2 := (List.triplewise_cons.1 (hc'.isCcwList hQ
    (fun x hx => hfr x ((hV.append hW).mem_iff.2 hx)) (hp.nodup_iff.1 hnd) H H.mem_interior)).1
  have heq : V.map Leg.point ++ t :: W.map Leg.point =
      V'.map Leg.point ++ t :: W'.map Leg.point :=
    List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => absurd hyx hxy.asymm) h1 h2
      ((hV.map _).append ((hW.map _).cons t))
  have htV : ∀ {A : List (Leg C)}, (∀ x ∈ A, (conj n * x.point).re ≠ b) →
      t ∉ A.map Leg.point := fun {A} hA ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact hA x hx H.lower_line
  have hlen : (V.map Leg.point).length = (V'.map Leg.point).length := by
    rw [List.length_map, List.length_map, hV.length_eq]
  obtain ⟨e1, e2⟩ := List.append_inj heq hlen
  have inj : ∀ x ∈ V ++ W, ∀ y ∈ V ++ W, x.point = y.point → x = y := fun x hx y hy =>
    List.inj_on_of_nodup_map hnd hx hy
  have same : ∀ {A A' : List (Leg C)}, A.map Leg.point = A'.map Leg.point →
      (∀ x ∈ A, x ∈ V ++ W) → (∀ x ∈ A', x ∈ V ++ W) → A = A' := by
    intro A A' e hA hA'
    refine List.ext_getElem (by simpa using congrArg List.length e) fun i hi hi' => ?_
    refine inj _ (hA _ (List.getElem_mem hi)) _ (hA' _ (List.getElem_mem hi')) ?_
    have := List.getElem_of_eq e (i := i) (by simpa using hi)
    simpa using this
  refine ⟨same e1 (fun x hx => List.mem_append_left _ hx)
    (fun x hx => List.mem_append_left _ (hV.mem_iff.2 hx)), ?_,
    same (List.cons.inj e2).2 (fun x hx => List.mem_append_right _ hx)
      (fun x hx => List.mem_append_right _ (hW.mem_iff.2 hx))⟩
  exact List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => absurd hyx hxy.not_gt) hc.ascending
    hc'.ascending hXp

/-- The same cut read in the opposite direction. -/
theorem IsCutLegs.neg (hQ : IsPiece Q) (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hc : IsCutLegs Q n b V X W) (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q)
    (hnd : ((V ++ W).map Leg.point).Nodup) :
    IsCutLegs Q (-n) (-b) W (revFlip flipLeg X) V := by
  obtain ⟨m, s, t, H⟩ := exists_markedLine hQ hc.ne_zero hl
  have neg : ∀ z : ℂ, conj (-n) * z = -(conj n * z) := fun z => by simp
  have := H.lower_lt.trans H.lt_upper
  refine IsCutLegs.of_isCcwList hQ (neg_ne_zero.2 hc.ne_zero) H.mem_interior H.lower_mem
    H.upper_mem (by rw [neg, Complex.neg_re, H.lower_line])
    (by rw [neg, Complex.neg_re, H.upper_line]) (by simp only [neg, Complex.neg_im]; linarith)
    (fun x hx => ?_) (fun x hx => ?_) ?_ ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    exact ⟨(hc.interior_line y hy).1, by rw [neg, Complex.neg_re, (hc.interior_line y hy).2]⟩
  · have hx' : x ∈ V ++ W := (List.perm_append_comm.mem_iff).1 hx
    exact ⟨hfr x hx', by rw [neg, Complex.neg_re, neg_inj.ne]; exact hc.off_line x hx'⟩
  · rw [revFlip, List.pairwise_reverse, List.pairwise_map]
    exact hc.ascending.imp fun {x y} h => by
      simpa [neg, flipLeg, -Complex.mul_im] using h
  · exact IsCcwList.append_comm (U := s :: V.map Leg.point) (V := t :: W.map Leg.point)
      (hc.isCcwList hQ hfr hnd H H.mem_interior)

end BordismPresentation.StringNets
