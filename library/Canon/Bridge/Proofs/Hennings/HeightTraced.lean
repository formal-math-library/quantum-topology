/-
The sweep of the events of the height is a diagram of the link.
-/
import Canon.Bridge.Proofs.Hennings.HeightSweep
import Canon.Bridge.Proofs.Hennings.SweepTrace

/-!
# The diagram of a swept link

The middles of the edges and the points of the events trace the word of the sweep along the
link, so the word is a diagram of the link.

## Main results

* `Canon.Link.HeightEvents.exists_isProjectionOf`: the diagram of the sweep and the link.
-/

noncomputable section

open Set

namespace Canon

open BeadCalculus.Sweep SlicedTangle

namespace Link

namespace HeightEvents

variable {K : Link} {N : Fin K.numComponents → ℕ} (E : K.HeightEvents N)

/-- Congruent parameters of double points go together. -/
lemma isDoublePoint_congr {i j : Fin K.numComponents} {s u : ℝ}
    (h : K.curve i s = K.curve j u) (hd : K.IsDoublePoint (i, s)) : K.IsDoublePoint (j, u) := by
  obtain ⟨rfl, z, rfl⟩ := K.eq_imp _ _ _ _ h
  rwa [K.isDoublePoint_iff_of_eq_add_int]

/-- Congruent parameters have one velocity of the shadow. -/
lemma deriv_shadow_congr {i j : Fin K.numComponents} {s u : ℝ} (h : K.curve i s = K.curve j u) :
    deriv (K.shadow i) s = (deriv (K.abscissa j) u, deriv (K.ordinate j) u) := by
  obtain ⟨rfl, z, rfl⟩ := K.eq_imp _ _ _ _ h
  rw [← K.deriv_shadow_eq, K.deriv_shadow_add_int]

/-- Branches directed upwards turn anticlockwise from the greater slope to the smaller. -/
lemma turnsLeft_of_slope_lt (hK : K.IsHeightGeneric) {p q : Ev N} (hne : q ≠ p)
    (h : E.point q = E.point p)
    (hs : K.slopeAt q.1 (E.time q) < K.slopeAt p.1 (E.time p)) :
    K.TurnsLeft (E.up p) (E.up q) (K.curve p.1 (E.time p)) (K.curve q.1 (E.time q)) := by
  intro i u j w hu hw
  rw [deriv_shadow_congr hu, deriv_shadow_congr hw, planeCross]
  have hdp := E.isDoublePoint_of_point_eq hne h
  have hdq := E.isDoublePoint_of_point_eq hne.symm h.symm
  have h0p : deriv (K.ordinate p.1) (E.time p) ≠ 0 := fun h' => hK.not_double _ _ h' hdp
  have h0q : deriv (K.ordinate q.1) (E.time q) ≠ 0 := fun h' => hK.not_double _ _ h' hdq
  have hp := (E.up_double hK hdp).1
  have hq := (E.up_double hK hdq).1
  rw [slopeAt, slopeAt] at hs
  set a := deriv (K.abscissa p.1) (E.time p)
  set b := deriv (K.ordinate p.1) (E.time p)
  set c := deriv (K.abscissa q.1) (E.time q)
  set d := deriv (K.ordinate q.1) (E.time q)
  have hsub : 0 < a / b - c / d := sub_pos.2 hs
  have hkey : a * d - b * c = (a / b - c / d) * (b * d) := by
    rw [div_sub_div a c h0p h0q, div_mul_cancel₀ _ (mul_ne_zero h0p h0q)]
  cases hbp : E.up p <;> cases hbq : E.up q <;> rw [hbp] at hp <;> rw [hbq] at hq <;>
    simp only [Bool.false_eq_true, false_iff, true_iff, not_lt, reduceIte] at hp hq ⊢
  · rw [hkey]
    exact mul_pos hsub (mul_pos_of_neg_of_neg (lt_of_le_of_ne hp h0p) (lt_of_le_of_ne hq h0q))
  · rw [hkey]
    exact mul_neg_of_pos_of_neg hsub (mul_neg_of_neg_of_pos (lt_of_le_of_ne hp h0p) hq)
  · rw [hkey]
    exact mul_neg_of_pos_of_neg hsub (mul_neg_of_pos_of_neg hp (lt_of_le_of_ne hq h0q))
  · rw [hkey]
    exact mul_pos hsub (mul_pos hp hq)

variable {m : ℕ} {cr : Fin m → ℝ × ℝ}

/-- The word of a sweep of all events, with its colours forgotten, draws the link. -/
theorem exists_isProjectionOf (hK : K.IsHeightGeneric) (hinj : Function.Injective cr)
    (hcr : ∀ p, (∃ c, cr c = p) ↔ ∃ e, E.point e = p ∧ K.IsDoublePoint (e.1, E.time e))
    (hN : ∀ i, 0 < N i)
    {w : List (Slice (Fin K.numComponents) (NoCoupon (Fin K.numComponents)))}
    (h : Steps (E.picture cr) w [] Finset.univ Finset.univ) :
    ((⟨w, h.isPath⟩ : SlicedTangle (Fin K.numComponents) (NoCoupon (Fin K.numComponents)) [] []
      ).colourStrands (fun _ => ()) :
        SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram.IsProjectionOf K := by
  let mid : Ev N → EuclideanSpace ℝ (Fin 3) := fun e => K.curve e.1 (E.middle e)
  let pt : Ev N → EuclideanSpace ℝ (Fin 3) := fun e => K.curve e.1 (E.time e)
  have hfree : ∀ e : Ev N, ∀ u ∈ Ioo (E.time e) (E.next e), ¬ K.IsDoublePoint (e.1, u) :=
    fun e u hu hd => E.not_isEvent e u hu (.inl hd)
  have hfirst : ∀ e : Ev N, ∃ z : ℤ, K.curve e.1 (E.next e) = pt (succEv e) ∧
      E.next e = E.time (succEv e) + z ∧
      K.curve e.1 (E.middle (succEv e) + z) = mid (succEv e) := fun e => by
    obtain ⟨z, hz⟩ := E.next_eq e
    exact ⟨z, by rw [hz, K.curve_add_int]; rfl, hz, by rw [K.curve_add_int]; rfl⟩
  have hbefore : ∀ e : Ev N, ∀ u ∈ Ioo (E.middle e) (E.next e), ¬ K.IsDoublePoint (e.1, u) :=
    fun e u hu => hfree e u ⟨(E.middle_mem e).1.trans hu.1, hu.2⟩
  have hafter : ∀ (e : Ev N) (z : ℤ), ∀ u ∈ Ioo (E.time (succEv e) + z)
      (E.middle (succEv e) + z), ¬ K.IsDoublePoint (e.1, u) := fun e z u hu => by
    rw [show u = (u - z) + (z : ℤ) by ring, K.isDoublePoint_iff_of_eq_add_int]
    exact hfree (succEv e) _
      ⟨by linarith [hu.1], by linarith [hu.2, (E.middle_mem (succEv e)).2]⟩
  refine h.isProjectionOf (K := K) (mid := mid) (pt := pt) hN rfl hK.isGeneric.immersed
    (fun e i u hu hd => hfree e _ (E.middle_mem e) (isDoublePoint_congr hu hd)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro e e' he
    obtain ⟨hi, z, hz⟩ := K.eq_imp _ _ _ _ he
    exact E.eq_of_congr hi.symm (E.middle_mem e) (E.middle_mem e')
      (z := -z) (by push_cast; linarith)
  · intro e hk
    have hnd := (E.kind_eq_none_iff hcr _).1 hk
    obtain ⟨z, h1, h2, h3⟩ := hfirst e
    refine ⟨e.1, E.middle e, E.middle (succEv e) + z, ?_, rfl, h3, fun u hu => ?_⟩
    · linarith [(E.middle_mem e).2, (E.middle_mem (succEv e)).1]
    rcases lt_trichotomy u (E.next e) with h' | h' | h'
    · exact hbefore e u ⟨hu.1, h'⟩
    · rw [h', h2, K.isDoublePoint_iff_of_eq_add_int]
      exact hnd
    · exact hafter e z u ⟨by rw [← h2]; exact h', hu.2⟩
  · intro e _
    obtain ⟨z, h1, h2, h3⟩ := hfirst e
    refine ⟨⟨e.1, E.middle e, E.next e, (E.middle_mem e).2, rfl, h1, hbefore e⟩,
      e.1, E.next e, E.middle (succEv e) + z, ?_, h1, h3, fun u hu => ?_⟩
    · linarith [(E.middle_mem (succEv e)).1]
    · exact hafter e z u ⟨by rw [← h2]; exact hu.1, hu.2⟩
  · intro p q c hp hq
    obtain ⟨hcp, hop⟩ := E.point_of_kind hp
    obtain ⟨hcq, hoq⟩ := E.point_of_kind hq
    have hne : q ≠ p := fun e => by
      rw [e, hp] at hq
      simp at hq
    have hqp : E.point q = E.point p := hcq.symm.trans hcp
    obtain ⟨hov, hov'⟩ := E.over_eq hK hne hqp
    refine ⟨hqp.symm, ?_, ?_⟩
    · cases hl : (E.picture cr).leftOver c
      · rw [hl] at hoq
        exact ((E.over_eq hK hne.symm hqp.symm).1).1 hoq.symm
      · rw [hl] at hop
        exact hov.1 hop.symm
    · rcases lt_or_gt_of_ne (E.slope_ne hK hne hqp) with hlt | hlt
      · exact E.turnsLeft_of_slope_lt hK hne hqp hlt
      · have := E.leftOver_eq hK hcq.symm.symm hne.symm hqp.symm hlt
        rw [← hoq] at this
        exact absurd this (by cases (E.picture cr).leftOver c <;> simp)
  · intro p q c c' o o' hp hq he
    exact hinj ((E.point_of_kind hp).1.trans (he.trans (E.point_of_kind hq).1.symm))
  · intro i u hd
    obtain ⟨e, rfl, z, rfl⟩ := E.exists_time i u (.inl hd)
    rw [K.isDoublePoint_iff_of_eq_add_int] at hd
    exact ⟨e, fun hk => (E.kind_eq_none_iff hcr e).1 hk hd, K.curve_add_int _ _ _⟩

end HeightEvents

end Link

end Canon

end
