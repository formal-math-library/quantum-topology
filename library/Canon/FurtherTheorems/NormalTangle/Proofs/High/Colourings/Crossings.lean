/-
Colourings of crossings.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Blackboard

/-!
# The colourings of a crossing

A crossing consists of two rising arcs that change places, so its colourings exchange the two
colours.

## Main results

* `FieldTheoryResults.FramedCurves.numColourings_of_isCrossing`
-/

open Matrix hiding row
open Set Function
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

/-- A continuous function of period one takes a value twice in a period. -/
theorem exists_eq_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, ∃ t' ∈ Ico (0 : ℝ) 1, t ≠ t' ∧ f t = f t' := by
  have hg : Continuous fun t => f (t + 1 / 2) - f t := by fun_prop
  have h1 : f (1 / 2 + 1 / 2) - f (1 / 2) = -(f (0 + 1 / 2) - f 0) := by
    have h := hp 0
    rw [zero_add] at h
    rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, h, zero_add, neg_sub]
  obtain ⟨t, ht, h0⟩ : ∃ t ∈ Ico (0 : ℝ) (1 / 2), f (t + 1 / 2) - f t = 0 := by
    by_cases h0 : f (0 + 1 / 2) - f 0 = 0
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, h0⟩
    have h2 : (0 : ℝ) ∈ uIcc (f (0 + 1 / 2) - f 0) (f (1 / 2 + 1 / 2) - f (1 / 2)) := by
      rw [h1, mem_uIcc]
      rcases le_total 0 (f (0 + 1 / 2) - f 0) with h | h
      · exact .inr ⟨neg_nonpos.2 h, h⟩
      · exact .inl ⟨h, neg_nonneg.2 h⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc hg.continuousOn h2
    rw [uIcc_of_le (by norm_num)] at ht
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, ht'⟩
    rintro rfl
    exact h0 (neg_eq_zero.1 (h1.symm.trans ht'))
  exact ⟨t + 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, t, ⟨ht.1, by linarith [ht.2]⟩,
    by simp, sub_eq_zero.1 h0⟩

variable {k : ℕ} {S : Type*} [MulAction ℤˣ S]

/-- A curve in the union of two disjoint graphs over the height runs in one of them. -/
theorem exists_eq_comp_height {p q γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))} (hp : Continuous p)
    (hq : Continuous q) (hpq : ∀ t, p t height = t ∧ q t height = t) (hne : ∀ t, p t ≠ q t)
    (hγ : Continuous γ) (h : ∀ t, γ t ∈ range p ∪ range q) :
    (∀ t, γ t = p (γ t height)) ∨ ∀ t, γ t = q (γ t height) := by
  have hh : Continuous fun t => γ t height := by fun_prop
  have h1 : IsClosed {t | γ t = p (γ t height)} := isClosed_eq hγ (hp.comp hh)
  have h2 : IsClosed {t | γ t = q (γ t height)} := isClosed_eq hγ (hq.comp hh)
  have h3 : ∀ t, γ t = p (γ t height) ∨ γ t = q (γ t height) := fun t => by
    rcases h t with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact .inl (by rw [← hs, (hpq s).1])
    · exact .inr (by rw [← hs, (hpq s).2])
  have h4 : {t | γ t = p (γ t height)} = {t | γ t = q (γ t height)}ᶜ := by
    ext t
    exact ⟨fun h h' => hne _ (h.symm.trans h'), fun h => (h3 t).resolve_right h⟩
  have h5 : IsClopen {t | γ t = p (γ t height)} := ⟨h1, h4 ▸ h2.isOpen_compl⟩
  rcases isClopen_iff.1 h5 with h6 | h6
  · exact .inr fun t => (h3 t).resolve_left fun h => (Set.ext_iff.1 h6 t).1 h
  · exact .inl fun t => (Set.ext_iff.1 h6 t).2 trivial

open Classical in
/-- **Crossings.**  A crossing exchanges the colours. -/
theorem numColourings_of_isCrossing {s t : Bool} {M : FramedCurves k [s, t] [t, s]}
    (h : M.IsCrossing) (x x' : S) (y : List S) :
    numColourings M [x, x'] y = if y = [x', x] then 1 else 0 := by
  by_cases hy : y.length = 2
  swap
  · rw [if_neg (by rintro rfl; exact hy rfl)]
    refine Nat.card_eq_zero.2 (.inl ⟨fun c => hy ?_⟩)
    have h1 := congrArg List.length (isRow_top M).map_eq
    rw [List.length_map, List.length_map] at h1
    rw [← c.2.2, List.length_map, h1]
    rfl
  obtain ⟨y₀, y₁, rfl⟩ := List.length_eq_two.1 hy
  obtain ⟨P, p, q, e, ω, hP, hS⟩ := exists_isScheme M
  obtain ⟨hM, u, v, j, hcar, hu, hv, hh, h0, h1, hover⟩ := h
  have hne : ∀ t, u t ≠ v t := fun t ht => by
    have := hover t (by rw [ht])
    rw [ht] at this
    exact lt_irrefl _ this
  have hcurve : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))}, Continuous γ → (∀ t, γ t ∈ M.carrier) →
      (∀ t, γ t = u (γ t height)) ∨ ∀ t, γ t = v (γ t height) := fun hγ hm =>
    exists_eq_comp_height hu hv hh hne hγ fun t => hcar ▸ hm t
  have hcirc : IsEmpty (Fin P.numCircles) := ⟨fun j => by
    have hc := (P.isParam.circle_contDiff j).continuous
    obtain ⟨t, ht, t', ht', hn, heq⟩ := exists_eq_of_periodic (f := fun t => P.circle j t height)
      (by fun_prop) fun t => congrArg (fun x => x height) (P.isParam.circle_periodic j t)
    refine hn (P.isParam.circle_injective j j t ht t' ht' ?_).2
    rcases hcurve hc (curve_mem P (.inr j)) with h2 | h2
    · rw [h2 t, h2 t']
      exact congrArg u heq
    · rw [h2 t, h2 t']
      exact congrArg v heq⟩
  have harc : ∀ i, Continuous (P.arc i) := fun i => (P.isParam.arc_contDiff i).continuous
  have hω : ∀ i, ω (.inl i) = 1 := fun i => by
    refine hS.eq_one_of_monotone hM ?_
    have hinj : Injective fun t => P.arc i t height := fun t t' heq => by
      refine (hP.arc_injective i i t t' ?_).2
      rcases hcurve (harc i) (curve_mem P (.inl i)) with h2 | h2
      · rw [h2 t, h2 t']
        exact congrArg u heq
      · rw [h2 t, h2 t']
        exact congrArg v heq
    have hc := harc i
    exact (Continuous.strictMono_of_inj (f := fun t => P.arc i t height) (by fun_prop) hinj).imp
      StrictMono.monotone StrictAnti.antitone
  -- the two ends of an arc lie on the same curve
  have hbot : endPoint p q (.inl 0) = u 0 ∧ endPoint p q (.inl 1) = v 0 := by
    obtain ⟨z, hz⟩ := hS.hasPositions.exists_endPoint (x := u 0) (hcar ▸ .inl ⟨0, rfl⟩)
      (.inl (hh 0).1)
    obtain ⟨z', hz'⟩ := hS.hasPositions.exists_endPoint (x := v 0) (hcar ▸ .inr ⟨0, rfl⟩)
      (.inl (hh 0).2)
    rcases z with r | r <;> rcases z' with r' | r'
    · have hlt : r < r' := hS.hasPositions.strictMono_bottom.lt_iff_lt.1 (by
        simpa [← hz, ← hz', endPoint] using h0)
      have h2 := r'.2
      rw [Fin.lt_def] at hlt
      have e1 : r = 0 := Fin.ext (by simp at h2 ⊢; omega)
      have e2 : r' = 1 := Fin.ext (by simp at h2 ⊢; omega)
      exact ⟨e1 ▸ hz, e2 ▸ hz'⟩
    all_goals
      have h2 := (hh 0).1
      have h3 := (hh 0).2
      simp [← hz, ← hz', endPoint] at h2 h3
  have htop : endPoint p q (.inr 0) = v 1 ∧ endPoint p q (.inr 1) = u 1 := by
    obtain ⟨z, hz⟩ := hS.hasPositions.exists_endPoint (x := v 1) (hcar ▸ .inr ⟨1, rfl⟩)
      (.inr (hh 1).2)
    obtain ⟨z', hz'⟩ := hS.hasPositions.exists_endPoint (x := u 1) (hcar ▸ .inl ⟨1, rfl⟩)
      (.inr (hh 1).1)
    rcases z with r | r <;> rcases z' with r' | r'
    rotate_left 3
    · have hlt : r < r' := hS.hasPositions.strictMono_top.lt_iff_lt.1 (by
        simpa [← hz, ← hz', endPoint] using h1)
      have h2 := r'.2
      rw [Fin.lt_def] at hlt
      have e1 : r = 0 := Fin.ext (by simp at h2 ⊢; omega)
      have e2 : r' = 1 := Fin.ext (by simp at h2 ⊢; omega)
      exact ⟨e1 ▸ hz, e2 ▸ hz'⟩
    all_goals
      have h2 := (hh 1).1
      have h3 := (hh 1).2
      simp [← hz, ← hz', endPoint] at h2 h3
  let side : Fin 2 ⊕ Fin 2 → Bool := Sum.elim ![true, false] ![false, true]
  have hz : ∀ z : Fin 2 ⊕ Fin 2, ∃ c, endPoint p q z = bif side z then u c else v c := by
    rintro (r | r) <;> fin_cases r
    exacts [⟨0, hbot.1⟩, ⟨0, hbot.2⟩, ⟨1, htop.1⟩, ⟨1, htop.2⟩]
  have hdisj : ∀ c c', u c ≠ v c' := fun c c' heq => by
    have h2 := congrArg (fun x => x height) heq
    simp only [(hh _).1, (hh _).2] at h2
    exact hne c (h2 ▸ heq)
  have hside : ∀ i, ∃ b, ∀ ε, side (e (i, ε)) = b := fun i => by
    rcases hcurve (harc i) (curve_mem P (.inl i)) with h2 | h2
    · refine ⟨true, fun ε => ?_⟩
      obtain ⟨c, hc⟩ := hz (e (i, ε))
      rw [← hS.arc_eq, h2] at hc
      by_contra hn
      rw [Bool.not_eq_true] at hn
      rw [hn] at hc
      exact hdisj _ _ hc
    · refine ⟨false, fun ε => ?_⟩
      obtain ⟨c, hc⟩ := hz (e (i, ε))
      rw [← hS.arc_eq, h2] at hc
      by_contra hn
      rw [Bool.not_eq_false] at hn
      rw [hn] at hc
      exact hdisj _ _ hc.symm
  have key := hS.numColourings_eq (S := S) (![x, x'] : Fin 2 → S) (![y₀, y₁] : Fin 2 → S)
  have hl : ∀ c d : S, List.ofFn (![c, d] : Fin 2 → S) = [c, d] := fun c d => by
    simp [List.ofFn_succ]
  have key' : numColourings M [x, x'] [y₀, y₁] =
      schemeCount e ω (Sum.elim (![x, x'] : Fin 2 → S) (![y₀, y₁] : Fin 2 → S)) := by
    rw [← hl x x', ← hl y₀ y₁]
    exact key
  rw [key', schemeCount, Finset.univ_eq_empty, Finset.prod_empty]
  refine if_congr ?_ rfl rfl
  have htwo : ∀ w w' w'' : Fin 2 ⊕ Fin 2, side w = side w' → side w = side w'' → w ≠ w' → w ≠ w'' →
      w' = w'' := by decide
  constructor
  · intro hi
    have hall : ∀ w w' : Fin 2 ⊕ Fin 2, side w = side w' → w ≠ w' →
        Sum.elim (![x, x'] : Fin 2 → S) (![y₀, y₁] : Fin 2 → S) w =
          Sum.elim (![x, x'] : Fin 2 → S) (![y₀, y₁] : Fin 2 → S) w' := fun w w' hw hn => by
      obtain ⟨⟨i, ε⟩, rfl⟩ := e.surjective w
      obtain ⟨b, hb⟩ := hside i
      have h2 : e (i, !ε) = w' := htwo (e (i, ε)) _ _ ((hb ε).trans (hb _).symm) hw
        (fun h => by simpa using e.injective h) hn
      rw [← h2]
      have h3 := hi i
      rw [hω, one_smul] at h3
      cases ε
      · exact h3.symm
      · exact h3
    rw [List.cons_eq_cons, List.cons_eq_cons]
    exact ⟨hall (.inr 0) (.inl 1) rfl (by simp), hall (.inr 1) (.inl 0) rfl (by simp), rfl⟩
  · intro hi i
    rw [List.cons_eq_cons, List.cons_eq_cons] at hi
    obtain ⟨rfl, rfl, -⟩ := hi
    obtain ⟨b, hb⟩ := hside i
    have hall : ∀ w : Fin 2 ⊕ Fin 2, Sum.elim (![y₁, y₀] : Fin 2 → S) (![y₀, y₁] : Fin 2 → S) w =
        bif side w then y₁ else y₀ := by
      rintro (r | r) <;> fin_cases r <;> rfl
    rw [hω, one_smul]
    exact (hall _).trans ((congrArg (fun b => bif b then y₁ else y₀)
      ((hb true).trans (hb false).symm)).trans (hall _).symm)

end FieldTheoryResults.FramedCurves
