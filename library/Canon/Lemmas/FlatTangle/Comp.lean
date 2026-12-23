import Canon.Lemmas.FlatTangle.Weave

/-!
# The composition of flat tangles is a flat tangle

For a flat `(k, m)`-tangle `b` and a flat `(m, n)`-tangle `a`, the set `FlatTangle.comp b a`,
which is `a` squeezed into the lower half of the strip together with `b` squeezed into the
upper half, is a flat `(k, n)`-tangle (`FlatTangle.isFlatTangle_comp`).  The arcs of `a` and of
`b` form a weave whose open junctions are the `2 m` points of the middle line
(`FlatTangle.exists_weave`); closing the junctions one by one joins the arcs into the arcs and
the new circles of the composition.
-/

open Set

namespace FlatTangle

/-- The strip squeezed onto its lower half (`t = 0`) or its upper half (`t = 1`). -/
noncomputable def squeeze (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1, (x.2 + t) / 2)

/-- The map `squeeze t` of the plane is injective for every `t`. -/
theorem squeeze_injective (t : ℝ) : Function.Injective (squeeze t) := fun x y h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [squeeze] at h1 h2
  exact Prod.ext h1 (by linarith)

/-- The composition `comp b a` is the union of `a` squeezed onto the lower half of the strip and `b`
squeezed onto the upper half. -/
theorem comp_eq_squeeze (b a : Set (ℝ × ℝ)) : comp b a = squeeze 0 '' a ∪ squeeze 1 '' b := by
  have e0 : (fun x : ℝ × ℝ => (x.1, x.2 / 2)) = squeeze 0 := by
    funext x
    simp [squeeze]
  rw [comp, e0]
  rfl

/-- The parameter of the first (`false`) or last (`true`) point of an arc. -/
noncomputable def endParam (e : Bool) : ℝ := if e then 1 else 0

/-- The parameter of the first point of an arc is `0`. -/
@[simp] theorem endParam_false : endParam false = 0 := by simp [endParam]

/-- The parameter of the last point of an arc is `1`. -/
@[simp] theorem endParam_true : endParam true = 1 := by simp [endParam]

/-- The parameter of an end point of an arc lies in `[0, 1]`. -/
theorem endParam_mem (e : Bool) : endParam e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp

/-- The parameter of an end point of an arc is `0` or `1`. -/
theorem endParam_eq (e : Bool) : endParam e = 0 ∨ endParam e = 1 := by cases e <;> simp

/-- The two ends of an arc have different parameters: `endParam` is injective. -/
theorem endParam_injective : Function.Injective endParam := fun e e' h => by
  cases e <;> cases e' <;> simp at h ⊢

end FlatTangle

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- The first point of an arc of a flat tangle is a marked point. -/
theorem arc_zero_mem (i : Fin p.nA) : p.arc i 0 ∈ markedPoints m n :=
  (p.ends _).2 ⟨i, Or.inl rfl⟩

/-- The last point of an arc of a flat tangle is a marked point. -/
theorem arc_one_mem (i : Fin p.nA) : p.arc i 1 ∈ markedPoints m n :=
  (p.ends _).2 ⟨i, Or.inr rfl⟩

/-- The arcs of a flat tangle lie in the closed strip. -/
theorem arc_snd_mem_Icc (i : Fin p.nA) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (p.arc i s).2 ∈ Icc (0 : ℝ) 1 := by
  have hmk : ∀ x ∈ markedPoints m n, x.2 ∈ Icc (0 : ℝ) 1 := by
    rintro x ⟨j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> simp
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
    exact hmk _ (p.arc_zero_mem i)
  · rcases eq_or_lt_of_le hs.2 with h' | h'
    · rw [h']
      exact hmk _ (p.arc_one_mem i)
    · exact Ioo_subset_Icc_self (p.arc_mem i s ⟨h, h'⟩)

/-- A point of an arc on the upper line is one of its marked points. -/
theorem arc_eq_of_snd_eq_one (i : Fin p.nA) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (p.arc i s).2 = 1) : ∃ l < 2 * m, p.arc i s = ((l : ℝ) + 1, 1) := by
  have hs01 : s = 0 ∨ s = 1 := by
    by_contra hcon
    rw [not_or] at hcon
    have := p.arc_mem i s ⟨lt_of_le_of_ne hs.1 (Ne.symm hcon.1), lt_of_le_of_ne hs.2 hcon.2⟩
    rw [h] at this
    exact lt_irrefl _ this.2
  have hm : p.arc i s ∈ markedPoints m n := by
    rcases hs01 with rfl | rfl
    · exact p.arc_zero_mem i
    · exact p.arc_one_mem i
  obtain ⟨l, ⟨-, hl⟩ | ⟨hl, hl'⟩⟩ := hm
  · rw [hl] at h
    norm_num at h
  · exact ⟨l, hl, hl'⟩

/-- A point of an arc on the lower line is one of its marked points. -/
theorem arc_eq_of_snd_eq_zero (i : Fin p.nA) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (p.arc i s).2 = 0) : ∃ l < 2 * n, p.arc i s = ((l : ℝ) + 1, 0) := by
  have hs01 : s = 0 ∨ s = 1 := by
    by_contra hcon
    rw [not_or] at hcon
    have := p.arc_mem i s ⟨lt_of_le_of_ne hs.1 (Ne.symm hcon.1), lt_of_le_of_ne hs.2 hcon.2⟩
    rw [h] at this
    exact lt_irrefl _ this.1
  have hm : p.arc i s ∈ markedPoints m n := by
    rcases hs01 with rfl | rfl
    · exact p.arc_zero_mem i
    · exact p.arc_one_mem i
  obtain ⟨l, ⟨hl, hl'⟩ | ⟨-, hl⟩⟩ := hm
  · exact ⟨l, hl, hl'⟩
  · rw [hl] at h
    norm_num at h

/-- A squeezed arc of a flat tangle is a strand. -/
theorem isStrand_squeeze (t : ℝ) (i : Fin p.nA) :
    IsStrand ((fun s => squeeze t (p.arc i s)) '' Icc 0 1) (squeeze t (p.arc i 0))
      (squeeze t (p.arc i 1)) := by
  obtain ⟨ε, hε, hv⟩ := p.vertical i
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun s => squeeze t (p.arc i s) :=
    (contDiff_fst.comp (p.smooth_arc i)).prodMk
      (((contDiff_snd.comp (p.smooth_arc i)).add contDiff_const).div_const 2)
  refine ⟨fun s => squeeze t (p.arc i s), hsm, fun s hs => ?_, fun s hs s' hs' h =>
    Or.inl (p.arc_inj i i s hs s' hs' (squeeze_injective t h)).2, rfl, rfl, rfl, ε, hε,
    fun s hs => hv s hs⟩
  have e2 : deriv (fun s => (squeeze t (p.arc i s)).2) s =
      deriv (fun s => (p.arc i s).2) s / 2 := by
    show deriv (fun s => ((p.arc i s).2 + t) / 2) s = _
    rw [deriv_div_const, deriv_add_const]
  rw [e2]
  rcases p.immersion_arc i s hs with h | h
  · exact Or.inl h
  · exact Or.inr (div_ne_zero h two_ne_zero)

/-- A squeezed circle of a flat tangle is a ring. -/
theorem isRing_squeeze {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Fin p.nL) :
    IsRing (squeeze t '' range (p.loop j)) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun s => squeeze t (p.loop j s) :=
    (contDiff_fst.comp (p.smooth_loop j)).prodMk
      (((contDiff_snd.comp (p.smooth_loop j)).add contDiff_const).div_const 2)
  refine ⟨fun s => squeeze t (p.loop j s), hsm, fun s => ?_, fun s => ?_, fun s s' h =>
    (p.loop_inj j j s s' (squeeze_injective t h)).2, fun s => ?_, range_comp (squeeze t) _⟩
  · show squeeze t (p.loop j (s + 1)) = squeeze t (p.loop j s)
    rw [p.periodic j s]
  · have e2 : deriv (fun s => (squeeze t (p.loop j s)).2) s =
        deriv (fun s => (p.loop j s).2) s / 2 := by
      show deriv (fun s => ((p.loop j s).2 + t) / 2) s = _
      rw [deriv_div_const, deriv_add_const]
    rw [e2]
    rcases p.immersion_loop j s with h | h
    · exact Or.inl h
    · exact Or.inr (div_ne_zero h two_ne_zero)
  · have := p.loop_mem j s
    show ((p.loop j s).2 + t) / 2 ∈ Ioo (0 : ℝ) 1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end FlatTangleEmbedding

namespace FlatTangle

variable {k m n : ℕ} (p : FlatTangleEmbedding m n) (q : FlatTangleEmbedding k m)

/-- The arcs of the lower tangle `p` and of the upper tangle `q`, squeezed into the two halves
of the strip. -/
noncomputable def weaveCurve : Fin p.nA ⊕ Fin q.nA → ℝ → ℝ × ℝ :=
  Sum.elim (fun i s => squeeze 0 (p.arc i s)) (fun i s => squeeze 1 (q.arc i s))

/-- Each squeezed arc of the two tangles is a strand from its first point to its last point. -/
theorem isStrand_weaveCurve (σ : Fin p.nA ⊕ Fin q.nA) :
    IsStrand (weaveCurve p q σ '' Icc 0 1) (weaveCurve p q σ 0) (weaveCurve p q σ 1) := by
  rcases σ with i | i
  · exact p.isStrand_squeeze 0 i
  · exact q.isStrand_squeeze 1 i

/-- The height of a squeezed arc of the lower tangle `p` is half of the height of the arc. -/
theorem weaveCurve_inl_snd (i : Fin p.nA) (s : ℝ) :
    (weaveCurve p q (Sum.inl i) s).2 = (p.arc i s).2 / 2 := by
  simp [weaveCurve, squeeze]

/-- The height of a squeezed arc of the upper tangle `q` at `s` is `((q.arc i s).2 + 1) / 2`. -/
theorem weaveCurve_inr_snd (i : Fin q.nA) (s : ℝ) :
    (weaveCurve p q (Sum.inr i) s).2 = ((q.arc i s).2 + 1) / 2 := rfl

/-- Two squeezed arcs of the lower tangle take the same value at parameters of `[0, 1]` only if the
arcs and the parameters are equal. -/
theorem weaveCurve_inl_inj {i i' : Fin p.nA} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : weaveCurve p q (Sum.inl i) s = weaveCurve p q (Sum.inl i') s') : i = i' ∧ s = s' :=
  p.arc_inj i i' s hs s' hs' (squeeze_injective 0 h)

/-- Two squeezed arcs of the upper tangle take the same value at parameters of `[0, 1]` only if the
arcs and the parameters are equal. -/
theorem weaveCurve_inr_inj {i i' : Fin q.nA} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : weaveCurve p q (Sum.inr i) s = weaveCurve p q (Sum.inr i') s') : i = i' ∧ s = s' :=
  q.arc_inj i i' s hs s' hs' (squeeze_injective 1 h)

/-- An arc of the lower tangle meets an arc of the upper tangle only in points of the middle
line. -/
theorem weaveCurve_inl_eq_inr {i : Fin p.nA} {i' : Fin q.nA} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : weaveCurve p q (Sum.inl i) s = weaveCurve p q (Sum.inr i') s') :
    ∃ l < 2 * m, weaveCurve p q (Sum.inl i) s = junction l := by
  have h2 := congrArg Prod.snd h
  rw [weaveCurve_inl_snd, weaveCurve_inr_snd] at h2
  have hy := (p.arc_snd_mem_Icc i hs).2
  have hy' := (q.arc_snd_mem_Icc i' hs').1
  obtain ⟨l, hl, hl'⟩ := p.arc_eq_of_snd_eq_one i hs (by linarith)
  refine ⟨l, hl, ?_⟩
  show squeeze 0 (p.arc i s) = junction l
  rw [hl']
  simp [squeeze, junction]

/-- Two points of squeezed arcs coincide only if they are the same point of the same arc, or
a point of the middle line. -/
theorem weaveCurve_eq (σ σ' : Fin p.nA ⊕ Fin q.nA) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : weaveCurve p q σ s = weaveCurve p q σ' s') :
    (σ = σ' ∧ s = s') ∨ ∃ l < 2 * m, weaveCurve p q σ s = junction l := by
  rcases σ with i | i <;> rcases σ' with i' | i'
  · obtain ⟨rfl, rfl⟩ := weaveCurve_inl_inj p q hs hs' h
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (weaveCurve_inl_eq_inr p q hs hs' h)
  · obtain ⟨l, hl, hl'⟩ := weaveCurve_inl_eq_inr p q hs' hs h.symm
    exact Or.inr ⟨l, hl, h.trans hl'⟩
  · obtain ⟨rfl, rfl⟩ := weaveCurve_inr_inj p q hs hs' h
    exact Or.inl ⟨rfl, rfl⟩

/-- Interior points of squeezed arcs lie in the open strip, off the middle line. -/
theorem weaveCurve_interior (σ : Fin p.nA ⊕ Fin q.nA) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (weaveCurve p q σ s).2 ∈ Ioo (0 : ℝ) 1 ∧ (weaveCurve p q σ s).2 ≠ 1 / 2 := by
  rcases σ with i | i
  · have := p.arc_mem i s hs
    rw [weaveCurve_inl_snd]
    exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, fun h => by linarith [this.2]⟩
  · have := q.arc_mem i s hs
    rw [weaveCurve_inr_snd]
    exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, fun h => by linarith [this.1]⟩

/-- The ends of squeezed arcs are marked points of the outer lines or points of the middle
line. -/
theorem weaveCurve_end (σ : Fin p.nA ⊕ Fin q.nA) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    weaveCurve p q σ s ∈ markedPoints k n ∨ ∃ l < 2 * m, weaveCurve p q σ s = junction l := by
  rcases σ with i | i
  · have hm : p.arc i s ∈ markedPoints m n := by
      rcases hs with rfl | rfl
      · exact p.arc_zero_mem i
      · exact p.arc_one_mem i
    obtain ⟨j, ⟨hj, hj'⟩ | ⟨hj, hj'⟩⟩ := hm
    · refine Or.inl ⟨j, Or.inl ⟨hj, ?_⟩⟩
      show squeeze 0 (p.arc i s) = _
      rw [hj']
      simp [squeeze]
    · refine Or.inr ⟨j, hj, ?_⟩
      show squeeze 0 (p.arc i s) = _
      rw [hj']
      simp [squeeze, junction]
  · have hm : q.arc i s ∈ markedPoints k m := by
      rcases hs with rfl | rfl
      · exact q.arc_zero_mem i
      · exact q.arc_one_mem i
    obtain ⟨j, ⟨hj, hj'⟩ | ⟨hj, hj'⟩⟩ := hm
    · refine Or.inr ⟨j, hj, ?_⟩
      show squeeze 1 (q.arc i s) = _
      rw [hj']
      simp [squeeze, junction]
    · refine Or.inl ⟨j, Or.inr ⟨hj, ?_⟩⟩
      show squeeze 1 (q.arc i s) = _
      rw [hj']
      norm_num [squeeze]

/-- Each marked point of the outer lines is an end of a squeezed arc. -/
theorem exists_weaveCurve_eq_of_mem_markedPoints {x : ℝ × ℝ} (hx : x ∈ markedPoints k n) :
    ∃ σ e, weaveCurve p q σ (endParam e) = x := by
  obtain ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩ := hx
  · obtain ⟨i, hi⟩ := (p.ends _).1
      (show ((j : ℝ) + 1, (0 : ℝ)) ∈ markedPoints m n from ⟨j, Or.inl ⟨hj, rfl⟩⟩)
    rcases hi with hi | hi
    · refine ⟨Sum.inl i, false, ?_⟩
      show squeeze 0 (p.arc i (endParam false)) = _
      rw [endParam_false, hi]
      simp [squeeze]
    · refine ⟨Sum.inl i, true, ?_⟩
      show squeeze 0 (p.arc i (endParam true)) = _
      rw [endParam_true, hi]
      simp [squeeze]
  · obtain ⟨i, hi⟩ := (q.ends _).1
      (show ((j : ℝ) + 1, (1 : ℝ)) ∈ markedPoints k m from ⟨j, Or.inr ⟨hj, rfl⟩⟩)
    rcases hi with hi | hi
    · refine ⟨Sum.inr i, false, ?_⟩
      show squeeze 1 (q.arc i (endParam false)) = _
      rw [endParam_false, hi]
      norm_num [squeeze]
    · refine ⟨Sum.inr i, true, ?_⟩
      show squeeze 1 (q.arc i (endParam true)) = _
      rw [endParam_true, hi]
      norm_num [squeeze]

/-- Each point of the middle line is an end of a squeezed arc of the lower tangle. -/
theorem exists_weaveCurve_inl_eq_junction {l : ℕ} (hl : l < 2 * m) :
    ∃ i e, weaveCurve p q (Sum.inl i) (endParam e) = junction l := by
  obtain ⟨i, hi⟩ := (p.ends _).1
    (show ((l : ℝ) + 1, (1 : ℝ)) ∈ markedPoints m n from ⟨l, Or.inr ⟨hl, rfl⟩⟩)
  rcases hi with hi | hi
  · refine ⟨i, false, ?_⟩
    show squeeze 0 (p.arc i (endParam false)) = _
    rw [endParam_false, hi]
    simp [squeeze, junction]
  · refine ⟨i, true, ?_⟩
    show squeeze 0 (p.arc i (endParam true)) = _
    rw [endParam_true, hi]
    simp [squeeze, junction]

/-- Each point of the middle line is an end of a squeezed arc of the upper tangle. -/
theorem exists_weaveCurve_inr_eq_junction {l : ℕ} (hl : l < 2 * m) :
    ∃ i e, weaveCurve p q (Sum.inr i) (endParam e) = junction l := by
  obtain ⟨i, hi⟩ := (q.ends _).1
    (show ((l : ℝ) + 1, (0 : ℝ)) ∈ markedPoints k m from ⟨l, Or.inl ⟨hl, rfl⟩⟩)
  rcases hi with hi | hi
  · refine ⟨i, false, ?_⟩
    show squeeze 1 (q.arc i (endParam false)) = _
    rw [endParam_false, hi]
    simp [squeeze, junction]
  · refine ⟨i, true, ?_⟩
    show squeeze 1 (q.arc i (endParam true)) = _
    rw [endParam_true, hi]
    simp [squeeze, junction]

/-- The squeezed arcs of the lower tangle lie in the lower half of the strip: their points have
height at most `1 / 2`. -/
theorem snd_le_of_mem_weaveCurve_inl {i : Fin p.nA} {x : ℝ × ℝ}
    (hx : x ∈ weaveCurve p q (Sum.inl i) '' Icc 0 1) : x.2 ≤ 1 / 2 := by
  obtain ⟨s, hs, rfl⟩ := hx
  rw [weaveCurve_inl_snd]
  linarith [(p.arc_snd_mem_Icc i hs).2]

/-- The squeezed arcs of the upper tangle lie in the upper half of the strip: their points have
height at least `1 / 2`. -/
theorem le_snd_of_mem_weaveCurve_inr {i : Fin q.nA} {x : ℝ × ℝ}
    (hx : x ∈ weaveCurve p q (Sum.inr i) '' Icc 0 1) : 1 / 2 ≤ x.2 := by
  obtain ⟨s, hs, rfl⟩ := hx
  rw [weaveCurve_inr_snd]
  linarith [(q.arc_snd_mem_Icc i hs).1]

/-- The squeezed circles of the lower tangle lie strictly below the middle line. -/
theorem snd_lt_of_mem_squeeze_zero_loop {j : Fin p.nL} {x : ℝ × ℝ}
    (hx : x ∈ squeeze 0 '' range (p.loop j)) : x.2 < 1 / 2 := by
  obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
  show ((p.loop j s).2 + 0) / 2 < 1 / 2
  linarith [(p.loop_mem j s).2]

/-- The squeezed circles of the upper tangle lie strictly above the middle line. -/
theorem lt_snd_of_mem_squeeze_one_loop {j : Fin q.nL} {x : ℝ × ℝ}
    (hx : x ∈ squeeze 1 '' range (q.loop j)) : 1 / 2 < x.2 := by
  obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
  show 1 / 2 < ((q.loop j s).2 + 1) / 2
  linarith [(q.loop_mem j s).1]

/-- The arcs and circles of two flat tangles, one above the other, form a weave whose open
junctions are the points of the middle line. -/
theorem exists_weave :
    Nonempty (Weave ((Fin p.nA ⊕ Fin q.nA) × Bool) k n (2 * m) (comp q.image p.image)) := by
  refine ⟨⟨univ, fun d => (d.1, !d.2), fun d => weaveCurve p q d.1 (endParam d.2),
    fun d => weaveCurve p q d.1 '' Icc 0 1,
    range (fun j : Fin p.nL => squeeze 0 '' range (p.loop j)) ∪
      range (fun j : Fin q.nL => squeeze 1 '' range (q.loop j)),
    fun _ _ => mem_univ _, fun d _ => by simp, fun d _ h => ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, (finite_range _).union (finite_range _), ?_, ?_, ?_, ?_⟩⟩
  · -- mate_ne
    have := congrArg Prod.snd h
    simp at this
  · -- isStrand
    rintro ⟨σ, e⟩ -
    cases e
    · show IsStrand (weaveCurve p q σ '' Icc 0 1) (weaveCurve p q σ (endParam false))
        (weaveCurve p q σ (endParam true))
      rw [endParam_false, endParam_true]
      exact isStrand_weaveCurve p q σ
    · show IsStrand (weaveCurve p q σ '' Icc 0 1) (weaveCurve p q σ (endParam true))
        (weaveCurve p q σ (endParam false))
      rw [endParam_false, endParam_true]
      exact (isStrand_weaveCurve p q σ).symm
  · -- inter
    rintro ⟨σ, e⟩ - ⟨σ', e'⟩ - hne hne' x ⟨s, hs, rfl⟩ ⟨s', hs', h'⟩
    have hσ : σ ≠ σ' := by
      rintro rfl
      rcases Bool.eq_or_eq_not e' e with h | h
      · exact hne (by rw [h])
      · exact hne' (by rw [h])
    rcases weaveCurve_eq p q σ σ' hs hs' h'.symm with ⟨h1, -⟩ | h1
    · exact absurd h1 hσ
    · exact h1
  · -- interior
    rintro ⟨σ, e⟩ - x ⟨s, hs, rfl⟩ h1 h2
    have hs0 : s ≠ 0 ∧ s ≠ 1 := by
      cases e
      · exact ⟨fun h => h1 (by rw [h]; simp), fun h => h2 (by rw [h]; simp)⟩
      · exact ⟨fun h => h2 (by rw [h]; simp), fun h => h1 (by rw [h]; simp)⟩
    have := weaveCurve_interior p q σ
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0.1), lt_of_le_of_ne hs.2 hs0.2⟩
    exact ⟨this.1, fun l _ h => this.2 (by rw [h]; rfl)⟩
  · -- pt_mem
    rintro ⟨σ, e⟩ -
    exact weaveCurve_end p q σ (endParam_eq e)
  · -- marked
    intro x hx
    obtain ⟨σ, e, h⟩ := exists_weaveCurve_eq_of_mem_markedPoints p q hx
    refine ⟨(σ, e), mem_univ _, h, ?_⟩
    rintro ⟨σ', e'⟩ - h'
    rcases weaveCurve_eq p q σ' σ (endParam_mem e') (endParam_mem e) (h'.trans h.symm) with
      ⟨h1, h2⟩ | ⟨l, -, hl⟩
    · rw [h1, endParam_injective h2]
    · exact absurd (hl ▸ h' ▸ hx) (junction_notMem_markedPoints k n l)
  · -- junctions
    intro l hl
    obtain ⟨i, e, h⟩ := exists_weaveCurve_inl_eq_junction p q hl
    obtain ⟨i', e', h'⟩ := exists_weaveCurve_inr_eq_junction p q hl
    refine ⟨(Sum.inl i, e), mem_univ _, (Sum.inr i', e'), mem_univ _, by simp, h, h', ?_⟩
    rintro ⟨σ, e''⟩ - hd
    rcases σ with i'' | i''
    · obtain ⟨rfl, h2⟩ := weaveCurve_inl_inj p q (endParam_mem e'') (endParam_mem e)
        (hd.trans h.symm)
      exact Or.inl (by rw [endParam_injective h2])
    · obtain ⟨rfl, h2⟩ := weaveCurve_inr_inj p q (endParam_mem e'') (endParam_mem e')
        (hd.trans h'.symm)
      exact Or.inr (by rw [endParam_injective h2])
  · -- isRing
    rintro Y (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact p.isRing_squeeze le_rfl zero_le_one j
    · exact q.isRing_squeeze zero_le_one le_rfl j
  · -- rings_disjoint
    rintro Y (⟨j, rfl⟩ | ⟨j, rfl⟩) Y' (⟨j', rfl⟩ | ⟨j', rfl⟩) hne
    · rw [Set.disjoint_left]
      rintro x ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨s', rfl⟩, h⟩
      have := (p.loop_inj j' j s' s (squeeze_injective 0 h)).1
      exact hne (by rw [this])
    · rw [Set.disjoint_left]
      intro x hx hx'
      linarith [snd_lt_of_mem_squeeze_zero_loop p hx, lt_snd_of_mem_squeeze_one_loop q hx']
    · rw [Set.disjoint_left]
      intro x hx hx'
      linarith [snd_lt_of_mem_squeeze_zero_loop p hx', lt_snd_of_mem_squeeze_one_loop q hx]
    · rw [Set.disjoint_left]
      rintro x ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨s', rfl⟩, h⟩
      have := (q.loop_inj j' j s' s (squeeze_injective 1 h)).1
      exact hne (by rw [this])
  · -- strand_ring
    rintro ⟨σ, e⟩ - Y (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> rcases σ with i | i
    · rw [Set.disjoint_left]
      rintro x ⟨s, hs, rfl⟩ ⟨_, ⟨s', rfl⟩, h⟩
      exact p.arc_ne_loop i j s hs s' (squeeze_injective 0 h).symm
    · rw [Set.disjoint_left]
      intro x hx hx'
      linarith [le_snd_of_mem_weaveCurve_inr p q hx, snd_lt_of_mem_squeeze_zero_loop p hx']
    · rw [Set.disjoint_left]
      intro x hx hx'
      linarith [snd_le_of_mem_weaveCurve_inl p q hx, lt_snd_of_mem_squeeze_one_loop q hx']
    · rw [Set.disjoint_left]
      rintro x ⟨s, hs, rfl⟩ ⟨_, ⟨s', rfl⟩, h⟩
      exact q.arc_ne_loop i j s hs s' (squeeze_injective 1 h).symm
  · -- union
    rw [comp_eq_squeeze]
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨⟨σ, e⟩, -, s, hs, rfl⟩ := mem_iUnion₂.1 hx
        rcases σ with i | i
        · exact Or.inl ⟨p.arc i s, Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩), rfl⟩
        · exact Or.inr ⟨q.arc i s, Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩), rfl⟩
      · obtain ⟨Y, ⟨j, rfl⟩ | ⟨j, rfl⟩, hx⟩ := hx
        · obtain ⟨y, hy, rfl⟩ := hx
          exact Or.inl ⟨y, Or.inr (mem_iUnion.2 ⟨j, hy⟩), rfl⟩
        · obtain ⟨y, hy, rfl⟩ := hx
          exact Or.inr ⟨y, Or.inr (mem_iUnion.2 ⟨j, hy⟩), rfl⟩
    · rintro (⟨y, hy | hy, rfl⟩ | ⟨y, hy | hy, rfl⟩)
      · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hy
        exact Or.inl (mem_iUnion₂.2 ⟨(Sum.inl i, false), mem_univ _, s, hs, rfl⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact Or.inr ⟨_, Or.inl ⟨j, rfl⟩, y, hj, rfl⟩
      · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hy
        exact Or.inl (mem_iUnion₂.2 ⟨(Sum.inr i, false), mem_univ _, s, hs, rfl⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact Or.inr ⟨_, Or.inr ⟨j, rfl⟩, y, hj, rfl⟩

/-- **The composition of flat tangles is a flat tangle**: if `b` is a flat `(k, m)`-tangle and
`a` is a flat `(m, n)`-tangle, then `b` put on top of `a` is a flat `(k, n)`-tangle. -/
theorem isFlatTangle_comp {k m n : ℕ} {a b : Set (ℝ × ℝ)} (hb : IsFlatTangle k m b)
    (ha : IsFlatTangle m n a) : IsFlatTangle k n (comp b a) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  obtain ⟨w⟩ := exists_weave p q
  obtain ⟨w'⟩ := Weave.exists_zero _ w
  exact w'.isFlatTangle

end FlatTangle
