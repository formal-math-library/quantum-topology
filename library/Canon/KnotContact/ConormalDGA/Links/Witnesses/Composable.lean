/-
The boundary of a disc passes from one component of the link to another along its chords.
-/
import Canon.KnotContact.ConormalDGA.Links

/-!
# Composable words

Each boundary arc of a disc lies on one component of the link.  So the chords at the negative
punctures, in the order of the boundary, lead from the component where the positive chord begins to
that where it ends.

## Main definitions

* `KnotContact.Links.IsComposable`: the chords of a word lead from one component to another.

## Main results

* `KnotContact.Links.Disc.isComposable`: the word of a disc is composable.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Links

open SingularInstanton

variable {n : ℕ} {L : SpaceLink n} {J : Phase → Phase →L[ℝ] Phase}

/-- The chords lead from the component `i` to the component `j`: each begins on the component where
the chord before it ends. -/
def IsComposable : Fin n → List (Chord L) → Fin n → Prop
  | i, [], j => i = j
  | i, c :: l, j => c.source = i ∧ IsComposable c.target l j

/-- The word of chords that join `side 0`, `side 1`, … in turn. -/
theorem isComposable_ofFn {k : ℕ} {c : Fin k → Chord L} {side : Fin (k + 1) → Fin n}
    (h : ∀ i, (c i).source = side i.castSucc ∧ (c i).target = side i.succ) :
    IsComposable (side 0) (List.ofFn c) (side (Fin.last k)) := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    rw [List.ofFn_succ]
    exact ⟨(h 0).1, (h 0).2 ▸ ih (c := fun i => c i.succ) (side := fun i => side i.succ)
      fun i => h i.succ⟩

/-- The components are compact. -/
theorem isCompact_range (L : SpaceLink n) (j : Fin n) : IsCompact (range (L j)) :=
  (L.periodic j).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff j).continuous

/-- At its ends in the strip a map tends to the ends of its chord. -/
theorem tendsto_fst {u : ℂ → Phase} {a σ : ℝ} {c : Chord L}
    (h : IsAsymptoticToCylinder u a σ c.cylinder) {l : Filter ℝ}
    (hl : Tendsto (fun r => σ * r) l atTop) :
    Tendsto (fun r => (u ((a + Real.exp r : ℝ) : ℂ)).1) l (𝓝 c.start.1) ∧
      Tendsto (fun r => (u ((a - Real.exp r : ℝ) : ℂ)).1) l (𝓝 c.finish.1) := by
  obtain ⟨s, -, h⟩ := h
  obtain ⟨δ, hδ, C, R, h⟩ := h 0
  have key {θ : ℝ} (hθ : θ = 0 ∨ θ = Real.pi) {v : ℝ → Phase} {x : Space}
      (hv : ∀ r, v r = u (a + Complex.exp (r + θ * Complex.I)))
      (hx : ∀ r : ℝ, (c.cylinder (r + θ * Complex.I)).1 = x) :
      Tendsto (fun r => (v r).1) l (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((hl.eventually_ge_atTop R).mono fun r hr => ?_) ((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hδ))).const_mul C |>.trans_eq (by simp)))
    have h1 := h (r + θ * Complex.I) (by
      obtain rfl | rfl := hθ <;> simp [endStrip, Real.pi_pos.le]) (by simpa using hr)
    rw [norm_iteratedFDerivWithin_zero] at h1
    rw [hv, ← hx r]
    exact (norm_fst_le _).trans (h1.trans_eq (by simp))
  exact ⟨key (.inl rfl) (fun r => by simp) fun r => by simp [Chord.cylinder, flowCylinder],
    key (.inr rfl) (fun r => by simp [Complex.exp_add, sub_eq_add_neg]) fun r => by
      simp [Chord.cylinder, Chord.finish, flowCylinder, reebFlow, Real.pi_ne_zero]⟩

/-- Where a disc tends to a chord, the boundary on one side lies on the component where the chord
begins. -/
theorem source_eq {u : ℂ → Phase} {a σ : ℝ} {c : Chord L}
    (h : IsAsymptoticToCylinder u a σ c.cylinder) {l : Filter ℝ} [l.NeBot]
    (hl : Tendsto (fun r => σ * r) l atTop) {j : Fin n}
    (hj : ∀ᶠ r in l, (u ((a + Real.exp r : ℝ) : ℂ)).1 ∈ range (L j)) : c.source = j := by
  obtain ⟨s, hs⟩ := (isCompact_range L j).isClosed.mem_of_tendsto (tendsto_fst h hl).1 hj
  obtain ⟨t, ht, -⟩ := c.start_mem
  exact (L.injective (ht.trans hs.symm)).1

/-- On the other side it lies on that where the chord ends. -/
theorem target_eq {u : ℂ → Phase} {a σ : ℝ} {c : Chord L}
    (h : IsAsymptoticToCylinder u a σ c.cylinder) {l : Filter ℝ} [l.NeBot]
    (hl : Tendsto (fun r => σ * r) l atTop) {j : Fin n}
    (hj : ∀ᶠ r in l, (u ((a - Real.exp r : ℝ) : ℂ)).1 ∈ range (L j)) : c.target = j := by
  obtain ⟨s, hs⟩ := (isCompact_range L j).isClosed.mem_of_tendsto (tendsto_fst h hl).2 hj
  obtain ⟨t, ht, -⟩ := c.finish_mem
  exact (L.injective (ht.trans hs.symm)).1

namespace Disc

variable (D : Disc L J)

/-- The boundary arcs, run from `+∞` to `-∞`: the arc `i` lies below `i` punctures. -/
def arc (i : Fin (D.arity + 1)) : Set ℝ :=
  {s | ∀ j, if j.rev.castSucc < i then s < D.puncture j else D.puncture j < s}

/-- Each arc lies on one component. -/
theorem exists_component (i : Fin (D.arity + 1)) :
    ∃ j, ∀ s ∈ D.arc i, (D.toFun s).1 ∈ range (L j) := by
  have hne (s : ℝ) (hs : s ∈ D.arc i) (j : Fin D.arity) : s ≠ D.puncture j := by
    have h := hs j
    split_ifs at h
    exacts [h.ne, h.ne']
  have hc : IsPreconnected (D.arc i) := by
    refine OrdConnected.isPreconnected ⟨fun s hs t ht r hr j => ?_⟩
    have h1 := hs j
    have h2 := ht j
    split_ifs at h1 h2 ⊢
    exacts [hr.2.trans_lt h2, h1.trans_le hr.1]
  obtain h | ⟨s, hs⟩ := (D.arc i).eq_empty_or_nonempty
  · exact ⟨D.positive.source, by simp [h]⟩
  have hb (t : ℝ) (ht : t ∈ D.arc i) : ∃ j, (D.toFun t).1 ∈ range (L j) :=
    let ⟨j, _, t, h, _⟩ := D.boundary t (hne t ht)
    ⟨j, t, h⟩
  have hf : ContinuousOn (fun t : ℝ => (D.toFun t).1) (D.arc i) :=
    (continuous_fst.comp_continuousOn D.contDiffOn.continuousOn).comp
      Complex.continuous_ofReal.continuousOn
      fun t ht => ⟨by simp, fun j => by exact_mod_cast hne t ht j⟩
  obtain ⟨j, hj⟩ := hb s hs
  refine ⟨j, fun t ht => by_contra fun htj => ?_⟩
  obtain ⟨x, -, ⟨a, ha⟩, h⟩ := isPreconnected_closed_iff.1 (hc.image _ hf) (range (L j))
    (⋃ j' ∈ ({j}ᶜ : Set (Fin n)), range (L j')) (isCompact_range L j).isClosed
    ((toFinite _).isClosed_biUnion fun j' _ => (isCompact_range L j').isClosed)
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨j', hj'⟩ := hb t ht
      obtain rfl | h := eq_or_ne j' j
      exacts [.inl hj', .inr (mem_iUnion₂.2 ⟨j', h, hj'⟩)])
    ⟨_, mem_image_of_mem _ hs, hj⟩
    (by
      obtain ⟨j', hj'⟩ := hb t ht
      exact ⟨_, mem_image_of_mem _ ht, mem_iUnion₂.2 ⟨j', fun h => htj (h ▸ hj'), hj'⟩⟩)
  obtain ⟨j', hj', b, hb⟩ := mem_iUnion₂.1 h
  exact hj' (L.injective (hb.trans ha.symm)).1

/-- The word of a disc leads from the component where its positive chord begins to that where it
ends. -/
theorem isComposable :
    IsComposable D.positive.source (List.ofFn fun i => D.negative i.rev) D.positive.target := by
  choose side hside using D.exists_component
  have h1 : Tendsto (fun r : ℝ => 1 * r) atTop atTop := tendsto_id.congr fun r => (one_mul r).symm
  have h2 : Tendsto (fun r : ℝ => -1 * r) atBot atTop := by simpa using tendsto_neg_atBot_atTop
  have h3 {x : ℝ} (h : 0 < x) : ∀ᶠ r in atBot, Real.exp r < x :=
    Real.tendsto_exp_atBot.eventually_lt_const h
  have h4 (x : ℝ) : ∀ᶠ r in atTop, x < Real.exp r :=
    Real.tendsto_exp_atTop.eventually_gt_atTop x
  rw [source_eq D.asymptotic_positive h1 (j := side 0) ((eventually_all.2 fun j =>
      h4 (D.puncture j)).mono fun r hr => hside 0 _ fun j => by simpa using hr j),
    target_eq D.asymptotic_positive h1 (j := side (Fin.last _)) ((eventually_all.2 fun j =>
      h4 (-D.puncture j)).mono fun r hr => hside (Fin.last _) _ fun j => by
        rw [if_pos (Fin.castSucc_lt_last _)]
        linarith [hr j])]
  refine isComposable_ofFn fun i => ⟨source_eq (D.asymptotic_negative i.rev) h2
      ((eventually_all.2 fun j => ?_).mono fun r hr => hside i.castSucc _ hr),
    target_eq (D.asymptotic_negative i.rev) h2
      ((eventually_all.2 fun j => ?_).mono fun r hr => hside i.succ _ hr)⟩
  · split_ifs with h
    · rw [Fin.castSucc_lt_castSucc_iff, Fin.rev_lt_iff] at h
      exact (h3 (sub_pos.2 (D.puncture_strictMono h))).mono fun r hr => by linarith
    · rw [Fin.castSucc_lt_castSucc_iff, Fin.rev_lt_iff, not_lt] at h
      exact .of_forall fun r => (D.puncture_strictMono.monotone h).trans_lt
        (lt_add_of_pos_right _ r.exp_pos)
  · split_ifs with h
    · rw [Fin.castSucc_lt_succ_iff, Fin.rev_le_iff] at h
      exact .of_forall fun r => (sub_lt_self _ r.exp_pos).trans_le
        (D.puncture_strictMono.monotone h)
    · rw [Fin.castSucc_lt_succ_iff, Fin.rev_le_iff, not_le] at h
      exact (h3 (sub_pos.2 (D.puncture_strictMono h))).mono fun r hr => by linarith

end Disc

end KnotContact.Links
