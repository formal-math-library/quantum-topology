/-
Descending arcs over a disc are the core of descending arcs over a larger one.
-/
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs

/-!
# Descending arcs over a larger disc

Descending arcs enter their disc transversally at no crossing, and nothing else comes near it.  So
a slightly larger disc has descending arcs too, of which those over the smaller disc are a core:
between the two rims there are only legs, which run outwards and project injectively.

## Main results

* `Canon.Link.DescendingArcs.exists_enlarged`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} (A : L.DescendingArcs c r m)

/-- Near its ends an arc runs transversally to the rim, and the pieces near different ends have
disjoint shadows. -/
private lemma exists_nearLength {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ > 0, δ < δ₀ ∧ (∀ j, δ < (A.hi j - A.lo j) / 2) ∧
    (∀ j, δ < (A.lo j + 1 - A.hi j) / 2) ∧
    (∀ j s, |s - A.lo j| ≤ δ → L.radialSpeed c (A.comp j) s < 0) ∧
    (∀ j s, |s - A.hi j| ≤ δ → 0 < L.radialSpeed c (A.comp j) s) ∧
    ∀ e e' : Fin m × Bool, e ≠ e' → ∀ x y : ℝ, |x - A.endParam e| ≤ δ → |y - A.endParam e'| ≤ δ →
      L.shadow (A.comp e.1) x ≠ L.shadow (A.comp e'.1) y := by
  have hball : ∀ {P : ℝ → Prop} {x : ℝ}, (∀ᶠ s in 𝓝 x, P s) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, |s - x| ≤ δ → P s := by
    intro P x h
    obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hε)] with δ hδ s hs
    exact hP (by rw [Real.dist_eq]; exact hs.trans_lt hδ)
  have hsmall : ∀ {x : ℝ}, 0 < x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < x := fun hx =>
    nhdsWithin_le_nhds (gt_mem_nhds hx)
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < (A.hi j - A.lo j) / 2 := eventually_all.2 fun j =>
    hsmall (by linarith [A.lo_lt j])
  have h1' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < (A.lo j + 1 - A.hi j) / 2 :=
    eventually_all.2 fun j => hsmall (by linarith [A.hi_lt j])
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j s, |s - A.lo j| ≤ δ →
      L.radialSpeed c (A.comp j) s < 0 := eventually_all.2 fun j =>
    hball ((L.continuous_radialSpeed c (A.comp j)).continuousAt.eventually
      (gt_mem_nhds (A.speed_lo j)))
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j s, |s - A.hi j| ≤ δ →
      0 < L.radialSpeed c (A.comp j) s := eventually_all.2 fun j =>
    hball ((L.continuous_radialSpeed c (A.comp j)).continuousAt.eventually
      (lt_mem_nhds (A.speed_hi j)))
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e e' : Fin m × Bool, e ≠ e' → ∀ x y : ℝ,
      |x - A.endParam e| ≤ δ → |y - A.endParam e'| ≤ δ →
        L.shadow (A.comp e.1) x ≠ L.shadow (A.comp e'.1) y := by
    refine eventually_all.2 fun e => eventually_all.2 fun e' => ?_
    by_cases he : e = e'
    · exact .of_forall fun δ h => absurd he h
    have hne : L.shadow (A.comp e.1) (A.endParam e) ≠ L.shadow (A.comp e'.1) (A.endParam e') := by
      intro h
      obtain ⟨hj, hs⟩ := A.rim_injective _ _ _ (A.endParam_mem e) _ (A.endParam_mem e') h
      obtain ⟨j, b⟩ := e
      obtain ⟨j', b'⟩ := e'
      obtain rfl : j = j' := hj
      refine he (Prod.ext rfl ?_)
      cases b <;> cases b' <;>
        simp only [endParam, Bool.false_eq_true, if_false, if_true] at hs ⊢ <;>
          linarith [A.lo_lt j]
    obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds hne
    filter_upwards [hball ((L.contDiff_shadow_infty _).continuous.continuousAt.preimage_mem_nhds
        hU),
      hball ((L.contDiff_shadow_infty _).continuous.continuousAt.preimage_mem_nhds hV)]
      with δ hx hy _ x y hxd hyd h
    exact Set.disjoint_left.1 hd (hx x hxd) (h ▸ hy y hyd : _ ∈ V)
  obtain ⟨δ, e0, e1, e1', e2, e3, e4, hδ⟩ :=
    ((hsmall hδ₀).and (h1.and (h1'.and (h2.and (h3.and (h4.and
      (self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0)))))))).exists
  exact ⟨δ, hδ, e0, e1, e1', e2, e3, e4⟩

/-- **Descending arcs are a core of descending arcs over a larger disc**, which have their
directions and end as near theirs as desired. -/
theorem exists_enlarged (A : L.DescendingArcs c r m) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (r₂ : ℝ) (A₂ : L.DescendingArcs c r₂ m), A₂.comp = A.comp ∧ A₂.dir = A.dir ∧
      (∀ j, A.lo j - δ₀ < A₂.lo j ∧ A₂.hi j < A.hi j + δ₀) ∧ A₂.IsCore r A.lo A.hi := by
  obtain ⟨δ, hδ, hδδ₀, hlen, hgap, hneg, hpos, hsep⟩ := exists_nearLength A hδ₀
  set D := fun i => L.sqDist c i with hD
  have hDc : ∀ i, Continuous (D i) := fun i => L.continuous_sqDist c i
  have hanti : ∀ j, StrictAntiOn (D (A.comp j)) (Icc (A.lo j - δ) (A.lo j + δ)) := fun j =>
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hDc _).continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
      linarith [hneg j s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  have hmono : ∀ j, StrictMonoOn (D (A.comp j)) (Icc (A.hi j - δ) (A.hi j + δ)) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hDc _).continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
      linarith [hpos j s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  have hloD : ∀ j, r ^ 2 < D (A.comp j) (A.lo j - δ) := fun j => by
    rw [← A.sqDist_lo j]
    exact hanti j ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhiD : ∀ j, r ^ 2 < D (A.comp j) (A.hi j + δ) := fun j => by
    rw [← A.sqDist_hi j]
    exact hmono j ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- the rest of the link stays away
  set K := fun i => Icc (0 : ℝ) 1 ∩ ⋂ (j) (_ : A.comp j = i) (k : ℤ),
    {s : ℝ | s + k ∉ Ioo (A.lo j - δ) (A.hi j + δ)} with hK
  have hKc : ∀ i, IsCompact (K i) := fun i => isCompact_Icc.inter_right <|
    isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun k =>
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun s : ℝ => s + (k : ℝ))).isClosed_compl
  have hKD : ∀ i, ∀ᶠ ρ in 𝓝[>] r, ∀ s ∈ K i, ρ ^ 2 < D i s := by
    intro i
    rcases (K i).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨s₀, hs₀, hle⟩ := (hKc i).exists_isMinOn h (hDc i).continuousOn
    have h0 : r ^ 2 < D i s₀ := by
      by_contra hn
      obtain ⟨j, hj, k, hk⟩ := A.cover i s₀ (not_lt.1 hn)
      refine (mem_iInter.1 (mem_iInter₂.1 hs₀.2 j hj) k) ⟨?_, ?_⟩ <;> linarith [hk.1, hk.2]
    filter_upwards [nhdsWithin_le_nhds
      ((continuous_pow 2).continuousAt.eventually (gt_mem_nhds h0))] with ρ hρ s hs
    exact hρ.trans_le (hle hs)
  obtain ⟨ρ, hρK, hρlo, hρhi, hrρ⟩ : ∃ ρ, (∀ i, ∀ s ∈ K i, ρ ^ 2 < D i s) ∧
      (∀ j, ρ ^ 2 < D (A.comp j) (A.lo j - δ)) ∧ (∀ j, ρ ^ 2 < D (A.comp j) (A.hi j + δ)) ∧
      r < ρ :=
    ((eventually_all.2 hKD).and (((eventually_all.2 fun j => nhdsWithin_le_nhds
        ((continuous_pow 2).continuousAt.eventually (gt_mem_nhds (hloD j)))) :
          ∀ᶠ ρ in 𝓝[>] r, ∀ j, ρ ^ 2 < D (A.comp j) (A.lo j - δ)).and
      (((eventually_all.2 fun j => nhdsWithin_le_nhds
        ((continuous_pow 2).continuousAt.eventually (gt_mem_nhds (hhiD j)))) :
          ∀ᶠ ρ in 𝓝[>] r, ∀ j, ρ ^ 2 < D (A.comp j) (A.hi j + δ)).and
        eventually_mem_nhdsWithin))).exists
  have hρ0 : 0 < ρ := A.radius_pos.trans hrρ
  have hr2 : r ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hrρ A.radius_pos.le two_ne_zero
  choose a ha hDa using fun j => intermediate_value_Ioo' (by linarith) (hDc (A.comp j)).continuousOn
    (show ρ ^ 2 ∈ Ioo (D (A.comp j) (A.lo j)) (D (A.comp j) (A.lo j - δ)) from
      ⟨(A.sqDist_lo j).trans_lt hr2, hρlo j⟩)
  choose b hb hDb using fun j => intermediate_value_Ioo (by linarith) (hDc (A.comp j)).continuousOn
    (show ρ ^ 2 ∈ Ioo (D (A.comp j) (A.hi j)) (D (A.comp j) (A.hi j + δ)) from
      ⟨(A.sqDist_hi j).trans_lt hr2, hρhi j⟩)
  -- position of a parameter of a longer arc
  have hleft : ∀ j, ∀ s ∈ Icc (a j) (A.lo j), r ^ 2 ≤ D (A.comp j) s ∧
      (a j < s → D (A.comp j) s < ρ ^ 2) := by
    intro j s hs
    have hs' : s ∈ Icc (A.lo j - δ) (A.lo j + δ) :=
      ⟨by linarith [(ha j).1, hs.1], by linarith [hs.2]⟩
    refine ⟨(A.sqDist_lo j).ge.trans ((hanti j).antitoneOn hs' ⟨by linarith, by linarith⟩ hs.2),
      fun h => (hDa j) ▸ hanti j ⟨(ha j).1.le, by linarith [(ha j).2]⟩ hs' h⟩
  have hright : ∀ j, ∀ s ∈ Icc (A.hi j) (b j), r ^ 2 ≤ D (A.comp j) s ∧
      (s < b j → D (A.comp j) s < ρ ^ 2) := by
    intro j s hs
    have hs' : s ∈ Icc (A.hi j - δ) (A.hi j + δ) :=
      ⟨by linarith [hs.1], by linarith [(hb j).2, hs.2]⟩
    refine ⟨(A.sqDist_hi j).ge.trans ((hmono j).monotoneOn ⟨by linarith, by linarith⟩ hs' hs.1),
      fun h => (hDb j) ▸ hmono j hs' ⟨by linarith [(hb j).1], (hb j).2.le⟩ h⟩
  have hiff : ∀ j, ∀ s ∈ Icc (a j) (b j), D (A.comp j) s < r ^ 2 ↔ s ∈ Ioo (A.lo j) (A.hi j) := by
    intro j s hs
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => A.mem_open j s h⟩ <;> by_contra hn
    exacts [(hleft j s ⟨hs.1, not_lt.1 hn⟩).1.not_gt h, (hright j s ⟨not_lt.1 hn, hs.2⟩).1.not_gt h]
  have hnear : ∀ j, ∀ s ∈ Icc (a j) (b j), s ∉ Ioo (A.lo j) (A.hi j) →
      ∃ e : Bool, |s - A.endParam (j, e)| ≤ δ := by
    intro j s hs hn
    rcases not_and_or.1 hn with h | h
    · refine ⟨false, abs_le.2 ?_⟩
      simp only [endParam, Bool.false_eq_true, if_false]
      exact ⟨by linarith [(ha j).1, hs.1], by linarith [not_lt.1 h]⟩
    · refine ⟨true, abs_le.2 ?_⟩
      simp only [endParam, if_true]
      exact ⟨by linarith [not_lt.1 h], by linarith [(hb j).2, hs.2]⟩
  have hsimple : ∀ j j', ∀ s ∈ Icc (a j) (b j), ∀ u ∈ Icc (a j') (b j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u → s ∉ Ioo (A.lo j) (A.hi j) →
        j = j' ∧ s = u := by
    intro j j' s hs u hu heq hout
    have hDeq : D (A.comp j) s = D (A.comp j') u := by simp only [hD, sqDist, heq]
    have hout' : u ∉ Ioo (A.lo j') (A.hi j') := fun h =>
      hout ((hiff j s hs).1 (hDeq ▸ (hiff j' u hu).2 h))
    obtain ⟨e, hse⟩ := hnear j s hs hout
    obtain ⟨e', hue⟩ := hnear j' u hu hout'
    by_cases hee : (j, e) = (j', e')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hee
      refine ⟨rfl, ?_⟩
      cases e <;> simp only [endParam, Bool.false_eq_true, if_false, if_true] at hse hue <;>
        obtain ⟨h1, h2⟩ := abs_le.1 hse <;> obtain ⟨h3, h4⟩ := abs_le.1 hue
      · exact (hanti j).injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hDeq
      · exact (hmono j).injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hDeq
    · exact absurd heq (hsep _ _ hee s u hse hue)
  have hinner : ∀ j, ∀ s ∈ Ioo (A.lo j) (A.hi j), s ∈ Icc (A.lo j) (A.hi j) := fun _ _ hs =>
    Ioo_subset_Icc_self hs
  have hord : ∀ j j', ∀ s ∈ Icc (a j) (b j), ∀ u ∈ Icc (a j') (b j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u →
      (j = j' ∧ s = u) ∨ s ∈ Ioo (A.lo j) (A.hi j) ∧ u ∈ Ioo (A.lo j') (A.hi j') := by
    intro j j' s hs u hu heq
    by_cases h : s ∈ Ioo (A.lo j) (A.hi j)
    · refine .inr ⟨h, (hiff j' u hu).1 ?_⟩
      have h' := (hiff j s hs).2 h
      simp only [hD, sqDist, heq] at h'
      exact h'
    · exact .inl (hsimple j j' s hs u hu heq h)
  have hspeed : ∀ j, ∀ s ∈ Icc (a j) (b j), s ∉ Ioo (A.lo j) (A.hi j) →
      L.radialSpeed c (A.comp j) s ≠ 0 := by
    intro j s hs hn
    obtain ⟨e, he⟩ := hnear j s hs hn
    cases e <;> simp only [endParam, Bool.false_eq_true, if_false, if_true] at he
    exacts [(hneg j s he).ne, (hpos j s he).ne']
  let A₂ : L.DescendingArcs c ρ m :=
    { comp := A.comp
      lo := a
      hi := b
      dir := A.dir
      dir_eq := A.dir_eq
      radius_pos := hρ0
      lo_lt := fun j => by linarith [(ha j).2, (hb j).1, A.lo_lt j]
      hi_lt := fun j => by linarith [(ha j).1, (hb j).2, hgap j]
      cover := fun i s hs => ?cover
      inj := fun j j' s hs u hu he => by
        rcases hord j j' s hs u hu (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1)) he)
          with h | ⟨h, h'⟩
        exacts [h, A.inj j j' s (hinner j s h) u (hinner j' u h') he]
      mem_open := fun j s hs => ?mem
      sqDist_lo := hDa
      sqDist_hi := hDb
      speed_lo := fun j => hneg j _ (abs_le.2 ⟨by linarith [(ha j).1], by linarith [(ha j).2]⟩)
      speed_hi := fun j => hpos j _ (abs_le.2 ⟨by linarith [(hb j).1], by linarith [(hb j).2]⟩)
      rim_injective := fun j j' s hs u hu he => by
        have hmem : ∀ j, ∀ s ∈ ({a j, b j} : Set ℝ),
            s ∈ Icc (a j) (b j) ∧ s ∉ Ioo (A.lo j) (A.hi j) := by
          rintro j s (rfl | rfl)
          · exact ⟨⟨le_rfl, by linarith [(ha j).2, (hb j).1, A.lo_lt j]⟩,
              fun h => by linarith [h.1, (ha j).2]⟩
          · exact ⟨⟨by linarith [(ha j).2, (hb j).1, A.lo_lt j], le_rfl⟩,
              fun h => by linarith [h.2, (hb j).1]⟩
        exact hsimple j j' s (hmem j s hs).1 u (hmem j' u hu).1 he (hmem j s hs).2
      later_higher := fun j j' s hs u hu hlt he => by
        rcases hord j j' s hs u hu he with ⟨rfl, rfl⟩ | ⟨h, h'⟩
        · rcases hlt with h | ⟨-, h⟩ <;> exact absurd h (lt_irrefl _)
        · exact A.later_higher j j' s (hinner j s h) u (hinner j' u h') hlt he
      steady := fun j s hs => by
        by_cases h : s ∈ Ioo (A.lo j) (A.hi j)
        · exact A.steady j s (hinner j s h)
        · exact .inl fun h0 => hspeed j s hs h (by simp [radialSpeed, h0]) }
  case cover =>
    have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hsD : D i (Int.fract s) ≤ ρ ^ 2 := by
      have : L.shadow i (Int.fract s) = L.shadow i s := by
        rw [show Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) by push_cast; exact sub_eq_add_neg _ _,
          L.shadow_add_int]
      simp only [hD, sqDist, this]
      exact hs
    obtain ⟨j, hj, k, hk⟩ : ∃ j, A.comp j = i ∧ ∃ k : ℤ,
        Int.fract s + k ∈ Ioo (A.lo j - δ) (A.hi j + δ) := by
      by_contra hn
      push Not at hn
      exact (hρK i _ ⟨hfr, mem_iInter₂.2 fun j hj => mem_iInter.2 fun k => hn j hj k⟩).not_ge hsD
    refine ⟨j, hj, k - ⌊s⌋, ?_⟩
    have hx : s + ((k - ⌊s⌋ : ℤ) : ℝ) = Int.fract s + k := by
      push_cast [Int.fract]; ring
    rw [hx]
    subst hj
    rw [show D (A.comp j) (Int.fract s) = D (A.comp j) (Int.fract s + k) by
      simp only [hD, sqDist, L.shadow_add_int]] at hsD
    constructor <;> by_contra hn
    · have := hanti j ⟨hk.1.le, by linarith [not_le.1 hn, (ha j).2]⟩
        ⟨(ha j).1.le, by linarith [(ha j).2]⟩ (not_le.1 hn)
      linarith [hDa j]
    · have := hmono j ⟨by linarith [(hb j).1], (hb j).2.le⟩
        ⟨by linarith [not_le.1 hn, (hb j).1], hk.2.le⟩ (not_le.1 hn)
      linarith [hDb j]
  case mem =>
    show D (A.comp j) s < ρ ^ 2
    by_cases h : s ∈ Ioo (A.lo j) (A.hi j)
    · exact ((hiff j s (Ioo_subset_Icc_self hs)).2 h).trans hr2
    · rcases not_and_or.1 h with h | h
      exacts [(hleft j s ⟨hs.1.le, not_lt.1 h⟩).2 hs.1, (hright j s ⟨not_lt.1 h, hs.2.le⟩).2 hs.2]
  refine ⟨ρ, A₂, rfl, rfl, fun j => ⟨?_, ?_⟩, A.radius_pos, hrρ, fun j => (ha j).2, A.lo_lt,
    fun j => (hb j).1, A.sqDist_lo, A.sqDist_hi, fun j s hs => hneg j s (abs_le.2 ⟨?_, ?_⟩),
    fun j s hs => hpos j s (abs_le.2 ⟨?_, ?_⟩), hiff, hsimple⟩
  · show A.lo j - δ₀ < a j
    linarith [(ha j).1]
  · show b j < A.hi j + δ₀
    linarith [(hb j).2]
  · linarith [(ha j).1, hs.1]
  · linarith [hs.2]
  · linarith [hs.1]
  · linarith [(hb j).2, hs.2]

end Canon.Link.DescendingArcs

end
