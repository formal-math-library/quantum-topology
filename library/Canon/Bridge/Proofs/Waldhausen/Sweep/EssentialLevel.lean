import Canon.Bridge.Proofs.Waldhausen.Sweep.LevelDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs

/-!
# An essential curve on some level

Let a function on a closed connected surface have finitely many critical points, none of which
costs more than one dimension of lifts and no more than two on one level.  If four circle-valued
maps have no non-zero combination with a lift, a curve of some regular level bounds no disc: else
some interval around one critical value would carry all four from lifting above it to having two
independent combinations that lift everywhere.

## Main results

* `WaldhausenSphere.Sweep.exists_level_circle_no_disc`
-/

open Set Metric Filter Topology Function Canon Manifold3.Sweep

namespace WaldhausenSphere.Sweep

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A real number just below `a` with no member of a finite set from it up to `a`. -/
theorem exists_lt_forall_notMem {V : Set ℝ} (hV : V.Finite) {a : ℝ} (ha : a ∉ V) :
    ∃ a' < a, ∀ v ∈ V, a' < v → a < v := by
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
    (hV.isClosed.isOpen_compl.mem_nhds ha) (exists_lt a)
  exact ⟨l, hl, fun v hv hlv => not_le.1 fun hva => hsub ⟨hlv, hva⟩ hv⟩

/-- A property that fails at `a` and holds at `b` does so at the ends of an interval with at most
one member of a finite set. -/
theorem exists_change {V : Finset ℝ} {P : ℝ → Prop} {a b : ℝ} (hab : a < b) (ha : a ∉ V)
    (hb : b ∉ V) (hPa : ¬P a) (hPb : P b) :
    ∃ a' b', a' < b' ∧ a' ∉ V ∧ b' ∉ V ∧ ¬P a' ∧ P b' ∧
      (V.filter fun v => a' < v ∧ v < b').card ≤ 1 := by
  induction hn : (V.filter fun v => a < v ∧ v < b).card using Nat.strong_induction_on
    generalizing a b with
  | _ n ih =>
    by_cases h1 : (V.filter fun v => a < v ∧ v < b).card ≤ 1
    · exact ⟨a, b, hab, ha, hb, hPa, hPb, h1⟩
    obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.1 (not_le.1 h1)
    obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y, x ∈ V.filter (fun v => a < v ∧ v < b) ∧
        y ∈ V.filter (fun v => a < v ∧ v < b) ∧ x < y := by
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨v, w, hv, hw, h⟩, ⟨w, v, hw, hv, h⟩]
    obtain ⟨c, hc, hcV⟩ := ((Ioo_infinite hxy).sdiff V.finite_toSet).nonempty
    simp only [Finset.mem_filter] at hx hy
    have hac : a < c := hx.2.1.trans hc.1
    have hcb : c < b := hc.2.trans hy.2.2
    by_cases hPc : P c
    · refine ih _ ?_ hac ha hcV hPa hPc rfl
      rw [← hn]
      refine Finset.card_lt_card ⟨fun v hv => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.1, hv.2.2.trans hcb⟩
      · have := h (show y ∈ V.filter (fun v => a < v ∧ v < b) by simp [hy.1, hy.2.1, hy.2.2])
        simp only [Finset.mem_filter] at this
        linarith [this.2.2, hc.2]
    · refine ih _ ?_ hcb hcV hb hPc hPb rfl
      rw [← hn]
      refine Finset.card_lt_card ⟨fun v hv => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hac.trans hv.2.1, hv.2.2⟩
      · have := h (show x ∈ V.filter (fun v => a < v ∧ v < b) by simp [hx.1, hx.2.1, hx.2.2])
        simp only [Finset.mem_filter] at this
        linarith [this.2.1, hc.1]

variable [CompactSpace X] [PreconnectedSpace X]

/-- With four circle-valued maps of which no non-zero combination lifts, some regular level has a
circle that bounds no disc. -/
theorem exists_level_circle_no_disc [Nonempty X] (hX : HasPlaneCharts X) {f : X → ℝ}
    (hf : Continuous f) (C : Finset X) (htwo : ∀ x ∈ C, HasTwoPieces f x)
    (hreg : ∀ x, x ∉ C → HasOnePiece f x ∧ HasOnePiece (fun y => -f y) x ∧
      x ∈ closure {y | f x < f y})
    (hcard : ∀ t, (C.filter fun x => f x = t).card ≤ 2)
    (harcs : ∀ a, (∀ x ∈ C, f x ≠ a) → HasArcs {x | f x = a})
    {e : Fin 4 → X → Circle} (he : ∀ j, Continuous (e j))
    (hind : ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬HasLift (combination e n) univ) :
    ∃ a, (∀ x ∈ C, f x ≠ a) ∧ ∃ γ : C(Circle, X), Injective γ ∧ range γ ⊆ {x | f x = a} ∧
      ¬∃ D, IsDiscMap D ∧ D '' sphere 0 1 = range γ := by
  classical
  by_contra! hno
  set V := C.image f
  have hV : ∀ {a}, a ∉ V → ∀ x ∈ C, f x ≠ a := fun {a} ha x hx h =>
    ha (Finset.mem_image.2 ⟨x, hx, h⟩)
  have hdich : ∀ a, a ∉ V → ¬(∀ j, HasLift (e j) {x | a ≤ f x}) →
      ∀ c : X → Circle, Continuous c → HasLift c {x | a ≤ f x} → HasLift c univ := by
    intro a ha hP
    have hL : IsCompact {x | f x = a} := (isClosed_eq hf continuous_const).isCompact
    have harc := harcs a (hV ha)
    refine (hasLift_dichotomy hX hf (finite_image_connectedComponentIn hL harc) ?_ ?_ ?_
      (fun x hx => (hreg x fun h => hV ha x h hx).1)
      (fun x hx => (hreg x fun h => hV ha x h hx).2.1)).resolve_left fun h => hP fun j => h _ (he j)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨γ, hγ, hγr⟩ := exists_circle_range_eq hL harc hx
      obtain ⟨D, hD, hDs⟩ := hno a (hV ha) γ hγ (hγr ▸ connectedComponentIn_subset _ _)
      exact ⟨D, hD, hDs.trans hγr⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      refine disjoint_left.2 fun z hzx hzy => hne ?_
      rw [connectedComponentIn_eq hzx, connectedComponentIn_eq hzy]
    · refine Subset.antisymm (sUnion_subset ?_) fun x hx =>
        mem_sUnion.2 ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩
      rintro _ ⟨x, -, rfl⟩
      exact connectedComponentIn_subset _ _
  obtain ⟨lo, hlo⟩ := (isCompact_range hf).bddBelow
  obtain ⟨hi, hhi⟩ := (isCompact_range hf).bddAbove
  have hout : ∀ t, (t < lo ∨ hi < t) → t ∉ V := fun t ht h => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
    rcases ht with ht | ht
    exacts [not_le.2 ht (hlo ⟨x, rfl⟩), not_le.2 ht (hhi ⟨x, rfl⟩)]
  have hlohi : lo ≤ hi := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (hlo ⟨x, rfl⟩).trans (hhi ⟨x, rfl⟩)
  have hsingle : ∀ j : Fin 4, combination e (Pi.single j 1) = e j := fun j => funext fun x => by
    rw [combination, Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (by simp), Pi.single_eq_same, zpow_one]
  obtain ⟨a, b, hab, ha, hb, hPa, hPb, hbetween⟩ :=
    exists_change (V := V) (P := fun t => ∀ j, HasLift (e j) {x | t ≤ f x})
      (a := lo - 1) (b := hi + 1) (by linarith) (hout _ (Or.inl (by linarith)))
      (hout _ (Or.inr (by linarith)))
      (fun h => hind (Pi.single (0 : Fin 4) 1) (by simp) (by
        rw [hsingle]
        exact (h 0).mono fun x _ => show lo - 1 ≤ f x by linarith [hlo ⟨x, rfl⟩]))
      fun j => ⟨0, continuousOn_const, fun x (hx : hi + 1 ≤ f x) =>
        absurd (hhi ⟨x, rfl⟩) (by linarith)⟩
  obtain ⟨a', ha', ha'V⟩ := exists_lt_forall_notMem V.finite_toSet ha
  choose L hL hLe using hPb
  have hk : (C.filter fun x => a' < f x ∧ f x ≤ b).card ≤ 2 := by
    rcases (C.filter fun x => a' < f x ∧ f x ≤ b).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · simp [h]
    refine (Finset.card_le_card fun x hx => ?_).trans (hcard (f x₀))
    simp only [Finset.mem_filter] at hx hx₀ ⊢
    have hval : ∀ y ∈ C, a' < f y → f y ≤ b → f y ∈ V.filter fun v => a < v ∧ v < b :=
      fun y hy h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f hy,
        ha'V _ (Finset.mem_image_of_mem f hy) h1, h2.lt_of_ne (hV hb y hy)⟩
    exact ⟨hx.1, Finset.card_le_one.1 hbetween _ (hval x hx.1 hx.2.1 hx.2.2) _
      (hval x₀ hx₀.1 hx₀.2.1 hx₀.2.2)⟩
  obtain ⟨n, g, hn, hg, -⟩ := exists_lifts_superlevel hf he C htwo (ha'.trans hab).le
    (fun x hx _ _ => ⟨(hreg x hx).1, (hreg x hx).2.2⟩) (d := 2) hk
    (⟨fun i => Pi.single i 1, L, by
        simpa using Pi.linearIndependent_single_one (Fin 4) ℤ,
      fun i => ⟨(hL i).mono fun y (hy : b < f y) => show b ≤ f y from hy.le,
        fun y hy => (hLe i y (show b ≤ f y from hy.le)).trans (congrFun (hsingle i) y).symm⟩,
      fun x hx => hx.elim⟩)
  exact hind (n 0) (hn.ne_zero 0) (hdich a ha hPa _ (continuous_combination he _)
    ⟨g 0, (hg 0).1.mono fun x (hx : a ≤ f x) => ha'.trans_le hx,
      fun x hx => (hg 0).2 x (ha'.trans_le hx)⟩)

end WaldhausenSphere.Sweep
