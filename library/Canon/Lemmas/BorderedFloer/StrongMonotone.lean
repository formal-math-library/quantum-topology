/-
Weakly boundary monotone curves with strongly boundary monotone asymptotics.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs

/-!
# Strong boundary monotonicity of curves

A weakly boundary monotone curve may meet an arc several times at one height.  If its first
generator and the chords at its punctures are strongly boundary monotone, it does not.  For, going
up, the arcs that the curve meets, with their multiplicities, change only at the heights of the
punctures, and there the arcs of the initial points of the chords are replaced by those of the
final points.

## Main result

* `BorderedFloer.IsWeakCurve.isStrongAt`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer

open CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type}

variable (H) in
/-- At the height `t` every arc is met in at most one point. -/
def IsStrongAt (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (t : ℝ) : Prop :=
  ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.arc i)}.Subsingleton

namespace IsWeakCurve

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- **The arcs near a height.**  Let `k` points of the surface with labels have nearby points over
the heights of a filter, off the punctures and on the arcs of the labels.  Then these are all points
on arcs over those heights. -/
theorem eventually_labels (h : IsWeakCurve H J Pm Pp E u v) {ι : Type*} [Finite ι]
    (hcard : Nat.card ι = k) {pt : ι → X} (hpt : Function.Injective pt) {lab : ι → Fin (2 * k)}
    {l : Filter ℝ} (hnear : ∀ j, ∀ M ∈ 𝓝 (pt j), ∀ᶠ t : ℝ in l, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (lab j)))
    (hfree : ∀ᶠ t : ℝ in l, ∀ q ∈ E, v q ≠ 1 + t * Complex.I) :
    ∀ᶠ t in l, arcsAt H Pm Pp E u v t = range lab ∧
      (IsStrongAt H Pm Pp E u v t ↔ Function.Injective lab) := by
  have := h.source.1
  have := h.source.2
  have : T2Space X := BorderedRiemannSurface.toT2Space
  obtain ⟨W, hW, hdisj⟩ := (finite_range pt).t2_separation
  filter_upwards [eventually_all.2 fun j => hnear j _ ((hW (pt j)).2.mem_nhds (hW (pt j)).1), hfree]
    with t ht htE
  choose p hpW hpP hvp hup using ht
  have hinj : Function.Injective p := fun a b hab => hpt (by
    by_contra hne
    exact disjoint_left.1 (hdisj (mem_range_self a) (mem_range_self b) hne) (hpW a) (hab ▸ hpW b))
  have huniq : ∀ {q : X} {i j}, q ∉ Pm ∪ Pp ∪ E → u q ∈ range (H.arc i) → u q ∈ range (H.arc j) →
      i = j := fun {q i j} hq hi hj => by
    by_contra hne
    exact hq (.inr ((h.eq_puncture_iff q).1 ((H.arc_spec.2 i j hne).subset ⟨hi, hj⟩)))
  -- all points on arcs over the height are among the nearby points
  have hall : {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)} =
      range p := by
    have hk := h.ncard_arc_add_east t
    rw [show {q | q ∈ E ∧ v q = 1 + t * Complex.I} = ∅ from
      eq_empty_of_forall_notMem fun q hq => htE q hq.1 hq.2, ncard_empty, add_zero] at hk
    refine (eq_of_subset_of_ncard_le ?_ ?_ ?_).symm
    · rintro _ ⟨j, rfl⟩
      exact ⟨hpP j, hvp j, mem_iUnion.2 ⟨_, hup j⟩⟩
    · rw [hk, ← image_univ, hinj.injOn.ncard_image, ncard_univ, hcard]
    · exact (h.ncard_punctures.2.2.1 (1 + t * Complex.I) (by simp)).1.subset
        fun q hq => ⟨fun h' => hq.1 (.inl h'), hq.2.1⟩
  have hmem : ∀ q, q ∉ Pm ∪ Pp ∪ E → v q = 1 + t * Complex.I → ∀ i, u q ∈ range (H.arc i) →
      ∃ j, p j = q ∧ lab j = i := fun q hq hvq i hi => by
    obtain ⟨j, rfl⟩ := hall.subset ⟨hq, hvq, mem_iUnion.2 ⟨i, hi⟩⟩
    exact ⟨j, rfl, huniq hq (hup j) hi⟩
  refine ⟨Subset.antisymm ?_ ?_, fun hs a b hab => hinj ?_, fun hl i q hq r hr => ?_⟩
  · rintro i ⟨q, hq, hvq, hi⟩
    obtain ⟨j, -, rfl⟩ := hmem q hq hvq i hi
    exact mem_range_self j
  · rintro _ ⟨j, rfl⟩
    exact ⟨p j, hpP j, hvp j, hup j⟩
  · exact hs (lab a) ⟨hpP a, hvp a, hup a⟩ ⟨hpP b, hvp b, hab ▸ hup b⟩
  · obtain ⟨a, rfl, ha⟩ := hmem q hq.1 hq.2.1 i hq.2.2
    obtain ⟨b, rfl, hb⟩ := hmem r hr.1 hr.2.1 i hr.2.2
    rw [hl (ha.trans hb.symm)]

/-- **The two sides of a height.**  The points on arcs over the height `T` and the punctures there
continue to the points on arcs over nearby heights: the punctures to the arcs of the final points of
their chords above, and to those of the initial points below. -/
theorem exists_labels (h : IsWeakCurve H J Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {chord : E → Fin (4 * k) × Fin (4 * k)} (hch : ∀ q : E, H.HasChord u q (chord q)) (T : ℝ) :
    ∃ (A : Type) (a : A → Fin (2 * k)),
      let below := Sum.elim a fun q : {q : E // v q = 1 + T * Complex.I} => Z.matching (chord q).1
      let above := Sum.elim a fun q : {q : E // v q = 1 + T * Complex.I} => Z.matching (chord q).2
      (arcsAt H Pm Pp E u v T = range a ∧
        (IsStrongAt H Pm Pp E u v T ↔ Function.Injective a)) ∧
      (∀ᶠ t in 𝓝[<] T, arcsAt H Pm Pp E u v t = range below ∧
        (IsStrongAt H Pm Pp E u v t ↔ Function.Injective below)) ∧
      ∀ᶠ t in 𝓝[>] T, arcsAt H Pm Pp E u v t = range above ∧
        (IsStrongAt H Pm Pp E u v t ↔ Function.Injective above) := by
  have := h.source.1
  have := h.source.2
  set A := {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + T * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)} with hA
  set B := {q : E // v q = 1 + T * Complex.I}
  have hAfin : A.Finite := (h.ncard_punctures.2.2.1 (1 + T * Complex.I) (by simp)).1.subset
    fun q hq => ⟨fun h' => hq.1 (.inl h'), hq.2.1⟩
  have : Finite A := hAfin.to_subtype
  have : Finite E := (h.punctures.1.subset subset_union_right).to_subtype
  choose a ha using fun q : A => mem_iUnion.1 q.2.2.2
  have huniq : ∀ (q : A) {i}, u q ∈ range (H.arc i) → a q = i := fun q i hi => by
    by_contra hne
    exact q.2.1 (.inr ((h.eq_puncture_iff _).1 ((H.arc_spec.2 _ i hne).subset ⟨ha q, hi⟩)))
  have hinj : Function.Injective (Sum.elim (Subtype.val : A → X) fun q : B => (q.1 : X)) :=
    Function.Injective.sumElim Subtype.val_injective
      (fun b c hbc => Subtype.ext (Subtype.ext hbc)) fun q c hqc => q.2.1 (.inr (hqc ▸ c.1.2))
  have hcard : Nat.card (A ⊕ B) = k := by
    rw [Nat.card_sum, Nat.card_coe_set_eq, ← h.ncard_arc_add_east T, ← Nat.card_coe_set_eq
      {q | q ∈ E ∧ v q = 1 + T * Complex.I}]
    exact congrArg _ (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E)
      fun q => v q = 1 + T * Complex.I))
  have key : ∀ {l : Filter ℝ} (_ : l ≤ 𝓝[≠] T) {f : B → Fin (2 * k)}
      (_ : ∀ c : B, ∀ M ∈ 𝓝 (c.1 : X), ∀ᶠ t : ℝ in l, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
        v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (f c))),
      ∀ᶠ t in l, arcsAt H Pm Pp E u v t = range (Sum.elim a f) ∧
        (IsStrongAt H Pm Pp E u v t ↔ Function.Injective (Sum.elim a f)) := fun {l} hl f hf => by
    refine h.eventually_labels hcard hinj ?_ ((h.eventually_ne_east T).filter_mono hl)
    rintro (q | c) M hM
    · exact (hl.trans nhdsWithin_le_nhds)
        (h.eventually_exists_near q.2.1 q.2.2.1 (ha q) hM)
    · exact hf c M hM
  have hside := fun (c : B) M (hM : M ∈ 𝓝 (c.1 : X)) =>
    h.eventually_exists_near_sides hV hJ c.1.2 (hch c.1) c.2 hM
  refine ⟨A, a, ⟨?_, fun hs q r hqr => ?_, fun hinj' i q hq r hr => ?_⟩,
    key (nhdsWithin_mono _ fun t (ht : t < T) => ne_of_lt ht) fun c M hM => (hside c M hM).2,
    key (nhdsWithin_mono _ fun t (ht : T < t) => ne_of_gt ht) fun c M hM => (hside c M hM).1⟩
  · refine Subset.antisymm (fun i ⟨q, hq, hvq, hi⟩ => ?_) ?_
    · exact ⟨⟨q, hq, hvq, mem_iUnion.2 ⟨i, hi⟩⟩, huniq _ hi⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, q.2.1, q.2.2.1, ha q⟩
  · exact Subtype.ext (hs (a q) ⟨q.2.1, q.2.2.1, ha q⟩ ⟨r.2.1, r.2.2.1, hqr ▸ ha r⟩)
  · exact congrArg Subtype.val (hinj' ((huniq ⟨q, hq.1, hq.2.1, mem_iUnion.2 ⟨i, hq.2.2⟩⟩
      hq.2.2).trans (huniq ⟨r, hr.1, hr.2.1, mem_iUnion.2 ⟨i, hr.2.2⟩⟩ hr.2.2).symm))

/-- Between two heights with no puncture between them the arcs do not change, and if every arc is
met in at most one point at the first, it is at the second. -/
theorem arcsAt_eq_of_noPuncture (h : IsWeakCurve H J Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {chord : E → Fin (4 * k) × Fin (4 * k)} (hch : ∀ q : E, H.HasChord u q (chord q)) {S : Set ℝ}
    (hS : IsPreconnected S) (hE : ∀ q ∈ E, ∀ t ∈ S, v q ≠ 1 + t * Complex.I) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hs : IsStrongAt H Pm Pp E u v a) :
    arcsAt H Pm Pp E u v b = arcsAt H Pm Pp E u v a ∧ IsStrongAt H Pm Pp E u v b := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have key := IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun t : S => (arcsAt H Pm Pp E u v t, IsStrongAt H Pm Pp E u v t))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) ⟨a, ha⟩ ⟨b, hb⟩
  · exact ⟨(congrArg Prod.fst key).symm, (congrArg Prod.snd key).mp hs⟩
  obtain ⟨A, f, ⟨h0, h0'⟩, h1, h2⟩ := h.exists_labels hV hJ hch t
  have hempty : IsEmpty {q : E // v q = 1 + (t : ℝ) * Complex.I} :=
    ⟨fun q => hE q.1 q.1.2 t t.2 q.2⟩
  have hne : ∀ᶠ s in 𝓝[≠] (t : ℝ), (arcsAt H Pm Pp E u v s, IsStrongAt H Pm Pp E u v s) =
      (arcsAt H Pm Pp E u v t, IsStrongAt H Pm Pp E u v t) := by
    have hinj : ∀ g : {q : E // v q = 1 + (t : ℝ) * Complex.I} → Fin (2 * k),
        range (Sum.elim f g) = range f ∧
          (Function.Injective (Sum.elim f g) ↔ Function.Injective f) := fun g => by
      refine ⟨by rw [Sum.elim_range, range_eq_empty g, union_empty], fun h' => h'.comp
        Sum.inl_injective, fun h' => h'.sumElim (Function.injective_of_subsingleton g)
          fun _ q => hempty.elim q⟩
    rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup]
    exact ⟨h1.mono fun s hs => by rw [hs.1, hs.2, h0, h0', (hinj _).1, (hinj _).2],
      h2.mono fun s hs => by rw [hs.1, hs.2, h0, h0', (hinj _).1, (hinj _).2]⟩
  have hall : ∀ᶠ s in 𝓝 (t : ℝ), (arcsAt H Pm Pp E u v s, IsStrongAt H Pm Pp E u v s) =
      (arcsAt H Pm Pp E u v t, IsStrongAt H Pm Pp E u v t) :=
    (eventually_nhdsWithin_iff.1 hne).mono fun s hs => by
      by_cases h' : s = t
      · rw [h']
      · exact hs h'
  exact continuous_subtype_val.continuousAt.eventually hall

/-- Far down the arcs met are those occupied by the first generator, each once. -/
theorem eventually_arcsAt_atBot (h : IsWeakCurve H J Pm Pp E u v) {x : H.Generator}
    (hx : u '' Pm = x.1) :
    ∀ᶠ t in atBot, arcsAt H Pm Pp E u v t = ↑(H.occupied x) ∧ IsStrongAt H Pm Pp E u v t := by
  have := h.source.1
  have := h.source.2
  have hv := h.isStripMap
  have hex : ∀ i : H.occupied x, ∃ q ∈ Pm, u q ∈ range (H.arc i) := fun ⟨i, hi⟩ => by
    obtain ⟨a, hax, hai⟩ : (x.1 ∩ range (H.arc i)).Nonempty := by
      simpa [AnalyticBorderedDiagram.occupied] using hi
    obtain ⟨q, hq, rfl⟩ := hx.symm.subset hax
    exact ⟨q, hq, hai⟩
  choose pt hptP hpt using hex
  have hptE : ∀ i, pt i ∉ E := fun i h' => disjoint_left.1 h.punctures.2.2.2 (.inl (hptP i)) h'
  have hne : ∀ i, u (pt i) ≠ H.puncture := fun i h' => hptE i ((h.eq_puncture_iff _).1 h')
  have hEc : IsClosed E := (h.punctures.1.subset subset_union_right).isClosed
  refine (h.eventually_labels (ι := H.occupied x) (pt := pt) (lab := Subtype.val)
    (by rw [Nat.card_eq_finsetCard, card_occupied]) (fun i j hij => ?_) (fun i M hM => ?_) ?_).mono
    fun t ht => ⟨ht.1.trans Subtype.range_coe, ht.2.2 Subtype.val_injective⟩
  · by_contra hij'
    exact hne i ((H.arc_spec.2 i j fun e => hij' (Subtype.ext e)).subset ⟨hpt i, hij ▸ hpt j⟩)
  · obtain ⟨U, hU, -, -, -, R, hR⟩ := hv.exists_injOn_bot (hptP i)
      (inter_mem (inter_mem hM (hEc.isOpen_compl.mem_nhds (hptE i)))
        (h.continuous.1.continuousAt.preimage_mem_nhds (eventually_mem_arc (hpt i) (hne i))))
    filter_upwards [eventually_lt_atBot R] with t ht
    obtain ⟨p, hp, hpP, hpv⟩ := hR (1 + t * Complex.I) (by simp) (by simpa using ht)
    obtain ⟨⟨hpM, hpE⟩, hpu⟩ := hU hp.1
    have hP : p ∉ Pm ∪ Pp ∪ E := fun h' => h'.elim hpP hpE
    refine ⟨p, hpM, hP, hpv, hpu ?_ fun h' => hpE ((h.eq_puncture_iff p).1 h')⟩
    have hpb : p ∈ (𝓡∂ 2).boundary X := by
      by_contra hpb
      exact (hv.re_mem_Ioo hpb).2.ne (by simp [hpv])
    rcases h.boundary p ⟨hpb, hP⟩ with h1 | h1
    · exact h1.2
    · rw [hpv] at h1
      simp at h1
  · obtain ⟨R, hR⟩ := ((h.punctures.1.subset subset_union_right).image fun q => (v q).im).bddBelow
    filter_upwards [eventually_lt_atBot R] with t ht q hq hvq
    have := hR ⟨q, hq, rfl⟩
    simp [hvq] at this
    exact this.not_gt ht

/-- **Strong boundary monotonicity.**  A weakly boundary monotone curve whose first generator and
chords are strongly boundary monotone meets every arc at most once at every height. -/
theorem isStrongAt (h : IsWeakCurve H J Pm Pp E u v) {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {x : H.Generator} (hx : u '' Pm = x.1) {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hρ : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    (hchords : ∃ (τ : Fin ρs.length → ℝ)
      (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
        StrictMono τ ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
          ∀ q : E, v q = 1 + τ (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2) (t : ℝ) :
    IsStrongAt H Pm Pp E u v t := by
  classical
  obtain ⟨τ, lab, hτ, hlab, hch⟩ := hchords
  have hlevel : ∀ (q : E) (s : ℝ), v q = 1 + s * Complex.I → τ (lab q).1 = s := fun q s hs => by
    simpa using congrArg Complex.im ((hch q).1.symm.trans hs)
  have hfree : ∀ {S : Set ℝ}, IsPreconnected S → (∀ l, τ l ∉ S) → ∀ {a b : ℝ}, a ∈ S → b ∈ S →
      IsStrongAt H Pm Pp E u v a →
        arcsAt H Pm Pp E u v b = arcsAt H Pm Pp E u v a ∧ IsStrongAt H Pm Pp E u v b :=
    fun hS hτS _ _ ha hb => h.arcsAt_eq_of_noPuncture hV hJ (fun q => (hch q).2) hS
      (fun q hq s hs hvq => hτS _ (hlevel ⟨q, hq⟩ s hvq ▸ hs)) ha hb
  have key : ∀ m ≤ ρs.length, ∀ s : ℝ, (∀ l : Fin ρs.length, (l : ℕ) < m → τ l < s) →
      (∀ l : Fin ρs.length, m ≤ (l : ℕ) → s < τ l) → arcsAt H Pm Pp E u v s =
        ↑(AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take m)) ∧
          IsStrongAt H Pm Pp E u v s := by
    intro m
    induction m with
    | zero =>
      intro _ s _ hs
      obtain ⟨a, ha, has⟩ := ((h.eventually_arcsAt_atBot hx).and (eventually_le_atBot s)).exists
      have := hfree (S := Iic s) isPreconnected_Iic (fun l h => (hs l (Nat.zero_le _)).not_ge h)
        has self_mem_Iic ha.2
      exact ⟨this.1.trans ha.1, this.2⟩
    | succ m ih =>
      intro hm s hlo hhi
      set L : Fin ρs.length := ⟨m, hm⟩
      obtain ⟨A, a, -, hB, hA⟩ := h.exists_labels hV hJ (fun q => (hch q).2) (τ L)
      set O := AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take m) with hO
      obtain ⟨-, -, hstep⟩ := hρ
      obtain ⟨-, hfin, -, hnext⟩ := hstep L
      -- below the height the arcs are those left after the first `m` sets
      have hbelow : ∀ᶠ t in 𝓝[<] τ L, ∀ l : Fin ρs.length, l < L → τ l < t :=
        eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
      obtain ⟨b, hb, hbl, hbT⟩ := (hB.and (hbelow.and self_mem_nhdsWithin)).exists
      obtain ⟨hbO, hbs⟩ := ih (by omega) b (fun l hl => hbl l hl) fun l hl =>
        lt_of_lt_of_le (hbT : b < τ L) (hτ.monotone (show L ≤ l from hl))
      have hinj := hb.2.1 hbs
      have hrange := hb.1.symm.trans hbO
      -- the punctures at the height carry the set of chords
      have hmem : ∀ q : {q : E // v q = 1 + τ L * Complex.I},
          (lab q).1 = L ∧ (lab q).2 ∈ ρs[(L : ℕ)] := fun q => by
        have h1 : (lab q).1 = L := hτ.injective (hlevel q.1 _ q.2)
        have h2 : (lab q).2 ∈ ρs[((lab q).1 : ℕ)] := hlab.mapsTo (mem_univ q.1)
        exact ⟨h1, by simpa only [h1] using h2⟩
      have hsurj : ∀ c ∈ ρs[(L : ℕ)], ∃ q : {q : E // v q = 1 + τ L * Complex.I},
          (lab q).2 = c := fun c hc => by
        obtain ⟨q, -, hq⟩ := hlab.surjOn (show (L, c) ∈ _ from hc)
        exact ⟨⟨q, by rw [(hch q).1, hq]⟩, by rw [hq]⟩
      -- so above the height no arc is met twice
      have hinj' : Function.Injective (Sum.elim a fun q : {q : E // v q = 1 + τ L * Complex.I} =>
          Z.matching (lab q).2.2) := by
        refine Function.Injective.sumElim (hinj.comp Sum.inl_injective) (fun q r hqr => ?_)
          fun i q hiq => ?_
        · have h1 : (lab q).2 = (lab r).2 := hfin (hmem q).2 (hmem r).2 hqr
          exact Subtype.ext (hlab.injOn (mem_univ _) (mem_univ _)
            (Prod.ext ((hmem q).1.trans (hmem r).1.symm) h1))
        · obtain ⟨d, hd, hdq⟩ := hnext _ (hmem q).2 (by
            rw [← hiq]
            exact_mod_cast hrange.subset ⟨.inl i, rfl⟩)
          obtain ⟨r, rfl⟩ := hsurj d hd
          exact Sum.inl_ne_inr (hinj (a₁ := .inl i) (a₂ := .inr r) (hiq.trans hdq.symm))
      have hup : ∀ᶠ t in 𝓝[>] τ L, t < s :=
        (gt_mem_nhds (hlo L (Nat.lt_succ_self m))).filter_mono nhdsWithin_le_nhds
      obtain ⟨c, hc, hcs, hTc⟩ := (hA.and (hup.and self_mem_nhdsWithin)).exists
      obtain ⟨h1, h2⟩ := hfree (S := Icc c s) isPreconnected_Icc (fun l hl => by
        rcases lt_or_ge (m : ℕ) l with h' | h'
        · exact (hhi l h').not_ge hl.2
        · exact ((hτ.monotone (show l ≤ L from h')).trans_lt hTc).not_ge hl.1)
        (left_mem_Icc.2 hcs.le) (right_mem_Icc.2 hcs.le) (hc.2.2 hinj')
      refine ⟨?_, h2⟩
      have himage : ∀ f : Fin (4 * k) × Fin (4 * k) → Fin (2 * k),
          range (fun q : {q : E // v q = 1 + τ L * Complex.I} => f (lab q).2) =
            f '' ↑ρs[(L : ℕ)] := fun f => by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨q, rfl⟩
          exact mem_image_of_mem f (hmem q).2
        · rintro _ ⟨d, hd, rfl⟩
          obtain ⟨q, rfl⟩ := hsurj d hd
          exact mem_range_self q
      have hdisj : Disjoint (range a)
          (range fun q : {q : E // v q = 1 + τ L * Complex.I} => Z.matching (lab q).2.1) :=
        disjoint_left.2 fun _ ⟨i, hi⟩ ⟨q, hq⟩ =>
          Sum.inl_ne_inr (hinj (a₁ := .inl i) (a₂ := .inr q) (hi.trans hq.symm))
      rw [Sum.elim_range, himage fun c => Z.matching c.1] at hrange
      rw [himage fun c => Z.matching c.1] at hdisj
      have hsucc : AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take (m + 1)) =
          (O \ ρs[(L : ℕ)].image fun c => Z.matching c.1) ∪
            ρs[(L : ℕ)].image fun c => Z.matching c.2 := by
        rw [List.take_succ_eq_append_getElem hm, AnalyticBorderedDiagram.occupiedAfter,
          List.foldl_append]
        rfl
      rw [h1, hc.1, Sum.elim_range, himage fun c => Z.matching c.2, hsucc, Finset.coe_union,
        Finset.coe_sdiff, Finset.coe_image, Finset.coe_image, ← hrange, union_sdiff_right,
        hdisj.sdiff_eq_left]
  -- every height has the heights just below it between two levels
  have hex : ∃ m, ∀ l : Fin ρs.length, m ≤ (l : ℕ) → t ≤ τ l :=
    ⟨ρs.length, fun l hl => absurd hl (not_le.2 l.2)⟩
  have hm : Nat.find hex ≤ ρs.length := Nat.find_min' hex fun l hl => absurd hl (not_le.2 l.2)
  have hlow : ∀ l : Fin ρs.length, (l : ℕ) < Nat.find hex → τ l < t := fun l hl => by
    by_contra hlt
    exact Nat.find_min hex hl fun l' hl' => (not_lt.1 hlt).trans (hτ.monotone hl')
  obtain ⟨A, a, h0, hB, -⟩ := h.exists_labels hV hJ (fun q => (hch q).2) t
  obtain ⟨s, hs, hsl, hst⟩ := (hB.and ((eventually_all.2 fun l : Fin ρs.length =>
    eventually_imp_distrib_left.2 fun hl : (l : ℕ) < Nat.find hex =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hlow l hl))).and self_mem_nhdsWithin)).exists
  exact h0.2.2 ((hs.2.1 (key _ hm s hsl fun l hl =>
    lt_of_lt_of_le hst (Nat.find_spec hex l hl)).2).comp Sum.inl_injective)

end IsWeakCurve

end BorderedFloer
