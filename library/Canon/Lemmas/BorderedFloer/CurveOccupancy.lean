/-
The arcs of a curve of a bordered diagram change at a puncture by the ends of its chords.
-/
import Canon.Lemmas.BorderedFloer.StrongMonotone

/-!
# Occupied arcs along a curve

Just below a puncture at east infinity a curve meets the arc of the initial point of the chord,
just above it that of the final point.  As it meets `k` arcs off these heights, passing the height
of a set of chords frees the arcs of the initial points and occupies those of the final points,
and the second generator occupies the arcs left after all sets.

## Main results

* `BorderedFloer.CurveOccupancy.eventually_exists_near_sides`: the two sides of one puncture.
* `BorderedFloer.CurveOccupancy.exists_level_step`: passing one height.
* `BorderedFloer.CurveOccupancy.exists_heights`: the arcs met between the heights of the sets.
* `BorderedFloer.CurveOccupancy.occupiedAfter_eq`: the idempotents of a curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.CurveOccupancy

open CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The two sides of a puncture.** Just above a puncture at east infinity with the chord `c` the
curve meets the arc of the final point of `c`, just below it that of the initial point, in any
given neighbourhood of the puncture. -/
theorem eventually_exists_near_sides (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hch : H.HasChord u q c) {T : ℝ}
    (hT : v q = 1 + T * Complex.I) {M : Set X} (hM : M ∈ 𝓝 q) :
    (∀ᶠ t : ℝ in 𝓝[>] T, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t * Complex.I ∧
        u p ∈ range (H.arc (Z.matching c.2))) ∧
      ∀ᶠ t : ℝ in 𝓝[<] T, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t * Complex.I ∧
        u p ∈ range (H.arc (Z.matching c.1)) :=
  hc.isWeakCurve.eventually_exists_near_sides hV hJ hq hch hT hM

/-- The arcs on one side of the height `T`: those met over `T` and, one for each puncture there,
those met near it; they are different. -/
theorem eventually_arcsAt_eq (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {T : ℝ}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → X}
    (hg : BijOn g ↑ρ {q | q ∈ E ∧ v q = 1 + T * Complex.I})
    {f : Fin (4 * k) × Fin (4 * k) → Fin (2 * k)} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] T)
    (hf : ∀ c ∈ ρ, ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in l, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (f c))) :
    (∀ᶠ t in l, arcsAt H Pm Pp E u v t = arcsAt H Pm Pp E u v T ∪ f '' ↑ρ) ∧
      Disjoint (arcsAt H Pm Pp E u v T) (f '' ↑ρ) := by
  set A := arcsAt H Pm Pp E u v T
  choose pA hpA hvA huA using fun i : A => i.2
  let pt : A ⊕ ρ → X := Sum.elim pA fun c => g c
  let lab : A ⊕ ρ → Fin (2 * k) := Sum.elim Subtype.val fun c => f c
  have hpt : Function.Injective pt := by
    refine Function.Injective.sumElim (fun a b hab => Subtype.ext ?_)
      (fun a b hab => Subtype.ext (hg.injOn a.2 b.2 hab))
      fun a c hac => hpA a (.inr (hac ▸ (hg.mapsTo c.2).1))
    by_contra hne
    exact hpA a (.inr ((hc.eq_puncture_iff _).1
      ((H.arc_spec.2 _ _ hne).subset ⟨huA a, hab ▸ huA b⟩)))
  have hcard : Nat.card (A ⊕ ρ) = k := by
    have hk := ncard_arcsAt hc T
    rwa [← hg.image_eq, hg.injOn.ncard_image, ncard_coe_finset, ← Nat.card_coe_set_eq,
      ← Nat.card_eq_finsetCard, ← Nat.card_sum] at hk
  have hall := hc.isWeakCurve.eventually_labels hcard hpt (lab := lab) (l := l) (by
    rintro (i | c) M hM
    · exact (hl.trans nhdsWithin_le_nhds)
        (hc.isWeakCurve.eventually_exists_near (hpA i) (hvA i) (huA i) hM)
    · exact hf c c.2 M hM) ((hc.isWeakCurve.eventually_ne_east T).filter_mono hl)
  refine ⟨hall.mono fun t ht => ht.1.trans (by simp [lab, Sum.elim_range, image_eq_range]), ?_⟩
  obtain ⟨t, -, hi⟩ := hall.exists
  rw [disjoint_left]
  rintro i hiA ⟨c, hcρ, rfl⟩
  exact Sum.inl_ne_inr (hi.1 (fun j => (hc.monotone t).2.2 j) (a₁ := .inl ⟨f c, hiA⟩)
    (a₂ := .inr ⟨c, hcρ⟩) rfl)

/-- **Passing one height.** Above a height the curve meets the arcs it meets below, less those
of the initial points of the chords at the height, and those of their final points. -/
theorem exists_level_step (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {T : ℝ}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → X}
    (hg : BijOn g ↑ρ {q | q ∈ E ∧ v q = 1 + T * Complex.I})
    (hch : ∀ c ∈ ρ, H.HasChord u (g c) c) :
    ∃ B : Set (Fin (2 * k)), (∀ᶠ t in 𝓝[<] T, arcsAt H Pm Pp E u v t = B) ∧
      ∀ᶠ t in 𝓝[>] T, arcsAt H Pm Pp E u v t =
        (B \ (fun c => Z.matching c.1) '' (ρ : Set (Fin (4 * k) × Fin (4 * k)))) ∪
          (fun c => Z.matching c.2) '' (ρ : Set (Fin (4 * k) × Fin (4 * k))) := by
  have hside := fun c (hcρ : c ∈ ρ) M (hM : M ∈ 𝓝 (g c)) =>
    eventually_exists_near_sides hc hV hJ (hg.mapsTo hcρ).1 (hch c hcρ) (hg.mapsTo hcρ).2 hM
  obtain ⟨h₂, -⟩ := eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.2)
    (l := 𝓝[>] T) (nhdsWithin_mono _ fun t (ht : T < t) => ne_of_gt ht)
    fun c h M hM => (hside c h M hM).1
  obtain ⟨h₁, hd⟩ := eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.1)
    (l := 𝓝[<] T) (nhdsWithin_mono _ fun t (ht : t < T) => ne_of_lt ht)
    fun c h M hM => (hside c h M hM).2
  refine ⟨_, h₁, h₂.mono fun t ht => ?_⟩
  rw [ht, union_sdiff_right, hd.sdiff_eq_left]

/-- **The arcs along a curve.** The punctures lie at increasing heights with the sets of chords,
and between the heights the curve meets the arcs left after the sets below. -/
theorem exists_heights (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    ∃ τ : Fin ρs.length → ℝ, StrictMono τ ∧
      (∀ l : Fin ρs.length, ∃ g, BijOn g ↑ρs[(l : ℕ)] {q | q ∈ E ∧ v q = 1 + τ l * Complex.I} ∧
        ∀ c ∈ ρs[(l : ℕ)], H.HasChord u (g c) c) ∧
      ∀ m ≤ ρs.length, ∀ s : ℝ, (∀ l : Fin ρs.length, (l : ℕ) < m → τ l < s) →
        (∀ l : Fin ρs.length, m ≤ (l : ℕ) → s < τ l) → arcsAt H Pm Pp E u v s =
          ↑(AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take m)) := by
  classical
  obtain ⟨τ, lab, hτ, hlab, hchord⟩ := hc.chords
  have hheight : ∀ q ∈ E, ∀ s : ℝ, v q = 1 + s * Complex.I → ∃ l, τ l = s := fun q hq s hs => by
    refine ⟨(lab ⟨q, hq⟩).1, ?_⟩
    have := congrArg Complex.im ((hchord ⟨q, hq⟩).1.symm.trans hs)
    simpa using this
  have hdef : ∀ c : Fin (4 * k) × Fin (4 * k), Nonempty X := fun c => by
    have hk : 0 < H.genus := by
      have := c.1.pos
      simp only [AnalyticBorderedDiagram.genus]
      omega
    exact ⟨((hc.monotone 0).1 ⟨0, hk⟩).choose⟩
  have hstep : ∀ l : Fin ρs.length, ∃ g, BijOn g ↑ρs[(l : ℕ)]
      {q | q ∈ E ∧ v q = 1 + τ l * Complex.I} ∧ ∀ c ∈ ρs[(l : ℕ)], H.HasChord u (g c) c := by
    intro l
    have hex : ∀ c ∈ ρs[(l : ℕ)], ∃ q : E, lab q = (l, c) := fun c hc' =>
      (hlab.surjOn (show (l, c) ∈ _ from hc')).imp fun q hq => hq.2
    refine ⟨fun c => if h : c ∈ ρs[(l : ℕ)] then (hex c h).choose.1
      else (hdef c).some,
      ⟨fun c hc' => ?_, fun c hc' d hd' hcd => ?_, fun q hq => ?_⟩, fun c hc' => ?_⟩
    · rw [Finset.mem_coe] at hc'
      simp only [dif_pos hc']
      refine ⟨(hex c hc').choose.2, ?_⟩
      rw [(hchord _).1, (hex c hc').choose_spec]
    · rw [Finset.mem_coe] at hc' hd'
      simp only [dif_pos hc', dif_pos hd'] at hcd
      have h1 := congrArg lab (Subtype.ext hcd)
      rw [(hex c hc').choose_spec, (hex d hd').choose_spec] at h1
      exact (Prod.ext_iff.1 h1).2
    · obtain ⟨hqE, hvq⟩ := hq
      have h1 : τ (lab ⟨q, hqE⟩).1 = τ l := by
        simpa using congrArg Complex.im ((hchord ⟨q, hqE⟩).1.symm.trans hvq)
      have h2 : (lab ⟨q, hqE⟩).2 ∈ ρs[(l : ℕ)] := by
        have h3 : (lab ⟨q, hqE⟩).2 ∈ ρs[((lab ⟨q, hqE⟩).1 : ℕ)] := hlab.mapsTo (mem_univ _)
        simpa only [hτ.injective h1] using h3
      refine ⟨_, h2, ?_⟩
      simp only [dif_pos h2]
      refine congrArg Subtype.val (hlab.injOn (mem_univ _) (mem_univ ⟨q, hqE⟩) ?_)
      rw [(hex _ h2).choose_spec]
      exact Prod.ext (hτ.injective h1).symm rfl
    · simp only [dif_pos hc']
      simpa only [(hex c hc').choose_spec] using (hchord (hex c hc').choose).2
  have hfree : ∀ {S : Set ℝ}, IsPreconnected S → (∀ l, τ l ∉ S) → ∀ {a b : ℝ}, a ∈ S → b ∈ S →
      arcsAt H Pm Pp E u v a = arcsAt H Pm Pp E u v b := fun hS hτS _ _ ha hb =>
    arcsAt_eq_of_noPuncture hc hS
      (fun q hq t ht hvq => by obtain ⟨l, rfl⟩ := hheight q hq t hvq; exact hτS l ht) ha hb
  have key : ∀ m ≤ ρs.length, ∀ s : ℝ, (∀ l : Fin ρs.length, (l : ℕ) < m → τ l < s) →
      (∀ l : Fin ρs.length, m ≤ (l : ℕ) → s < τ l) → arcsAt H Pm Pp E u v s =
        ↑(AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take m)) := by
    intro m
    induction m with
    | zero =>
      intro _ s _ hs
      obtain ⟨a, ha, has⟩ := ((eventually_arcsAt_atBot hc).and (eventually_le_atBot s)).exists
      rw [hfree (S := Iic s) isPreconnected_Iic
        (fun l h => (hs l (Nat.zero_le _)).not_ge h) self_mem_Iic has, ha]
      rfl
    | succ m ih =>
      intro hm s hlo hhi
      set L : Fin ρs.length := ⟨m, hm⟩
      obtain ⟨g, hg, hch⟩ := hstep L
      obtain ⟨B, hB, hA⟩ := exists_level_step hc hV hJ hg hch
      have hbelow : ∀ᶠ t in 𝓝[<] τ L, ∀ l : Fin ρs.length, l < L → τ l < t :=
        eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
      obtain ⟨a, haB, hal, haT⟩ := (hB.and (hbelow.and self_mem_nhdsWithin)).exists
      have hBeq := ih (by omega) a (fun l hl => hal l hl) fun l hl =>
        lt_of_lt_of_le (haT : a < τ L) (hτ.monotone (show L ≤ l from hl))
      have hup : ∀ᶠ t in 𝓝[>] τ L, t < s :=
        (gt_mem_nhds (hlo L (Nat.lt_succ_self m))).filter_mono nhdsWithin_le_nhds
      obtain ⟨b, hbA, hbs, hTb⟩ := (hA.and (hup.and self_mem_nhdsWithin)).exists
      rw [← hfree (S := Icc b s) isPreconnected_Icc (fun l h => ?_) (left_mem_Icc.2 hbs.le)
        (right_mem_Icc.2 hbs.le), hbA, ← haB, hBeq, List.take_succ_eq_append_getElem hm,
        AnalyticBorderedDiagram.occupiedAfter, AnalyticBorderedDiagram.occupiedAfter,
        List.foldl_append]
      · simp [L]
      · rcases lt_or_ge (m : ℕ) l with hl | hl
        · exact (hhi l hl).not_ge h.2
        · exact ((hτ.monotone (show l ≤ L from hl)).trans_lt hTb).not_ge h.1
  exact ⟨τ, hτ, hstep, key⟩

/-- **The idempotents of a curve.** The second generator occupies the arcs left after all sets
of chords, starting from those of the first. -/
theorem occupiedAfter_eq (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) ρs = H.occupied y := by
  obtain ⟨τ, -, -, key⟩ := exists_heights hc hV hJ
  obtain ⟨s, hs, hsτ⟩ := ((eventually_arcsAt_atTop hc).and
    (eventually_all.2 fun l : Fin ρs.length => eventually_gt_atTop (τ l))).exists
  have := key _ le_rfl s (fun l _ => hsτ l) fun l hl => absurd hl (not_le.2 l.2)
  rw [hs, List.take_length] at this
  exact_mod_cast this.symm

end BorderedFloer.CurveOccupancy
