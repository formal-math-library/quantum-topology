/-
The chains inside a drawing adapted to arcs, and to arcs beside a circle, over a disc.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.InnerChains
import Canon.FoamCategories.Ball.Proofs.NestedDrawings
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Fitted
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledArcs

/-!
# The chains of adapted drawings

In a drawing adapted to a disc the segments in the disc follow the link over it.  So the chains
are the arcs, and the circle where there is one, whatever the crossings are; if no two points of
these lie over one place there are no crossings inside.  The chart turns the rim forwards, so arcs
whose ends do not interlace on the one rim have nested chains on the other.

## Main results

* `FloerLinks.LocalMaps.exists_innerChains`, `exists_innerChains_circled`: the chains.
* `FloerLinks.LocalMaps.InnerChains.isNested_of_chart`: nested chains.
-/

noncomputable section

open Set FoamCat GlFoam
open AffineMap (lineMap)
open Canon (circlePlanePoint openRoundDisc)
open scoped Manifold ContDiff

namespace FloerLinks.LocalMaps

variable {L : Canon.Link} {c o : ℝ × ℝ} {r ρ : ℝ} {B : Drawn L} {n : ℕ}

/-- The chart takes the interior of the disc to the open disc. -/
theorem chart_mem_open_iff (hB : IsSelfAdapted c r B o ρ n) (hr : 0 < r) (x : ℝ × ℝ) :
    B.chart x ∈ openRoundDisc c r ↔ x ∈ interior (Canon.roundDisc o ρ) := by
  rw [← B.chart.injective.mem_set_image (s := interior (Canon.roundDisc o ρ)),
    B.chart.image_interior, hB.chart_disc]
  refine Iff.trans ?_ (MorseFlat.mem_interior_iff_discFun hr.ne').symm
  rw [openRoundDisc, mem_ofPred_eq, MorseFlat.discFun, sub_neg]

/-- The segments in the disc of an adapted drawing run along the link over the disc, meet on it
only where one follows the other, and cover it. -/
theorem exists_segmentParams (hB : IsSelfAdapted c r B o ρ n)
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r) :
    ∃ (i : Fin B.diagram.numEdges → Fin L.numComponents)
      (τ : Fin B.diagram.numEdges → ℝ → ℝ),
      (∀ e, InDisc B.diagram (Canon.roundDisc o ρ) e →
        ContinuousOn (τ e) (Icc 0 1) ∧ StrictMonoOn (τ e) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1,
            L.shadow (i e) (τ e s) =
              B.chart (lineMap (B.diagram.tail e) (B.diagram.head e) s) ∧
            L.curve (i e) (τ e s) ∈ L.overDisc c r) ∧
      (∀ e e', InDisc B.diagram (Canon.roundDisc o ρ) e →
        InDisc B.diagram (Canon.roundDisc o ρ) e' → B.diagram.tail e' = B.diagram.head e →
          L.curve (i e') (τ e' 0) = L.curve (i e) (τ e 1)) ∧
      (∀ x, InDisc B.diagram (Canon.roundDisc o ρ) (B.diagram.overEdge x) →
        InDisc B.diagram (Canon.roundDisc o ρ) (B.diagram.underEdge x) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        lineMap (B.diagram.tail (B.diagram.overEdge x)) (B.diagram.head (B.diagram.overEdge x)) s =
          lineMap (B.diagram.tail (B.diagram.underEdge x))
            (B.diagram.head (B.diagram.underEdge x)) s' →
        L.curve (i (B.diagram.underEdge x)) (τ (B.diagram.underEdge x) s') 2 <
          L.curve (i (B.diagram.overEdge x)) (τ (B.diagram.overEdge x) s) 2) ∧
      ∀ y ∈ L.overDisc c r, ∃ e, InDisc B.diagram (Canon.roundDisc o ρ) e ∧
        ∃ s ∈ Icc (0 : ℝ) 1, L.curve (i e) (τ e s) = y := by
  obtain ⟨hU, -, -, -, -, hfit, -⟩ := id hB.agree
  obtain ⟨comp, u, hu, hnext, hcov, hover⟩ :=
    Adapted.exists_runsAlong_inDisc B.draws hL hB.chart_disc hfit.2.1
  have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  refine ⟨comp, fun e s => (2 * Real.pi)⁻¹ * u e s, fun e he => ?_, fun e e' he he' h => ?_,
    fun x hx hx' s hs s' hs' h => ?_, fun y hy => ?_⟩
  · obtain ⟨hc, hm, hp⟩ := hu e he
    refine ⟨continuousOn_const.mul hc,
      fun a ha b hb hab => mul_lt_mul_of_pos_left (hm ha hb hab) hpos, fun s hs => ?_⟩
    have h := hp s hs
    rw [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at h
    refine ⟨h, mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
    show planeProj _ ∈ Canon.roundDisc c r
    rw [h, ← hB.chart_disc]
    exact mem_image_of_mem _ (hU.convex.segment_subset he.1 he.2
      (segment_eq_image_lineMap ℝ (B.diagram.tail e) _ ▸ mem_image_of_mem _ hs))
  · simpa only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] using hnext e e' he he' h
  · simpa only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] using
      hover x hx hx' s hs s' hs' h
  · obtain ⟨i, t, rfl⟩ : ∃ i t, L.curve i t = y := by simpa [Canon.Link.image] using hy.1
    have ht : Knot.Link.ofPeriodOne L (Equiv.refl _) i (2 * Real.pi * t) = L.curve i t := by
      rw [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply, inv_mul_cancel_left₀ (by positivity)]
    obtain ⟨e, he, s, hs, hes⟩ := hcov i (2 * Real.pi * t) (by rw [ht]; exact hy.2)
    rw [ht, Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at hes
    exact ⟨e, he, s, hs, hes.symm⟩

/-- Two segments at one place and one height follow each other, or are one. -/
theorem eq_or_next_of_height_eq {D : GlFoam.DrawnDiagram} {z : Fin D.numEdges → ℝ → ℝ}
    {e e' : Fin D.numEdges} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hline : lineMap (D.tail e) (D.head e) s = lineMap (D.tail e') (D.head e') s')
    (hover : ∀ x, D.overEdge x = e → D.underEdge x = e' → z e' s' < z e s)
    (hunder : ∀ x, D.overEdge x = e' → D.underEdge x = e → z e s < z e' s')
    (hz : z e s = z e' s') :
    e = e' ∨ D.head e = D.tail e' ∨ D.head e' = D.tail e := by
  rcases eq_or_ne e e' with h | hne
  · exact .inl h
  have hp : lineMap (D.tail e) (D.head e) s ∈
      segment ℝ (D.tail e) (D.head e) ∩ segment ℝ (D.tail e') (D.head e') :=
    ⟨segment_eq_image_lineMap ℝ (D.tail e) _ ▸ mem_image_of_mem _ hs,
      hline ▸ segment_eq_image_lineMap ℝ (D.tail e') _ ▸ mem_image_of_mem _ hs'⟩
  obtain ⟨h₁, h₂⟩ := D.meet e e' hne (fun x => ⟨fun h => (hover x h.1 h.2).ne hz.symm,
    fun h => (hunder x h.1 h.2).ne hz⟩) hp
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · obtain ⟨p, hp', -⟩ := D.existsUnique_prev e
    exact absurd ((D.existsUnique_next p).unique hp'.symm ((h₂.symm.trans h₁).trans hp'.symm)) hne
  · exact .inr (.inr (h₂.symm.trans h₁))
  · exact .inr (.inl (h₁.symm.trans h₂))
  · obtain ⟨q, hq, -⟩ := D.existsUnique_next e
    exact absurd ((D.existsUnique_prev q).unique hq.symm ((h₂.symm.trans h₁).trans hq.symm)) hne

/-- A connected set in the union of finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isPreconnected {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {S : ι → Set X} (hc : ∀ j, IsClosed (S j)) (hd : Pairwise fun j j' => Disjoint (S j) (S j'))
    {T : Set X} (hT : IsPreconnected T) (hsub : T ⊆ ⋃ j, S j) {x : X} (hx : x ∈ T) :
    ∃ j, T ⊆ S j := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨j, ((isPreconnected_iff_subset_of_disjoint_closed.1 hT) (S j)
    (⋃ (j') (_ : j' ≠ j), S j') (hc j)
    (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ => hc j')
    (fun y hy => ?_) ?_).resolve_right fun h => ?_⟩
  · obtain ⟨j', hj'⟩ := mem_iUnion.1 (hsub hy)
    by_cases he : j' = j
    · exact .inl (he ▸ hj')
    · exact .inr (mem_iUnion₂.2 ⟨j', he, hj'⟩)
  · refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨j', he, hj'⟩ := mem_iUnion₂.1 hy.2.2
    exact disjoint_left.1 (hd he) hj' hy.2.1
  · obtain ⟨j', he, hj'⟩ := mem_iUnion₂.1 (h hx)
    exact disjoint_left.1 (hd he) hj' hj

/-- Of finitely many closed sets that cover a connected set, two that reach it are linked by any
relation that links those with a common point. -/
theorem eqvGen_of_isPreconnected {ι X : Type*} [Finite ι] [TopologicalSpace X] {F : ι → Set X}
    {R : ι → ι → Prop} (hc : ∀ f, IsClosed (F f))
    (hmeet : ∀ f f' x, x ∈ F f → x ∈ F f' → Relation.EqvGen R f f') {T : Set X}
    (hT : IsPreconnected T) (hsub : T ⊆ ⋃ f, F f) {e e' : ι} {x x' : X} (hx : x ∈ T)
    (hxe : x ∈ F e) (hx' : x' ∈ T) (hxe' : x' ∈ F e') : Relation.EqvGen R e e' := by
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hT)
    (⋃ (f) (_ : Relation.EqvGen R e f), F f) (⋃ (f) (_ : ¬Relation.EqvGen R e f), F f)
    (isClosed_iUnion_of_finite fun f => isClosed_iUnion_of_finite fun _ => hc f)
    (isClosed_iUnion_of_finite fun f => isClosed_iUnion_of_finite fun _ => hc f)
    (fun y hy => by
      obtain ⟨f, hf⟩ := mem_iUnion.1 (hsub hy)
      by_cases hef : Relation.EqvGen R e f
      · exact .inl (mem_iUnion₂.2 ⟨f, hef, hf⟩)
      · exact .inr (mem_iUnion₂.2 ⟨f, hef, hf⟩))
    (eq_empty_iff_forall_notMem.2 fun y hy => by
      obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 hy.2.1
      obtain ⟨f', hf', hyf'⟩ := mem_iUnion₂.1 hy.2.2
      exact hf' (hf.trans _ _ _ (hmeet f f' y hyf hyf'))) with h | h
  · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 (h hx')
    exact hf.trans _ _ _ (hmeet f e' x' hxf hxe')
  · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 (h hx)
    exact absurd (hmeet e f x hxe hxf) hf

/-- A continuous function with values in the translates by integers of an interval shorter than
one has them in one translate. -/
theorem exists_int_forall_add_mem {f : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) (hne : s.Nonempty) {a b : ℝ} (hb : b < a + 1)
    (h : ∀ x ∈ s, ∃ m : ℤ, f x + m ∈ Icc a b) : ∃ m : ℤ, ∀ x ∈ s, f x + m ∈ Icc a b := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨m, hm⟩ := h x₀ hx₀
  refine ⟨m, fun x hx => ?_⟩
  have hI := (hs.image f hf).ordConnected
  have hgap : ∀ k : ℤ, (a + b - 1) / 2 + k ∉ f '' s := by
    rintro k ⟨y, hy, e⟩
    obtain ⟨l, hl₁, hl₂⟩ := h y hy
    rw [e] at hl₁ hl₂
    have e₁ : (0 : ℝ) < ((k + l : ℤ) : ℝ) := by push_cast; linarith
    have e₂ : ((k + l : ℤ) : ℝ) < 1 := by push_cast; linarith
    norm_cast at e₁ e₂
    omega
  obtain ⟨m', hm'⟩ := h x hx
  rcases lt_trichotomy m' m with hlt | rfl | hlt
  · have e : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    refine absurd (hI.out (mem_image_of_mem f hx₀) (mem_image_of_mem f hx) ⟨?_, ?_⟩)
      (hgap (-m + 1)) <;> push_cast <;> linarith [hm.2, hm'.1]
  · exact hm'
  · have e : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    refine absurd (hI.out (mem_image_of_mem f hx) (mem_image_of_mem f hx₀) ⟨?_, ?_⟩)
      (hgap (-m)) <;> push_cast <;> linarith [hm.1, hm'.2]

/-- A segment that runs in an arc reaches the rim only at its own end, at the arc's on the same
side. -/
theorem eq_end_of_runs_in_arc {i i' : Fin L.numComponents} {a b : ℝ} (hb : b < a + 1)
    (hopen : ∀ t ∈ Ioo a b, L.shadow i t ∈ openRoundDisc c r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hmono : StrictMonoOn f (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, L.curve i' (f s) ∈ L.curve i '' Icc a b) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hout : L.shadow i' (f v) ∉ openRoundDisc c r) :
    (v = 0 ∧ L.curve i' (f v) = L.curve i a) ∨ (v = 1 ∧ L.curve i' (f v) = L.curve i b) := by
  obtain ⟨t, -, h0⟩ := h v hv
  obtain rfl : i = i' := (L.eq_imp _ _ _ _ h0).1
  obtain ⟨m, hm⟩ := exists_int_forall_add_mem isPreconnected_Icc hf ⟨v, hv⟩ hb fun s hs => by
    obtain ⟨t, ht, e⟩ := h s hs
    obtain ⟨-, k, rfl⟩ := L.eq_imp _ _ _ _ e.symm
    exact ⟨k, ht⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm v hv) with e | e | e
  · refine .inl ⟨by_contra fun hv0 => ?_, by rw [← L.curve_add_int _ _ m, e]⟩
    linarith [(hm 0 (left_mem_Icc.2 zero_le_one)).1, hmono (left_mem_Icc.2 zero_le_one) hv
      (hv.1.lt_of_ne (Ne.symm hv0))]
  · refine .inr ⟨by_contra fun hv1 => ?_, by rw [← L.curve_add_int _ _ m, e]⟩
    linarith [(hm 1 (right_mem_Icc.2 zero_le_one)).2, hmono hv (right_mem_Icc.2 zero_le_one)
      (hv.2.lt_of_ne hv1)]
  · exact absurd (L.shadow_add_int i (f v) m ▸ hopen _ e) hout

/-- The range of a component is closed. -/
theorem isClosed_range_curve (L : Canon.Link) (i : Fin L.numComponents) :
    IsClosed (range (L.curve i)) :=
  ((L.periodic i).compact_of_continuous one_ne_zero (L.smooth i).continuous).isClosed

/-- **The chains over given pieces.**  If what lies over the disc is given arcs, from a point of
the rim to one, and given components over the open disc, these are the chains of every adapted
drawing. -/
theorem exists_innerChains_of_pieces (hB : IsSelfAdapted c r B o ρ n)
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r) {k l : ℕ}
    (comp : Fin k → Fin L.numComponents) (lo hi : Fin k → ℝ)
    (loop : Fin l → Fin L.numComponents) (hlt : ∀ j, lo j < hi j) (hlen : ∀ j, hi j < lo j + 1)
    (cover : ∀ i s, L.shadow i s ∈ Canon.roundDisc c r →
      (∃ j, comp j = i ∧ ∃ m : ℤ, s + m ∈ Icc (lo j) (hi j)) ∨ ∃ q, loop q = i)
    (inj : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
      L.curve (comp j) s = L.curve (comp j') u → j = j' ∧ s = u)
    (hloop : Function.Injective loop) (hne : ∀ j q, comp j ≠ loop q)
    (hopen : ∀ q s, L.shadow (loop q) s ∈ openRoundDisc c r)
    (hmem : ∀ j, ∀ s ∈ Ioo (lo j) (hi j), L.shadow (comp j) s ∈ openRoundDisc c r)
    (hlo : ∀ j, L.sqDist c (comp j) (lo j) = r ^ 2)
    (hhi : ∀ j, L.sqDist c (comp j) (hi j) = r ^ 2) :
    ∃ C : InnerChains (Canon.roundDisc o ρ) B.diagram k l,
      ∀ j, B.chart (C.source j) = L.shadow (comp j) (lo j) ∧
        B.chart (C.target j) = L.shadow (comp j) (hi j) := by
  classical
  obtain ⟨i, τ, hτ, hnext, hover, hcov⟩ := exists_segmentParams hB hL
  have hin := chart_mem_open_iff hB hL.radius_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the pieces
  let S : Fin k ⊕ Fin l → Set (EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (fun j => L.curve (comp j) '' Icc (lo j) (hi j))
      fun q => range (L.curve (loop q))
  have hSc : ∀ x, IsClosed (S x) := by
    rintro (j | q)
    · exact (isCompact_Icc.image (L.smooth _).continuous).isClosed
    · exact isClosed_range_curve L _
  have hSd : Pairwise fun x x' => Disjoint (S x) (S x') := by
    rintro (j | q) (j' | q') hxy <;> refine disjoint_left.2 ?_
    · rintro _ ⟨s, hs, rfl⟩ ⟨u, hu, e⟩
      exact hxy (congrArg Sum.inl (inj j j' s hs u hu e.symm).1)
    · rintro _ ⟨s, -, rfl⟩ ⟨u, e⟩
      exact hne j q' (L.eq_imp _ _ _ _ e).1.symm
    · rintro _ ⟨s, rfl⟩ ⟨u, -, e⟩
      exact hne j' q (L.eq_imp _ _ _ _ e).1
    · rintro _ ⟨s, rfl⟩ ⟨u, e⟩
      exact hxy (congrArg Sum.inr (hloop (L.eq_imp _ _ _ _ e).1).symm)
  have hScov : L.overDisc c r ⊆ ⋃ x, S x := by
    rintro _ ⟨hy, hyd⟩
    obtain ⟨i', s, rfl⟩ := by simpa [Canon.Link.image] using hy
    rcases cover i' s hyd with ⟨j, rfl, m, hm⟩ | ⟨q, rfl⟩
    · exact mem_iUnion.2 ⟨.inl j, s + m, hm, L.curve_add_int _ _ m⟩
    · exact mem_iUnion.2 ⟨.inr q, s, rfl⟩
  have hSsub : ∀ x, S x ⊆ L.overDisc c r := by
    rintro (j | q)
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      exacts [(hlo j).le, (hhi j).le, le_of_lt (α := ℝ) (hmem j t ht')]
    · rintro _ ⟨t, rfl⟩
      exact ⟨mem_iUnion.2 ⟨_, _, rfl⟩, le_of_lt (α := ℝ) (hopen q t)⟩
  have huniq : ∀ {x y z}, z ∈ S x → z ∈ S y → x = y := fun hx hy =>
    by_contra fun h => disjoint_left.1 (hSd h) hx hy
  -- the piece of a segment
  have hone : ∀ e : {e // InDisc B.diagram (Canon.roundDisc o ρ) e},
      ∃ x, ∀ s ∈ Icc (0 : ℝ) 1, L.curve (i e.1) (τ e.1 s) ∈ S x := fun e => by
    obtain ⟨x, hx⟩ := exists_subset_of_isPreconnected hSc hSd
      (isPreconnected_Icc.image _
        ((L.smooth (i e.1)).continuous.comp_continuousOn (hτ e.1 e.2).1))
      (by rintro _ ⟨s, hs, rfl⟩; exact hScov ((hτ e.1 e.2).2.2 s hs).2)
      (mem_image_of_mem _ h0)
    exact ⟨x, fun s hs => hx (mem_image_of_mem _ hs)⟩
  choose name hname using hone
  -- a segment is on the rim only at an end, where the arc's end of that side is
  have hat : ∀ e, ∀ v ∈ Icc (0 : ℝ) 1,
      lineMap (B.diagram.tail e.1) (B.diagram.head e.1) v ∉ interior (Canon.roundDisc o ρ) →
      ∃ j, name e = .inl j ∧ ((v = 0 ∧ L.curve (i e.1) (τ e.1 v) = L.curve (comp j) (lo j)) ∨
        (v = 1 ∧ L.curve (i e.1) (τ e.1 v) = L.curve (comp j) (hi j))) := by
    intro e v hv hout
    have hno : L.shadow (i e.1) (τ e.1 v) ∉ openRoundDisc c r := by
      rwa [((hτ e.1 e.2).2.2 v hv).1, hin]
    have hx := hname e
    generalize name e = y at hx
    rcases y with j | q
    · exact ⟨j, rfl, eq_end_of_runs_in_arc (hlen j) (hmem j) (hτ e.1 e.2).1 (hτ e.1 e.2).2.1 hx
        hv hno⟩
    · obtain ⟨t, het⟩ := hx v hv
      exact absurd ((show L.shadow (loop q) t = L.shadow (i e.1) (τ e.1 v) from
        congrArg planeProj het) ▸ hopen q t) hno
  let source : Fin k → ℝ × ℝ := fun j => B.chart.symm (L.shadow (comp j) (lo j))
  let target : Fin k → ℝ × ℝ := fun j => B.chart.symm (L.shadow (comp j) (hi j))
  have hend : ∀ e : {e // InDisc B.diagram (Canon.roundDisc o ρ) e}, ∀ v ∈ Icc (0 : ℝ) 1, ∀ i' t,
      L.curve (i e.1) (τ e.1 v) = L.curve i' t →
      lineMap (B.diagram.tail e.1) (B.diagram.head e.1) v = B.chart.symm (L.shadow i' t) :=
    fun e v hv i' t h => B.chart.eq_symm_apply.2
      (((hτ e.1 e.2).2.2 v hv).1.symm.trans (congrArg planeProj h))
  have hsrc : ∀ j t, t ∈ ({lo j, hi j} : Set ℝ) →
      B.chart.symm (L.shadow (comp j) t) ∉ interior (Canon.roundDisc o ρ) ∧ ∃ e,
        name e = .inl j ∧ (t = lo j → B.diagram.tail e.1 = source j) ∧
          (t = hi j → B.diagram.head e.1 = target j) := by
    intro j t ht
    have htI : t ∈ Icc (lo j) (hi j) := by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 (hlt j).le, right_mem_Icc.2 (hlt j).le]
    have hout : B.chart.symm (L.shadow (comp j) t) ∉ interior (Canon.roundDisc o ρ) := fun h => by
      have h' : L.shadow (comp j) t ∈ openRoundDisc c r := by
        rw [← B.chart.apply_symm_apply (L.shadow (comp j) t)]
        exact (hin _).2 h
      change L.sqDist c (comp j) t < r ^ 2 at h'
      rcases ht with rfl | rfl
      exacts [h'.ne (hlo j), h'.ne (hhi j)]
    obtain ⟨f, hf, v, hv, hfv⟩ := hcov _ (hSsub (.inl j) (mem_image_of_mem _ htI))
    obtain ⟨j', hj', hve⟩ := hat ⟨f, hf⟩ v hv (hend ⟨f, hf⟩ v hv _ _ hfv ▸ hout)
    rcases hve with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · obtain ⟨rfl, rfl⟩ :=
        inj j j' t htI _ (left_mem_Icc.2 (hlt _).le) (hfv.symm.trans he)
      refine ⟨hout, ⟨f, hf⟩, hj', fun _ => ?_, fun h => absurd h (hlt j).ne⟩
      simpa using hend ⟨f, hf⟩ 0 h0 _ _ he
    · obtain ⟨rfl, rfl⟩ :=
        inj j j' t htI _ (right_mem_Icc.2 (hlt _).le) (hfv.symm.trans he)
      refine ⟨hout, ⟨f, hf⟩, hj', fun h => absurd h.symm (hlt j).ne, fun _ => ?_⟩
      simpa using hend ⟨f, hf⟩ 1 h1 _ _ he
  refine ⟨{
    name := name
    source := source
    target := target
    surjective := fun x => ?_
    name_next := fun e e' h => huniq (hname e 1 h1)
      (hnext e.1 e'.1 e.2 e'.2 h.symm ▸ hname e' 0 h0)
    chained := fun e e' hee => ?_
    tail_rim := fun e he => ?_
    head_rim := fun e he => ?_
    source_rim := fun j => ?_
    target_rim := fun j => ?_ },
    fun j => ⟨B.chart.apply_symm_apply _, B.chart.apply_symm_apply _⟩⟩
  · rcases x with j | q
    · obtain ⟨-, e, he, -⟩ := hsrc j (lo j) (mem_insert _ _)
      exact ⟨e, he⟩
    · obtain ⟨f, hf, s, hs, hfs⟩ := hcov _ (hSsub (.inr q) (mem_range_self (0 : ℝ)))
      exact ⟨⟨f, hf⟩, huniq (hname ⟨f, hf⟩ s hs) ⟨0, hfs.symm⟩⟩
  · -- the segments of a piece form one chain
    have hpre : IsPreconnected (S (name e)) := by
      rcases name e with j | q
      exacts [isPreconnected_Icc.image _ (L.smooth _).continuous.continuousOn,
        isPreconnected_range (L.smooth _).continuous]
    refine eqvGen_of_isPreconnected
      (F := fun f : {e // InDisc B.diagram (Canon.roundDisc o ρ) e} =>
        (fun s => L.curve (i f.1) (τ f.1 s)) '' Icc 0 1)
      (fun f => (isCompact_Icc.image_of_continuousOn
        ((L.smooth (i f.1)).continuous.comp_continuousOn (hτ f.1 f.2).1)).isClosed) ?_ hpre ?_
      (hname e 0 h0) (mem_image_of_mem _ h0) (hee ▸ hname e' 0 h0) (mem_image_of_mem _ h0)
    · rintro f f' _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
      have hl : lineMap (B.diagram.tail f.1) (B.diagram.head f.1) s =
          lineMap (B.diagram.tail f'.1) (B.diagram.head f'.1) s' :=
        B.chart.injective (((hτ f.1 f.2).2.2 s hs).1.symm.trans
          ((congrArg planeProj h.symm).trans ((hτ f'.1 f'.2).2.2 s' hs').1))
      rcases eq_or_next_of_height_eq (z := fun x v => L.curve (i x) (τ x v) 2) hs hs' hl
        (fun x hx hx' => by
          have := hover x (hx ▸ f.2) (hx' ▸ f'.2) s hs s' hs' (by rw [hx, hx']; exact hl)
          rwa [hx, hx'] at this)
        (fun x hx hx' => by
          have := hover x (hx ▸ f'.2) (hx' ▸ f.2) s' hs' s hs (by rw [hx, hx']; exact hl.symm)
          rwa [hx, hx'] at this)
        (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h.symm) with h' | h' | h'
      · exact Subtype.ext h' ▸ Relation.EqvGen.refl f
      · exact .rel _ _ h'
      · exact .symm _ _ (.rel _ _ h')
    · intro y hy
      obtain ⟨f, hf, s, hs, hfs⟩ := hcov y (hSsub _ hy)
      exact mem_iUnion.2 ⟨⟨f, hf⟩, s, hs, hfs⟩
  · obtain ⟨j, hj, ⟨-, h⟩ | ⟨h, -⟩⟩ := hat e 0 h0 (by rwa [AffineMap.lineMap_apply_zero])
    exacts [⟨j, hj, by simpa using hend e 0 h0 _ _ h⟩, absurd h zero_ne_one]
  · obtain ⟨j, hj, ⟨h, -⟩ | ⟨-, h⟩⟩ := hat e 1 h1 (by rwa [AffineMap.lineMap_apply_one])
    exacts [absurd h one_ne_zero, ⟨j, hj, by simpa using hend e 1 h1 _ _ h⟩]
  · obtain ⟨hout, e, he, h, -⟩ := hsrc j (lo j) (mem_insert _ _)
    exact ⟨hout, e, he, h rfl⟩
  · obtain ⟨hout, e, he, -, h⟩ := hsrc j (hi j) (mem_insert_of_mem _ rfl)
    exact ⟨hout, e, he, h rfl⟩

/-- Where no two points of the link over the disc lie over one place an adapted drawing has no
crossing inside. -/
theorem numCrossings_eq_of_injOn (hB : IsSelfAdapted c r B o ρ n)
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (hplain : InjOn planeProj (L.overDisc c r)) : B.diagram.numCrossings = n := by
  obtain ⟨-, -, -, -, -, hfit, -⟩ := id hB.agree
  obtain ⟨i, τ, hτ, -, hover, -⟩ := exists_segmentParams hB hL
  refine le_antisymm (not_lt.1 fun hn => ?_) hfit.1
  obtain ⟨ho, hu⟩ := hfit.2.2.2 ⟨n, hn⟩ le_rfl
  obtain ⟨x, hx, hx'⟩ := (B.diagram.crosses ⟨n, hn⟩).2
  rw [openSegment_eq_image_lineMap] at hx hx'
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', he⟩ := hx'
  have hsI := Ioo_subset_Icc_self hs
  have hsI' := Ioo_subset_Icc_self hs'
  refine (hover _ ho hu s hsI s' hsI' he.symm).ne (congrArg
    (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (hplain ((hτ _ hu).2.2 s' hsI').2
      ((hτ _ ho).2.2 s hsI).2 ?_))
  exact ((hτ _ hu).2.2 s' hsI').1.trans ((congrArg B.chart he).trans
    ((hτ _ ho).2.2 s hsI).1.symm)

/-- **The chains of arcs.**  The chains of a drawing adapted to descending arcs are the arcs. -/
theorem exists_innerChains {k : ℕ} (A : L.DescendingArcs c r k)
    (hB : IsSelfAdapted c r B o ρ n) :
    ∃ C : InnerChains (Canon.roundDisc o ρ) B.diagram k 0,
      ∀ j, B.chart (C.source j) = L.shadow (A.comp j) (A.lo j) ∧
        B.chart (C.target j) = L.shadow (A.comp j) (A.hi j) :=
  exists_innerChains_of_pieces hB (crossesRim_of_descendingArcs A) A.comp A.lo A.hi
    (fun q => q.elim0) A.lo_lt A.hi_lt (fun i s h => .inl (A.cover i s h)) A.inj
    (fun q => q.elim0) (fun _ q => q.elim0) (fun q => q.elim0) A.mem_open A.sqDist_lo A.sqDist_hi

/-- A link with arcs and a circle over a disc crosses the rim as the arcs do. -/
theorem crossesRim_of_circledArcs {k : ℕ} (A : L.CircledArcs c r k) :
    Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r := by
  have hW := crossesRim_of_descendingArcs A.arcs
  have hcirc : ∀ θ : ℝ, ((L.shadow A.circle θ).1 - c.1) ^ 2 +
      ((L.shadow A.circle θ).2 - c.2) ^ 2 ≠ r ^ 2 := fun θ => ne_of_lt (α := ℝ) (A.mem_open θ)
  refine ⟨A.radius_pos, fun i θ h0 => ?_, fun i i' s s' hst hrim => ?_⟩
  · obtain ⟨q, rfl⟩ := L.exists_withoutIndex (i := A.circle) (l := i) fun e =>
      hcirc ((2 * Real.pi)⁻¹ * θ) (by subst e; exact h0)
    exact hW.transverse q θ h0
  · have hon := sub_eq_zero.1 ((MorseFlat.mem_frontier_iff_discFun A.radius_pos.ne').1 hrim)
    obtain ⟨q, rfl⟩ := L.exists_withoutIndex (i := A.circle) (l := i) fun e =>
      hcirc ((2 * Real.pi)⁻¹ * s) (by subst e; exact hon)
    obtain ⟨q', rfl⟩ := L.exists_withoutIndex (i := A.circle) (l := i') fun e =>
      hcirc ((2 * Real.pi)⁻¹ * s') (by subst e; rw [hst] at hon; exact hon)
    exact hW.injective q q' s s' hst hrim

/-- **The chains of arcs and a circle.**  The chains of an adapted drawing of arcs and a circle
without double points are these, and no crossing is inside. -/
theorem exists_innerChains_circled {k : ℕ} (A : L.CircledArcs c r k)
    (hA : ∀ j j', ∀ s ∈ Icc (A.arcs.lo j) (A.arcs.hi j),
      ∀ u ∈ Icc (A.arcs.lo j') (A.arcs.hi j'),
      (L.without A.circle).shadow (A.arcs.comp j) s =
        (L.without A.circle).shadow (A.arcs.comp j') u → j = j' ∧ s = u)
    (hsimple : ∀ s u, L.shadow A.circle s = L.shadow A.circle u → ∃ m : ℤ, u = s + m)
    (hapart : ∀ j, ∀ s ∈ Icc (A.arcs.lo j) (A.arcs.hi j), ∀ u,
      (L.without A.circle).shadow (A.arcs.comp j) s ≠ L.shadow A.circle u)
    (hB : IsSelfAdapted c r B o ρ n) :
    B.diagram.numCrossings = n ∧ ∃ C : InnerChains (Canon.roundDisc o ρ) B.diagram k 1,
      ∀ j, B.chart (C.source j) = (L.without A.circle).shadow (A.arcs.comp j) (A.arcs.lo j) ∧
        B.chart (C.target j) = (L.without A.circle).shadow (A.arcs.comp j) (A.arcs.hi j) := by
  have hL := crossesRim_of_circledArcs A
  set idx := L.withoutIndex A.circle
  have hcover : ∀ i s, L.shadow i s ∈ Canon.roundDisc c r →
      (∃ j, idx (A.arcs.comp j) = i ∧ ∃ m : ℤ, s + m ∈ Icc (A.arcs.lo j) (A.arcs.hi j)) ∨
        ∃ _q : Fin 1, A.circle = i := fun i s h => by
    by_cases hi : i = A.circle
    · exact .inr ⟨0, hi.symm⟩
    obtain ⟨q, rfl⟩ := L.exists_withoutIndex hi
    obtain ⟨j, rfl, hm⟩ := A.arcs.cover q s h
    exact .inl ⟨j, rfl, hm⟩
  refine ⟨numCrossings_eq_of_injOn hB hL ?_,
    exists_innerChains_of_pieces hB hL (fun j => idx (A.arcs.comp j)) A.arcs.lo A.arcs.hi
      (fun _ : Fin 1 => A.circle) A.arcs.lo_lt A.arcs.hi_lt hcover A.arcs.inj
      (fun _ _ _ => Subsingleton.elim _ _) (fun j _ => L.withoutIndex_ne _ _)
      (fun _ => A.mem_open) A.arcs.mem_open A.arcs.sqDist_lo A.arcs.sqDist_hi⟩
  rintro x ⟨hx, hxd⟩ y ⟨hy, hyd⟩ hxy
  obtain ⟨i, s, rfl⟩ := by simpa [Canon.Link.image] using hx
  obtain ⟨i', u, rfl⟩ := by simpa [Canon.Link.image] using hy
  rcases hcover i s hxd with ⟨j, rfl, m, hm⟩ | ⟨-, rfl⟩ <;>
    rcases hcover i' u hyd with ⟨j', rfl, m', hm'⟩ | ⟨-, rfl⟩
  · obtain ⟨rfl, he⟩ := hA j j' _ hm _ hm' (by
      rw [(L.without A.circle).shadow_add_int, (L.without A.circle).shadow_add_int]
      exact hxy)
    rw [← L.curve_add_int _ s m, he, L.curve_add_int]
  · exact absurd ((L.without A.circle).shadow_add_int _ s m |>.trans hxy) (hapart j _ hm u)
  · exact absurd ((L.without A.circle).shadow_add_int _ u m' |>.trans hxy.symm)
      (hapart j' _ hm' s)
  · obtain ⟨m, rfl⟩ := hsimple s u hxy
    exact (L.curve_add_int _ s m).symm

/-- **Nested chains.**  If the chart takes the ends of the chains to the points of a rim list in
whose order they do not interlace, the chains are nested. -/
theorem InnerChains.isNested_of_chart {D : GlFoam.DrawnDiagram} {k l : ℕ}
    (C : InnerChains (Canon.roundDisc o ρ) D k l) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hψ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x) (hρ : 0 < ρ) (hr : 0 < r)
    (himg : H '' Canon.roundDisc o ρ = Canon.roundDisc c r) {M : Canon.Link} {q : ℕ}
    {e : Fin q → Canon.PictureEnd} (he : M.IsRimList c r e) (σ : Fin q ≃ Fin k × Bool)
    (hσ : ∀ x, H (if (σ x).2 then C.target (σ x).1 else C.source (σ x).1) = planeProj (e x).1)
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((σ.symm x : ℕ) : ℝ)) :
    C.IsNested o ρ := by
  obtain ⟨φ, hφc, hφm, hφt, hφ⟩ := Adapted.exists_rimLift hψ hρ hr himg
  obtain ⟨φ', hm', ht', hφ'⟩ := Adapted.exists_angleInverse hφc hφm hφt
  obtain ⟨θ, hθm, hspan, hθ⟩ := he.2.2
  obtain ⟨α, hα⟩ : ∃ α, ∀ x, θ x ∈ Ioo α (α + 2 * Real.pi) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨0, fun x => x.elim0⟩
    refine ⟨(θ ⟨q - 1, by omega⟩ - 2 * Real.pi + θ ⟨0, hq⟩) / 2, fun x => ?_⟩
    have e₁ := hθm.monotone (show (⟨0, hq⟩ : Fin q) ≤ x from Nat.zero_le _)
    have e₂ := hθm.monotone (show x ≤ (⟨q - 1, by omega⟩ : Fin q) from
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt x.isLt))
    constructor <;> linarith [hspan ⟨0, hq⟩ ⟨q - 1, by omega⟩]
  refine ⟨φ' α, fun x => φ' (θ (σ.symm x)),
    hm'.injective.comp (hθm.injective.comp σ.symm.injective),
    fun x => ⟨hm' (hα _).1, ?_⟩, fun j => ?_, fun j j' hne => ?_⟩
  · rw [← ht']
    exact hm' (hα _).2
  · have key : ∀ x, (if (σ x).2 then C.target (σ x).1 else C.source (σ x).1) =
        circlePlanePoint o ρ (φ' (θ x)) := fun x => H.injective (by
      rw [hσ, hφ, hφ']
      exact hθ x)
    refine ⟨?_, ?_⟩
    · simpa using key (σ.symm (j, false))
    · simpa using key (σ.symm (j, true))
  · have hle : ∀ x y, φ' (θ (σ.symm x)) ≤ φ' (θ (σ.symm y)) ↔
        ((σ.symm x : ℕ) : ℝ) ≤ ((σ.symm y : ℕ) : ℝ) := fun x y => by
      rw [hm'.le_iff_le, hθm.le_iff_le, Nat.cast_le, Fin.val_fin_le]
    simpa only [mem_uIcc, hle] using hlink j j' hne

end FloerLinks.LocalMaps

end
