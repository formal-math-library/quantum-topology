/-
Cuts on legs have the classes of comparisons.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.CarriedPieces
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Basic
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Colours

/-!
# The class of a cut on a leg

The map of a cut on a leg is made of traces of an isotopy that moves the inner nodes alone, and is
no map of traces of the diagrams: the corner at the cut stays.  Let an isotopy with a map of
traces take every old plain point along its free arc.  Both take the vertices to the same nodes,
both give the plain segments the same colours, and the colours at the corners of a ladder decide
the others, so the two have one map.

## Main results

* `FloerLinks.InnerMoves.sameEnds_of_fixed_points`: ends are the same when plain points agree.
* `FloerLinks.InnerMoves.toFun_eq_of_legCut`: **the class of the cut**, both ways.
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks.TraceMatching

namespace FloerLinks.InnerMoves

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

section Colours

variable {D E : DrawnDiagram}

/-- Colourings of one resolution that agree on the plain segments are equal. -/
theorem colouring_eq_of_plain (hD : CrossingsApart D) (hu : D.IsUncoloured) {r : D.State}
    {γ δ : Fin (D.resolution r).numEdges → Finset (Fin N)} (hγ : (D.resolution r).IsColouring γ)
    (hδ : (D.resolution r).IsColouring δ)
    (h : ∀ e, D.IsPlain e → ∀ a, (D.resolution r).tail a = D.tail e →
      (D.resolution r).head a = D.head e → γ a = δ a) : γ = δ := by
  funext a
  have hne := D.pieceThickness_pieceAt r a
  have ht : (D.resolution r).tail a = D.pieceTail (D.pieceAt r a) := rfl
  have hh : (D.resolution r).head a = D.pieceHead (D.pieceAt r a) := rfl
  generalize D.pieceAt r a = z at ht hh hne
  rcases z with e | ⟨c, i⟩
  · exact h e (D.isPlain_of_present r hne) a ht hh
  refine OuterPassing.colour_eq_ladder (i := i) hu hu rfl rfl hγ hδ (fun k hk b b' hb hb' => ?_)
    ⟨ht, hh⟩ ⟨ht, hh⟩ hne
  have hk' := node_mem_plainSupport (c := c) hD hk
  have hv := not_isVertex_of_mem_plainSupport (r := r) hu hk'
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hk'
  obtain ⟨j, h₁, h₂⟩ := exists_segment_plain (r := r) he
  have hj : D.node c k ∈ segment ℝ ((D.resolution r).tail j) ((D.resolution r).head j) := by
    rwa [h₁, h₂]
  rw [colour_eq_of_not_isVertex hγ hv hb hj, colour_eq_of_not_isVertex hδ hv hb' hj,
    h e he j h₁ h₂]

/-- The vertices of a resolution are finitely many. -/
theorem finite_setOf_isVertex (hu : D.IsUncoloured) (r : D.State) :
    {p | (D.resolution r).IsVertex p}.Finite :=
  (finite_range fun x : Fin D.numCrossings × Fin 8 => D.node x.1 x.2).subset fun p hp => by
    obtain ⟨c, -, h | h⟩ := exists_node_of_isVertex hu hp
    exacts [⟨(c, 4), h.symm⟩, ⟨(c, 7), h.symm⟩]

variable {ψ ψ' : PlaneIsotopy} {r : D.State} {r' : E.State}
  {W W' : FoamBetween (D.resolution r) (E.resolution r')}

/-- **The same ends.**  Two traces onto a resolution that take the vertices alike have the same
ends, if every plain segment of the top has a plain point that the one fixes and the other moves
along its free arc. -/
theorem sameEnds_of_fixed_points (hE : CrossingsApart E) (hu : D.IsUncoloured)
    (hu' : E.IsUncoloured) (hW : IsTraceFoam ψ W) (hW' : IsTraceFoam ψ' W')
    (hv : ∀ p, (D.resolution r).IsVertex p → ψ.toFun 1 p = ψ'.toFun 1 p)
    (hpts : ∀ e, E.IsPlain e → ∃ x ∈ segment ℝ (E.tail e) (E.head e), x ∈ plainSupport D ∧
      ψ.toFun 1 x = x ∧ ψ'.toFun 1 x ∈ plainSupport E ∧
        JoinedIn (freeSupport E) (ψ'.toFun 1 x) x) :
    SameEnds N (D.resolution r) (E.resolution r') ψ ψ' := by
  classical
  refine ⟨hv, fun γ hγ e' => ?_⟩
  have P := Trace.polyhedron_of_isTraceFoam ψ hW
  have P' := Trace.polyhedron_of_isTraceFoam ψ' hW'
  set y := spreadColouring P hγ with hy
  set y' := spreadColouring P' hγ with hy'
  -- the two colourings of the top agree
  have htop : W.topPigments y = W'.topPigments y' := by
    refine colouring_eq_of_plain hE hu' (W.isColouring_topPigments y)
      (W'.isColouring_topPigments y') fun e he a ha ha' => ?_
    obtain ⟨x, hxe, hxD, hx, hxE, hjoin⟩ := hpts e he
    have hxv := not_isVertex_of_mem_plainSupport (r := r) hu hxD
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hxD
    obtain ⟨b, hb₁, hb₂⟩ := exists_segment_plain (r := r) hd
    obtain ⟨d', hd', hxd'⟩ := mem_iUnion₂.1 hxE
    obtain ⟨b', hb₁', hb₂'⟩ := exists_segment_plain (r := r') hd'
    rw [← hb₁, ← hb₂] at hxd
    rw [← hb₁', ← hb₂'] at hxd'
    rw [← ha, ← ha'] at hxe
    have hxa : x ∈ plainSupport E := mem_iUnion₂.2 ⟨e, he, ha ▸ ha' ▸ hxe⟩
    rw [TraceMatching.topPigments_eq P y (hx.symm ▸ hxe) hxv hxd,
      OuterPassing.colour_eq_of_free hE hu' (W'.isColouring_topPigments y') hxa hxE hjoin.symm
        hxe hxd',
      TraceMatching.topPigments_eq P' y' hxd' hxv hxd, hy, hy',
      bottomPigments_spreadColouring P, bottomPigments_spreadColouring P']
  have hfin := finite_setOf_isVertex hu r
  obtain ⟨q, hq, hqn⟩ : ∃ q ∈ segment ℝ ((E.resolution r').tail e') ((E.resolution r').head e'),
      q ∉ ψ.toFun 1 '' {p | (D.resolution r).IsVertex p} ∪
        ψ'.toFun 1 '' {p | (D.resolution r).IsVertex p} := by
    refine Set.Infinite.exists_notMem_finite ?_ ((hfin.image _).union (hfin.image _))
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite (zero_lt_one (α := ℝ))).image
      (AffineMap.lineMap_injective ℝ ((E.resolution r').tail_ne_head e')).injOn
  have hqT : q ∈ webSupport (E.resolution r') := mem_iUnion.2 ⟨e', hq⟩
  obtain ⟨p, hp, rfl⟩ := (image_webSupport hW).symm.subset hqT
  obtain ⟨p', hp', hpp⟩ := (image_webSupport hW').symm.subset hqT
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  obtain ⟨f, hf⟩ := mem_iUnion.1 hp'
  have hpv : ¬ (D.resolution r).IsVertex p := fun h => hqn (.inl ⟨p, h, rfl⟩)
  have hpv' : ¬ (D.resolution r).IsVertex p' := fun h => hqn (.inr ⟨p', h, hpp⟩)
  refine ⟨p, p', e, f, hpv, hpv', he, hf, hq, hpp.symm ▸ hq, ?_⟩
  have h₁ := TraceMatching.topPigments_eq P y hq hpv he
  have h₂ := TraceMatching.topPigments_eq P' y' (hpp.symm ▸ hq) hpv' hf
  rw [htop, h₂, hy', hy, bottomPigments_spreadColouring P,
    bottomPigments_spreadColouring P'] at h₁
  exact h₁.symm

/-- Two lower corners on one free arc belong to one crossing. -/
theorem eq_of_joinedIn_node (hD : CrossingsApart D) {c c' : Fin D.numCrossings} {j : Fin 8}
    (hj : j = 0 ∨ j = 1) (h : JoinedIn (freeSupport D) (D.node c j) (D.node c' j)) : c = c' := by
  have hs : ∀ (d : Fin D.numCrossings), ¬ D.IsPlain (D.leftStrand d) ∧
      ¬ D.IsPlain (D.rightStrand d) := fun d => by
    constructor <;> intro hp <;> have := (D.isPlain_iff _).1 hp
    exacts [this (.inl d) rfl, this (.inr d) rfl]
  rcases hj with rfl | rfl
  · exact Sum.inl.inj (D.strands_injective (a₁ := .inl c) (a₂ := .inl c')
      (eq_of_joinedIn_tail hD (hs c).1 (hs c').1 h))
  · exact Sum.inr.inj (D.strands_injective (a₁ := .inr c) (a₂ := .inr c')
      (eq_of_joinedIn_tail hD (hs c).2 (hs c').2 h))

end Colours

variable {A A' : DrawnDiagram} {c : Fin A.numCrossings} {k : Fin 8}
  {v : ℝ × ℝ} {ψ χ ω : PlaneIsotopy}

/-- The crossings of the two diagrams of a cut, by their numbers. -/
theorem IsLegCut.exists_equiv (h : IsLegCut A A' c k v) :
    ∃ e : Fin A.numCrossings ≃ Fin A'.numCrossings, ∀ d, (e d : ℕ) = d :=
  ⟨finCongr h.numCrossings_eq.symm, fun _ => rfl⟩

/-- A crossing has a lower corner that the cut keeps. -/
theorem IsLegCut.exists_lower (h : IsLegCut A A' c k v) (d : Fin A.numCrossings)
    (d' : Fin A'.numCrossings) (hd : (d : ℕ) = d') :
    ∃ j : Fin 8, (j = 0 ∨ j = 1) ∧ j < 4 ∧ A'.node d' j = A.node d j := by
  obtain ⟨j, hj, hjk⟩ : ∃ j : Fin 8, (j = 0 ∨ j = 1) ∧ j ≠ k := by
    rcases eq_or_ne k 0 with rfl | hk
    exacts [⟨1, .inr rfl, by decide⟩, ⟨0, .inl rfl, Ne.symm hk⟩]
  have hj4 : j < 4 := by rcases hj with rfl | rfl <;> decide
  exact ⟨j, hj, hj4, by rw [h.corner d d' hd j hj4, if_neg fun e => hjk e.2]⟩

/-- The old plain segments are plain in the new diagram. -/
theorem IsLegCut.plainSupport_subset (h : IsLegCut A A' c k v) :
    plainSupport A ⊆ plainSupport A' := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  obtain ⟨e', he', heq⟩ := h.plain.symm.subset (mem_insert_of_mem _ ⟨e, he, rfl⟩)
  obtain ⟨ht, hh⟩ := Prod.mk.inj heq
  exact mem_iUnion₂.2 ⟨e', he', ht ▸ hh ▸ hxe⟩

/-- Every plain segment of the new diagram has an old plain point. -/
theorem IsLegCut.exists_old_point (h : IsLegCut A A' c k v) (hA : CrossingsApart A)
    {e : Fin A'.numEdges} (he : A'.IsPlain e) :
    ∃ x ∈ segment ℝ (A'.tail e) (A'.head e), x ∈ plainSupport A := by
  rcases h.plain.subset ⟨e, he, rfl⟩ with hnew | ⟨f, hf, hold⟩
  · refine ⟨A.node c k, ?_, node_mem_plainSupport hA h.index_lt⟩
    show A.node c k ∈ segment ℝ (A'.tail e, A'.head e).1 (A'.tail e, A'.head e).2
    rw [hnew, legPair]
    split_ifs
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  · obtain ⟨ht, hh⟩ := Prod.mk.inj hold
    exact ⟨A.tail f, by rw [ht]; exact left_mem_segment ℝ _ _,
      mem_iUnion₂.2 ⟨f, hf, left_mem_segment ℝ _ _⟩⟩

/-- **The cut has the class of a trace that follows the free arcs.** -/
theorem toFun_eq_legCut_forward (hap : CrossingsApart A) (hap' : CrossingsApart A')
    (h : IsLegCut A A' c k v) (hψ : IsLegMotion A A' ψ) {f G : GradedChainMap N A A' 0}
    {σ : Fin A.numCrossings ≃ Fin A'.numCrossings} (hf : IsMotionMap ψ f)
    (hG : IsTraceMap ω σ G)
    (hω : ∀ x ∈ plainSupport A, JoinedIn (freeSupport A') (ω.toFun 1 x) x) (i : ℤ) :
    f.toFun i = G.toFun i := by
  have hσ : ∀ d, (σ d : ℕ) = d := fun d => by
    obtain ⟨e, he⟩ := h.exists_equiv
    obtain ⟨j, hj, hj4, hn⟩ := h.exists_lower d (e d) (he d).symm
    have hx := hω _ (node_mem_plainSupport (c := d) hap hj4)
    rw [OuterPassing.apply_corner hG d hj4, ← hn] at hx
    rw [eq_of_joinedIn_node hap' hj hx, he]
  have hnum : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' → σ d = d' :=
    fun d d' e => Fin.ext ((hσ d).trans e)
  refine Sweep.component_ext (fun r r' => ?_) i
  by_cases hr : ∀ d, (r d : ℕ) = r' (σ d)
  swap
  · push Not at hr
    obtain ⟨d, hd⟩ := hr
    rw [hf.component_eq_zero r r' ⟨d, σ d, (hσ d).symm, hd⟩,
      hG.component_eq_zero r r' ⟨d, hd⟩]
  obtain ⟨W, hW, ef⟩ := hf.component_eq r r' fun d d' e => hnum d d' e ▸ hr d
  obtain ⟨W', hW', eG⟩ := hG.component_eq r r' hr
  rw [ef, eG, OrientedAffine.renumberSign_refl _ hσ, one_smul,
    foamMap_eq hW hW' (sameEnds_of_fixed_points hap' hG.uncoloured hG.uncoloured' hW hW'
      (fun p hp => ?_) fun e he => ?_)]
  · obtain ⟨d, hd, e | e⟩ := exists_node_of_isVertex hG.uncoloured hp <;> rw [e,
      hψ.node d (σ d) (hσ d).symm _ (by decide),
      OuterPassing.apply_node hG hW' hap hd ((hr d).symm.trans hd) (by decide)]
  · obtain ⟨x, hxe, hx⟩ := h.exists_old_point hap he
    exact ⟨x, hxe, hx, hψ.plain x hx, hG.plain.subset ⟨x, hx, rfl⟩, hω x hx⟩

/-- **Joining again has the class of a trace that follows the free arcs.** -/
theorem toFun_eq_legCut_backward (hap : CrossingsApart A) (hap' : CrossingsApart A')
    (h : IsLegCut A A' c k v) (hψ : IsLegMotion A A' ψ) (hχ : χ.toFun 1 = (ψ.toFun 1).symm)
    {g G : GradedChainMap N A' A 0} {τ : Fin A'.numCrossings ≃ Fin A.numCrossings}
    (hg : IsMotionMap χ g) (hG : IsTraceMap ω τ G)
    (hω : ∀ x ∈ plainSupport A, JoinedIn (freeSupport A) (ω.toFun 1 x) x) (i : ℤ) :
    g.toFun i = G.toFun i := by
  have hτ : ∀ d, (τ d : ℕ) = d := fun d => by
    obtain ⟨e, he⟩ := h.exists_equiv
    obtain ⟨d, rfl⟩ := e.surjective d
    obtain ⟨j, hj, hj4, hn⟩ := h.exists_lower d (e d) (he d).symm
    have hx := hω _ (node_mem_plainSupport (c := d) hap hj4)
    rw [← hn, OuterPassing.apply_corner hG (e d) hj4, hn] at hx
    rw [eq_of_joinedIn_node hap hj hx, he]
  have hnum : ∀ (d : Fin A'.numCrossings) (d' : Fin A.numCrossings), (d : ℕ) = d' → τ d = d' :=
    fun d d' e => Fin.ext ((hτ d).trans e)
  have hχv : ∀ {x y}, ψ.toFun 1 x = y → χ.toFun 1 y = x := fun e => by
    rw [hχ, Homeomorph.symm_apply_eq, e]
  refine Sweep.component_ext (fun r r' => ?_) i
  by_cases hr : ∀ d, (r d : ℕ) = r' (τ d)
  swap
  · push Not at hr
    obtain ⟨d, hd⟩ := hr
    rw [hg.component_eq_zero r r' ⟨d, τ d, (hτ d).symm, hd⟩,
      hG.component_eq_zero r r' ⟨d, hd⟩]
  obtain ⟨W, hW, eg⟩ := hg.component_eq r r' fun d d' e => hnum d d' e ▸ hr d
  obtain ⟨W', hW', eG⟩ := hG.component_eq r r' hr
  rw [eg, eG, OrientedAffine.renumberSign_refl _ hτ, one_smul,
    foamMap_eq hW hW' (sameEnds_of_fixed_points hap hG.uncoloured hG.uncoloured' hW hW'
      (fun p hp => ?_) fun e he => ?_)]
  · obtain ⟨d, hd, e | e⟩ := exists_node_of_isVertex hG.uncoloured hp <;> rw [e,
      hχv (hψ.node (τ d) d (hτ d) _ (by decide)),
      OuterPassing.apply_node hG hW' hap' hd ((hr d).symm.trans hd) (by decide)]
  · have hx : A.tail e ∈ plainSupport A := mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩
    exact ⟨A.tail e, left_mem_segment ℝ _ _, h.plainSupport_subset hx, hχv (hψ.plain _ hx),
      hG.plain.subset ⟨_, h.plainSupport_subset hx, rfl⟩, hω _ hx⟩

/-- **The class of a cut on a leg**, both ways. -/
theorem toFun_eq_of_legCut (hap : CrossingsApart A) (hap' : CrossingsApart A')
    (h : IsLegCut A A' c k v) {ω' : PlaneIsotopy} (hψ : IsLegMotion A A' ψ)
    (hχ : χ.toFun 1 = (ψ.toFun 1).symm)
    {f G : GradedChainMap N A A' 0} {g G' : GradedChainMap N A' A 0}
    {σ : Fin A.numCrossings ≃ Fin A'.numCrossings} {τ : Fin A'.numCrossings ≃ Fin A.numCrossings}
    (hf : IsMotionMap ψ f) (hg : IsMotionMap χ g) (hG : IsTraceMap ω σ G)
    (hω : ∀ x ∈ plainSupport A, JoinedIn (freeSupport A') (ω.toFun 1 x) x)
    (hG' : IsTraceMap ω' τ G')
    (hω' : ∀ x ∈ plainSupport A, JoinedIn (freeSupport A) (ω'.toFun 1 x) x) (i : ℤ) :
    f.toFun i = G.toFun i ∧ g.toFun i = G'.toFun i :=
  ⟨toFun_eq_legCut_forward hap hap' h hψ hf hG hω i,
    toFun_eq_legCut_backward hap hap' h hψ hχ hg hG' hω' i⟩

end FloerLinks.InnerMoves

end
