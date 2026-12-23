/-
Resolution of the crossings of links with at most one end at every puncture.
-/
import Canon.Bridge.Proofs.MullerSkein.Surjective
import Canon.Bridge.Proofs.MullerSkein.Triple
import Canon.Bridge.Proofs.RogerYang.MarkedBody
import Canon.Lemmas.Skein.RogerYang.Span.Reduced
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusProof
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Spanning

/-!
# Crossingless links span

On a marked surface with marked points on the boundary every tangle with at most one end over
each marked point is the lift of a link with simple ends.  The lifts of a crossing and its two
smoothings form a skein triple and the smoothings keep the ends, so the class of such a tangle is
a combination of classes of lifts of crossingless links with simple ends.  Transferred to the
closed surface these lifts are crossingless generalized framed links, so the crossingless links
with at most one end at every puncture span the classes of all links which come from tangles with
at most one end at every puncture.

## Main statements

* `Canon.MarkedSurface.mk_liftTangle_mem_span_crossingless`: resolution of the crossings.
* `Skein.RogerYang.Span.isCrossingless_push_liftTangle`: crossingless lifts stay crossingless.
* `Skein.RogerYang.Span.mk_push_mem_span_crossinglessSet`: the span in the closed surface.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface}

/-- At most one end of a diagram lies at each marked point. -/
def CurveDiagram.HasSimpleEnds (D : CurveDiagram S) : Prop :=
  ∀ i, D.isArc i = true → ∀ a j, D.isArc j = true → ∀ b,
    D.curve i (endParam a) = D.curve j (endParam b) → i = j ∧ a = b

/-- Diagrams with the same points near the marked points have simple ends together. -/
theorem CurveDiagram.HasSimpleEnds.of_sdiff_eq {D D' : CurveDiagram S} (h : D.HasSimpleEnds)
    {W : Set S.carrier} (hW : IsClosed W) (hWm : ∀ y ∈ S.marked, y ∉ W)
    (he : D'.image \ W = D.image \ W) : D'.HasSimpleEnds := by
  intro i hi a j hj b e
  by_contra hne
  set y := D'.curve i (endParam a) with hy
  have hm : y ∈ S.marked := D'.isTransverse.end_mem_marked hi a
  have hdir := CurveDiagram.directions_eq_of_image_sdiff_eq hW he (hWm y hm)
  -- both directions are positive multiples of the direction of one end of `D`
  have key : ∀ u ∈ D'.directions y, ∃ (k : Fin D.numCurves) (c : Bool) (r : ℝ),
      D.isArc k = true ∧ D.curve k (endParam c) = y ∧ 0 < r ∧
        u = r • endVelocity S (D.curve k) c := by
    intro u hu
    obtain ⟨k, t, ht, hkt, r, hr, hsgn, rfl⟩ := hdir.le hu
    obtain ⟨hk, c, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 (hkt ▸ hm)
    refine ⟨k, c, (bif c then -1 else 1) * r, hk, hkt, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hsgn hk
      cases c
      · simpa [endParam] using h0 rfl
      · simpa [endParam] using h1 rfl
    · rw [endVelocity, hk, smul_smul]
      cases c <;> simp [endParam]
  obtain ⟨k, c, r, hk, hkc, hr, hu⟩ := key _ (one_smul ℝ (endVelocity S (D'.curve i) a) ▸
      D'.endVelocity_mem_directions hi a one_pos)
  obtain ⟨k', c', r', hk', hkc', hr', hw⟩ := key _ (e ▸
      one_smul ℝ (endVelocity S (D'.curve j) b) ▸ D'.endVelocity_mem_directions hj b one_pos)
  obtain ⟨rfl, rfl⟩ := h k hk c k' hk' c' (hkc.trans hkc'.symm)
  refine D'.isTransverse.2.2.2.2.2.2.2 i j hi hj a b e hne (r / r') (div_pos hr hr') ?_
  rw [hu, hw, smul_smul, div_mul_cancel₀ _ hr'.ne']

namespace Link

/-- With simple ends the classes of two lifts are equal. -/
theorem mk_liftTangle_eq (hS : S.BoundaryMarked)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) (R : Type*) [CommRing R] (A : Rˣ)
    {L : Link S} (hL : L.HasSimpleEnds) {h h' : Fin L.numCurves → ℝ → ℝ} {r r' : ℝ}
    (H : IsLiftHeight L h r) (H' : IsLiftHeight L h' r') :
    _root_.Skein.TangleSkein.mk o (S.marked : Set S.carrier) Unit R A (liftTangle hS H) =
      _root_.Skein.TangleSkein.mk o (S.marked : Set S.carrier) Unit R A (liftTangle hS H') := by
  refine _root_.Skein.TangleSkein.mk_eq_of_isotopicB o _ Unit R A
    (isotopicB_liftTangle hS H H' fun i hi a j hj b e => ?_)
  obtain ⟨rfl, rfl⟩ := hL i hi a j hj b e
  simp

end Link

/-- **Resolution of the crossings**: the class of the lift of a link with simple ends is a
combination of classes of lifts of crossingless links with simple ends. -/
theorem mk_liftTangle_mem_span_crossingless (hS : S.BoundaryMarked) (R : Type*) [CommRing R]
    (A : Rˣ) (L : Link S) (hL : L.HasSimpleEnds) {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}
    (H : IsLiftHeight L h r) :
    _root_.Skein.TangleSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) Unit R A (liftTangle hS H) ∈
      Submodule.span R {x | ∃ (L' : Link S) (h' : Fin L'.numCurves → ℝ → ℝ) (r' : ℝ)
        (H' : IsLiftHeight L' h' r'), L'.IsCrossingless ∧ L'.HasSimpleEnds ∧
          x = _root_.Skein.TangleSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
            (S.marked : Set S.carrier) Unit R A (liftTangle hS H')} := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  induction hn : L.crossingPoints.ncard using Nat.strong_induction_on generalizing L h r with
  | _ n ih =>
    rcases eq_empty_or_nonempty L.crossingPoints with h0 | ⟨x, hx⟩
    · exact Submodule.subset_span
        ⟨L, h, r, H, CurveDiagram.crossingPoints_eq_empty_iff.1 h0, hL, rfl⟩
    obtain ⟨φ, hw, rfl, hU, -⟩ := CurveDiagram.exists_isCrossingWindow hx
      (((L.finite_crossingPoints.sdiff (t := {x})).isClosed.isOpen_compl).mem_nhds
        fun h => h.2 rfl)
    obtain ⟨DA, DB, hr⟩ := hw.exists_isResolution fun y hy =>
      (CurveDiagram.exists_isResolution hy Filter.univ_mem).imp
        fun χ ⟨DA, DB, h1, h2, _⟩ => ⟨DA, DB, h1, h2⟩
    obtain ⟨hA, hB⟩ := hr.crossingPoints_eq
    have hsq : L.crossingPoints ∩ φ '' modelSquare ⊆ {φ 0} := fun y ⟨hy, z, _, hz⟩ =>
      by_contra fun hne => hU ⟨z, hz⟩ ⟨hy, hne⟩
    have hdis : ∀ X : CurveDiagram S, X.crossingPoints = L.crossingPoints \ {φ 0} →
        Disjoint X.crossingPoints (windowCore φ) := fun X hX => disjoint_left.2 fun y hy hw =>
      (hX.le hy).2 (hsq ⟨(hX.le hy).1,
        windowCore_subset_smallWindow.trans smallWindow_subset hw⟩)
    obtain ⟨LA, LB, ht, hAB⟩ := Link.exists_isKauffmanTriple hr (hdis DA hA) (hdis DB hB)
    have hlt : (L.crossingPoints \ {φ 0}).ncard < n :=
      hn ▸ ncard_sdiff_singleton_lt_of_mem hx L.finite_crossingPoints
    have hsub : LA.crossingPoints = L.crossingPoints \ {φ 0} ∧
        LB.crossingPoints = L.crossingPoints \ {φ 0} := by
      rcases hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩ <;> rw [hA', hB']
      exacts [⟨hA, hB⟩, ⟨hB, hA⟩]
    obtain ⟨W, hWc, hWm, ⟨hsA, hsB⟩, -⟩ := ht.exists_sdiff_eq
    obtain ⟨h', gA, gB, r', H', HA, HB, TA, TB, -, htriple, iA, iB⟩ :=
      exists_isSkeinTriple_liftTangle hS B ht
    rw [Link.mk_liftTangle_eq hS _ R A hL H H',
      _root_.Skein.TangleSkein.mk_of_isSkeinTriple _ _ _ R A htriple,
      ← _root_.Skein.TangleSkein.mk_eq_of_isotopicB _ _ _ R A iA,
      ← _root_.Skein.TangleSkein.mk_eq_of_isotopicB _ _ _ R A iB]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (ih _ hlt LA (hL.of_sdiff_eq hWc hWm hsA) HA (by rw [hsub.1])))
      (Submodule.smul_mem _ _ (ih _ hlt LB (hL.of_sdiff_eq hWc hWm hsB) HB (by rw [hsub.2])))

end Canon.MarkedSurface

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {X : Set F}

/-- The ends of the arcs lie at different points exactly when the points of the tangle over each
point of the end locus are connected. -/
theorem IsTangleParam.injective_ends_iff [T2Space F] (hX : X ⊆ (𝓡∂ 2).boundary F)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleParam (𝓡∂ 2) X c a) :
    (Function.Injective fun q : Fin m × Bool => (a q.1 (Canon.MarkedSurface.endParam q.2, 0)).1) ↔
      ∀ y ∈ X, IsPreconnected (bandSystemSet c a ∩ Prod.fst ⁻¹' {y}) := by
  obtain ⟨hsys, hend, hmono, hdist⟩ := h
  let seg : Fin m × Bool → Set (F × ℝ) := fun q =>
    (fun t => a q.1 (Canon.MarkedSurface.endParam q.2, t)) '' Icc (-1) 1
  have hp : ∀ (b : Bool), Canon.MarkedSurface.endParam b ∈ ({0, 1} : Set ℝ) := fun b => by
    cases b <;> simp [Canon.MarkedSurface.endParam]
  have hI : ∀ (b : Bool), Canon.MarkedSurface.endParam b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [Canon.MarkedSurface.endParam]
  have hsegc : ∀ q, IsPreconnected (seg q) ∧ IsCompact (seg q) := fun q => by
    have hc : ContinuousOn (fun t => a q.1 (Canon.MarkedSurface.endParam q.2, t))
        (Icc (-1) 1) :=
      (hsys.2.1 q.1).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hI q.2, ht⟩
    exact ⟨isPreconnected_Icc.image _ hc, isCompact_Icc.image_of_continuousOn hc⟩
  have hfib : ∀ y ∈ X, bandSystemSet c a ∩ Prod.fst ⁻¹' {y} =
      ⋃ q ∈ {q : Fin m × Bool | (a q.1 (Canon.MarkedSurface.endParam q.2, 0)).1 = y}, seg q := by
    intro y hy
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨hp', hpy⟩
      have hb : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) :=
        mem_boundary_of_fst_mem (hpy ▸ hX hy)
      rcases hp' with hp' | hp'
      · exact absurd hb ((((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint p).1
          (HalfPlaneBand.bandSet_subset_interior hsys.1 hp'))
      · obtain ⟨j, ⟨t, s⟩, hts, rfl⟩ := mem_iUnion.1 hp'
        obtain ⟨b, rfl⟩ : ∃ b, Canon.MarkedSurface.endParam b = t := by
          rcases (hsys.2.2.2.2.1 j (t, s) hts).1 hb with h0 | h1
          exacts [⟨false, h0.symm⟩, ⟨true, h1.symm⟩]
        exact ⟨(j, b), (hend j _ (hp b) s hts.2).2.symm.trans hpy, s, hts.2, rfl⟩
    · rintro ⟨⟨j, b⟩, hq, s, hs, rfl⟩
      exact ⟨.inr (mem_iUnion.2 ⟨j, _, ⟨hI b, hs⟩, rfl⟩), (hend j _ (hp b) s hs).2.trans hq⟩
  constructor
  · intro hinj y hy
    rw [hfib y hy]
    have hsub : {q : Fin m × Bool |
        (a q.1 (Canon.MarkedSurface.endParam q.2, 0)).1 = y}.Subsingleton :=
      fun q hq q' hq' => hinj (hq.trans hq'.symm)
    rcases hsub.eq_empty_or_singleton with hq | ⟨q, hq⟩ <;> rw [hq]
    · simpa using isPreconnected_empty
    · simpa using (hsegc q).1
  · intro hconn q q' e
    by_contra hne
    set y := (a q.1 (Canon.MarkedSurface.endParam q.2, 0)).1 with hy
    have hyX : y ∈ X := (hend q.1 _ (hp q.2) 0 ⟨by norm_num, zero_le_one⟩).1
    have hdisj : ∀ k, k ≠ q → Disjoint (seg q) (seg k) := by
      rintro k hk
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', e'⟩
      obtain ⟨e1, e2⟩ := hsys.2.2.2.1 k.1 q.1 _ ⟨hI k.2, hs'⟩ _ ⟨hI q.2, hs⟩ e'
      refine hk (Prod.ext e1 ?_)
      have e3 := congrArg Prod.fst e2
      revert e3
      cases k.2 <;> cases q.2 <;> simp [Canon.MarkedSurface.endParam]
    set rest := ⋃ k ∈ {k : Fin m × Bool | k ≠ q}, seg k
    have hrest : IsClosed rest :=
      (Set.toFinite _).isClosed_biUnion fun k _ => (hsegc k).2.isClosed
    have hd : Disjoint (seg q) rest := disjoint_iUnion₂_right.2 hdisj
    have hpc := hconn y hyX
    rw [hfib y hyX] at hpc
    have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have hmem : ∀ k : Fin m × Bool, a k.1 (Canon.MarkedSurface.endParam k.2, 0) ∈ seg k :=
      fun k => ⟨0, hs0, rfl⟩
    obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 hpc (seg q) rest
      (hsegc q).2.isClosed hrest (iUnion₂_subset fun k _ => by
        rcases eq_or_ne k q with rfl | hk
        exacts [subset_union_left,
          (subset_biUnion_of_mem (u := seg) hk).trans subset_union_right])
      ⟨_, mem_biUnion (x := q) rfl (hmem q), hmem q⟩
      ⟨_, mem_biUnion (x := q') e.symm (hmem q'), mem_biUnion (x := q') (Ne.symm hne) (hmem q')⟩
    exact disjoint_left.1 hd hp1 hp2

/-- An isotopy of tangles keeps the number of ends over each point of the end locus at most
one. -/
theorem StatedTangle.IsotopicB.isPreconnected_over [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (hX : X ⊆ (𝓡∂ 2).boundary F) (hXf : X.Finite) {T T' : MarkedTangle (𝓡∂ 2) X}
    (hiso : T.IsotopicB T') (h : ∀ y ∈ X, IsPreconnected (T.1.1 ∩ Prod.fst ⁻¹' {y})) :
    ∀ y ∈ X, IsPreconnected (T'.1.1 ∩ Prod.fst ⁻¹' {y}) := by
  obtain ⟨n, m, c, a, σ, ⟨-, ha⟩, hp, e0, e1⟩ := hiso
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  rw [congrArg Prod.fst e0] at h
  rw [congrArg Prod.fst e1]
  refine ((hp 1 h1).injective_ends_iff hX).1 ?_
  have hinj := ((hp 0 h0).injective_ends_iff hX).2 h
  have hconst : ∀ q : Fin m × Bool, (a 1 q.1 (Canon.MarkedSurface.endParam q.2, 0)).1 =
      (a 0 q.1 (Canon.MarkedSurface.endParam q.2, 0)).1 := by
    intro q
    have hq : Canon.MarkedSurface.endParam q.2 ∈ ({0, 1} : Set ℝ) := by
      cases q.2 <;> simp [Canon.MarkedSurface.endParam]
    have hqI : Canon.MarkedSurface.endParam q.2 ∈ Icc (0 : ℝ) 1 := by
      cases q.2 <;> simp [Canon.MarkedSurface.endParam]
    have hc : ContinuousOn (fun u => (a u q.1 (Canon.MarkedSurface.endParam q.2, 0)).1)
        (Icc (0 : ℝ) 1) :=
      continuous_fst.comp_continuousOn ((ha q.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun u _ => ⟨mem_univ u, hqI, hs0⟩)
    by_contra hne
    exact (isPreconnected_Icc.image _ hc).infinite_of_nontrivial
      ⟨_, mem_image_of_mem _ h1, _, mem_image_of_mem _ h0, hne⟩
      (hXf.subset (image_subset_iff.2 fun u hu => ((hp u hu).2.1 q.1 _ hq 0 hs0).1))
  exact fun q q' e => hinj ((hconst q).symm.trans (e.trans (hconst q')))

namespace RogerYang.Span

open Canon.MarkedSurface

variable {Sbar : Type} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [CompactSpace Sbar] {S : Type*} [TopologicalSpace S]
  {ι : S → Sbar} (H : Holes (range ι)ᶜ) (o : Manifold.Orientation (𝓡 2) Sbar)

omit [TopologicalSpace S] in
/-- A lift of a crossingless link with simple ends, seen in the closed surface, is a crossingless
link with at most one end at every puncture. -/
theorem isCrossingless_push_liftTangle {L : Canon.MarkedSurface.Link (H.markedSurface o)}
    (hL : L.IsCrossingless) (hs : L.HasSimpleEnds) {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}
    (Hh : IsLiftHeight L h r)
    (T : MarkedTangle (𝓡∂ 2) H.marks)
    (hT : T.1.1 = (liftTangle (H.boundaryMarked_markedSurface o) Hh).1.1) :
    (H.push T).IsCrossingless (fun i => H.incl ∘ liftLoop L h r i)
      (fun j => H.incl ∘ liftArc L h r j) ∧
      HasSimpleEnds fun j => H.incl ∘ liftArc L h r j := by
  have hS := H.boundaryMarked_markedSurface o
  have hp : IsTangleParam (𝓡∂ 2) H.marks (liftLoop L h r) (liftArc L h r) :=
    H.coe_marked o ▸ Hh.isTangleParam hS
  have harcI : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ paramDomain (L.isArc (ShiftBoxes.arcOf L j)) :=
    fun j t ht => IsLiftHeight.mem_icc_param L j ht
  refine ⟨⟨H.isLinkParam_incl hp, ?_, fun i s t _ => rfl, fun j p _ => rfl, ?_⟩, ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
    exact congrArg (H.incl '' ·) hT
  · -- two points of the cores over one point
    have hcore : ∀ x ∈ (⋃ i, range fun s => (H.incl ∘ liftLoop L h r i) (s, 0)) ∪
        ⋃ j, (fun t => (H.incl ∘ liftArc L h r j) (t, 0)) '' Icc 0 1,
        ∃ i, ∃ t ∈ paramDomain (L.isArc i),
          x = H.incl (L.curve i t, h i t + r * 0) := by
      rintro x (hx | hx)
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, s, IsLiftHeight.mem_univ_param L i s, rfl⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, t, harcI j t ht, rfl⟩
    intro x hx y hy hxy hxV
    obtain ⟨i, s, hs', rfl⟩ := hcore x hx
    obtain ⟨j, t, ht', rfl⟩ := hcore y hy
    have e : L.curve i s = L.curve j t := Subtype.ext hxy
    have hm : L.curve i s ∉ (H.markedSurface o).marked := fun hm =>
      hxV ((H.coe_marked o).subset hm)
    obtain ⟨rfl, k, rfl⟩ := hL i j s (CurveDiagram.mem_innerDomain_of_notMem_marked hs' hm)
      t (CurveDiagram.mem_innerDomain_of_notMem_marked ht' (e ▸ hm)) e
    cases hi : L.isArc i
    · have hper := (Hh.periodic i hi).int_mul k s
      rw [mul_one] at hper
      rw [← e, hper]
    · have h1 := CurveDiagram.mem_innerDomain_of_notMem_marked hs' hm
      have h2 := CurveDiagram.mem_innerDomain_of_notMem_marked ht' (e ▸ hm)
      rw [hi] at h1 h2
      have hk1 : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
      have hk2 : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
      obtain rfl : k = 0 := by
        have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
        omega
      simp
  · intro q q' e
    have he : ∀ q : Fin _ × Bool, Straighten.endPoint (H.incl ∘ liftArc L h r q.1) q.2 =
        (L.curve (ShiftBoxes.arcOf L q.1) (endParam q.2) : Sbar) := by
      rintro ⟨j, b⟩
      cases b <;> simp [Straighten.endPoint, Straighten.endFlip, endParam, Holes.incl]
    obtain ⟨h1, h2⟩ := hs _ (ShiftBoxes.arcOf_isArc L q.1) q.2 _
      (ShiftBoxes.arcOf_isArc L q'.1) q'.2
      (Subtype.ext ((he q).symm.trans (e.trans (he q'))))
    exact Prod.ext (IsLiftHeight.arcOf_injective L h1) h2

/-- The class of a tangle with at most one end over each marked point is a combination of
classes of lifts of crossingless links with simple ends. -/
theorem tangleMk_mem_span_crossingless {M : Canon.MarkedSurface} (hM : M.BoundaryMarked)
    {X : Set M.carrier} (hX : (M.marked : Set M.carrier) = X) (R : Type*) [CommRing R] (A : Rˣ)
    (T : MarkedTangle (𝓡∂ 2) X)
    (hT : ∀ y ∈ X, IsPreconnected (T.1.1 ∩ Prod.fst ⁻¹' {y})) :
    TangleSkein.mk (Manifold.Orientation.ofOther M.orientation) X Unit R A T ∈
      Submodule.span R {x | ∃ (L : Canon.MarkedSurface.Link M) (h : Fin L.numCurves → ℝ → ℝ)
        (r : ℝ) (Hh : IsLiftHeight L h r) (T' : MarkedTangle (𝓡∂ 2) X),
          L.IsCrossingless ∧ L.HasSimpleEnds ∧ T'.1.1 = (liftTangle hM Hh).1.1 ∧
            x = TangleSkein.mk (Manifold.Orientation.ofOther M.orientation) X Unit R A T'} := by
  subst hX
  obtain ⟨n, m, c, a, σ, τ, hg, he, hs, hτ, hvert, hiso⟩ :=
    StatedTangle.exists_verticalGerm (Manifold.Orientation.ofOther M.orientation) hM T
  obtain ⟨L, h, r, Hh, hi⟩ := exists_isotopicB_liftTangle hM hg he hs hτ hvert hiso
  rw [TangleSkein.mk_eq_of_isotopicB _ _ Unit R A hi]
  -- the lift has simple ends
  have hinj := ((Hh.isTangleParam hM).injective_ends_iff fun _ hx => hM hx).2
      (hi.isPreconnected_over (fun _ hx => hM hx) M.marked.finite_toSet hT)
  have hL : L.HasSimpleEnds := by
    intro i hi' b j hj b' e
    have hk : ∀ k : {k // L.isArc k = true},
        ShiftBoxes.arcOf L (Fintype.equivFin (ShiftBoxes.ArcIndex L) k) = k.1 :=
      fun k => congrArg Subtype.val ((Fintype.equivFin (ShiftBoxes.ArcIndex L)).symm_apply_apply k)
    have := @hinj (Fintype.equivFin _ ⟨i, hi'⟩, b) (Fintype.equivFin _ ⟨j, hj⟩, b')
      (by
        show L.curve (ShiftBoxes.arcOf L _) (endParam b) =
          L.curve (ShiftBoxes.arcOf L _) (endParam b')
        rw [hk, hk]
        exact e)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    exact ⟨congrArg Subtype.val ((Fintype.equivFin _).injective e1), e2⟩
  refine Submodule.span_mono ?_ (mk_liftTangle_mem_span_crossingless hM R A L hL Hh)
  rintro _ ⟨L', h', r', H', hc, hs', rfl⟩
  exact ⟨L', h', r', H', _, hc, hs', rfl, rfl⟩

omit [TopologicalSpace S] in
/-- **Crossingless links span the links from tangles with simple ends.** -/
theorem mk_push_mem_span_crossinglessSet (R : Type*) [CommRing R] (s : Rˣ)
    (u : ↥(range ι)ᶜ → Rˣ) (T : MarkedTangle (𝓡∂ 2) H.marks)
    (hT : ∀ y ∈ H.marks, IsPreconnected (T.1.1 ∩ Prod.fst ⁻¹' {y})) :
    SkeinModule.mk o R s u (H.push T) ∈ Submodule.span R (crossinglessSet ι o R s u) := by
  have key := tangleMk_mem_span_crossingless (H.boundaryMarked_markedSurface o)
    (H.coe_marked o) R (s ^ 2) T hT
  rw [H.ofOther_orientation o] at key
  have := Submodule.mem_map_of_mem (f := H.transfer o R s u) key
  rw [H.transfer_mk, Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨L, h, r, Hh, T', hc, hs, hT', rfl⟩, rfl⟩
  obtain ⟨h1, h2⟩ := isCrossingless_push_liftTangle H o hc hs Hh T' hT'
  exact ⟨H.push T', _, _, _, _, h1, h2, H.transfer_mk o R s u T'⟩

end RogerYang.Span

end Skein
