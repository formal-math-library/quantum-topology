/-
Removing the circles of a planar piece of a link.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarArcs
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarLoop
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscFilling
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent

/-!
# The circles of a planar piece of a link

A compact piece of the shadow of a planar link is a loop. Circles are removed innermost first,
each for one loop value, from a set of curves that all run to infinity.

## Main results

* `Canon.Skein.BoxAlgebra.IsPlanarOver.exists_removeCircles`
-/

noncomputable section

open Set Function Filter Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.PlaneCurves

/-- The points of the plane enclosed by a set: those in bounded components of its complement. -/
def enclosed (c : Set ℂ) : Set ℂ :=
  {v | v ∉ c ∧ Bornology.IsBounded (connectedComponentIn cᶜ v)}

/-- The points that a loop does not enclose form an unbounded connected set. -/
theorem IsLoop.isPreconnected_compl_enclosed {c : ℝ → ℂ} (h : IsLoop c) :
    IsPreconnected (enclosed (range c))ᶜ ∧ ¬ Bornology.IsBounded (enclosed (range c))ᶜ := by
  obtain ⟨T, ⟨K, hK, hfix⟩, hT⟩ := h.exists_motion_image_sphere
  set f : ℂ → ℂ := T.toFun 1
  set g : ℂ → ℂ := T.invFun 1
  have hfc : Continuous f := (T.contMDiff_toFun_apply 1).continuous
  have hgc : Continuous g := (T.contMDiff_invFun_apply 1).continuous
  have hgf : ∀ z, g (f z) = z := T.left_inv 1
  have hfg : ∀ z, f (g z) = z := T.right_inv 1
  have hrange : ∀ z, f z ∈ range c ↔ ‖z‖ = 1 := fun z => by
    rw [← hT]
    constructor
    · rintro ⟨w, hw, e⟩
      rw [← hgf z, show f z = f w from e.symm, hgf]
      exact mem_sphere_zero_iff_norm.1 hw
    · exact fun hz => ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
  have hout : ¬ Bornology.IsBounded (f '' {z | 1 < ‖z‖}) := by
    intro hb
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    obtain ⟨k, hk⟩ := hK.isBounded.subset_closedBall 0
    set R : ℝ := max (max r k) 1 + 1
    have h1 : 1 < R ∧ r < R ∧ k < R :=
      ⟨by linarith [le_max_right (max r k) 1],
        by linarith [le_max_left r k, le_max_left (max r k) 1],
        by linarith [le_max_right r k, le_max_left (max r k) 1]⟩
    have hn : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [h1.1])]
    have hf : f R = R := hfix 1 _ fun hm => by
      have := mem_closedBall_zero_iff.1 (hk hm); linarith [h1.2.2]
    have := mem_closedBall_zero_iff.1
      (hr ⟨R, show 1 < ‖(R : ℂ)‖ by rw [hn]; exact h1.1, hf⟩)
    linarith [h1.2.1]
  have heq : (enclosed (range c))ᶜ = f '' {z | ‖z‖ ∈ Ici (1 : ℝ)} := by
    ext v
    obtain ⟨z, rfl⟩ : ∃ z, f z = v := ⟨g v, hfg v⟩
    rw [(LeftInverse.injective hgf).mem_set_image, mem_ofPred_eq, mem_Ici, mem_compl_iff]
    constructor
    · intro hv
      by_contra hlt
      refine hv ⟨fun hm => hlt ((hrange z).1 hm).ge, ?_⟩
      refine ((isCompact_closedBall (0 : ℂ) 1).image hfc).isBounded.subset fun w hw => ?_
      refine ⟨g w, mem_closedBall_zero_iff.2 (norm_lt_one_of_mem
        (isPreconnected_connectedComponentIn.image _ hgc.continuousOn) ?_
        ⟨f z, mem_connectedComponentIn (show f z ∈ (range c)ᶜ from fun hm => hlt ((hrange z).1 hm).ge),
          hgf z⟩
        (not_le.1 hlt) ⟨w, hw, rfl⟩).le, hfg w⟩
      rintro _ ⟨u, hu, rfl⟩ h1
      exact connectedComponentIn_subset _ _ hu (hfg u ▸ (hrange _).2 h1)
    · rintro hz ⟨hv, hb⟩
      have hz' : 1 < ‖z‖ := lt_of_le_of_ne hz fun e => hv ((hrange z).2 e.symm)
      refine hout (hb.subset ?_)
      refine ((isPreconnected_setOf_norm_mem isPreconnected_Ioi
        fun r (hr : r ∈ Ioi (1 : ℝ)) => by linarith [show 1 < r from hr]).image f
          hfc.continuousOn).subset_connectedComponentIn ⟨z, hz', rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩ hm
      exact (ne_of_gt (show 1 < ‖u‖ from hu)) ((hrange u).1 hm)
  rw [heq]
  exact ⟨(isPreconnected_setOf_norm_mem isPreconnected_Ici
    fun r (hr : r ∈ Ici (1 : ℝ)) => by linarith [show 1 ≤ r from hr]).image f hfc.continuousOn,
    fun hb => hout (hb.subset (image_mono fun z (hz : 1 < ‖z‖) => hz.le))⟩

/-- A connected set off a set with one point enclosed by it is enclosed by it. -/
lemma subset_enclosed {c S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S c) {v : ℂ}
    (hv : v ∈ S) (h : v ∈ enclosed c) : S ⊆ enclosed c := fun w hw => by
  have hsub : S ⊆ connectedComponentIn cᶜ v :=
    hS.subset_connectedComponentIn hv fun u hu => hd.notMem_of_mem_left hu
  refine ⟨hd.notMem_of_mem_left hw, ?_⟩
  rw [← connectedComponentIn_eq (hsub hw)]
  exact h.2

/-- What is enclosed by a loop enclosed by another loop is enclosed by that one. -/
lemma IsLoop.enclosed_subset {c : ℝ → ℂ} (h : IsLoop c) {S : Set ℂ}
    (hS : S ⊆ enclosed (range c)) : enclosed S ⊆ enclosed (range c) := fun v hv => by
  by_contra hn
  obtain ⟨hpre, hunb⟩ := h.isPreconnected_compl_enclosed
  exact hunb (hv.2.subset (hpre.subset_connectedComponentIn hn fun u hu hm => hu (hS hm)))

end Canon.PlaneCurves

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling
open Complex (equivRealProdCLM)
open PlaneCurves (enclosed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : Space → M} {L : FramedLink I M} {P : Set (ℝ × ℝ)}
  {R : Type*} [CommRing R] {A : Rˣ}

namespace IsPlanarOver

/-- A compact connected piece of the shadow, open in it, is the loop of one component. -/
theorem exists_loop (h : IsPlanarOver φ L P) (hφ : IsPositiveEmbedding o φ) {O : Set (ℝ × ℝ)}
    (hO : IsCompact O) (hOc : IsConnected O) (hOP : O ⊆ P)
    (hopen : ∀ w ∈ O, ∀ᶠ v in 𝓝 w, v ∈ P → v ∈ O) :
    ∃ j, PlaneCurves.IsLoop (shadow φ L j) ∧
      range (shadow φ L j) = equivRealProdCLM.symm '' O ∧
      range (L.curve j) = φ '' (flatPt '' O) := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM with he
  have hg : Injective fun w => φ (flatPt w) := hφ.1.injective.comp fun v w hvw => by
    simpa using congrArg Canon.planeProj hvw
  have hgc : Continuous fun w => φ (flatPt w) := hφ.2.1.continuous.comp continuous_flatPt
  obtain ⟨w₀, hw₀⟩ := hOc.nonempty
  obtain ⟨j, t₀, et₀⟩ := h.exists_curve_eq (hOP hw₀)
  set S : Set M := φ '' (flatPt '' O)
  have hScl : IsClosed S := ((hO.image continuous_flatPt).image hφ.2.1.continuous).isClosed
  have hsh : ∀ t, L.curve j t ∈ S → L.curve j t ∈ range φ := fun t ht => image_subset_range _ _ ht
  -- the component stays over the piece
  have hsub : range (L.curve j) ⊆ S := by
    have hclo : IsClopen (L.curve j ⁻¹' S) := by
      refine ⟨hScl.preimage (L.continuous_curve j), isOpen_iff_eventually.2 fun t ht => ?_⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, e'⟩ := id ht
      have hs : e (shadow φ L j t) = w :=
        hg ((h.curve_eq hφ (hsh t ht)).1.trans e'.symm)
      filter_upwards [(L.continuous_curve j).continuousAt.eventually_mem
        (hφ.1.isOpen_range.mem_nhds (hsh t ht)), (e.continuous.continuousAt.comp
          (contDiffAt_shadow hφ (hsh t ht)).continuousAt).eventually
          (show ∀ᶠ v in 𝓝 (e (shadow φ L j t)), v ∈ P → v ∈ O by rw [hs]; exact hopen w hw)]
        with u hu hv
      exact ⟨_, mem_image_of_mem _ (hv (h.curve_eq hφ hu).2), (h.curve_eq hφ hu).1⟩
    rcases isClopen_iff.1 hclo with h0 | h1
    · exact absurd (show t₀ ∈ L.curve j ⁻¹' S from ⟨_, mem_image_of_mem _ hw₀, et₀.symm⟩)
        (by rw [h0]; exact notMem_empty t₀)
    · exact range_subset_iff.2 (eq_univ_iff_forall.1 h1)
  have hsup : S ⊆ range (L.curve j) := by
    rw [← FramedLink.connectedComponentIn_image L j t₀]
    refine (((hOc.isPreconnected.image _ continuous_flatPt.continuousOn).image _
      hφ.2.1.continuous.continuousOn)).subset_connectedComponentIn
      ⟨_, mem_image_of_mem _ hw₀, et₀.symm⟩ ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨i, t, et⟩ := h.exists_curve_eq (hOP hw)
    exact FramedLink.mem_image_iff.2 ⟨i, t, et⟩
  have hrS : range (L.curve j) = S := hsub.antisymm hsup
  have hR : ∀ t, L.curve j t ∈ range φ := fun t => hsh t (hsub (mem_range_self t))
  refine ⟨j, ⟨contDiff_iff_contDiffAt.2 fun t => contDiffAt_shadow hφ (hR t),
    periodic_shadow j, fun s t hst => ?_, fun t => deriv_shadow_ne h hφ (hR t)⟩, ?_, hrS⟩
  · exact (L.isFramedLinkBand.injective j j s t ((h.curve_eq hφ (hR s)).1.symm.trans
      (by rw [hst]; exact (h.curve_eq hφ (hR t)).1))).2
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, e'⟩ := hsub (mem_range_self t)
      have : e (shadow φ L j t) = w := hg ((h.curve_eq hφ (hR t)).1.trans e'.symm)
      exact ⟨w, hw, by rw [← this]; exact e.symm_apply_apply _⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := hsup (mem_image_of_mem _ (mem_image_of_mem _ hw))
      exact ⟨t, by
        rw [← show e (shadow φ L j t) = w from hg ((h.curve_eq hφ (hR t)).1.trans ht)]
        exact (e.symm_apply_apply _).symm⟩

/-- A circle that encloses nothing else is left out for one loop value. -/
theorem exists_removeLoop (h : IsPlanarOver φ L P) (hE : finrank ℝ E = 3)
    (hφ : IsPositiveEmbedding o φ) {O : Set (ℝ × ℝ)} (hO : IsCompact O) (hOc : IsConnected O)
    (hOP : O ⊆ P) (hP : IsClosed (P \ O))
    (hfree : Disjoint (equivRealProdCLM.symm '' (P \ O))
      (enclosed (equivRealProdCLM.symm '' O))) :
    ∃ L₀ : FramedLink I M, IsPlanarOver φ L₀ (P \ O) ∧
      {z ∈ L₀.support | z.proj ∉ range φ} = {z ∈ L.support | z.proj ∉ range φ} ∧
      SkeinModule.mk o R A L = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₀ := by
  obtain ⟨j, hloop, hrange, hS⟩ := h.exists_loop hφ hO hOc hOP fun w hw => by
    filter_upwards [hP.isOpen_compl.mem_nhds fun hm => hm.2 hw] with v hv hvP
    exact not_not.1 fun hn => hv ⟨hvP, hn⟩
  obtain ⟨L₀, g, -, hg, hg', hband, -⟩ := exists_erase L j
  have hsup := support_erase hg hg' hband
  have hdis : ∀ z ∈ L₀.support, z.proj ∉ range (L.curve j) := by
    rintro z hz ⟨t, ht⟩
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hz
    rw [hband] at ht
    exact hg k (L.isFramedLinkBand.injective j (g k) t s ht).1.symm
  have hmem : ∀ z, z ∈ L₀.support ↔ z ∈ L.support ∧ z.proj ∉ range (L.curve j) := fun z => by
    refine ⟨fun hz => ⟨hsup.symm.subset (.inl hz), hdis z hz⟩, fun ⟨hz, hn⟩ => ?_⟩
    rcases hsup.subset hz with hz | ⟨t, rfl⟩
    exacts [hz, absurd (mem_range_self t) hn]
  have hgi : Injective fun w => φ (flatPt w) := hφ.1.injective.comp fun v w hvw => by
    simpa using congrArg Canon.planeProj hvw
  have hL₀ : IsPlanarOver φ L₀ (P \ O) := by
    rw [IsPlanarOver]
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      obtain ⟨hz, hn⟩ := (hmem z).1 hz
      obtain ⟨q, hq, rfl⟩ := h.subset ⟨hz, hr⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      refine mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, ⟨hw, fun hwO => hn ?_⟩, rfl⟩)
      rw [hS]
      exact mem_image_of_mem _ (mem_image_of_mem _ hwO)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      obtain ⟨hz, hr⟩ := h.superset
        (mem_image_of_mem (framed I φ) (mem_planarLift_iff.2 ⟨w, hw.1, rfl⟩))
      refine ⟨(hmem _).2 ⟨hz, fun hm => hw.2 ?_⟩, hr⟩
      rw [hS] at hm
      obtain ⟨_, ⟨v, hv, rfl⟩, ev⟩ := hm
      exact hgi ev ▸ hv
  have hout : {z ∈ L₀.support | z.proj ∉ range φ} = {z ∈ L.support | z.proj ∉ range φ} := by
    ext z
    refine ⟨fun hz => ⟨((hmem z).1 hz.1).1, hz.2⟩,
      fun hz => ⟨(hmem z).2 ⟨hz.1, fun hm => ?_⟩, hz.2⟩⟩
    rw [hS] at hm
    exact hz.2 (image_subset_range _ _ hm)
  have hO' : range (fun t => equivRealProdCLM (shadow φ L j t)) = O := by
    rw [show (fun t => equivRealProdCLM (shadow φ L j t)) =
      equivRealProdCLM ∘ shadow φ L j from rfl, range_comp, hrange, image_image]
    simp
  refine ⟨L₀, hL₀, hout, ?_⟩
  refine mk_eq_smul_of_loop hE hφ hloop hP (fun t hm => hm.2 (hO'.subset ⟨t, rfl⟩))
    (fun w hw hb => ?_) ?_ hL₀ hout.symm
  · refine hfree.notMem_of_mem_left (mem_image_of_mem _ hw) (hrange ▸ ⟨?_, hb⟩)
    rintro ⟨t, ht⟩
    exact hw.2 (hO'.subset ⟨t, by simp [ht]⟩)
  · rw [hO']
    rwa [sdiff_union_of_subset hOP]

/-- **Circles.** Circles beside a closed set of curves that all run to infinity are removed, each
for one loop value. -/
theorem exists_removeCircles (hE : finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    {P₀ : Set (ℝ × ℝ)} (hP₀ : IsClosed P₀)
    (hfar : ∀ w ∈ P₀, ∃ S ⊆ P₀, IsPreconnected S ∧ w ∈ S ∧ ¬ Bornology.IsBounded S)
    {ι : Type*} {O : ι → Set (ℝ × ℝ)} (hO : ∀ i, IsCompact (O i) ∧ IsConnected (O i))
    (hdis : ∀ i, Disjoint (O i) P₀) (hpw : Pairwise (Disjoint on O)) :
    ∀ (s : Finset ι) (L : FramedLink I M), IsPlanarOver φ L (P₀ ∪ ⋃ i ∈ s, O i) →
      ∃ L₀ : FramedLink I M, IsPlanarOver φ L₀ P₀ ∧
        {z ∈ L₀.support | z.proj ∉ range φ} = {z ∈ L.support | z.proj ∉ range φ} ∧
        SkeinModule.mk o R A L =
          (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ s.card • SkeinModule.mk o R A L₀ := by
  classical
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM with he
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro L hL
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨L, by simpa using hL, rfl, by simp⟩
  set P := P₀ ∪ ⋃ i ∈ s, O i with hPdef
  have hcl : ∀ i ∈ s, IsClosed (P₀ ∪ ⋃ k ∈ s.erase i, O k) := fun i _ =>
    hP₀.union ((s.erase i).finite_toSet.isClosed_biUnion fun k _ => (hO k).1.isClosed)
  have hdiff : ∀ i ∈ s, P \ O i = P₀ ∪ ⋃ k ∈ s.erase i, O k := fun i hi => by
    ext w
    simp only [hPdef, Set.mem_sdiff, mem_union, mem_iUnion₂, Finset.mem_erase]
    constructor
    · rintro ⟨h0 | ⟨k, hk, hw⟩, hn⟩
      exacts [.inl h0, .inr ⟨k, ⟨fun e => hn (e ▸ hw), hk⟩, hw⟩]
    · rintro (h0 | ⟨k, ⟨hki, hk⟩, hw⟩)
      exacts [⟨.inl h0, fun hm => (hdis i).le_bot ⟨hm, h0⟩⟩,
        ⟨.inr ⟨k, hk, hw⟩, fun hm => (hpw hki).le_bot ⟨hw, hm⟩⟩]
  have hOP : ∀ i ∈ s, O i ⊆ P := fun i hi => subset_union_of_subset_right
    (subset_biUnion_of_mem (u := O) hi) _
  set In : ι → Set ℂ := fun i => enclosed (e.symm '' O i)
  have hloop : ∀ i ∈ s, ∃ c, PlaneCurves.IsLoop c ∧ range c = e.symm '' O i := fun i hi => by
    obtain ⟨j, h1, h2, -⟩ := hL.exists_loop hφ (hO i).1 (hO i).2 (hOP i hi) fun w hw => by
      filter_upwards [(hcl i hi).isOpen_compl.mem_nhds (by
        rw [mem_compl_iff, ← hdiff i hi]; exact fun hm => hm.2 hw)] with v hv hvP
      refine not_not.1 fun hn => hv ?_
      rw [← hdiff i hi]
      exact ⟨hvP, hn⟩
    exact ⟨_, h1, h2⟩
  -- an innermost circle
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s
    (fun i => (s.filter fun k => e.symm '' O k ⊆ In i).card) hs
  have hinner : ∀ k ∈ s, k ≠ i → Disjoint (e.symm '' O k) (In i) := by
    intro k hk hki
    rw [Set.disjoint_left]
    intro v hv hvi
    obtain ⟨c, hc, hrc⟩ := hloop i hi
    have hd : ∀ {a b : ι}, a ≠ b → Disjoint (e.symm '' O a) (e.symm '' O b) := fun hab =>
      disjoint_image_of_injective e.symm.injective (hpw hab)
    have hsub : e.symm '' O k ⊆ In i := PlaneCurves.subset_enclosed
      ((hO k).2.image _ e.symm.continuous.continuousOn).isPreconnected (hd hki) hv hvi
    have hIn : In k ⊆ In i := by
      show enclosed _ ⊆ enclosed _
      rw [← hrc]
      exact hc.enclosed_subset (hrc ▸ hsub)
    refine (hmin k hk).not_gt (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
      ⟨k, Finset.mem_filter.2 ⟨hk, hsub⟩, fun hm => ?_⟩))
    · exact fun l hl => by
        simp only [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, hl.2.trans hIn⟩
    · exact ((Finset.mem_filter.1 hm).2 hv).1 hv
  have hfree : Disjoint (e.symm '' (P \ O i)) (In i) := by
    rw [hdiff i hi, image_union, image_iUnion₂, disjoint_union_left]
    refine ⟨Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ hm
      obtain ⟨S, hS, hSc, hwS, hSb⟩ := hfar w hw
      refine hSb ?_
      have := hm.2.subset ((hSc.image _ e.symm.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hwS) fun u hu hm' => ?_)
      · have hb := (e : ℂ →L[ℝ] ℝ × ℝ).lipschitz.isBounded_image this
        simpa only [ContinuousLinearEquiv.coe_coe, image_image, e.apply_symm_apply, image_id']
          using hb
      · obtain ⟨a, ha, rfl⟩ := hu
        obtain ⟨b, hb, eb⟩ := hm'
        exact (hdis i).le_bot ⟨e.symm.injective eb ▸ hb, hS ha⟩
    · simp only [Set.disjoint_iUnion_left]
      exact fun k hk => hinner k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  obtain ⟨L₁, hL₁, hout₁, hmk₁⟩ := hL.exists_removeLoop (R := R) (A := A) hE hφ (hO i).1 (hO i).2
    (hOP i hi) ((hdiff i hi).symm ▸ hcl i hi) hfree
  rw [hdiff i hi] at hL₁
  obtain ⟨L₀, hL₀, hout₀, hmk₀⟩ := ih _ (Finset.erase_ssubset hi) L₁ hL₁
  refine ⟨L₀, hL₀, hout₀.trans hout₁, ?_⟩
  rw [hmk₁, hmk₀, smul_smul, ← pow_succ', Finset.card_erase_add_one hi]

end IsPlanarOver

end Canon.Skein.BoxAlgebra

end
