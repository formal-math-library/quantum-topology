/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GarsideBaxter.DecoratedSurface
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.FinitePunctureExtension
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Decorated surfaces without their punctures

Goncharov and Shen remove the punctures of a decorated surface, and get a closed surface back by
filling them, and the holes. The library keeps the punctures as points of a compact surface. Here
the definition with the punctures removed is written out, and the two are compared: a compact
surface with marked points is a decorated surface of the library exactly when the surface without
the punctures is one of the source, every decorated surface of the source is obtained in this way,
and the admissible ones correspond.

## Main definitions

* `Checks.PuncturedDecoration.IsDecorated`, `Checks.PuncturedDecoration.IsAdmissible`: decorated
  surfaces whose punctures are removed, and the admissible ones.

## Main results

* `Checks.PuncturedDecoration.isDecoratedSurface_iff`: the two notions agree.
* `Checks.PuncturedDecoration.exists_isDecoratedSurface`: the punctures can be filled.
* `Checks.PuncturedDecoration.exists_homeomorph`: in one way only.
* `Checks.PuncturedDecoration.isAdmissibleDecoratedSurface_iff`: admissibility.
-/

open Set Topology TopManifold Surface

namespace Checks.PuncturedDecoration

variable {S M M' : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace M']
  {g b n : ℕ}

/-- A decorated surface with its punctures removed: `S` has `n` punctures and `b` holes, and is the
closed surface of genus `g` once these are filled; the special points `s` lie on the boundary, at
least one on each component; and there is a marked point. -/
structure IsDecorated (S : Type*) [TopologicalSpace S] (g b n : ℕ) (s : Finset S) : Prop where
  isOfType : IsOfType S g b n
  mem_boundary : ∀ x ∈ s, x ∈ boundary 2 S
  exists_mem : ∀ x ∈ boundary 2 S, ∃ p ∈ s, p ∈ connectedComponentIn (boundary 2 S) x
  pos : 0 < n + s.card

/-- The admissible ones: `g + μ ≥ 3`, or an annulus with two special points; and more than one
puncture, if there is no special point. -/
structure IsAdmissible (S : Type*) [TopologicalSpace S] (g b n : ℕ) (s : Finset S) : Prop extends
    IsDecorated S g b n s where
  genus_add : 3 ≤ g + (n + s.card) ∨ Nonempty (S ≃ₜ Circle × unitInterval) ∧ s.card = 2
  one_lt : s = ∅ → 1 < n

open Classical in
/-- The punctures: the marked points inside. -/
noncomputable def punctures (P : Finset M) : Finset M := {p ∈ P | p ∉ boundary 2 M}

/-- The surface without its punctures. -/
abbrev Punctured (P : Finset M) : Type _ := {x : M // x ∉ punctures P}

open Classical in
/-- The special points: the other marked points. -/
noncomputable def special (P : Finset M) : Finset (Punctured P) := P.subtype _

/-- A point off the punctures is special when it is marked. -/
theorem mem_special {P : Finset M} {x : Punctured P} : x ∈ special P ↔ (x : M) ∈ P := by
  classical exact Finset.mem_subtype

/-- The marked points are the punctures and the special points. -/
theorem card_add_card (P : Finset M) : (punctures P).card + (special P).card = P.card := by
  classical
  rw [special, Finset.card_subtype, punctures, ← Finset.card_filter_add_card_filter_not (s := P)
    (fun p => p ∉ boundary 2 M)]
  congr 2
  ext p
  simp only [Finset.mem_filter, not_and, not_not]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- Removing points inside a surface of finite type adds that many punctures. -/
theorem isOfType_compl {p : ℕ} (h : IsOfType M g b p) (V : Finset M)
    (hV : ∀ x ∈ V, x ∉ boundary 2 M) : IsOfType {x : M // x ∉ V} g b (p + V.card) := by
  classical
  obtain ⟨D, P, hD, hpair, hDP, hcard, ⟨e⟩⟩ := h
  have hinj : Function.Injective fun x : M => (e x : standard g) :=
    Subtype.val_injective.comp e.injective
  have hemb : IsEmbedding fun x : {x : M // x ∉ V} => (e x : standard g) :=
    (IsEmbedding.subtypeVal.comp e.isEmbedding).comp IsEmbedding.subtypeVal
  refine ⟨D, P ∪ V.image fun x => (e x : standard g), hD, hpair, fun j => ?_, ?_,
    ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩⟩
  · rw [Finset.coe_union, disjoint_union_right]
    refine ⟨hDP j, disjoint_left.2 fun y hy hy' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy')
    obtain ⟨v, hv, hvx⟩ := hy
    refine hV x hx ((mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).1 ?_)
    have hpl : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
    have hT : T2Space (standard g) := inferInstance
    refine (mem_boundary_compl_discs_iff D (P : Set (standard g)) hpl hD hpair P.finite_toSet hDP
      (e x)).2 (mem_iUnion.2 ⟨j, v, ?_, hvx⟩)
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨hv, fun hv' => (e x).2 (Or.inl (mem_iUnion.2 ⟨j, v, hv', hvx⟩))⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj, hcard]
    rw [Finset.disjoint_right]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    exact (e x).2 (Or.inr hz')
  · ext z
    simp only [mem_range, Subtype.exists, mem_compl_iff, mem_union, Finset.coe_union,
      Finset.coe_image, mem_image, Finset.mem_coe, not_or, not_exists, not_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => (e x).2 (Or.inl h), fun h => (e x).2 (Or.inr h),
        fun y hy hyx => hx (hinj hyx ▸ hy)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨e.symm ⟨z, fun h => h.elim h1 h2⟩, fun h => h3 _ h (by simp), by simp⟩

/-- A surface of finite type is compact with finitely many points inside removed. -/
theorem exists_filling (h : IsOfType S g b n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (V : Finset M), IsOfType M g b 0 ∧ V.card = n ∧
      (∀ x ∈ V, x ∉ boundary 2 M) ∧ Nonempty (S ≃ₜ {x : M // x ∉ V}) := by
  classical
  obtain ⟨D, Q, hD, hpair, hDQ, hcard, -⟩ := id h
  have hpl : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  have hT : T2Space (standard g) := inferInstance
  have hM : IsOfType ↥((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) :
      Set (standard g)))ᶜ g b 0 :=
    ⟨D, ∅, hD, hpair, by simp, rfl, ⟨Homeomorph.refl _⟩⟩
  have hQ : ∀ q ∈ Q, q ∈ ((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) :
      Set (standard g)))ᶜ := fun q hq hq' => by
    obtain ⟨j, v, hv, hvq⟩ := mem_iUnion.1 (hq'.resolve_right (by simp))
    exact disjoint_left.1 (hDQ j) ⟨v, Metric.ball_subset_closedBall hv, hvq⟩ hq
  have hV : ∀ x ∈ Q.subtype (· ∈ ((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) :
      Set (standard g)))ᶜ), x ∉ boundary 2 ↥((⋃ j, D j '' Metric.ball 0 1) ∪
        ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := fun x hx hx' => by
    obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 ((mem_boundary_compl_discs_iff D _ hpl hD hpair
      (Finset.finite_toSet _) (by simp) x).1 hx')
    exact disjoint_left.1 (hDQ j) ⟨v, Metric.sphere_subset_closedBall hv, hvx⟩
      (Finset.mem_subtype.1 hx)
  have hcard' : (Q.subtype (· ∈ ((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) :
      Set (standard g)))ᶜ)).card = n := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hQ, hcard]
  refine ⟨_, _, _, hM, hcard', hV, nonempty_homeomorph_of_isOfType h ?_⟩
  simpa [hcard'] using isOfType_compl hM _ hV

/-- Points inside a surface have small connected punctured neighbourhoods. -/
theorem hasConnectedPunctures {V : Set M} (hV : ∀ x ∈ V, IsPlanarAt x) :
    TopologicalSpace.HasConnectedPunctures V := fun p hp => by
  refine ⟨mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun N hN => ?_),
    fun N hN => ?_⟩
  · obtain ⟨y, hy, hyp⟩ := (hV p hp).exists_mem_ne hN
    exact ⟨y, hy, hyp⟩
  · obtain ⟨U, hU, hpU, hUN, hc⟩ := (hV p hp).exists_isOpen_isConnected_diff hN
    exact ⟨U, hUN, hU, hpU, hc.isPreconnected⟩

/-- Homeomorphic surfaces with finitely many points inside removed are so before. -/
theorem exists_extension [CompactSpace M] [T2Space M] [Nonempty M] [CompactSpace M'] [T2Space M']
    {V : Finset M} {V' : Finset M'} (hV : ∀ x ∈ V, IsPlanarAt x) (hV' : ∀ x ∈ V', IsPlanarAt x)
    (e : {x : M // x ∉ V} ≃ₜ {x : M' // x ∉ V'}) :
    ∃ Φ : M ≃ₜ M', (∀ x : {x : M // x ∉ V}, Φ x = e x) ∧ Φ '' V = V' := by
  classical
  have hc := hasConnectedPunctures (V := (V : Set M)) hV
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, x₀ ∉ V := by
    obtain ⟨x⟩ := ‹Nonempty M›
    by_cases hx : x ∈ V
    · have := (hc x hx).1
      exact (TopologicalSpace.eventually_notMem_of_finite V.finite_toSet x).exists
    · exact ⟨x, hx⟩
  let f : M → M' := fun x => if h : x ∉ V then e ⟨x, h⟩ else e ⟨x₀, hx₀⟩
  let k : M' → M := fun y => if h : y ∉ V' then e.symm ⟨y, h⟩ else x₀
  have hf : ∀ x : {x : M // x ∉ V}, f x = e x := fun x => dif_pos x.2
  have hk : ∀ y : {y : M' // y ∉ V'}, k y = e.symm y := fun y => dif_pos y.2
  obtain ⟨Φ, hΦ, -, hΦV⟩ := TopologicalSpace.exists_homeomorph_of_compl_finite V.finite_toSet hc
    V'.finite_toSet (hasConnectedPunctures (V := (V' : Set M')) hV') (f := f) (g := k)
    (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp e.continuous).congr fun x => (hf x).symm))
    (fun x hx => (hf ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).2)
    (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp e.symm.continuous).congr fun x => (hk x).symm))
    (fun x hx => (hk ⟨x, hx⟩).symm ▸ (e.symm ⟨x, hx⟩).2)
    (fun x hx => by rw [hf ⟨x, hx⟩, hk, e.symm_apply_apply])
    (fun x hx => by rw [hk ⟨x, hx⟩, hf, e.apply_symm_apply])
  exact ⟨Φ, fun x => (hΦ x.2).trans (hf x), hΦV⟩

/-- An embedding carries components of a subset to components of its image. -/
theorem image_connectedComponentIn {j : S → M} (hj : IsEmbedding j) {F : Set S} {x : S}
    (hx : x ∈ F) : j '' connectedComponentIn F x = connectedComponentIn (j '' F) (j x) := by
  refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn
    (isPreconnected_connectedComponentIn.image _ hj.continuous.continuousOn)
    (mem_image_of_mem j (mem_connectedComponentIn hx))
    (image_mono (connectedComponentIn_subset F x))) ?_
  have himg : j '' (j ⁻¹' connectedComponentIn (j '' F) (j x)) =
      connectedComponentIn (j '' F) (j x) :=
    image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
  rw [← himg]
  refine image_mono (IsPreconnected.subset_connectedComponentIn
    (hj.isInducing.isPreconnected_image.1 (by rw [himg]; exact isPreconnected_connectedComponentIn))
    (mem_connectedComponentIn (mem_image_of_mem j hx)) fun y hy => ?_)
  obtain ⟨z, hz, hzy⟩ := connectedComponentIn_subset _ _ hy
  exact hj.injective hzy ▸ hz

/-- The definition is one up to homeomorphism. -/
theorem IsDecorated.of_homeomorph {S' : Type*} [TopologicalSpace S'] {s : Finset S} {s' : Finset S'}
    (h : IsDecorated S g b n s) (e : S ≃ₜ S') (hs : s.map e.toEquiv.toEmbedding = s') :
    IsDecorated S' g b n s' := by
  subst hs
  have hb := image_boundary (n := 2) e
  refine ⟨h.isOfType.of_homeomorph e, fun x hx => ?_, fun x hx => ?_, by simpa using h.pos⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact hb ▸ mem_image_of_mem e (h.mem_boundary y hy)
  · obtain ⟨y, hy, rfl⟩ := hb.symm ▸ hx
    obtain ⟨p, hp, hpy⟩ := h.exists_mem y hy
    refine ⟨e p, Finset.mem_map_of_mem _ hp, ?_⟩
    rw [← hb, ← image_connectedComponentIn e.isEmbedding hy]
    exact mem_image_of_mem e hpy

/-- **The two notions agree**: a compact surface with marked points is a decorated surface exactly
when it is one of the source after removal of the punctures, of the same genus. -/
theorem isDecoratedSurface_iff [CompactSpace M] (hM : IsTopologicalManifold 2 M) (P : Finset M) :
    GarsideBaxter.IsDecoratedSurface M g b P ↔
      IsDecorated (Punctured P) g b (punctures P).card (special P) := by
  classical
  have := hM.t2Space
  have hV : ∀ x ∈ punctures P, x ∉ boundary 2 M := fun x hx => (Finset.mem_filter.1 hx).2
  have hpl : ∀ x ∈ punctures P, IsPlanarAt x := fun x hx =>
    (hM.exists_chart x).resolve_right (hV x hx)
  have hj : IsOpenEmbedding (Subtype.val : Punctured P → M) :=
    (punctures P).finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hb : Subtype.val '' boundary 2 (Punctured P) = boundary 2 M := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, fun h => hV x h hx⟩, ?_, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (mem_boundary_iff_of_isOpenEmbedding hj y).2 hy
    · exact (mem_boundary_iff_of_isOpenEmbedding hj _).1 hx
  have htype : IsOfType M g b 0 ↔ IsOfType (Punctured P) g b (punctures P).card := by
    refine ⟨fun h => by simpa using isOfType_compl h _ hV, fun h => ?_⟩
    obtain ⟨M₀, _, V, hM₀, -, hV₀, ⟨e⟩⟩ := exists_filling h
    have := hM₀.compactSpace
    have := hM₀.t2Space
    have := hM₀.connectedSpace.toNonempty
    obtain ⟨Φ, -⟩ := exists_extension
      (fun x hx => (hM₀.isTopologicalManifold.exists_chart x).resolve_right (hV₀ x hx)) hpl e.symm
    exact hM₀.of_homeomorph Φ
  have hspecial : ∀ x ∈ special P, x ∈ boundary 2 (Punctured P) := fun x hx => by
    refine (mem_boundary_iff_of_isOpenEmbedding hj x).1 ?_
    by_contra hx'
    exact x.2 (Finset.mem_filter.2 ⟨mem_special.1 hx, hx'⟩)
  have hcomp : (∀ x ∈ boundary 2 M, ∃ p ∈ P, p ∈ connectedComponentIn (boundary 2 M) x) ↔
      ∀ x ∈ boundary 2 (Punctured P), ∃ p ∈ special P,
        p ∈ connectedComponentIn (boundary 2 (Punctured P)) x := by
    rw [← hb, forall_mem_image]
    refine forall₂_congr fun x hx => ?_
    rw [← image_connectedComponentIn hj.isEmbedding hx]
    constructor
    · rintro ⟨_, hp, p, hpx, rfl⟩
      exact ⟨p, mem_special.2 hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, mem_special.1 hp, mem_image_of_mem _ hpx⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨htype.1 h1, hspecial, hcomp.1 h3, card_add_card P ▸ h2.card_pos⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨htype.2 h1, Finset.card_pos.1 (card_add_card P ▸ h4), hcomp.2 h3⟩

/-- **The punctures can be filled**: every decorated surface of the source is obtained from one of
the library, of the same genus. -/
theorem exists_isDecoratedSurface {s : Finset S} (h : IsDecorated S g b n s) :
    ∃ (M : Type) (_ : TopologicalSpace M) (P : Finset M) (e : S ≃ₜ Punctured P),
      GarsideBaxter.IsDecoratedSurface M g b P ∧ (punctures P).card = n ∧
        s.map e.toEquiv.toEmbedding = special P := by
  classical
  obtain ⟨M, _, V, hM, rfl, hV, ⟨e⟩⟩ := exists_filling h.isOfType
  have := hM.compactSpace
  have := hM.t2Space
  have hj : IsOpenEmbedding fun x : S => (e x : M) :=
    V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hP : punctures (V ∪ s.image fun x => (e x : M)) = V := by
    ext x
    simp only [punctures, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    refine ⟨?_, fun hx => ⟨Or.inl hx, hV x hx⟩⟩
    rintro ⟨hx | ⟨y, hy, rfl⟩, hx'⟩
    · exact hx
    · exact absurd ((mem_boundary_iff_of_isOpenEmbedding hj y).2 (h.mem_boundary y hy)) hx'
  let E : S ≃ₜ Punctured (V ∪ s.image fun x => (e x : M)) :=
    e.trans ((Homeomorph.refl M).subtype fun x => by rw [hP]; rfl)
  have hE : s.map E.toEquiv.toEmbedding = special (V ∪ s.image fun x => (e x : M)) := by
    ext x
    rw [mem_special, Finset.mem_union, or_iff_right fun hx => x.2 ((Finset.ext_iff.1 hP x).2 hx)]
    simp only [Finset.mem_map, Finset.mem_image, Subtype.ext_iff]
    rfl
  have hcard := congrArg Finset.card hP
  refine ⟨M, _, _, E, (isDecoratedSurface_iff hM.isTopologicalManifold _).2 ?_, hcard, hE⟩
  rw [hcard]
  exact h.of_homeomorph E hE

/-- **They are filled in one way only**: a homeomorphism of decorated surfaces with the punctures
removed comes from one of the compact surfaces with their marked points. -/
theorem exists_homeomorph {g' b' : ℕ} {P : Finset M} {P' : Finset M'}
    (h : GarsideBaxter.IsDecoratedSurface M g b P)
    (h' : GarsideBaxter.IsDecoratedSurface M' g' b' P') (e : Punctured P ≃ₜ Punctured P')
    (he : (special P).map e.toEquiv.toEmbedding = special P') :
    ∃ Φ : M ≃ₜ M', (∀ x : Punctured P, Φ x = e x) ∧ Φ '' P = P' := by
  classical
  have := h.1.compactSpace
  have := h'.1.compactSpace
  have := h.1.t2Space
  have := h'.1.t2Space
  have := h.1.connectedSpace.toNonempty
  obtain ⟨Φ, hΦ, hV⟩ := exists_extension
    (fun x hx => (h.1.isTopologicalManifold.exists_chart x).resolve_right
      (Finset.mem_filter.1 hx).2)
    (fun x hx => (h'.1.isTopologicalManifold.exists_chart x).resolve_right
      (Finset.mem_filter.1 hx).2) e
  refine ⟨Φ, hΦ, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hxV : x ∈ punctures P
    · exact (Finset.mem_filter.1 (show Φ x ∈ (punctures P' : Set M') from
        hV ▸ mem_image_of_mem Φ hxV)).1
    · rw [hΦ ⟨x, hxV⟩]
      exact mem_special.1 (he ▸ Finset.mem_map_of_mem _ (mem_special.2 hx))
  · by_cases hyV : y ∈ punctures P'
    · obtain ⟨x, hx, rfl⟩ := (hV.symm ▸ hyV : y ∈ Φ '' punctures P)
      exact mem_image_of_mem Φ (Finset.mem_filter.1 hx).1
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 (he.symm ▸ mem_special.2 hy :
        (⟨y, hyV⟩ : Punctured P') ∈ (special P).map e.toEquiv.toEmbedding)
      exact ⟨x, mem_special.1 hx, (hΦ x).trans (congrArg Subtype.val hxy)⟩

/-- **Admissibility** is the condition of the source. -/
theorem isAdmissibleDecoratedSurface_iff [CompactSpace M] (hM : IsTopologicalManifold 2 M)
    (P : Finset M) : GarsideBaxter.IsAdmissibleDecoratedSurface M g b P ↔
      IsAdmissible (Punctured P) g b (punctures P).card (special P) := by
  classical
  have key (h : IsDecorated (Punctured P) g b (punctures P).card (special P)) :
      ((3 ≤ g + P.card ∨ (g = 0 ∧ b = 2 ∧ P.card = 2 ∧ (P : Set M) ⊆ boundary 2 M)) ∧
        (b = 0 → 2 ≤ P.card)) ↔
      (3 ≤ g + ((punctures P).card + (special P).card) ∨
        Nonempty (Punctured P ≃ₜ Circle × unitInterval) ∧ (special P).card = 2) ∧
        (special P = ∅ → 1 < (punctures P).card) := by
    have hb : b = 0 ↔ special P = ∅ := by
      rw [← h.isOfType.topManifold_boundary_eq_empty_iff]
      refine ⟨fun h0 => Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_,
        fun h0 => eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
      · exact notMem_empty x (h0 ▸ h.mem_boundary x hx)
      · obtain ⟨p, hp, -⟩ := h.exists_mem x hx
        simp [h0] at hp
    have hsub : (P : Set M) ⊆ boundary 2 M ↔ (punctures P).card = 0 := by
      rw [Finset.card_eq_zero, punctures, Finset.filter_eq_empty_iff]
      exact forall₂_congr fun x _ => not_not.symm
    rw [h.isOfType.nonempty_homeomorph_iff isOfType_cylinder, hb, hsub, card_add_card]
    have hc := card_add_card P
    refine and_congr (or_congr_right ⟨?_, ?_⟩) (forall_congr' fun h0 => ?_)
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h4⟩, by omega⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, by omega, h3⟩
    · rw [h0, Finset.card_empty] at hc
      omega
  rw [GarsideBaxter.IsAdmissibleDecoratedSurface, isDecoratedSurface_iff hM]
  exact ⟨fun h => ⟨h.1, ((key h.1).1 h.2).1, ((key h.1).1 h.2).2⟩,
    fun h => ⟨h.1, (key h.1).2 ⟨h.2, h.3⟩⟩⟩

end Checks.PuncturedDecoration
