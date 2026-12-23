/-
Normal surfaces and their coordinates in the two parts of the library.
-/
import Canon.Bridge.Proofs.NormalSurface.DiscTypes
import Canon.Bridge.Proofs.NormalSurface.SpanningDisc
import Canon.NormalSurface.Basic
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Normal surfaces in the two parts of the library

An elementary disc of the other part of the library is the image of a flat section on which the coordinates of
one side add up to one half; this is the section of a linear form with values `-1` on that side and
`1` off it.  The discs of a normal surface in a tetrahedron are closed, connected and disjoint, so
they are the connected components of its part there, and counting them gives the normal
coordinates.

## Main results

* `TriangulationB.isElementaryDisc_of_toOther`
* `TriangulationB.pieces_of_toOther`
* `TriangulationB.isNormalSurface_of_toOther`
-/

open Set AbstractSimplicialComplex

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An elementary disc of the other part of the library is an elementary disc of this one. -/
theorem isElementaryDisc_of_toOther (T : TriangulationB X) (e : X ≃ₜ Y)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7)
    {Z : Set (Fin T.numVertices → ℝ)}
    (h : (T.toOther e).IsElementaryDisc (T.discTypeEquiv e i) Z) :
    T.IsElementaryDisc i.1 i.2 (T.toHomeomorph '' (Subtype.val ⁻¹' Z)) := by
  classical
  obtain ⟨h, hface, rfl⟩ := h
  let c : Fin T.numVertices → ℝ := fun v =>
    if v ∈ NormalSurface.discCut i.1.1 i.2 then -1 else 1
  let φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := fun x =>
    if hx : x ∈ closedFace i.1.1 then (h ⟨x, hx⟩).1 else x
  have hφ : ∀ x : ↥(closedFace i.1.1), φ x = (h x).1 := fun x => dif_pos x.2
  have hform : ∀ x : Fin T.numVertices → ℝ, x ∈ closedFace i.1.1 →
      ∑ v, c v * x v = 1 - 2 * ∑ v ∈ NormalSurface.discCut i.1.1 i.2, x v := by
    intro x hx
    have hs : ∑ v, x v = 1 := hx.1.2
    have hc : ∀ v, c v * x v =
        x v - 2 * if v ∈ NormalSurface.discCut i.1.1 i.2 then x v else 0 := by
      intro v
      simp only [c]
      split_ifs <;> ring
    simp only [hc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      hs]
  refine ⟨φ, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.continuous).congr fun x => (hφ x).symm
  · intro x hx y hy hxy
    exact congrArg Subtype.val
      (h.injective (Subtype.ext ((hφ ⟨x, hx⟩).symm.trans (hxy.trans (hφ ⟨y, hy⟩)))))
  · intro t ht
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxs : x ∈ closedFace i.1.1 := closedFace_mono ht hx
      rw [hφ ⟨x, hxs⟩]
      exact (hface t ht ⟨x, hxs⟩).mpr hx
    · intro hy
      have hys : y ∈ closedFace i.1.1 := closedFace_mono ht hy
      obtain ⟨x, hx⟩ := h.surjective ⟨y, hys⟩
      refine ⟨x.1, (hface t ht x).mp (by rw [hx]; exact hy), ?_⟩
      rw [hφ x, hx]
  · intro v hv
    simp [c, hv]
  · intro v hv
    simp [c, (Finset.mem_sdiff.mp hv).2]
  · refine congrArg (fun Z => T.toHomeomorph '' (Subtype.val ⁻¹' Z)) ?_
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.1, ⟨x.2, ?_⟩, hφ x⟩
      rw [hform x.1 x.2, show ∑ v ∈ NormalSurface.discCut i.1.1 i.2, x.1 v = 1 / 2 from hx]
      norm_num
    · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
      refine ⟨⟨x, hx⟩, ?_, (hφ ⟨x, hx⟩).symm⟩
      show ∑ v ∈ NormalSurface.discCut i.1.1 i.2, x v = 1 / 2
      have h1 := (hform x hx).symm.trans h0
      linarith

/-- The subset of the triangulated space that corresponds to an elementary disc is compact,
connected and nonempty, and lies in its tetrahedron. -/
theorem IsElementaryDisc.basic {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}
    (h : T.IsElementaryDisc s k δ) :
    IsCompact δ ∧ IsPreconnected δ ∧ δ.Nonempty ∧ δ ⊆ T.simplex s.1 := by
  obtain ⟨φ, c, hcont, hinj, hface, hneg, hpos, rfl⟩ := h
  have hsub : φ '' NormalSurface.flatSection s.1 c ⊆ closedFace s.1 :=
    (image_mono fun x hx => hx.1).trans (hface s.1 subset_rfl).subset
  have hsubK := hsub.trans (closedFace_subset_realization T.complex s.2.1)
  refine ⟨NormalSurface.isCompact_image_preimage T hsubK
      ((NormalSurface.isCompact_flatSection s.1 c).image_of_continuousOn
        (hcont.mono fun x hx => hx.1)),
    NormalSurface.isPreconnected_image_preimage T hsubK
      ((NormalSurface.convex_flatSection s.1 c).isPreconnected.image _
        (hcont.mono fun x hx => hx.1)),
    (NormalSurface.image_preimage_nonempty_iff T hsubK).mpr ?_, image_mono (preimage_mono hsub)⟩
  obtain ⟨u, hu, hud⟩ := NormalSurface.exists_mem_discCut s.2.2 k
  obtain ⟨v, hv, hvd⟩ := NormalSurface.exists_notMem_discCut s.2.2 k
  have huv : u ≠ v := fun e => hvd (e ▸ hud)
  have hsuv : ({u, v} : Finset (Fin T.numVertices)) ⊆ s.1 := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hu, hv⟩
  have hcu := hneg u hud
  have hcv := hpos v (Finset.mem_sdiff.mpr ⟨hv, hvd⟩)
  exact ((NormalSurface.image_flatSection_inter_pair_nonempty_iff hu hv huv hinj
    (hface _ hsuv) hcu.ne hcv.ne').mpr (mul_neg_of_neg_of_pos hcu hcv)).mono inter_subset_left

/-- The type of an elementary disc is determined by the disc: it is read off the edges that the
disc meets. -/
theorem IsElementaryDisc.type_eq {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k k' : Fin 7}
    {δ : Set X} (h : T.IsElementaryDisc s k δ) (h' : T.IsElementaryDisc s k' δ) : k = k' := by
  have key : ∀ {k : Fin 7}, T.IsElementaryDisc s k δ → ∀ u ∈ s.1, ∀ v ∈ s.1, u ≠ v →
      ((δ ∩ T.simplex {u, v}).Nonempty ↔
        ¬(u ∈ NormalSurface.discCut s.1 k ↔ v ∈ NormalSurface.discCut s.1 k)) := by
    intro k h u hu v hv huv
    obtain ⟨φ, c, -, hinj, hface, hneg, hpos, hδ⟩ := h
    have hsuv : ({u, v} : Finset (Fin T.numVertices)) ⊆ s.1 := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu, hv⟩
    have hsign : ∀ w ∈ s.1, (w ∈ NormalSurface.discCut s.1 k → c w < 0) ∧
        (w ∉ NormalSurface.discCut s.1 k → 0 < c w) := fun w hw =>
      ⟨hneg w, fun hn => hpos w (Finset.mem_sdiff.mpr ⟨hw, hn⟩)⟩
    have hne : ∀ w ∈ s.1, c w ≠ 0 := fun w hw => by
      by_cases hd : w ∈ NormalSurface.discCut s.1 k
      · exact ((hsign w hw).1 hd).ne
      · exact ((hsign w hw).2 hd).ne'
    have hsub : φ '' NormalSurface.flatSection s.1 c ∩ closedFace {u, v} ⊆
        T.complex.stdRealization := fun x hx =>
      closedFace_subset_realization _ s.2.1
        (closedFace_mono hsuv hx.2)
    rw [hδ, NormalSurface.image_preimage_inter_simplex]
    refine (NormalSurface.image_preimage_nonempty_iff T hsub).trans
      ((NormalSurface.image_flatSection_inter_pair_nonempty_iff hu hv huv hinj (hface _ hsuv)
        (hne u hu) (hne v hv)).trans ?_)
    obtain ⟨hu₁, hu₂⟩ := hsign u hu
    obtain ⟨hv₁, hv₂⟩ := hsign v hv
    by_cases hud : u ∈ NormalSurface.discCut s.1 k <;>
      by_cases hvd : v ∈ NormalSurface.discCut s.1 k <;> simp only [hud, hvd] <;>
      simp only [not_true, not_false_iff, iff_true, iff_false]
    · nlinarith [hu₁ hud, hv₁ hvd]
    · exact mul_neg_of_neg_of_pos (hu₁ hud) (hv₂ hvd)
    · exact mul_neg_of_pos_of_neg (hu₂ hud) (hv₁ hvd)
    · nlinarith [hu₂ hud, hv₂ hvd]
  refine NormalSurface.eq_of_separates_iff s.2.2 fun u hu v hv => ?_
  by_cases huv : u = v
  · subst huv
    simp
  · exact not_iff_not.mp ((key h u hu v hv huv).symm.trans (key h' u hu v hv huv))

/-- The parts in a tetrahedron of a normal surface of the other part of the library, seen in the triangulated
space, are elementary discs of the numbered types, the components of the part there, and each type
occurs as often as its coordinate says. -/
theorem pieces_of_toOther {T : TriangulationB X} {e : X ≃ₜ Y} {S : Set Y}
    {v : (T.toOther e).NormalDiscType → ℕ}
    (hS : (T.toOther e).IsNormalSurfaceWithCoordinates S v)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    (pieces (e ⁻¹' S ∩ T.simplex s.1)).Finite ∧
      (∀ δ ∈ pieces (e ⁻¹' S ∩ T.simplex s.1), ∃ k, T.IsElementaryDisc s k δ) ∧
      ∀ k, T.normalCoord (e ⁻¹' S) (s, k) = v (T.discTypeEquiv e (s, k)) := by
  classical
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  obtain ⟨E, hE, hdisj, hU⟩ :=
    hS.exists_discs s.1 ((mem_simplicesOfDim_toOther T e).mpr s.2)
  -- number each disc by its type
  have hnum : ∀ i : (Σ d : {d : (T.toOther e).NormalDiscType // d.tetrahedron = s.1},
      Fin (v d.1)), ∃ k, T.discTypeEquiv e (s, k) = i.1.1 := by
    intro i
    obtain ⟨⟨s', k⟩, hk⟩ := (T.discTypeEquiv e).surjective i.1.1
    have : s' = s := Subtype.ext (by
      have := i.1.2
      rw [← hk] at this
      exact this)
    exact ⟨k, this ▸ hk⟩
  choose num hnum using hnum
  set δ := fun i => T.toHomeomorph '' (Subtype.val ⁻¹' E i) with hδ
  have hdisc : ∀ i, T.IsElementaryDisc s (num i) (δ i) := fun i =>
    isElementaryDisc_of_toOther T e (s, num i) (by rw [hnum]; exact hE i)
  have hdisjX : ∀ i j, (δ i ∩ δ j).Nonempty → i = j := by
    intro i j hne
    by_contra hij
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩ := hne
    rw [T.toHomeomorph.injective hxy] at hy
    exact Set.disjoint_left.mp (hdisj hij) hx hy
  have hinj : Function.Injective δ := fun i j hij =>
    hdisjX i j (by rw [hij, inter_self]; exact (hdisc j).basic.2.2.1)
  have hunion : e ⁻¹' S ∩ T.simplex s.1 = ⋃₀ range δ := by
    rw [sUnion_range, ← Set.image_iUnion, ← preimage_iUnion]
    ext x
    obtain ⟨p, rfl⟩ := T.toHomeomorph.surjective x
    rw [TriangulationB.simplex, mem_inter_iff, T.toHomeomorph.injective.mem_set_image,
      T.toHomeomorph.injective.mem_set_image, mem_preimage (s := ⋃ i, E i)]
    have h := congrArg (fun Z : Set (Fin T.numVertices → ℝ) => p.1 ∈ Z) hU
    simp only [eq_iff_iff] at h
    refine ⟨fun hp => h.mpr ⟨⟨p, hp.1, rfl⟩, hp.2⟩, fun hp => ?_⟩
    obtain ⟨⟨q, hq, hqp⟩, hp⟩ := h.mp hp
    rw [Subtype.ext hqp] at hq
    exact ⟨hq, hp⟩
  have hpieces : pieces (e ⁻¹' S ∩ T.simplex s.1) = range δ := by
    have hfin := finite_range δ
    have hcl : ∀ C ∈ range δ, IsClosed C := by
      rintro _ ⟨i, rfl⟩
      exact (hdisc i).basic.1.isClosed
    have hconn : ∀ C ∈ range δ, IsPreconnected C := by
      rintro _ ⟨i, rfl⟩
      exact (hdisc i).basic.2.1
    have hd : ∀ C ∈ range δ, ∀ C' ∈ range δ, (C ∩ C').Nonempty → C = C' := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rw [hdisjX i j hne]
    ext C
    rw [hunion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
      rwa [NormalSurface.connectedComponentIn_sUnion_eq hfin hcl hconn hd hD hxD]
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := (hdisc i).basic.2.2.1
      exact ⟨x, mem_sUnion.mpr ⟨_, mem_range_self i, hx⟩,
        (NormalSurface.connectedComponentIn_sUnion_eq hfin hcl hconn hd (mem_range_self i) hx).symm⟩
  refine ⟨hpieces ▸ finite_range δ, fun C hC => ?_, fun k => ?_⟩
  · rw [hpieces] at hC
    obtain ⟨i, rfl⟩ := hC
    exact ⟨num i, hdisc i⟩
  · let d : {d : (T.toOther e).NormalDiscType // d.tetrahedron = s.1} :=
      ⟨T.discTypeEquiv e (s, k), rfl⟩
    have hset : {C | C ∈ pieces (e ⁻¹' S ∩ T.simplex s.1) ∧ T.IsElementaryDisc s k C} =
        δ '' range fun j : Fin (v d.1) => (⟨d, j⟩ : Σ d, Fin (v d.1)) := by
      rw [hpieces]
      ext C
      constructor
      · rintro ⟨⟨⟨d', j⟩, rfl⟩, hk⟩
        have hd' : d' = d := Subtype.ext (by
          rw [show d.1 = T.discTypeEquiv e (s, k) from rfl, hk.type_eq (hdisc ⟨d', j⟩)]
          exact (hnum ⟨d', j⟩).symm)
        subst hd'
        exact ⟨_, mem_range_self j, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        have hk : num ⟨d, j⟩ = k := congrArg Prod.snd
          ((T.discTypeEquiv e).injective (hnum ⟨d, j⟩))
        exact ⟨mem_range_self _, hk ▸ hdisc ⟨d, j⟩⟩
    show {C | C ∈ pieces (e ⁻¹' S ∩ T.simplex s.1) ∧ T.IsElementaryDisc s k C}.ncard = _
    rw [hset, ncard_image_of_injective _ hinj,
      ncard_range_of_injective (f := fun j : Fin (v d.1) => (⟨d, j⟩ : Σ d, Fin (v d.1)))
        fun a b hab => sigma_mk_injective (i := d) hab, Nat.card_fin]

/-- A compact normal surface of the other part of the library is a normal surface of this one. -/
theorem isNormalSurface_of_toOther {T : TriangulationB X} {e : X ≃ₜ Y} {S : Set Y}
    {v : (T.toOther e).NormalDiscType → ℕ}
    (hS : (T.toOther e).IsNormalSurfaceWithCoordinates S v) (hc : IsCompact S) :
    T.IsNormalSurface (e ⁻¹' S) := by
  obtain ⟨hM, hsurf⟩ := hS.properlyEmbedded
  refine ⟨?_, fun x hx => ?_, fun s => ⟨(pieces_of_toOther hS s).1, (pieces_of_toOther hS s).2.1⟩⟩
  · rw [← e.image_symm]
    exact (hsurf.isProperSurface hM hc).image e.symm
  · obtain ⟨p, rfl⟩ := T.toHomeomorph.surjective x
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.mp p.2
    obtain ⟨t, ht, hst⟩ := Canon.Triangulation.exists_tet_superset
      ((T.toOther e).isPLManifoldSet_geometricComplex hM) hs
    exact mem_iUnion.mpr ⟨⟨t, (mem_simplicesOfDim_toOther T e).mp ht⟩,
      mem_image_of_mem _ (closedFace_mono hst hp)⟩

end TriangulationB
