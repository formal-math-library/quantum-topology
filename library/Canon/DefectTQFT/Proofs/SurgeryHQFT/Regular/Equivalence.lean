/-
Regular systems related by homeomorphisms have diffeomorphic dual graphs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.StrandTangents
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.CollarTrack
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndProduct
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.HomeomorphicGraphs

/-!
# Dual graphs up to homeomorphism

Let a homeomorphism carry a regular system to a regular one and be, on each end, the last map of
a track.  It is changed near the ends alone to one that keeps the collars and follows the tracks
on the segments of the legs there; this one carries the dual graph to the dual graph, so the
decorated cobordisms with these graphs are diffeomorphic.

## Main results

* `DefectTQFT.TetraSystem.isDiffeomorphic_of_homeomorph`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB RibbonGraphB DGGPR Manifold

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u}

/-- Where a map runs through a track between two collars, over a marked point it is a local
diffeomorphism and carries the framed segment to the framed segment. -/
theorem tangentMap_collarFlow_of_track {S : DecoratedSurface C}
    {q : ℝ → S.surface.carrier → S.surface.carrier} (hq : IsEndTrack S q)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) {X X' : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X']
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X}
    {c' : EuclideanHalfSpace 1 × S.surface.carrier → X'} {f : X → X'}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') {δ r s : ℝ} (hδ : 0 < δ)
    (hnear : ∀ z, halfLineCoord z.1 < δ / 3 → f (c z) = c' z)
    (hprod : ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      f (c (halfLineMk s, y)) = c' (halfLineMk s, q (s / δ) y))
    (h0 : 0 ≤ s) (hs : s < r) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (c (halfLineMk s, p.pt)) ∧
      tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (CGP.collarFlow c p.pt p.vec s) =
        CGP.collarFlow c' p.pt p.vec s := by
  have hreg : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (c (halfLineMk s, p.pt)) := by
    have hopen : ∀ b, IsOpen {z : EuclideanHalfSpace 1 × S.surface.carrier |
        halfLineCoord z.1 < b} := fun b =>
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    rcases lt_or_ge s (δ / 3) with hlt | hge
    · refine isLocalDiffeomorphAt_of_collar hc hc' (Eventually.mono ((hopen _).mem_nhds ?_)
        fun z hz => hnear z hz)
      show halfLineCoord (halfLineMk s) < δ / 3
      rwa [halfLineCoord_mk_of_nonneg h0]
    · refine isLocalDiffeomorphAt_of_shear hc hc' hδ (by linarith) (hq.regular p hp _) ?_
      have hr : {z : EuclideanHalfSpace 1 × S.surface.carrier | halfLineCoord z.1 < r} ∈
          𝓝 (halfLineMk s, p.pt) := (hopen r).mem_nhds (by
        show halfLineCoord (halfLineMk s) < r
        rwa [halfLineCoord_mk_of_nonneg h0])
      filter_upwards [hr, (continuous_snd.tendsto (halfLineMk s, p.pt)).eventually hprod]
        with z hz hzy
      have h := hzy _ (halfLineCoord_nonneg z.1) hz
      rwa [halfLineMk_coord] at h
  exact ⟨hreg, tangentMap_collarFlow_of_slice hc hc' (hreg.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt hp _) (hq.apply_pt p hp _) (hq.mfderiv_vec p hp _)
    (hprod.mono fun y hy => hy s h0 hs)⟩

namespace TetraSystem

section Compact

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))

theorem isCompact_legPoint_image (a : Fin T.card × Fin 4) {s : Set ℝ} (hs : IsCompact s)
    (hs' : s ⊆ Icc 0 1) : IsCompact (T.legPoint a '' s) :=
  hs.image_of_continuousOn ((T.continuousOn_chart a.1).comp
    (DualModel.contDiff_leg a.2).continuous.continuousOn fun _ ht =>
      (exists_piece_coords (leg_mem_piece a.2 (hs' ht))).1)

theorem isCompact_plaque_image (hT : T.IsRegular) (t : Fin T.card) :
    IsCompact (T.plaque t '' unitSquare) := by
  obtain ⟨O, -, hO, hsm⟩ := plaque_smooth hT t
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hsm.continuousOn.mono hO)

end Compact

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}

/-- A map that carries the framed legs to the framed legs carries the figure of a dual graph to
the figure of the carried one. -/
theorem DualData.figure_map {W W' : BordismB S.surface S'.surface}
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} {e f : W.carrier ≃ₜ W'.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W'.carrier}
    {d : T.DualData C} (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular) (hd : d.MarksMatch)
    (hd' : (d.map e hB).MarksMatch)
    (hleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (T.legPoint a t) ∧
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (T.legFrame a t) = (T.map e hB).legFrame a t)
    (hplaque : ∀ t, ∀ q ∈ unitSquare, f (T.plaque t q) = (T.map e hB).plaque t q) :
    (d.ribbons hT hd).figure.map f = ((d.map e hB).ribbons hT' hd').figure := by
  have harc : ∀ (a : Fin T.card × Fin 4), ∀ u ∈ Icc (0 : ℝ) 1,
      (T.map e hB).arcFrame a u =
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (T.arcFrame a u) := by
    intro a u hu
    cases hm : T.mate a with
    | none =>
      rw [arcFrame_of_none hm, arcFrame_of_none (T := T.map e hB) hm]
      exact (hleg a _ (by split <;> constructor <;> linarith [hu.1, hu.2])).2.symm
    | some b =>
      rw [arcFrame_of_some hm, arcFrame_of_some (T := T.map e hB) hm]
      split_ifs with h
      · exact (hleg a _ ⟨by linarith [hu.1], by linarith⟩).2.symm
      · exact (hleg b _ ⟨by linarith [hu.2], by linarith⟩).2.symm
  have htan : ∀ a : Fin T.card × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1, (d.map e hB).legTangents a t =
      (fun z => ⟨f z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z.1 z.2.2.1, z.2.2.2⟩) '' d.legTangents a t := by
    intro a t ht
    have hs := T.arcParam_mem a ht
    have key := strandTangents_image (C := C) (k := f) (γ := T.arcFrame (T.arcOf a).1)
      (γ' := (T.map e hB).arcFrame (T.arcOf a).1) (r := 1) (m := 0) (s := T.arcParam a t)
      (rfl : d.obj a = d.obj a) hs one_pos
      (by
        rw [one_mul, add_zero]
        exact ((Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt _
          (arcFrame_smooth hT _ hs).1).mdifferentiableWithinAt (by simp))
      (by
        rw [one_mul, add_zero, proj_arcFrame_arcParam (T := T) a ht]
        exact (hleg a t ht).1.mdifferentiableAt (by simp))
      (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp only [one_mul, add_zero]
        exact ⟨hu, harc _ u hu⟩)
    rw [one_mul, add_zero] at key
    exact key
  have hpt : ∀ a : Fin T.card × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
      ((T.map e hB).legPoint a t ∈ (𝓡∂ (2 + 1)).interior W'.carrier ↔
        T.legPoint a t ∈ (𝓡∂ (2 + 1)).interior W.carrier) := fun a t ht => by
    have h : f (T.legPoint a t) = (T.map e hB).legPoint a t :=
      congrArg Bundle.TotalSpace.proj (hleg a t ht).2
    rw [← h]
    exact ((hleg a t ht).1.isInteriorPoint_iff (by simp)).symm
  refine Prod.ext (Set.ext fun z' => ?_) (Set.ext fun w' => ?_)
  · constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hint, a, t, ht, hzt⟩ := (d.figure_ribbons_fst hT hd z).1 hz
      have hm := (htan a t ht).symm ▸ mem_image_of_mem _ hzt
      refine ((d.map e hB).figure_ribbons_fst hT' hd' _).2 ⟨?_, a, t, ht, hm⟩
      rw [(d.map e hB).fst_of_mem_legTangents ht hm]
      exact (hpt a t ht).2 (d.fst_of_mem_legTangents ht hzt ▸ hint)
    · intro hz
      obtain ⟨hint, a, t, ht, hzt⟩ := ((d.map e hB).figure_ribbons_fst hT' hd' z').1 hz
      rw [(d.map e hB).fst_of_mem_legTangents ht hzt] at hint
      rw [htan a t ht] at hzt
      obtain ⟨z, hzd, rfl⟩ := hzt
      refine ⟨z, (d.figure_ribbons_fst hT hd z).2 ⟨?_, a, t, ht, hzd⟩, rfl⟩
      rw [d.fst_of_mem_legTangents ht hzd]
      exact (hpt a t ht).1 hint
  · have hsq : ∀ c, (unitSquare.domRestrict ((T.map e hB).plaque c)) =
        f ∘ unitSquare.domRestrict (T.plaque c) := fun c =>
      funext fun q => (hplaque c q q.2).symm
    constructor
    · rintro ⟨w, ⟨c, hc, hs⟩, rfl⟩
      exact ⟨c, hc, (hsq c).symm ▸ hs.comp_left f⟩
    · rintro ⟨c, hc, hs⟩
      refine ⟨(f.symm ∘ w'.1, w'.2), ⟨c, hc, ?_⟩, Prod.ext (funext fun q => ?_) rfl⟩
      · have h := hs.comp_left f.symm
        change IsSameCoupon (f.symm ∘ unitSquare.domRestrict ((T.map e hB).plaque c)) _ at h
        rwa [hsq c, ← comp_assoc, f.symm_comp_self, id_comp] at h
      · exact f.apply_symm_apply (w'.1 q)

/-- **Dual graphs up to homeomorphism.**  If a homeomorphism carries a regular system to a
regular one and is, on each end, the last map of a track, then decorated cobordisms of one
weight whose graphs are the dual graphs of the two systems, coloured alike, are diffeomorphic. -/
theorem isDiffeomorphic_of_homeomorph {M M' : DecoratedCobordism S S'}
    {T : TetraSystem M.toBordismB.carrier ((𝓡∂ (2 + 1)).boundary M.toBordismB.carrier)}
    (e : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier =
      (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier)
    (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular) {d : T.DualData C} (hd : d.MarksMatch)
    (hd' : (d.map e hB).MarksMatch) (hfig : M.graph.figure = (d.ribbons hT hd).figure)
    (hfig' : M'.graph.figure = ((d.map e hB).ribbons hT' hd').figure)
    {q : ℝ → S.surface.carrier → S.surface.carrier}
    {q' : ℝ → S'.surface.carrier → S'.surface.carrier} (hq : IsEndTrack S q)
    (hq' : IsEndTrack S' q')
    (hin : ∀ y, e (M.toBordismB.inEnd y) = M'.toBordismB.inEnd (q 1 y))
    (hout : ∀ y, e (M.toBordismB.outEnd y) = M'.toBordismB.outEnd (q' 1 y))
    (hweight : M.weight = M'.weight) : M.IsDiffeomorphic M' := by
  classical
  obtain ⟨V, G, n⟩ := M
  obtain ⟨V', G', n'⟩ := M'
  dsimp only at *
  have hci : IsOpenEmbedding V.inCollar := V.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V.injective_inCollar
  have hco : IsOpenEmbedding V.outCollar := V.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V.injective_outCollar
  have hci' : IsOpenEmbedding V'.inCollar := V'.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V'.injective_inCollar
  have hco' : IsOpenEmbedding V'.outCollar := V'.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V'.injective_outCollar
  -- a common length of the segments at the free faces
  have hfree : ∀ a, ∀ᶠ r in 𝓝[>] (0 : ℝ), T.mate a = none →
      (∃ p ∈ S.marks,
        (∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
          e (V.inCollar (halfLineMk s, y)) = V'.inCollar (halfLineMk s, q 1 y)) ∧
        ∀ t ∈ Icc (1 - r) 1,
          T.legFrame a t = CGP.collarFlow V.inCollar p.pt p.vec (17 / 20 * (1 - t)) ∧
            (T.map e hB).legFrame a t = CGP.collarFlow V'.inCollar p.pt p.vec (17 / 20 * (1 - t))) ∨
      ∃ p ∈ S'.marks,
        (∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
          e (V.outCollar (halfLineMk s, y)) = V'.outCollar (halfLineMk s, q' 1 y)) ∧
        ∀ t ∈ Icc (1 - r) 1,
          T.legFrame a t = CGP.collarFlow V.outCollar p.pt p.vec (17 / 20 * (1 - t)) ∧
            (T.map e hB).legFrame a t =
              CGP.collarFlow V'.outCollar p.pt p.vec (17 / 20 * (1 - t)) := by
    intro a
    by_cases hm : T.mate a = none
    · rcases hd.free a hm with ⟨p, hp, -, -, ha⟩ | ⟨p, hp, -, -, ha⟩
      · filter_upwards [exists_end_product_in hT hT' hq hin hm hp ha] with r hr _
        exact Or.inl ⟨p, hp, hr⟩
      · filter_upwards [exists_end_product_out hT hT' hq' hout hm hp ha] with r hr _
        exact Or.inr ⟨p, hp, hr⟩
    · exact Eventually.of_forall fun _ h => absurd h hm
  obtain ⟨r, hr, hr0, hr1⟩ := ((eventually_all.2 hfree).and
    ((eventually_nhdsWithin_of_forall (fun r (h : (0 : ℝ) < r) => h)).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))))).exists
  replace hr1 : r < 1 := hr1
  -- the middle part, which the ends are kept away from
  set K : Set V.carrier := (⋃ t, T.plaque t '' unitSquare) ∪
    ⋃ a, T.legPoint a '' Icc 0 (if T.mate a = none then 1 - r / 2 else 1) with hK
  have hKc : IsCompact K :=
    (isCompact_iUnion fun t => T.isCompact_plaque_image hT t).union (isCompact_iUnion fun a =>
      T.isCompact_legPoint_image a isCompact_Icc
        (Icc_subset_Icc le_rfl (by split <;> linarith)))
  have hKb : ∀ x ∈ K, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier := by
    rintro x (hx | hx) hb
    · obtain ⟨t, p, hp, rfl⟩ := mem_iUnion.1 hx
      have h := plaque_mem_interior (T := T) t hp
      rw [← ModelWithCorners.compl_boundary] at h
      exact h hb
    · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
      have ht1 : t ≤ 1 := ht.2.trans (by split <;> linarith)
      obtain ⟨j, hj, hl⟩ := T.chart_mem_boundary (leg_mem_piece a.2 ⟨ht.1, ht1⟩) hb
      obtain ⟨rfl, rfl⟩ := DualModel.leg_injective ht.1 zero_le_one hl
      rw [if_pos hj] at ht
      linarith [ht.2]
  have hKb' : ∀ x ∈ e '' K, x ∉ (𝓡∂ (2 + 1)).boundary V'.carrier := by
    rintro _ ⟨x, hx, rfl⟩ hb
    rw [← hB, e.injective.mem_set_image] at hb
    exact hKb x hx hb
  obtain ⟨ε₁, hε₁, h₁⟩ := BordismB.exists_collar_avoid V hci.continuous
    (BordismB.inEnd_mem_boundary V) hKc.isClosed hKb
  obtain ⟨ε₂, hε₂, h₂⟩ := BordismB.exists_collar_avoid V hco.continuous
    (BordismB.outEnd_mem_boundary V) hKc.isClosed hKb
  obtain ⟨ε₃, hε₃, h₃⟩ := BordismB.exists_collar_avoid V' hci'.continuous
    (BordismB.inEnd_mem_boundary V') (hKc.image e.continuous).isClosed hKb'
  obtain ⟨ε₄, hε₄, h₄⟩ := BordismB.exists_collar_avoid V' hco'.continuous
    (BordismB.outEnd_mem_boundary V') (hKc.image e.continuous).isClosed hKb'
  obtain ⟨R, hR0, hR⟩ := exists_between (lt_min hr0 (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)))
  simp only [lt_min_iff] at hR
  obtain ⟨hRr, ⟨hR₁, hR₂⟩, hR₃, hR₄⟩ := hR
  -- the incoming and then the outgoing end
  obtain ⟨f₁, δ₁, hδ₁, hnear₁, hfar₁, hprod₁⟩ :=
    exists_collar_track hci hci' e hq.continuous hq.bijective hq.eq_id hq.eq_one hin hR0
  have hapart : ∀ w ∈ range V.outCollar, e w ∈ range V'.outCollar → f₁ =ᶠ[𝓝 w] e :=
    fun w hw hew => hfar₁ w
      (fun h => disjoint_left.1 V.disjoint_range (image_subset_range _ _ h) hw)
      fun h => disjoint_left.1 V'.disjoint_range (image_subset_range _ _ h) hew
  obtain ⟨f, δ₂, hδ₂, hnear₂, hfar₂, hprod₂⟩ :=
    exists_collar_track hco hco' f₁ hq'.continuous hq'.bijective hq'.eq_id hq'.eq_one
      (fun y => (hapart _ ⟨_, rfl⟩ ⟨_, (hout y).symm⟩).eq_of_nhds.trans (hout y)) hR0
  have hapart₂ : ∀ w ∈ range V.inCollar, f₁ w ∈ range V'.inCollar → f =ᶠ[𝓝 w] f₁ :=
    fun w hw hew => hfar₂ w
      (fun h => disjoint_left.1 V.disjoint_range hw (image_subset_range _ _ h))
      fun h => disjoint_left.1 V'.disjoint_range hew (image_subset_range _ _ h)
  have hfin : ∀ z, halfLineCoord z.1 < δ₁ / 3 → f (V.inCollar z) = V'.inCollar z := fun z hz =>
    ((hapart₂ _ ⟨_, rfl⟩ ⟨_, (hnear₁ z hz).symm⟩).eq_of_nhds).trans (hnear₁ z hz)
  have hmid : ∀ w ∈ K, f =ᶠ[𝓝 w] e := by
    intro w hw
    have h₁' : f₁ =ᶠ[𝓝 w] e := hfar₁ w
      (by rintro ⟨p, hp, rfl⟩; exact h₁ p (lt_of_le_of_lt hp hR₁) hw)
      (by rintro ⟨p, hp, hpw⟩; exact h₃ p (lt_of_le_of_lt hp hR₃) ⟨w, hw, hpw.symm⟩)
    refine (hfar₂ w (by rintro ⟨p, hp, rfl⟩; exact h₂ p (lt_of_le_of_lt hp hR₂) hw) ?_).trans h₁'
    rintro ⟨p, hp, hpw⟩
    exact h₄ p (lt_of_le_of_lt hp hR₄) ⟨w, hw, (hpw.trans h₁'.eq_of_nhds).symm⟩
  have hprod_in : ∀ {y : S.surface.carrier},
      (∀ s, 0 ≤ s → s < r → e (V.inCollar (halfLineMk s, y)) =
        V'.inCollar (halfLineMk s, q 1 y)) →
      ∀ s, 0 ≤ s → s < r → f (V.inCollar (halfLineMk s, y)) =
        V'.inCollar (halfLineMk s, q (s / δ₁) y) := fun {y} hy s h0 hs =>
    ((hapart₂ _ ⟨_, rfl⟩ ⟨_, (hprod₁ y r hRr.le hy s h0 hs).symm⟩).eq_of_nhds).trans
      (hprod₁ y r hRr.le hy s h0 hs)
  have hprod_out : ∀ {y : S'.surface.carrier},
      (∀ s, 0 ≤ s → s < r → e (V.outCollar (halfLineMk s, y)) =
        V'.outCollar (halfLineMk s, q' 1 y)) →
      ∀ s, 0 ≤ s → s < r → f (V.outCollar (halfLineMk s, y)) =
        V'.outCollar (halfLineMk s, q' (s / δ₂) y) := fun {y} hy =>
    hprod₂ y r hRr.le fun s h0 hs =>
      (hapart _ ⟨_, rfl⟩ ⟨_, (hy s h0 hs).symm⟩).eq_of_nhds.trans (hy s h0 hs)
  -- along the legs
  have hleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (T.legPoint a t) ∧
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (T.legFrame a t) = (T.map e hB).legFrame a t := by
    intro a t ht
    by_cases h : T.mate a ≠ none ∨ t ≤ 1 - r / 2
    · have hev : f =ᶠ[𝓝 (T.legPoint a t)] e := by
        refine hmid _ (Or.inr (mem_iUnion.2 ⟨a, t, ⟨ht.1, ?_⟩, rfl⟩))
        split_ifs with hm
        · exact h.resolve_left fun h => h hm
        · exact ht.2
      obtain ⟨hd₁, hd₂⟩ := tangentMap_legFrame hT hT' (hB := hB) a ht
        (h.symm.imp_left fun h => by linarith)
      refine ⟨hd₁.congr_of_eventuallyEq hev, ?_⟩
      rw [← hd₂]
      exact Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq (congrArg
        (fun L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
          L (T.legFrame a t).2) hev.mfderiv_eq))
    · simp only [not_or, not_not, not_le] at h
      have h0 : 0 ≤ 17 / 20 * (1 - t) := by linarith [ht.2]
      have hs : 17 / 20 * (1 - t) < r := by linarith [h.2]
      have ht' : t ∈ Icc (1 - r) 1 := ⟨by linarith [h.2], ht.2⟩
      rcases hr a h.1 with ⟨p, hp, hev, hl⟩ | ⟨p, hp, hev, hl⟩
      · obtain ⟨hd₁, hd₂⟩ := tangentMap_collarFlow_of_track hq hp V.isLocalDiffeomorph_inCollar
          V'.isLocalDiffeomorph_inCollar hδ₁ hfin (hev.mono fun y hy => hprod_in hy) h0 hs
        have hpt := congrArg Bundle.TotalSpace.proj (hl t ht').1
        exact ⟨(show T.legPoint a t = _ from hpt) ▸ hd₁, by rw [(hl t ht').1, (hl t ht').2, hd₂]⟩
      · obtain ⟨hd₁, hd₂⟩ := tangentMap_collarFlow_of_track hq' hp V.isLocalDiffeomorph_outCollar
          V'.isLocalDiffeomorph_outCollar hδ₂ hnear₂ (hev.mono fun y hy => hprod_out hy) h0 hs
        have hpt := congrArg Bundle.TotalSpace.proj (hl t ht').1
        exact ⟨(show T.legPoint a t = _ from hpt) ▸ hd₁, by rw [(hl t ht').1, (hl t ht').2, hd₂]⟩
  have hsquare : ∀ t, ∀ p ∈ unitSquare,
      f =ᶠ[𝓝 (T.plaque t p)] e ∧ IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f
        (T.plaque t p) := fun t p hp => by
    have hev := hmid _ (Or.inl (mem_iUnion.2 ⟨t, p, hp, rfl⟩))
    exact ⟨hev, (isLocalDiffeomorphAt_chart hT hT' (hB := hB) t
      (Or.inl ⟨_, T.plaque_coord_mem t hp, rfl⟩)).congr_of_eventuallyEq hev⟩
  -- the closed set
  set A : Set V.carrier := (𝓡∂ (2 + 1)).boundary V.carrier ∪
    ((⋃ a, T.legPoint a '' Icc 0 1) ∪ ⋃ t, T.plaque t '' unitSquare) with hA
  have hbd : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f x := by
    intro x hx
    rw [V.boundary_eq] at hx
    rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · refine isLocalDiffeomorphAt_of_collar V.isLocalDiffeomorph_inCollar
        V'.isLocalDiffeomorph_inCollar (Eventually.mono ((isOpen_lt
          (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds ?_) hfin)
      show z.1.1 0 < δ₁ / 3
      rw [show z.1.1 0 = 0 from hz]
      linarith
    · refine isLocalDiffeomorphAt_of_collar V.isLocalDiffeomorph_outCollar
        V'.isLocalDiffeomorph_outCollar (Eventually.mono ((isOpen_lt
          (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds ?_) hnear₂)
      show z.1.1 0 < δ₂ / 3
      rw [show z.1.1 0 = 0 from hz]
      linarith
  refine (exists_isDiffeomorphic_of_homeomorph f ⟨δ₁ / 3, by linarith, fun p hp => hfin p hp⟩
    ⟨δ₂ / 3, by linarith, fun p hp => hnear₂ p hp⟩ (A := A) ?_ subset_union_left ?_ ?_ ?_ ?_
    hweight).1
  · exact (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).union
      ((isCompact_iUnion fun a => T.isCompact_legPoint_image a isCompact_Icc subset_rfl).union
        (isCompact_iUnion fun t => T.isCompact_plaque_image hT t)).isClosed
  · have hin' : ⋃ h, G.chart h '' (G.diagram.support ∩ openCube) ⊆ A := by
      rw [G.iUnion_chart_image_support_eq, hfig]
      rintro x (⟨z, hz, rfl⟩ | hx)
      · obtain ⟨-, a, t, ht, hzt⟩ := (d.figure_ribbons_fst hT hd z).1 hz
        rw [d.fst_of_mem_legTangents ht hzt]
        exact Or.inr (Or.inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩))
      · obtain ⟨w, ⟨c, -, hc⟩, hx⟩ := mem_iUnion₂.1 hx
        rw [hc.range_eq] at hx
        obtain ⟨p, rfl⟩ := hx
        exact Or.inr (Or.inr (mem_iUnion.2 ⟨c, p.1, p.2, rfl⟩))
    refine union_subset (union_subset hin' ?_) ?_
    · rintro _ ⟨y, -, rfl⟩
      exact Or.inl (BordismB.inEnd_mem_boundary V y)
    · rintro _ ⟨y, -, rfl⟩
      exact Or.inl (BordismB.outEnd_mem_boundary V y)
  · rintro x (hx | hx | hx)
    · exact hbd x hx
    · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact (hleg a t ht).1
    · obtain ⟨t, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact (hsquare t p hp).2
  · intro x
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    have hmid' : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare :=
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    refine ⟨T.plaque t (1 / 2, 1 / 2), ?_, Or.inr (Or.inr (mem_iUnion.2 ⟨t, _, hmid', rfl⟩)),
      (preservesAt_chart hT hT' (hB := hB) t
        (Or.inl ⟨_, T.plaque_coord_mem t hmid', rfl⟩)).congr_of_eventuallyEq
          (hsquare t _ hmid').1.symm⟩
    have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
    refine (isPreconnected_range (T.cell t).continuous).subset_connectedComponent ⟨y, rfl⟩ ?_
    exact ⟨_, (T.chart_of_mem (openTetrahedron_mem_stdSimplex
      (DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hmid')))).symm⟩
  · rw [hfig, hfig']
    exact DualData.figure_map hT hT' hd hd' hleg fun t p hp =>
      (hsquare t p hp).1.eq_of_nhds.trans (T.chart_map e hB t _).symm

end TetraSystem

end DefectTQFT

end
