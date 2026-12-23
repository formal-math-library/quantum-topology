/-
Homeomorphisms of decorated cobordisms that are products near the marked points.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.CollarTrack
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Segment
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.HomeomorphicGraphs
import Canon.DGGPR.Proofs.LawsHold.SupportClosed

/-!
# Cobordisms related by homeomorphisms that are products at the marked points

A homeomorphism of decorated cobordisms that respects the ends, is a local diffeomorphism near
the graph inside, is the product with the collars near the marked points and carries the figure
to the figure gives a diffeomorphism of decorated cobordisms: near the ends it is changed to the
map of the collars, which does not change it near the graph.

## Main results

* `DefectTQFT.FRS.exists_bordismEquiv_of_product_near_marks`,
  `DefectTQFT.FRS.isDiffeomorphic_of_product_near_marks`.
-/

open Set Filter Function Topology CategoryTheory
open scoped ContDiff
open BordismB DGGPR Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Finitely many product neighbourhoods have a common depth. -/
theorem exists_common_depth {F : DecoratedSurface C} {X X' : Type}
    {c : EuclideanHalfSpace 1 × F.surface.carrier → X}
    {c' : EuclideanHalfSpace 1 × F.surface.carrier → X'} {e : X → X'}
    (h : ∀ p ∈ F.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      e (c (halfLineMk s, y)) = c' (halfLineMk s, y)) :
    ∃ (r : ℝ) (U : Set F.surface.carrier), 0 < r ∧ IsOpen U ∧ MarkedPoint.pt '' F.marks ⊆ U ∧
      ∀ y ∈ U, ∀ s, 0 ≤ s → s < r → e (c (halfLineMk s, y)) = c' (halfLineMk s, y) := by
  choose! r hr hev using h
  obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ > (0 : ℝ), ∀ p ∈ F.marks, r₀ ≤ r p := by
    rcases F.marks.eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun p hp => absurd (hE ▸ hp) (notMem_empty p)⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := Set.exists_min_image F.marks r F.finite_marks hE
      exact ⟨r p₀, hr p₀ hp₀, hmin⟩
  refine ⟨r₀, ⋃ p ∈ F.marks, interior {y | ∀ s, 0 ≤ s → s < r p →
      e (c (halfLineMk s, y)) = c' (halfLineMk s, y)}, hr₀, ?_, ?_, ?_⟩
  · exact isOpen_biUnion fun _ _ => isOpen_interior
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion₂.2 ⟨p, hp, mem_interior_iff_mem_nhds.2 (hev p hp)⟩
  · intro y hy s h0 hs
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 hy
    exact (show ∀ s, 0 ≤ s → s < r p → e (c (halfLineMk s, y)) = c' (halfLineMk s, y) from
      interior_subset hy) s h0 (hs.trans_le (hle p hp))

/-- **A homeomorphism that is a product at the marked points is changed to an identification of
bordisms which does the same to the graph.** -/
theorem exists_bordismEquiv_of_product_near_marks {M : DecoratedCobordism S S'}
    {V' : BordismB S.surface S'.surface} (e : M.toBordismB.carrier ≃ₜ V'.carrier)
    (hin : ∀ y, e (M.toBordismB.inEnd y) = V'.inEnd y)
    (hout : ∀ y, e (M.toBordismB.outEnd y) = V'.outEnd y)
    (hreg : ∀ x ∈ M.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x)
    (hpin : ∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      e (M.toBordismB.inCollar (halfLineMk s, y)) = V'.inCollar (halfLineMk s, y))
    (hpout : ∀ p ∈ S'.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      e (M.toBordismB.outCollar (halfLineMk s, y)) = V'.outCollar (halfLineMk s, y))
    (hmeet : ∀ x, (∃ y, M.toBordismB.inEnd y ∈ connectedComponent x) ∨
      ∃ y, M.toBordismB.outEnd y ∈ connectedComponent x) :
    ∃ (d : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier),
      CGP.IsBordismEquiv M.toBordismB V' d ∧ M.graph.figure.map d = M.graph.figure.map e := by
  classical
  obtain ⟨V, G, n⟩ := M
  dsimp only at *
  have hci : IsOpenEmbedding V.inCollar := V.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V.injective_inCollar
  have hco : IsOpenEmbedding V.outCollar := V.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V.injective_outCollar
  have hci' : IsOpenEmbedding V'.inCollar := V'.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V'.injective_inCollar
  have hco' : IsOpenEmbedding V'.outCollar := V'.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V'.injective_outCollar
  obtain ⟨ri, Ui, hri, hUi, hsi, hpi⟩ := exists_common_depth hpin
  obtain ⟨ro, Uo, hro, hUo, hso, hpo⟩ := exists_common_depth hpout
  set Oi : Set V.carrier := V.inCollar '' {p | halfLineCoord p.1 < ri ∧ p.2 ∈ Ui} with hOi
  set Oo : Set V.carrier := V.outCollar '' {p | halfLineCoord p.1 < ro ∧ p.2 ∈ Uo} with hOo
  have hopen : ∀ {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
      {b : ℝ} {U : Set F.carrier}, IsOpenEmbedding c → IsOpen U →
      IsOpen (c '' {p | halfLineCoord p.1 < b ∧ p.2 ∈ U}) := fun {F c b U} hc hU =>
    hc.isOpenMap _ ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).inter (hU.preimage continuous_snd))
  -- the graph away from the ends
  set K : Set V.carrier := G.support \ (Oi ∪ Oo) with hK
  have hKc : IsCompact K :=
    (G.isClosed_support.sdiff ((hopen hci hUi).union (hopen hco hUo))).isCompact
  have hz : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hKb : ∀ x ∈ K, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier := by
    rintro x ⟨hx, hxO⟩ hb
    rw [V.boundary_eq] at hb
    rcases hb with ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩ <;>
      obtain rfl : t = halfLineMk 0 := halfLine_ext (ht.trans hz.symm)
    · exact hxO (Or.inl ⟨(halfLineMk 0, y),
        ⟨by rw [hz]; exact hri, hsi ((G.inEnd_mem_support_iff y).1 hx)⟩, rfl⟩)
    · exact hxO (Or.inr ⟨(halfLineMk 0, y),
        ⟨by rw [hz]; exact hro, hso ((G.outEnd_mem_support_iff y).1 hx)⟩, rfl⟩)
  have hB : ∀ x, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier → e x ∉ (𝓡∂ (2 + 1)).boundary V'.carrier := by
    intro x hx hb
    rw [V'.boundary_eq] at hb
    rcases hb with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
    · refine hx (e.injective (hpx.symm.trans ?_) ▸ BordismB.inEnd_mem_boundary V p.2)
      rw [hin]
      exact congrArg V'.inCollar (Prod.ext (halfLine_ext (hp.trans hz.symm)) rfl)
    · refine hx (e.injective (hpx.symm.trans ?_) ▸ BordismB.outEnd_mem_boundary V p.2)
      rw [hout]
      exact congrArg V'.outCollar (Prod.ext (halfLine_ext (hp.trans hz.symm)) rfl)
  have hKb' : ∀ x ∈ e '' K, x ∉ (𝓡∂ (2 + 1)).boundary V'.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact hB x (hKb x hx)
  obtain ⟨ε₁, hε₁, h₁⟩ := BordismB.exists_collar_avoid V hci.continuous
    (BordismB.inEnd_mem_boundary V) hKc.isClosed hKb
  obtain ⟨ε₂, hε₂, h₂⟩ := BordismB.exists_collar_avoid V hco.continuous
    (BordismB.outEnd_mem_boundary V) hKc.isClosed hKb
  obtain ⟨ε₃, hε₃, h₃⟩ := BordismB.exists_collar_avoid V' hci'.continuous
    (BordismB.inEnd_mem_boundary V') (hKc.image e.continuous).isClosed hKb'
  obtain ⟨ε₄, hε₄, h₄⟩ := BordismB.exists_collar_avoid V' hco'.continuous
    (BordismB.outEnd_mem_boundary V') (hKc.image e.continuous).isClosed hKb'
  obtain ⟨R, hR0, hR⟩ := exists_between
    (lt_min (lt_min hri hro) (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)))
  simp only [lt_min_iff] at hR
  obtain ⟨⟨hRi, hRo⟩, ⟨hR₁, hR₂⟩, hR₃, hR₄⟩ := hR
  -- the change near the two ends
  obtain ⟨f₁, δ₁, hδ₁, hnear₁, hfar₁, hprod₁⟩ := exists_collar_track hci hci' e
    (q := fun _ y => y) continuous_snd (fun _ => bijective_id) (fun _ _ _ => rfl) (fun _ _ => rfl)
    hin hR0
  have hapart : ∀ w ∈ range V.outCollar, e w ∈ range V'.outCollar → f₁ =ᶠ[𝓝 w] e :=
    fun w hw hew => hfar₁ w
      (fun h => disjoint_left.1 V.disjoint_range (image_subset_range _ _ h) hw)
      fun h => disjoint_left.1 V'.disjoint_range (image_subset_range _ _ h) hew
  obtain ⟨f, δ₂, hδ₂, hnear₂, hfar₂, hprod₂⟩ := exists_collar_track hco hco' f₁
    (q := fun _ y => y) continuous_snd (fun _ => bijective_id) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun y => (hapart _ ⟨_, rfl⟩ ⟨_, (hout y).symm⟩).eq_of_nhds.trans (hout y)) hR0
  have hapart₂ : ∀ w ∈ range V.inCollar, f₁ w ∈ range V'.inCollar → f =ᶠ[𝓝 w] f₁ :=
    fun w hw hew => hfar₂ w
      (fun h => disjoint_left.1 V.disjoint_range hw (image_subset_range _ _ h))
      fun h => disjoint_left.1 V'.disjoint_range hew (image_subset_range _ _ h)
  have hfin : ∀ z, halfLineCoord z.1 < δ₁ / 3 → f (V.inCollar z) = V'.inCollar z := fun z hz =>
    ((hapart₂ _ ⟨_, rfl⟩ ⟨_, (hnear₁ z hz).symm⟩).eq_of_nhds).trans (hnear₁ z hz)
  -- near the graph nothing changes
  have hOiEq : ∀ x ∈ Oi, f x = e x := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    rw [← halfLineMk_coord t]
    have h1 := hprod₁ y ri hRi.le (hpi y hy) _ (halfLineCoord_nonneg t) ht
    rw [(hapart₂ _ ⟨_, rfl⟩ ⟨_, h1.symm⟩).eq_of_nhds, h1,
      hpi y hy _ (halfLineCoord_nonneg t) ht]
  have hOoEq : ∀ x ∈ Oo, f x = e x := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    rw [← halfLineMk_coord t]
    have hs : ∀ s, 0 ≤ s → s < ro →
        f₁ (V.outCollar (halfLineMk s, y)) = V'.outCollar (halfLineMk s, y) := fun s h0 hs =>
      (hapart _ ⟨_, rfl⟩ ⟨_, (hpo y hy s h0 hs).symm⟩).eq_of_nhds.trans (hpo y hy s h0 hs)
    rw [hprod₂ y ro hRo.le hs _ (halfLineCoord_nonneg t) ht,
      hpo y hy _ (halfLineCoord_nonneg t) ht]
  have hev : ∀ x ∈ G.support, f =ᶠ[𝓝 x] e := by
    intro x hx
    by_cases hOmem : x ∈ Oi ∪ Oo
    · filter_upwards [((hopen hci hUi).union (hopen hco hUo)).mem_nhds hOmem] with z hz
      exact hz.elim (hOiEq z) (hOoEq z)
    · have hxK : x ∈ K := ⟨hx, hOmem⟩
      have h₁' : f₁ =ᶠ[𝓝 x] e := hfar₁ x
        (by rintro ⟨p, hp, rfl⟩; exact h₁ p (lt_of_le_of_lt hp hR₁) hxK)
        (by rintro ⟨p, hp, hpw⟩; exact h₃ p (lt_of_le_of_lt hp hR₃) ⟨x, hxK, hpw.symm⟩)
      refine (hfar₂ x (by rintro ⟨p, hp, rfl⟩; exact h₂ p (lt_of_le_of_lt hp hR₂) hxK) ?_).trans h₁'
      rintro ⟨p, hp, hpw⟩
      exact h₄ p (lt_of_le_of_lt hp hR₄) ⟨x, hxK, (hpw.trans h₁'.eq_of_nhds).symm⟩
  have hcollar : ∀ {F : ClosedOrientedManifold 2}
      {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
      {c' : EuclideanHalfSpace 1 × F.carrier → V'.carrier} {δ : ℝ}, 0 < δ →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' →
      (∀ z, halfLineCoord z.1 < δ / 3 → f (c z) = c' z) →
      ∀ z : EuclideanHalfSpace 1 × F.carrier, z.1.1 0 = 0 →
        (∀ᶠ w in 𝓝 z, f (c w) = c' w) ∧
          IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (c z) := by
    intro F c c' δ hδ hc hc' hnear z hz0
    have hev' : ∀ᶠ w in 𝓝 z, f (c w) = c' w := by
      refine Eventually.mono ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds ?_) hnear
      show halfLineCoord z.1 < δ / 3
      rw [show halfLineCoord z.1 = 0 from hz0]
      linarith
    exact ⟨hev', isLocalDiffeomorphAt_of_collar hc hc' hev'⟩
  have hbd : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f x := by
    intro x hx
    rw [V.boundary_eq] at hx
    rcases hx with ⟨z, hz0, rfl⟩ | ⟨z, hz0, rfl⟩
    · exact (hcollar hδ₁ V.isLocalDiffeomorph_inCollar V'.isLocalDiffeomorph_inCollar hfin z hz0).2
    · exact (hcollar hδ₂ V.isLocalDiffeomorph_outCollar V'.isLocalDiffeomorph_outCollar hnear₂
        z hz0).2
  set A : Set V.carrier := (𝓡∂ (2 + 1)).boundary V.carrier ∪ G.support
  have hreg' : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f x := by
    intro x hx
    by_cases hb : x ∈ (𝓡∂ (2 + 1)).boundary V.carrier
    · exact hbd x hb
    · exact (hreg x (hx.resolve_left hb) hb).congr_of_eventuallyEq (hev x (hx.resolve_left hb))
  obtain ⟨d, T, -, -, hde⟩ := exists_diffeomorph_rel f
    ((ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).union G.isClosed_support)
    subset_union_left hreg'
  refine ⟨d, ⟨preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_, ?_, ?_⟩, ?_⟩
  · rcases hmeet x with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨_, hy, Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
        (hde _ (Or.inl (BordismB.inEnd_mem_boundary V y))).symm⟩
      obtain ⟨hev', hdiff⟩ := hcollar hδ₁ V.isLocalDiffeomorph_inCollar
        V'.isLocalDiffeomorph_inCollar hfin (halfLineMk 0, y) hz
      exact Manifold.Orientation.PreservesAt.of_comp_right (j := V.inCollar) (ψ := f)
        (w := (halfLineMk 0, y)) (V.preserves_inCollar _)
        ((V'.preserves_inCollar _).congr_of_eventuallyEq (EventuallyEq.symm hev'))
        (hdiff.mdifferentiableAt (by simp))
        ((V.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
    · refine ⟨_, hy, Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
        (hde _ (Or.inl (BordismB.outEnd_mem_boundary V y))).symm⟩
      obtain ⟨hev', hdiff⟩ := hcollar hδ₂ V.isLocalDiffeomorph_outCollar
        V'.isLocalDiffeomorph_outCollar hnear₂ (halfLineMk 0, y) hz
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1
        (Manifold.Orientation.PreservesAt.of_comp_right (j := V.outCollar) (ψ := f)
        (w := (halfLineMk 0, y)) (V.reverses_outCollar _)
        ((V'.reverses_outCollar _).congr_of_eventuallyEq (EventuallyEq.symm hev'))
        (hdiff.mdifferentiableAt (by simp))
        ((V.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)))
  · exact exists_collar_eq V.isLocalDiffeomorph_inCollar.contMDiff.continuous
      ⟨δ₁ / 3, by linarith, fun p hp => hfin p hp⟩
      fun y => hde _ (Or.inl (BordismB.inEnd_mem_boundary V y))
  · exact exists_collar_eq V.isLocalDiffeomorph_outCollar.contMDiff.continuous
      ⟨δ₂ / 3, by linarith, fun p hp => hnear₂ p hp⟩
      fun y => hde _ (Or.inl (BordismB.outEnd_mem_boundary V y))
  · refine figure_map_congr (fun z hz => ?_) fun w hw q => ?_
    · exact (hde _ (Or.inr (G.fst_mem_of_mem_figure hz).1)).trans
        (hev _ (G.fst_mem_of_mem_figure hz).1)
    · have hq : w.1 q ∈ G.support := Or.inl (Or.inl (by
        rw [G.iUnion_chart_image_support_eq]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)))
      exact ((hde _ (Or.inr hq)).trans (hev _ hq)).eq_of_nhds

/-- **Cobordisms related by a homeomorphism that is a product at the marked points are
diffeomorphic.** -/
theorem isDiffeomorphic_of_product_near_marks {M M' : DecoratedCobordism S S'}
    (e : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    (hin : ∀ y, e (M.toBordismB.inEnd y) = M'.toBordismB.inEnd y)
    (hout : ∀ y, e (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y)
    (hreg : ∀ x ∈ M.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x)
    (hpin : ∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      e (M.toBordismB.inCollar (halfLineMk s, y)) = M'.toBordismB.inCollar (halfLineMk s, y))
    (hpout : ∀ p ∈ S'.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      e (M.toBordismB.outCollar (halfLineMk s, y)) = M'.toBordismB.outCollar (halfLineMk s, y))
    (hmeet : ∀ x, ∃ y, M.toBordismB.inEnd y ∈ connectedComponent x)
    (hfig : M.graph.figure.map e = M'.graph.figure) (hweight : M.weight = M'.weight) :
    M.IsDiffeomorphic M' := by
  obtain ⟨d, hd, hfig'⟩ := exists_bordismEquiv_of_product_near_marks e hin hout hreg hpin hpout
    fun x => Or.inl (hmeet x)
  exact ⟨d, hd, hfig'.trans hfig, hweight⟩

end DefectTQFT.FRS
