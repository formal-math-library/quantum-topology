/-
The shadow of the network of a layout.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutLaws

/-!
# The shadows of layouts

Beyond the line of depth `1` the shadow of the network of a layout is the moved set with the
coupons, so its faces are planes; in the collar it is the shifted boundary.

## Main results

* `DefectTQFT.FRS.Layout.isShiftedBoundary`: the shifted boundary.
* `DefectTQFT.FRS.Layout.hasDiscFaces`: the faces.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Topology
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Points of depth at least `1` are moved ones. -/
theorem BoundaryCollar.exists_push_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] (c : BoundaryCollar Y) {x : Y}
    (hx : 1 ≤ c.depth x) : ∃ y, c.push y = x ∧ (c.depth x = 1 → y ∈ (𝓡∂ 2).boundary Y) := by
  obtain ⟨y, rfl⟩ : x ∈ range c.push := c.range_push.ge hx
  exact ⟨y, rfl, fun h => by_contra fun hy => (c.one_lt_depth_push hy).ne' h⟩

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c)

theorem plaque_coupon (i : L.Site) (d : (L.piece i).part.Coupon) :
    L.network.plaque (L.coupon i d) = (L.piece i).part.plaque d :=
  L.gluing.network_plaque i d

theorem strand_ribbon (x : L.gluing.Ribbon) (s : ℝ) :
    (L.network.strand (L.ribbon x) s).1 = L.gluing.core x s :=
  congrArg Prod.fst (L.gluing.network_strand x s)

theorem plaque_subset_shadow (d : Fin L.network.graph.coupons) :
    L.network.plaque d '' unitSquare ⊆ L.network.shadow := fun _ hx => Or.inl (mem_iUnion.2 ⟨d, hx⟩)

theorem core_subset_shadow {x : L.gluing.Ribbon} (h : L.network.IsPlanar (L.ribbon x)) :
    L.gluing.core x '' Icc 0 1 ⊆ L.network.shadow := by
  rintro _ ⟨s, hs, rfl⟩
  exact Or.inr (mem_iUnion₂.2 ⟨L.ribbon x, h, s, hs, L.strand_ribbon x s⟩)

theorem isPlanar_seg (σ : L.Seg) : L.network.IsPlanar (L.ribbon (.inr σ)) := fun p above h => by
  obtain ⟨i, r, he, -⟩ := (L.isVertical_iff p above _).1 h
  exact Sum.inr_ne_inl he

theorem isPlanar_inner {i : L.Site} {r : (L.piece i).part.Inner}
    (h : ∀ p above, ¬ (L.piece i).part.IsVertical p above r) :
    L.network.IsPlanar (L.ribbon (.inl ⟨i, r⟩)) := fun p above hv => by
  obtain ⟨i', r', he, hr⟩ := (L.isVertical_iff p above _).1 hv
  obtain ⟨rfl, hρ⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj he)
  exact h p above (eq_of_heq hρ ▸ hr)

/-- A moved point of the set lies on a coupon, an inner ribbon inside or a segment. -/
theorem push_carrier {y : X.carrier} (hy : y ∈ L.carrier) :
    (∃ d, c.push y ∈ L.network.plaque d '' unitSquare) ∨
      (∃ i r, (∀ p above, ¬ (L.piece i).part.IsVertical p above r) ∧
        c.push y ∈ (L.piece i).part.core r '' Icc 0 1) ∨
      ∃ σ, y ∈ L.curve σ '' Icc 0 1 := by
  have key : ∀ i j, ∀ ρ ∈ Icc 0 ((L.piece i).a j), y = (L.disc i).rayCurve (L.angle i) j ρ →
      (∃ d, c.push y ∈ L.network.plaque d '' unitSquare) ∨
      (∃ i r, (∀ p above, ¬ (L.piece i).part.IsVertical p above r) ∧
        c.push y ∈ (L.piece i).part.core r '' Icc 0 1) ∨
      ∃ σ, y ∈ L.curve σ '' Icc 0 1 := by
    rintro i j ρ hρ rfl
    rcases (L.piece i).covered j ρ hρ with ⟨d, hd⟩ | hr
    · exact Or.inl ⟨L.coupon i d, (L.plaque_coupon i d).symm ▸ hd⟩
    · exact Or.inr (Or.inl ⟨i, hr⟩)
  rcases L.cuts.cover y hy with ⟨i, hi⟩ | ⟨i, j, ρ, hρ, he⟩ | ⟨σ, hσ⟩
  · refine key i ⟨0, (L.star i).pos⟩ 0 ⟨le_rfl, ((L.piece i).a_mem _).1.le⟩ ?_
    rw [hi]
    simp [Net.Disc.rayCurve, Net.Disc.centrePt, Net.polar]
  · exact key i j ρ (Ioo_subset_Icc_self hρ) he
  · exact Or.inr (Or.inr ⟨σ, hσ⟩)

/-- The line of depth `1` is covered by the module ribbons and their coupons. -/
theorem isOnBoundaryLine {x : X.carrier} (hx : c.depth x = 1) : L.network.IsOnBoundaryLine x := by
  obtain ⟨y, rfl, hy⟩ := c.exists_push_eq hx.ge
  rcases L.push_carrier (L.boundary_subset (hy hx)) with ⟨d, hd⟩ | ⟨i, r, hv, s, hs, he⟩ |
      ⟨σ, s, hs, rfl⟩
  · obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    refine Or.inr ⟨L.coupon i d, ?_, hd⟩
    rw [kind_coupon]
    by_contra hline
    obtain ⟨z, hz, he⟩ := (L.plaque_coupon i d) ▸ hd
    exact ((L.piece i).deeper d hline z hz).ne' (he ▸ hx)
  · rcases (L.piece i).inner r with ⟨⟨p, above, h⟩, -⟩ | ⟨b, -, -, h⟩ | ⟨-, -, h⟩
    · exact absurd h (hv p above)
    · exact absurd (he ▸ (h s hs).1) hx.not_lt
    · exact absurd (he ▸ (h s hs).2) hx.not_gt
  · refine Or.inl ⟨L.ribbon (.inr σ), (L.endsAsModule_iff _).2 ⟨σ, rfl, fun t ht => ?_⟩, s, hs,
      L.strand_ribbon _ s⟩
    exact (((L.sides σ).resolve_right fun h => h s hs (hy hx)) t ht).1

/-- **The network of a layout has the shifted boundary in the collar.** -/
theorem isShiftedBoundary : L.network.IsShiftedBoundary c.depth c.proj := by
  refine ⟨fun x hx => L.isOnBoundaryLine hx, fun r hr s hs => ?_, fun d hd => ?_, fun b x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective r
    obtain ⟨σ, rfl, hσ⟩ := (L.endsAsModule_iff x).1 hr
    rw [L.strand_ribbon]
    exact (c.push_boundary (hσ s hs)).1
  · obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    simp only [kind_coupon, plaque_coupon] at hd ⊢
    exact (L.piece i).crosses d hd
  · obtain ⟨i, hi⟩ := L.bdry b
    rcases (L.piece i).collar b hi.symm x hx with ⟨r, hr, hrx⟩ | ⟨d, hd, hdx⟩
    · refine Or.inl ⟨L.ribbon (.inl ⟨i, r⟩), (L.isBoundaryLeg_iff b _).2 ⟨i, r, rfl, hr⟩, ?_⟩
      obtain ⟨s, hs, rfl⟩ := hrx
      exact ⟨s, hs, L.strand_ribbon _ s⟩
    · exact Or.inr ⟨L.coupon i d, (L.kind_coupon i d).trans hd,
        (L.plaque_coupon i d).symm ▸ hdx⟩
  · obtain ⟨hS, hd⟩ := hx
    rcases hS with hc | hr
    · obtain ⟨d, hd'⟩ := mem_iUnion.1 hc
      obtain ⟨i, d, rfl⟩ := L.exists_coupon d
      refine Or.inl (Or.inr ⟨_, ?_, hd'⟩)
      rw [kind_coupon]
      by_contra hline
      obtain ⟨z, hz, rfl⟩ := hd'
      rw [L.plaque_coupon] at hd
      exact ((L.piece i).deeper d hline z hz).not_ge hd
    · obtain ⟨r, hp, s, hs, rfl⟩ := mem_iUnion₂.1 hr
      obtain ⟨⟨i, ρ⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective r
      · replace hd : c.depth ((L.piece i).part.core ρ s) ≤ 1 :=
          (congrArg c.depth (L.strand_ribbon _ s)).symm.trans_le hd
        rcases (L.piece i).inner ρ with ⟨⟨p, above, h⟩, -⟩ | ⟨b, hb, -⟩ | ⟨-, -, h⟩
        · exact absurd ((L.isVertical_iff p above _).2 ⟨i, ρ, rfl, h⟩) (hp p above)
        · exact Or.inr ⟨b, _, (L.isBoundaryLeg_iff b _).2 ⟨i, ρ, rfl, hb⟩, s, hs, rfl⟩
        · exact absurd hd (h s hs).2.not_ge
      · exact Or.inl (L.isOnBoundaryLine (le_antisymm hd ((c.range_push.le
          (mem_range_self (L.curve σ s))).trans (congrArg c.depth (L.strand_ribbon _ s)).ge)))

theorem preimage_shadow : c.push ⁻¹' L.network.shadow =
    L.carrier ∪ ⋃ d, c.push ⁻¹' (L.network.plaque d '' unitSquare) := by
  refine Subset.antisymm (fun y hy => ?_) (union_subset (fun y hy => ?_)
    (iUnion_subset fun d => preimage_mono (L.plaque_subset_shadow d)))
  · rcases hy with hc | hr
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hc
      exact Or.inr (mem_iUnion.2 ⟨d, hd⟩)
    · obtain ⟨r, hp, s, hs, he⟩ := mem_iUnion₂.1 hr
      obtain ⟨⟨i, ρ⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective r
      · replace he : (L.piece i).part.core ρ s = c.push y := (L.strand_ribbon _ s).symm.trans he
        rcases (L.piece i).inner ρ with ⟨⟨p, above, h⟩, -⟩ | ⟨b, -, -, h⟩ | ⟨-, -, h⟩
        · exact absurd ((L.isVertical_iff p above _).2 ⟨i, ρ, rfl, h⟩) (hp p above)
        · exact absurd (he ▸ (h s hs).1) (not_lt.2 (c.range_push.le (mem_range_self y)))
        · obtain ⟨y', hy', e⟩ := (h s hs).1
          exact Or.inl (c.injective_push (e.trans he) ▸ hy')
      · exact Or.inl (c.injective_push ((L.strand_ribbon _ s).symm.trans he) ▸
          (L.curve_mem σ hs).1)
  · rcases L.push_carrier hy with ⟨d, hd⟩ | ⟨i, r, hv, hr⟩ | ⟨σ, s, hs, rfl⟩
    · exact L.plaque_subset_shadow d hd
    · exact L.core_subset_shadow (x := .inl ⟨i, r⟩) (L.isPlanar_inner hv) hr
    · exact L.core_subset_shadow (L.isPlanar_seg σ) ⟨s, hs, rfl⟩

theorem planeFaces_preimage : ∀ y ∉ c.push ⁻¹' L.network.shadow,
    Nonempty (connectedComponentIn (c.push ⁻¹' L.network.shadow)ᶜ y ≃ₜ ℝ × ℝ) := by
  classical
  set K : Fin L.network.graph.coupons → Set X.carrier := fun d =>
    c.push ⁻¹' (L.network.plaque d '' unitSquare) with hK
  have key : ∀ F : Finset (Fin L.network.graph.coupons), ∀ y ∉ L.carrier ∪ ⋃ d ∈ F, K d,
      Nonempty (connectedComponentIn (L.carrier ∪ ⋃ d ∈ F, K d)ᶜ y ≃ₜ ℝ × ℝ) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      have h0 : L.carrier ∪ ⋃ d ∈ (∅ : Finset _), K d = L.carrier := by simp
      rw [h0]
      exact L.faces
    | @insert d F hd ih =>
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm (K d)]
      obtain ⟨i, d', rfl⟩ := L.exists_coupon d
      have hKd : K (L.coupon i d') = c.push ⁻¹' ((L.piece i).part.plaque d' '' unitSquare) :=
        congrArg (fun g => c.push ⁻¹' (g '' unitSquare)) (L.plaque_coupon i d')
      rw [hKd]
      refine ((L.piece i).fills d').planeFaces_union subset_union_left ?_ ih
      rintro y ⟨hy | hy, z, hz, he⟩
      · exact hy
      · obtain ⟨d'', hd'', z', hz', he'⟩ := mem_iUnion₂.1 hy
        rw [← L.plaque_coupon i d'] at he
        exact absurd ((L.network.plaque_injective _ _ z' hz' z hz (he'.trans he.symm)).1 ▸ hd'') hd
  rw [L.preimage_shadow]
  have huniv := key Finset.univ
  rwa [show (⋃ d ∈ (Finset.univ : Finset (Fin L.network.graph.coupons)), K d) = ⋃ d, K d by
    simp] at huniv

/-- **Beyond the collar the faces are planes.** -/
theorem hasDiscFaces : HasDiscFaces c.depth L.network.shadow := by
  intro x hx hd
  obtain ⟨y, rfl, -⟩ := c.exists_push_eq hd.le
  set C := connectedComponentIn L.network.shadowᶜ (c.push y)
  have hC : C ⊆ L.network.shadowᶜ := connectedComponentIn_subset _ _
  have hxC : c.push y ∈ C := mem_connectedComponentIn hx
  have hline : ∀ z, c.depth z = 1 → z ∈ L.network.shadow := fun z hz => by
    rcases L.isOnBoundaryLine hz with ⟨r, hr, hrz⟩ | ⟨d, -, hdz⟩
    · obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective r
      obtain ⟨σ, rfl, -⟩ := (L.endsAsModule_iff x).1 hr
      obtain ⟨s, hs, rfl⟩ := hrz
      exact L.core_subset_shadow (L.isPlanar_seg σ) ⟨s, hs, (L.strand_ribbon _ s).symm⟩
    · exact L.plaque_subset_shadow d hdz
  have hdeep : C ⊆ {z | 1 < c.depth z} :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const c.contMDiff_depth.continuous)
      (isOpen_lt c.contMDiff_depth.continuous continuous_const)
      (disjoint_left.2 fun z (h : 1 < c.depth z) (h' : c.depth z < 1) => lt_asymm h h')
      (fun z hz => (lt_trichotomy (c.depth z) 1).elim Or.inr fun h =>
        h.elim (fun h => absurd (hline z h) (hC hz)) Or.inl)
      ⟨_, hxC, hd⟩
  have hemb : IsClosedEmbedding c.push :=
    c.contMDiff_push.continuous.isClosedEmbedding c.injective_push
  have himg : c.push '' connectedComponentIn (c.push ⁻¹' L.network.shadow)ᶜ y = C := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · refine (isPreconnected_connectedComponentIn.image _
        hemb.continuous.continuousOn).subset_connectedComponentIn
          ⟨y, mem_connectedComponentIn hx, rfl⟩ ?_
      rintro _ ⟨y', hy', rfl⟩
      exact connectedComponentIn_subset (c.push ⁻¹' L.network.shadow)ᶜ y hy'
    · obtain ⟨y', rfl, -⟩ := c.exists_push_eq (hdeep hz).le
      refine mem_image_of_mem _ ((IsPreconnected.subset_connectedComponentIn
        (s := c.push ⁻¹' C) ?_ (show y ∈ c.push ⁻¹' C from hxC)
          fun y'' hy'' => @hC (c.push y'') hy'') hz)
      refine hemb.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset fun z hz =>
        c.range_push.ge (show 1 ≤ c.depth z from (hdeep hz).le)]
      exact isPreconnected_connectedComponentIn
  obtain ⟨e⟩ := L.planeFaces_preimage y hx
  exact ⟨((Homeomorph.setCongr himg.symm).trans
    (hemb.isEmbedding.homeomorphImage _).symm).trans e⟩

end Layout

end DefectTQFT.FRS

end
