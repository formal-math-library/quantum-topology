/-
The one-manifold of a composition of wiring diagrams.
-/
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.BarNatan.WiringCurves
import Canon.Lemmas.TopManifold.Boundary

/-!
# Composing wiring diagrams by gluing one-manifolds

A wiring diagram is a compact one-manifold up to homeomorphism, in combinatorial terms.  Placing
wiring diagrams into the holes of another one means gluing the one-manifolds at the marked points on
the two sides of the seams: this file proves that the combinatorial composition is the wiring
diagram of the one-manifold that is obtained by gluing.

## Main definitions

* `BarNatan.ArcDiagram.IsGluing`: a one-manifold is obtained by gluing others along the seams.

## Main results

* `BarNatan.ArcDiagram.IsGluing.isWiringOf_iff`: the wiring diagram of a one-manifold that is
  obtained by gluing is the composition of the wiring diagrams.
-/

open Checks.OneManifold Function Set Topology
open scoped Manifold ContDiff

namespace BarNatan

section Quotient

variable {A M W Z : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace W]
  [TopologicalSpace Z] {q : W → Z} {F : W → A}

/-- A union of pieces to which the quotient map `q` glues nothing else becomes a union of
components. -/
theorem mem_of_mk_eq (hq : IsQuotientMap q) (hF : Continuous F) {T : Set A}
    (hT : ∀ v w, F v ∈ T → q v = q w → F w ∈ T) {v w : W} (hv : F v ∈ T)
    (h : ConnectedComponents.mk (q v) = ConnectedComponents.mk (q w)) : F w ∈ T := by
  have hp : q ⁻¹' (q '' (F ⁻¹' T)) = F ⁻¹' T :=
    Subset.antisymm (fun _ ⟨v, hv, hx⟩ => hT v _ hv hx) (subset_preimage_image q _)
  have hc : IsClopen (q '' (F ⁻¹' T)) :=
    ⟨hq.isClosed_preimage.1 (hp.symm ▸ (isClosed_discrete T).preimage hF),
      hq.isOpen_preimage.1 (hp.symm ▸ (isOpen_discrete T).preimage hF)⟩
  exact hp.subset (hc.connectedComponent_subset (mem_image_of_mem q hv)
    (ConnectedComponents.coe_eq_coe'.1 h.symm))

/-- Let `q` glue the pieces of `W`, which are the fibres of `F`, at their ends: `a` exchanges the
two ends of a piece and `s` the two sides of a seam.  The components of the result without free
ends are the pieces without ends and the closed curves made of the other ones. -/
theorem card_connectedComponents_eq {a s : M → M} (ha : Involutive a) (hs : Involutive s)
    {μ : M → W} (hq : IsQuotientMap q) (hF : Continuous F) (hFs : Surjective F)
    (hFq : ∀ v w, F v = F w → ConnectedComponents.mk (q v) = ConnectedComponents.mk (q w))
    (hμ : ∀ x y, F (μ x) = F (μ y) ↔ y = x ∨ y = a x)
    (hqs : ∀ v w, q v = q w ↔ v = w ∨ ∃ x, μ x = v ∧ μ (s x) = w) :
    Nat.card {γ : ConnectedComponents Z // ∀ x, s x = x → ConnectedComponents.mk (q (μ x)) ≠ γ} =
      Nat.card ({α : A // ∀ x, F (μ x) ≠ α} ⊕ ClosedCurve ha hs) := by
  let R := curveSetoid ha hs
  -- a piece of each curve
  let r : {α : A // ∀ x, F (μ x) ≠ α} ⊕ ClosedCurve ha hs → W :=
    Sum.elim (fun α => surjInv hFs α.1) fun c => μ c.1.out
  -- the pieces of each curve
  let T : {α : A // ∀ x, F (μ x) ≠ α} ⊕ ClosedCurve ha hs → Set A :=
    Sum.elim (fun α => {α.1}) fun c => {α | ∃ x, Quotient.mk R x = c.1 ∧ F (μ x) = α}
  have hr : ∀ y, F (r y) ∈ T y := by
    rintro (α | c)
    exacts [surjInv_eq hFs _, ⟨_, Quotient.out_eq _, rfl⟩]
  have hmk : ∀ x y, F (μ x) = F (μ y) → Quotient.mk R y = Quotient.mk R x := fun x y h => by
    rcases (hμ x y).1 h with rfl | rfl
    exacts [rfl, Quotient.sound (curveSetoid_arc ha hs x)]
  have hT : ∀ y v w, F v ∈ T y → q v = q w → F w ∈ T y := by
    rintro (α | c) v w hv h
    · rcases (hqs v w).1 h with rfl | ⟨x, rfl, rfl⟩
      exacts [hv, absurd hv (α.2 x)]
    · rcases (hqs v w).1 h with rfl | ⟨x, rfl, rfl⟩
      · exact hv
      · obtain ⟨y, hy, hyx⟩ := hv
        exact ⟨s x, (Quotient.sound (curveSetoid_seam ha hs x)).trans
          ((hmk _ _ hyx).trans hy), rfl⟩
  have hΦ : ∀ x y, Quotient.mk R x = Quotient.mk R y →
      ConnectedComponents.mk (q (μ x)) = ConnectedComponents.mk (q (μ y)) := fun x y h =>
    apply_eq_of_curveSetoid ha hs (fun x => ConnectedComponents.mk (q (μ x)))
      (fun w => hFq _ _ ((hμ _ _).2 (.inr (ha w).symm)))
      (fun w => congrArg _ ((hqs _ _).2 (.inr ⟨s w, rfl, by rw [hs w]⟩))) (Quotient.exact h)
  have hG : ∀ y x, s x = x → ConnectedComponents.mk (q (μ x)) ≠ ConnectedComponents.mk (q (r y)) :=
    fun y x hx h => by
    have := mem_of_mk_eq hq hF (hT y) (hr y) h.symm
    rcases y with α | c
    · exact α.2 x this
    · obtain ⟨y, hy, hyx⟩ := this
      exact c.2 x ((hmk _ _ hyx).trans hy) hx
  refine (Nat.card_eq_of_bijective (fun y => ⟨_, hG y⟩) ⟨fun y y' h => ?_, fun ⟨γ, hγ⟩ => ?_⟩).symm
  · have := mem_of_mk_eq hq hF (hT y) (hr y) (Subtype.mk.inj h)
    rcases y with α | c <;> rcases y' with α' | c'
    · exact congrArg Sum.inl (Subtype.ext (this.symm.trans (surjInv_eq hFs _)))
    · exact absurd this (α.2 _)
    · obtain ⟨y, hy, hyx⟩ := this
      exact absurd (hyx.trans (surjInv_eq hFs _)) (α'.2 y)
    · obtain ⟨y, hy, hyx⟩ := this
      exact congrArg Sum.inr (Subtype.ext (((hmk _ _ hyx).trans hy).symm.trans
        (Quotient.out_eq c'.1)))
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe γ
    obtain ⟨w, rfl⟩ := hq.surjective p
    by_cases hw : ∀ x, F (μ x) ≠ F w
    · exact ⟨.inl ⟨F w, hw⟩, Subtype.ext (hFq _ _ (surjInv_eq hFs _))⟩
    · push Not at hw
      obtain ⟨x, hx⟩ := hw
      exact ⟨.inr ⟨Quotient.mk R x, fun y hy hsy => hγ y hsy ((hΦ _ _ hy).trans (hFq _ _ hx))⟩,
        Subtype.ext ((hΦ _ _ (Quotient.out_eq _)).trans (hFq _ _ hx))⟩

end Quotient

namespace ArcDiagram

section Boundary

variable {X : CompactOrientedCurve} {p : X.carrier}

/-- The component of a boundary point is an interval that starts there. -/
theorem exists_isOpenEmbedding_of_isBoundaryPoint (hp : (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ f : unitInterval → X.carrier, IsOpenEmbedding f ∧ f 0 = p ∧ range f = connectedComponent p ∧
      ∀ t, (𝓡∂ 1).IsBoundaryPoint (f t) → t = 0 ∨ t = 1 := by
  obtain ⟨f, hf, h⟩ := exists_isPart_of_isBoundaryPoint hp
  have ho : IsOpenEmbedding (X := unitInterval) f := .of_continuous_injective_isOpenMap
    hf.isLocalDiffeomorph.contMDiff.continuous hf.injective hf.isLocalDiffeomorph.isOpenMap
  have hb := fun t => (isBoundaryPoint_iff_of_isPart hf t).1
  rcases h with rfl | rfl
  · exact ⟨f, ho, rfl, range_eq_of_isPart hf _, hb⟩
  · refine ⟨f ∘ unitInterval.symm, ho.comp unitInterval.symmHomeomorph.isOpenEmbedding,
      congrArg f unitInterval.symm_zero, ?_, fun t ht => ?_⟩
    · exact (unitInterval.symmHomeomorph.surjective.range_comp f).trans (range_eq_of_isPart hf _)
    · exact (hb _ ht).symm.imp unitInterval.symm_eq_one.1 unitInterval.symm_eq_zero.1

/-- Two connected sets with a common boundary point have other points in common, if neither is only
this point. -/
theorem nontrivial_inter_of_isBoundaryPoint (hp : (𝓡∂ 1).IsBoundaryPoint p) {A B : Set X.carrier}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hpA : p ∈ A) (hpB : p ∈ B)
    (hA' : A.Nontrivial) (hB' : B.Nontrivial) : (A ∩ B).Nontrivial := by
  obtain ⟨f, hf, rfl, hr, -⟩ := exists_isOpenEmbedding_of_isBoundaryPoint hp
  have key : ∀ C : Set X.carrier, IsPreconnected C → f 0 ∈ C → C.Nontrivial →
      ∃ t, t ≠ 0 ∧ Icc 0 t ⊆ f ⁻¹' C := fun C hC h0 hC' => by
    obtain ⟨x, hx, h⟩ := hC'.exists_ne (f 0)
    have hCf : C ⊆ range f := hr ▸ hC.subset_connectedComponent h0
    obtain ⟨t, rfl⟩ := hCf hx
    exact ⟨t, fun ht => h (congrArg f ht),
      (hC.preimage_of_isOpenMap hf.injective hf.isOpenMap hCf).Icc_subset h0 hx⟩
  obtain ⟨s, hs, hAs⟩ := key A hA hpA hA'
  obtain ⟨t, ht, hBt⟩ := key B hB hpB hB'
  refine ⟨f 0, ⟨hpA, hpB⟩, f (min s t), ⟨hAs ⟨unitInterval.nonneg', min_le_left _ _⟩,
    hBt ⟨unitInterval.nonneg', min_le_right _ _⟩⟩, hf.injective.ne ?_⟩
  rcases min_choice s t with h | h <;> rw [h]
  exacts [hs.symm, ht.symm]

/-- A boundary point lies on a connected set with other points, none of which is a boundary
point. -/
theorem exists_isPreconnected_of_isBoundaryPoint (hp : (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ A : Set X.carrier, IsPreconnected A ∧ p ∈ A ∧ A.Nontrivial ∧
      ∀ x ∈ A, (𝓡∂ 1).IsBoundaryPoint x → x = p := by
  obtain ⟨f, hf, rfl, -, hb⟩ := exists_isOpenEmbedding_of_isBoundaryPoint hp
  obtain ⟨t, h0, h1⟩ := exists_between (zero_lt_one (α := unitInterval))
  have h : f 0 ∈ f '' Iio 1 := ⟨0, mem_Iio.2 zero_lt_one, rfl⟩
  refine ⟨f '' Iio 1, isPreconnected_Iio.image f hf.continuous.continuousOn, h,
    ⟨f 0, h, f t, ⟨t, h1, rfl⟩, hf.injective.ne h0.ne⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ h
  rw [(hb s h).resolve_right (ne_of_lt hs)]

end Boundary

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {X Z : CompactOrientedCurve}
  {b : ArcEnd ι ks k → X.carrier} {Y : ι → CompactOrientedCurve}
  {c : ∀ i, ArcEnd (κ i) (ls i) (ks i) → (Y i).carrier}

/-- Two marked points lie on one component exactly when they are equal or joined by an arc. -/
theorem IsWiringOf.mk_eq_mk_iff (h : D.IsWiringOf X b) {x y : ArcEnd ι ks k} :
    ConnectedComponents.mk (b x) = ConnectedComponents.mk (b y) ↔ y = x ∨ y = D.pair x := by
  constructor
  · intro hxy
    obtain ⟨f, hf, h0, hr, hb⟩ :=
      exists_isOpenEmbedding_of_isBoundaryPoint (h.range_eq.subset ⟨x, rfl⟩)
    have key : ∀ z, ConnectedComponents.mk (b z) = ConnectedComponents.mk (b x) →
        z = x ∨ f 1 = b z := fun z hz => by
      obtain ⟨t, ht⟩ := hr.superset (ConnectedComponents.coe_eq_coe'.1 hz)
      rcases hb t (ht ▸ h.range_eq.subset ⟨z, rfl⟩) with rfl | rfl
      exacts [.inl (h.injective (ht.symm.trans h0)), .inr ht]
    have h1 := (key _ (ConnectedComponents.coe_eq_coe.2 (h.pair x))).resolve_left (D.pair_ne x)
    exact (key y hxy.symm).imp_right fun h2 => h.injective (h2.symm.trans h1)
  · rintro (rfl | rfl)
    exacts [rfl, ConnectedComponents.coe_eq_coe.2 (h.pair x).symm]

/-- The marked points of the one-manifolds `X` and `Y i`, as points of their disjoint union. -/
def unionMark (b : ArcEnd ι ks k → X.carrier)
    (c : ∀ i, ArcEnd (κ i) (ls i) (ks i) → (Y i).carrier) :
    SubstEnd ι ks k κ ls → X.carrier ⊕ Σ i, (Y i).carrier :=
  Sum.map b (Sigma.map id c)

/-- The boundary points of the disjoint union are the marked points. -/
theorem mem_boundary_union_iff (h : D.IsWiringOf X b) (h' : ∀ i, (E i).IsWiringOf (Y i) (c i))
    (w : X.carrier ⊕ Σ i, (Y i).carrier) :
    w ∈ TopManifold.boundary 1 (X.carrier ⊕ Σ i, (Y i).carrier) ↔ w ∈ range (unionMark b c) := by
  rcases w with x | ⟨i, y⟩
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding .inl,
      TopManifold.boundary_eq_modelBoundary, ← h.range_eq]
    simp [unionMark]
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding .inr,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding .sigmaMk,
      TopManifold.boundary_eq_modelBoundary, ← (h' i).range_eq]
    refine ⟨fun ⟨x, hx⟩ => ⟨.inr ⟨i, x⟩, hx ▸ rfl⟩, ?_⟩
    rintro ⟨x | ⟨j, x⟩, hx⟩
    · exact absurd hx Sum.inl_ne_inr
    · cases hx
      exact ⟨x, rfl⟩

/-- The marked points which remain are those away from the seams. -/
theorem exists_substIncl {z : SubstEnd ι ks k κ ls} (hz : substSeam z = z) :
    ∃ x, substIncl x = z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
  exacts [⟨.inl q, rfl⟩, absurd hz Sum.inr_ne_inl, absurd hz Sum.inl_ne_inr,
    ⟨.inr ⟨⟨i, j⟩, p⟩, rfl⟩]

/-- The one-manifold `Z` is obtained by gluing the one-manifolds `X` and `Y i` along the seams: the
map `q` from their disjoint union onto `Z` identifies the `p`-th marked point of the hole `i` of `X`
with the `p`-th marked point of the outer circle of `Y i`, for all `i` and `p`, and nothing else. -/
structure IsGluing (b : ArcEnd ι ks k → X.carrier)
    (c : ∀ i, ArcEnd (κ i) (ls i) (ks i) → (Y i).carrier)
    (q : (X.carrier ⊕ Σ i, (Y i).carrier) → Z.carrier) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  eq_iff : ∀ v w, q v = q w ↔ v = w ∨ ∃ z, unionMark b c z = v ∧ unionMark b c (substSeam z) = w

namespace IsGluing

variable {q : (X.carrier ⊕ Σ i, (Y i).carrier) → Z.carrier}

/-- Two different points that are identified do not lie both in `X`, nor both outside `X`. -/
theorem eq_or_isLeft_ne (hq : IsGluing b c q) {v w : X.carrier ⊕ Σ i, (Y i).carrier}
    (h : q v = q w) : v = w ∨ v.isLeft ≠ w.isLeft := by
  rcases (hq.eq_iff v w).1 h with rfl | ⟨(x | x) | ⟨i, x | x⟩, rfl, rfl⟩
  exacts [.inl rfl, .inl rfl, .inr Bool.noConfusion, .inr Bool.noConfusion, .inl rfl]

/-- The points of the seams are inner points of `Z`. -/
theorem not_isBoundaryPoint (hq : IsGluing b c q) (h : D.IsWiringOf X b)
    (h' : ∀ i, (E i).IsWiringOf (Y i) (c i)) (i : ι) (p : Fin (ks i)) :
    ¬(𝓡∂ 1).IsBoundaryPoint (q (.inl (b (.inr ⟨i, p⟩)))) := fun hp => by
  obtain ⟨A, hA, hpA, hA', hAb⟩ :=
    exists_isPreconnected_of_isBoundaryPoint (h.range_eq.subset ⟨.inr ⟨i, p⟩, rfl⟩)
  obtain ⟨B, hB, hpB, hB', -⟩ :=
    exists_isPreconnected_of_isBoundaryPoint ((h' i).range_eq.subset ⟨.inl p, rfl⟩)
  let f : X.carrier → Z.carrier := fun x => q (.inl x)
  let g : (Y i).carrier → Z.carrier := fun y => q (.inr ⟨i, y⟩)
  have hf : Injective f := fun x y hxy =>
    Sum.inl_injective ((hq.eq_or_isLeft_ne hxy).resolve_right fun h => h rfl)
  have hg : Injective g := fun x y hxy => eq_of_heq (Sigma.mk.inj
    (Sum.inr_injective ((hq.eq_or_isLeft_ne hxy).resolve_right fun h => h rfl))).2
  have hpq : g (c i (.inl p)) = f (b (.inr ⟨i, p⟩)) :=
    (hq.eq_iff _ _).2 (.inr ⟨.inr ⟨i, .inl p⟩, rfl, rfl⟩)
  obtain ⟨_, ⟨⟨x, hx, rfl⟩, y, -, hxy⟩, hne⟩ := (nontrivial_inter_of_isBoundaryPoint hp
    (hA.image f (hq.continuous.comp continuous_inl).continuousOn)
    (hB.image g (hq.continuous.comp (continuous_inr.comp continuous_sigmaMk)).continuousOn)
    ⟨_, hpA, rfl⟩ ⟨_, hpB, hpq⟩ (hA'.image hf) (hB'.image hg)).exists_ne (f (b (.inr ⟨i, p⟩)))
  rcases (hq.eq_iff _ _).1 hxy with h1 | ⟨z, -, hz⟩
  · exact Sum.inr_ne_inl h1
  · obtain ⟨x', hx'⟩ : x ∈ range b := by
      generalize substSeam z = z' at hz
      rcases z' with x' | y'
      exacts [⟨x', Sum.inl_injective hz⟩, absurd hz Sum.inr_ne_inl]
    exact hne (congrArg f (hAb x hx (h.range_eq.subset ⟨x', hx'⟩)))

/-- Gluing is a quotient map. -/
theorem isQuotientMap [Finite ι] (hq : IsGluing b c q) : IsQuotientMap q :=
  hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective

/-- Away from the seams, the boundary points of `Z` are the marked points. -/
theorem isBoundaryPoint_iff [Finite ι] [∀ i, Finite (κ i)] (hq : IsGluing b c q)
    (h : D.IsWiringOf X b) (h' : ∀ i, (E i).IsWiringOf (Y i) (c i))
    {w : X.carrier ⊕ Σ i, (Y i).carrier} (hw : ∀ z, substSeam z ≠ z → unionMark b c z ≠ w) :
    (𝓡∂ 1).IsBoundaryPoint (q w) ↔ w ∈ range (unionMark b c) := by
  let U : Set (X.carrier ⊕ Σ i, (Y i).carrier) := (unionMark b c '' {z | substSeam z ≠ z})ᶜ
  have hU : IsOpen U := ((toFinite {z | substSeam z ≠ z}).image _).isClosed.isOpen_compl
  have key : ∀ v ∈ U, ∀ w, q v = q w → v = w := fun v hv w hvw => by
    rcases (hq.eq_iff v w).1 hvw with rfl | ⟨z, rfl, rfl⟩
    · rfl
    · by_cases hz : substSeam z = z
      exacts [by rw [hz], absurd ⟨z, hz, rfl⟩ hv]
  have hqU : IsOpenEmbedding fun u : U => q u := .of_continuous_injective_isOpenMap
    (hq.continuous.comp continuous_subtype_val) (fun u v h => Subtype.ext (key u u.2 v h))
    fun V hV => by
      refine hq.isQuotientMap.isOpen_preimage.1 ?_
      convert hU.isOpenMap_subtype_val V hV
      ext w
      exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, key u u.2 w h⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, congrArg q h⟩⟩
  have hwU : w ∈ U := fun ⟨z, hz, hzw⟩ => hw z hz hzw
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 1) hqU ⟨w, hwU⟩
  rw [TopManifold.boundary_eq_modelBoundary] at h1
  exact (h1.trans (TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
    ⟨w, hwU⟩).symm).trans (mem_boundary_union_iff h h' w)

end IsGluing

/-- A one-manifold that is obtained by gluing has the composition of the wiring diagrams as its
wiring diagram. -/
theorem IsGluing.isWiringOf [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {q : (X.carrier ⊕ Σ i, (Y i).carrier) → Z.carrier}
    (hq : IsGluing b c q) (h : D.IsWiringOf X b) (h' : ∀ i, (E i).IsWiringOf (Y i) (c i)) :
    (D.subst E).IsWiringOf Z fun x => q (unionMark b c (substIncl x)) := by
  have ha := substArc_involutive D E
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
  have hinj : Injective (unionMark b c) :=
    h.injective.sumMap (injective_id.sigma_map fun i => (h' i).injective)
  have hlc : ∀ V : CompactOrientedCurve, LocallyConnectedSpace V.carrier := fun V =>
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) V.carrier
  let F : (X.carrier ⊕ Σ i, (Y i).carrier) →
      ConnectedComponents X.carrier ⊕ Σ i, ConnectedComponents (Y i).carrier :=
    Sum.map ConnectedComponents.mk (Sigma.map id fun _ => ConnectedComponents.mk)
  have hF : Continuous F := ConnectedComponents.continuous_coe.sumMap
    (Continuous.sigma_map fun _ => ConnectedComponents.continuous_coe)
  have hFs : Surjective F := ConnectedComponents.surjective_coe.sumMap
    (surjective_id.sigma_map fun _ => ConnectedComponents.surjective_coe)
  have hFq : ∀ v w, F v = F w → ConnectedComponents.mk (q v) = ConnectedComponents.mk (q w) := by
    rintro (x | ⟨i, y⟩) (x' | ⟨j, y'⟩) hvw
    · exact congrArg (hq.continuous.comp continuous_inl).connectedComponentsMap
        (Sum.inl_injective hvw)
    · exact absurd hvw Sum.inl_ne_inr
    · exact absurd hvw Sum.inr_ne_inl
    · obtain ⟨hij, hy⟩ := Sigma.mk.inj (Sum.inr_injective hvw)
      obtain rfl : i = j := hij
      exact congrArg
        (hq.continuous.comp (continuous_inr.comp continuous_sigmaMk)).connectedComponentsMap
        (eq_of_heq hy)
  have hμ : ∀ x y, F (unionMark b c x) = F (unionMark b c y) ↔ y = x ∨ y = substArc D E x := by
    rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩)
    · exact Sum.inl_injective.eq_iff.trans (h.mk_eq_mk_iff.trans
        (or_congr Sum.inl_injective.eq_iff.symm Sum.inl_injective.eq_iff.symm))
    · exact iff_of_false Sum.inl_ne_inr (not_or.2 ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩)
    · exact iff_of_false Sum.inr_ne_inl (not_or.2 ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
    · by_cases hij : i = j
      · subst hij
        have hi : Injective fun z => (Sum.inr ⟨i, z⟩ : SubstEnd ι ks k κ ls) :=
          Sum.inr_injective.comp sigma_mk_injective
        exact (Sum.inr_injective.comp sigma_mk_injective).eq_iff.trans
          ((h' i).mk_eq_mk_iff.trans (or_congr hi.eq_iff.symm hi.eq_iff.symm))
      · exact iff_of_false (fun h => hij (Sigma.mk.inj (Sum.inr_injective h)).1)
          (not_or.2 ⟨fun h => hij (Sigma.mk.inj (Sum.inr_injective h)).1.symm,
            fun h => hij (Sigma.mk.inj (Sum.inr_injective h)).1.symm⟩)
  have hs : ∀ x z, substSeam z ≠ z → unionMark b c z ≠ unionMark b c (substIncl x) :=
    fun x z hz hzx => hz (by rw [hinj hzx, substSeam_substIncl])
  refine ⟨fun x y hxy => ?_, Subset.antisymm ?_ fun p hp => ?_, fun x => ?_, ?_⟩
  · have hxy' : substIncl (ks := ks) x = substIncl y := by
      rcases (hq.eq_iff _ _).1 hxy with hxy | ⟨z, hz, hzy⟩
      · exact hinj hxy
      · rw [← hinj hzy, hinj hz, substSeam_substIncl]
    exact ((substProj_substIncl x x).symm.trans (congrArg _ hxy')).trans (substProj_substIncl x y)
  · rintro _ ⟨x, rfl⟩
    exact (hq.isBoundaryPoint_iff h h' (hs x)).2 ⟨_, rfl⟩
  · obtain ⟨w, rfl⟩ := hq.surjective p
    by_cases hw : ∀ z, substSeam z ≠ z → unionMark b c z ≠ w
    · obtain ⟨z, rfl⟩ := (hq.isBoundaryPoint_iff h h' hw).1 hp
      obtain ⟨x, rfl⟩ := exists_substIncl (not_not.1 fun hz => hw z hz rfl)
      exact ⟨x, rfl⟩
    · push Not at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rcases z with (z | ⟨i, p⟩) | ⟨i, p | z⟩
      · exact absurd rfl hz
      · exact absurd hp (hq.not_isBoundaryPoint h h' i p)
      · refine absurd hp ?_
        rw [(hq.eq_iff (unionMark b c (.inr ⟨i, .inl p⟩)) _).2 (.inr ⟨_, rfl, rfl⟩)]
        exact hq.not_isBoundaryPoint h h' i p
      · exact absurd rfl hz
  · rw [substIncl_subst_pair]
    exact ConnectedComponents.coe_eq_coe.1 (apply_eq_of_curveSetoid ha hb
      (fun z => ConnectedComponents.mk (q (unionMark b c z)))
      (fun z => hFq _ _ ((hμ _ _).2 (.inr (ha z).symm)))
      (fun z => congrArg _ ((hq.eq_iff _ _).2 (.inr ⟨substSeam z, rfl, by rw [hb z]⟩)))
      ((curveSetoid ha hb).trans (curveSetoid_iterate_throughStep ha hb _ _)
        (curveSetoid_arc ha hb _)))
  · have hT : ∀ γ, (∀ x, ConnectedComponents.mk (q (unionMark b c (substIncl x))) ≠ γ) ↔
        ∀ z, substSeam z = z → ConnectedComponents.mk (q (unionMark b c z)) ≠ γ := fun γ => by
      refine ⟨fun h z hz => ?_, fun h x => h _ (substSeam_substIncl x)⟩
      obtain ⟨x, rfl⟩ := exists_substIncl hz
      exact h x
    let G : {γ : ConnectedComponents X.carrier // ∀ x, ConnectedComponents.mk (b x) ≠ γ} ⊕
        (Σ i, {γ : ConnectedComponents (Y i).carrier // ∀ x, ConnectedComponents.mk (c i x) ≠ γ}) →
        {α // ∀ x, F (unionMark b c x) ≠ α} :=
      Sum.elim
        (fun γ => ⟨.inl γ.1, Sum.rec (fun x hx => γ.2 x (Sum.inl_injective hx)) fun _ hx =>
          Sum.inr_ne_inl hx⟩)
        fun γ => ⟨.inr ⟨γ.1, γ.2.1⟩, Sum.rec (fun _ hx => Sum.inl_ne_inr hx) fun ⟨i, x⟩ hx => by
          obtain ⟨j, γ, hγ⟩ := γ
          obtain ⟨hij, hx⟩ := Sigma.mk.inj (Sum.inr_injective hx)
          obtain rfl : i = j := hij
          exact hγ x (eq_of_heq hx)⟩
    have hG : Bijective G := by
      constructor
      · rintro (γ | ⟨i, γ⟩) (γ' | ⟨j, γ'⟩) hγ
        · exact congrArg _ (Subtype.ext (Sum.inl_injective (congrArg Subtype.val hγ)))
        · exact absurd (congrArg Subtype.val hγ) Sum.inl_ne_inr
        · exact absurd (congrArg Subtype.val hγ) Sum.inr_ne_inl
        · obtain ⟨hij, hγ⟩ := Sigma.mk.inj (Sum.inr_injective (congrArg Subtype.val hγ))
          obtain rfl : i = j := hij
          obtain rfl : γ = γ' := Subtype.ext (eq_of_heq hγ)
          rfl
      · rintro ⟨γ | ⟨i, γ⟩, hγ⟩
        · exact ⟨.inl ⟨γ, fun x hx => hγ (.inl x) (congrArg Sum.inl hx)⟩, rfl⟩
        · exact ⟨.inr ⟨i, γ, fun x hx => hγ (.inr ⟨i, x⟩) (hx ▸ rfl)⟩, rfl⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hT),
      card_connectedComponents_eq ha hb hq.isQuotientMap hF hFs hFq hμ hq.eq_iff, Nat.card_sum,
      ← Nat.card_eq_of_bijective G hG, Nat.card_sum, Nat.card_sigma, ← h.loops]
    exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun i _ => (h' i).loops))
      Nat.card_eq_fintype_card.symm

/-- **Composing wiring diagrams means gluing the one-manifolds**: let `D` be the wiring diagram of
`X` and `E i` that of `Y i`.  If `Z` is obtained by gluing `X` and the `Y i` along the seams, then
the composition `D.subst E` is the wiring diagram of `Z`, and the only one. -/
theorem IsGluing.isWiringOf_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {q : (X.carrier ⊕ Σ i, (Y i).carrier) → Z.carrier}
    (hq : IsGluing b c q) (h : D.IsWiringOf X b) (h' : ∀ i, (E i).IsWiringOf (Y i) (c i))
    {F : ArcDiagram (Σ i, κ i) (fun x => ls x.1 x.2) k} :
    F.IsWiringOf Z (fun x => q (unionMark b c (substIncl x))) ↔ F = D.subst E := by
  have hZ := hq.isWiringOf h h'
  exact ⟨fun hF => (existsUnique_isWiringOf hZ.injective hZ.range_eq).unique hF hZ,
    fun hF => hF ▸ hZ⟩

end ArcDiagram

end BarNatan
