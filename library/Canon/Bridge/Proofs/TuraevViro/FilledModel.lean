/-
A closed smooth model of a Dehn filling: all boundary tori filled, the manifolds as exteriors of
tubes.
-/
import Canon.Bridge.Proofs.Hyperbolic.FillingTubes
import Canon.Bridge.Proofs.TuraevViro.SmoothTubes
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Manifold3.BoundaryTori

/-!
# A closed model of a Dehn filling

When some of the boundary tori of a compact oriented 3-manifold `M'` are filled to give `M`, fill
all of them.  The result is homeomorphic to a closed oriented smooth manifold with framed tubes,
and `M'` is the exterior of all the tubes, `M` the exterior of those about the tori not filled.

## Main results

* `Manifold3.IsDehnFilling.exists_tubesModel`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold

namespace Manifold3

open SolidTorusExtension

/-- The complement of the open solid tori of a gluing is the space that is filled. -/
theorem IsDehnFillingGluing.range_eq_compl_open {ι : Type*} [Finite ι] {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] {T : ι → Set N} {c : ι → Circle → N} {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} (h : IsDehnFillingGluing j g T c)
    {σ : ι → Circle × ℂ → M}
    (hσ : ∀ i x (hx : ‖x.2‖ ≤ 1), σ i x = g i (⟨x.2, mem_closedBall_zero_iff.2 hx⟩, x.1)) :
    range j = (⋃ i, σ i '' {p | ‖p.2‖ < 1})ᶜ := by
  ext y
  refine ⟨fun hy hy' => ?_, fun hy => ?_⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy'
    rw [hσ i p hp.le] at hy
    exact hp.ne ((h.apply_mem_range_iff_norm_eq_one i _).1 hy)
  · rcases (h.2.2.2.1.symm ▸ mem_univ y : y ∈ range j ∪ ⋃ i, range (g i)) with hy' | hy'
    · exact hy'
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy'
    refine (h.apply_mem_range_iff_norm_eq_one i x).2 (le_antisymm
      (mem_closedBall_zero_iff.1 x.1.2) (not_lt.1 fun hlt => hy (mem_iUnion.2
        ⟨i, (x.2, (x.1 : ℂ)), hlt, hσ i _ hlt.le⟩)))

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] {k : ℕ}

omit [CompactSpace M'] in
/-- The boundary torus through a point is the component of that point in the boundary. -/
theorem BoundaryTori.connectedComponentIn_eq (B : BoundaryTori M' k) {l : Fin k} {x : M'}
    (hx : x ∈ range (B.torus l)) :
    connectedComponentIn (TopManifold.boundary 3 M') x = range (B.torus l) := by
  have hbd : TopManifold.boundary 3 M' = ⋃ i, range (B.torus i) :=
    TopManifold.boundary_eq_modelBoundary.trans B.iUnion_range.symm
  have hcl : ∀ i, IsClosed (range (B.torus i)) := fun i =>
    (isCompact_range (B.isEmbedding i).continuous).isClosed
  have hsub : range (B.torus l) ⊆ TopManifold.boundary 3 M' :=
    hbd ▸ subset_iUnion (fun i => range (B.torus i)) l
  refine Subset.antisymm (fun y hy => ?_)
    ((isPreconnected_range (B.isEmbedding l).continuous).subset_connectedComponentIn hx hsub)
  by_contra hyl
  obtain ⟨z, -, hzl, hzo⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (range (B.torus l)) (⋃ i : {i // i ≠ l}, range (B.torus i)) (hcl l)
    (isClosed_iUnion_of_finite fun i => hcl i)
    (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hbd ▸ connectedComponentIn_subset _ _ hz)
      by_cases hil : i = l
      · exact .inl (hil ▸ hi)
      · exact .inr (mem_iUnion.2 ⟨⟨i, hil⟩, hi⟩))
    ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
    (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hbd ▸ connectedComponentIn_subset _ _ hy)
      exact ⟨y, hy, mem_iUnion.2 ⟨⟨i, fun e => hyl (e ▸ hi)⟩, hi⟩⟩)
  obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.1 hzo
  exact disjoint_left.1 (B.disjoint hi) hzi hzl

/-- **A closed model of a Dehn filling.**  Filling along all the tori gives, up to homeomorphism,
a closed oriented smooth manifold with framed tubes in which the manifold filled is the exterior
of all the tubes and the filling that of some of them. -/
theorem IsDehnFilling.exists_tubesModel (B : BoundaryTori M' k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M')ᶜ)
    {ι : Type} [Finite ι] {tori : ι → Set M'} {slope : ι → Circle → M'} {M : Type}
    [TopologicalSpace M] (hM : IsDehnFilling M' tori slope M) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (t : Fin k → Circle × ℂ → X.carrier)
      (S : Set (Fin k)), Canon.IsFramedLinkTubes X.orientation t ∧
      Nonempty (M' ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) ∧
      Nonempty (M ≃ₜ ↥(⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ) := by
  classical
  have hN := hM.isTopologicalManifold
  obtain ⟨j, g, hg⟩ := hM.exists_gluing
  have hj : IsClosedEmbedding j := hg.1
  have hbd : TopManifold.boundary 3 M' = ⋃ i, range (B.torus i) :=
    TopManifold.boundary_eq_modelBoundary.trans B.iUnion_range.symm
  -- each torus that is filled is one of the boundary tori
  have hf : ∀ i, ∃ l, tori i = range (B.torus l) := fun i => by
    obtain ⟨x, hx, hi⟩ := hM.exists_eq_component i
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hbd ▸ hx)
    exact ⟨l, hi.trans (B.connectedComponentIn_eq hl)⟩
  choose f hf using hf
  have hfinj : Injective f := fun i i' e => by
    by_contra hne
    obtain ⟨x, hx⟩ := hg.nonempty_torus i
    exact disjoint_left.1 (hg.disjoint_torus hne) hx (by rwa [hf i', ← e, ← hf i])
  have hψ : ∀ i, ∃ ψ : Circle × Circle → M', IsClosedEmbedding ψ ∧ range ψ = tori i ∧
      ∀ u, ψ (u, 1) = slope i u := fun i => by
    obtain ⟨a, ha⟩ := exists_homeomorph_of_range_eq_image (b := g i ∘ torusToSolidTorus)
      ((hg.2.1 i).isEmbedding.comp isEmbedding_torusToSolidTorus) hj.isEmbedding (T := tori i)
      (by rw [range_comp, range_torusToSolidTorus]; exact hg.2.2.2.2.2.1 i)
    refine ⟨fun q => (a q : M'), (continuous_subtype_val.comp a.continuous).isClosedEmbedding
      (Subtype.val_injective.comp a.injective), ?_, fun u => hj.injective ((ha _).trans ?_)⟩
    · exact (a.surjective.range_comp Subtype.val).trans Subtype.range_coe
    · exact hg.2.2.2.2.2.2 i u
  choose ψ hψe hψr hψs using hψ
  let φ : Fin k → Circle × Circle → M' := extend f ψ B.torus
  have hφf : ∀ i, φ (f i) = ψ i := fun i => hfinj.extend_apply _ _ i
  have hφr : ∀ l, range (φ l) = range (B.torus l) := fun l => by
    by_cases hl : ∃ i, f i = l
    · obtain ⟨i, rfl⟩ := hl
      rw [hφf, hψr, hf]
    · rw [show φ l = B.torus l from extend_apply' _ _ _ hl]
  have hφe : ∀ l, IsClosedEmbedding (φ l) := fun l => by
    by_cases hl : ∃ i, f i = l
    · obtain ⟨i, rfl⟩ := hl
      rw [hφf]
      exact hψe i
    · rw [show φ l = B.torus l from extend_apply' _ _ _ hl]
      exact (B.isEmbedding l).continuous.isClosedEmbedding (B.isEmbedding l).injective
  have hTb : ∀ l, range (φ l) ⊆ TopManifold.boundary 3 M' := fun l => by
    rw [hφr, hbd]
    exact subset_iUnion (fun i => range (B.torus i)) l
  -- fill all the tori
  obtain ⟨Y, _, hY⟩ := exists_isDehnFilling φ hφe
    (fun i l hil => by rw [hφr, hφr]; exact B.disjoint hil) hN hTb
  have hYm := hY.isTopologicalManifold_filling
  have := hYm.t2Space
  obtain ⟨J, G, hG⟩ := hY.exists_gluing
  have := hG.compactSpace
  have hYb : TopManifold.boundary 3 Y = ∅ :=
    hG.boundary_eq_empty hN (by rw [hbd]; exact iUnion_congr hφr)
  obtain ⟨col, hcol, hcol0, hcolb⟩ := hN.toOther.exists_boundaryCollar
  obtain ⟨σ, hσ, hσd, -, hin, -⟩ := hG.exists_openTubes_collar hN hTb hcol hcol0 hcolb
  have hJ : IsClosedEmbedding J := hG.1
  have hrange := hG.range_eq_compl_open hin
  have hcl : (⋃ i, σ i '' {p | ‖p.2‖ ≤ 1})ᶜ = J '' (TopManifold.boundary 3 M')ᶜ := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : y ∈ range J := hrange ▸ fun hy' => by
        obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hy'
        exact hy (mem_iUnion.2 ⟨i, p, show ‖p.2‖ ≤ 1 from le_of_lt hp, hpy⟩)
      refine ⟨n, fun hn => hy ?_, rfl⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hbd ▸ hn)
      rw [← hφr l] at hl
      obtain ⟨x, -, hx⟩ := (hG.2.2.2.2.2.1 l).symm.subset (mem_image_of_mem J hl)
      refine mem_iUnion.2 ⟨l, (x.2, (x.1 : ℂ)), mem_closedBall_zero_iff.1 x.1.2, ?_⟩
      rw [hin l _ (mem_closedBall_zero_iff.1 x.1.2)]
      exact hx
    · rintro ⟨n, hn, rfl⟩ hy
      obtain ⟨l, x, hx, e⟩ := mem_iUnion.1 hy
      exact hn (hTb l ((hG.preimage_range l).subset ⟨_, (hin l x hx).symm.trans e⟩))
  obtain ⟨e₀⟩ := Knot.OpenTube.nonempty_homeomorph_compl_cores hσ hσd
  obtain ⟨X, h, t, ht, him⟩ := Canon.exists_closedOrientedModel_of_openTubes
    (fun y => (hYm.2.2 y).resolve_right fun ⟨_, Φ, hΦ, h0⟩ =>
      eq_empty_iff_forall_notMem.1 hYb y ⟨Φ, hΦ, h0⟩)
    hσ hσd (InstantonFloer.nonempty_rOrientation_of_homeomorph
      ((e₀.trans (Homeomorph.setCongr hcl)).trans (hJ.isEmbedding.homeomorphImage _).symm) ⟨μ⟩)
  let j₁ : M' → X.carrier := h.symm ∘ J
  have hj₁ : IsClosedEmbedding j₁ := h.symm.isClosedEmbedding.comp hJ
  let g₁ : Fin k → closedBall (0 : ℂ) 1 × Circle → X.carrier := fun l => h.symm ∘ G l
  have hG₁ : IsDehnFillingGluing j₁ g₁ (fun l => range (φ l)) fun l u => φ l (u, 1) :=
    hG.of_homeomorph_right h.symm
  have hint : ∀ l q, g₁ l q ∈ t l '' {p | ‖p.2‖ < 1} ↔ ‖(q.1 : ℂ)‖ < 1 := fun l q => by
    rw [← h.injective.mem_set_image, him]
    show h (h.symm (G l q)) ∈ _ ↔ _
    rw [h.apply_symm_apply]
    refine ⟨?_, fun hq => ⟨(q.2, (q.1 : ℂ)), hq, hin l _ hq.le⟩⟩
    rintro ⟨p, hp, e⟩
    rw [hin l p (le_of_lt hp)] at e
    rw [← (hG.2.1 l).injective e]
    exact hp
  have hrange₁ : range j₁ = (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := by
    rw [range_comp, hrange, image_compl_eq h.symm.bijective, image_iUnion]
    simp only [← him]
    refine congrArg compl (iUnion_congr fun i => ?_)
    exact Equiv.symm_image_image h.toEquiv _
  refine ⟨X, t, (range f)ᶜ, ht,
    ⟨hj₁.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange₁)⟩, ?_⟩
  -- the filling along some of the tori, inside the model
  set Z : Set X.carrier := (⋃ l ∈ (range f)ᶜ, t l '' {p | ‖p.2‖ < 1})ᶜ with hZdef
  have hjZ : ∀ n, j₁ n ∈ Z := fun n hn => by
    obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hn
    exact (hrange₁.subset ⟨n, rfl⟩) (mem_iUnion.2 ⟨l, hl⟩)
  have hgZ : ∀ i q, g₁ (f i) q ∈ Z := fun i q hn => by
    obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 hn
    have hne : f i ≠ l := fun e => hl ⟨i, e⟩
    obtain ⟨p, hp, e⟩ : ∃ p, ‖p.2‖ < 1 ∧ σ l p = G (f i) q := by
      have := mem_image_of_mem h hl'
      rw [him, show h (g₁ (f i) q) = G (f i) q from h.apply_symm_apply _] at this
      exact this
    rw [hin l p hp.le] at e
    exact disjoint_left.1 (hG.2.2.1 _ _ hne) ⟨q, rfl⟩ ⟨_, e⟩
  let j₂ : M' → Z := codRestrict j₁ Z hjZ
  let g₂ : ι → closedBall (0 : ℂ) 1 × Circle → Z := fun i => codRestrict (g₁ (f i)) Z (hgZ i)
  have hfill : IsDehnFillingGluing j₂ g₂ tori slope := by
    obtain ⟨hje, hge, hdis, hcov, hmeet, hbdy, hmer⟩ := hG₁
    refine ⟨(hje.continuous.subtype_mk hjZ).isClosedEmbedding
      (fun a b e => hje.injective (congrArg Subtype.val e)),
      fun i => ((hge (f i)).continuous.subtype_mk (hgZ i)).isClosedEmbedding
        (fun a b e => (hge (f i)).injective (congrArg Subtype.val e)),
      fun i i' hii => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => Subtype.ext ?_⟩
    · refine disjoint_left.2 ?_
      rintro z ⟨a, rfl⟩ ⟨b, e⟩
      exact disjoint_left.1 (hdis _ _ (hfinj.ne hii)) ⟨a, rfl⟩ ⟨b, congrArg Subtype.val e⟩
    · refine eq_univ_of_forall fun ⟨z, hz⟩ => ?_
      rcases (hcov.symm ▸ mem_univ z : z ∈ range j₁ ∪ ⋃ l, range (g₁ l)) with ⟨n, rfl⟩ | hz'
      · exact .inl ⟨n, rfl⟩
      obtain ⟨l, q, rfl⟩ := mem_iUnion.1 hz'
      by_cases hl : l ∈ range f
      · obtain ⟨i, rfl⟩ := hl
        exact .inr (mem_iUnion.2 ⟨i, q, rfl⟩)
      have hq : ‖(q.1 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 q.1.2)
        (not_lt.1 fun hlt => hz (mem_iUnion₂.2 ⟨l, hl, (hint l q).2 hlt⟩))
      obtain ⟨n, -, hn⟩ := (hbdy l).subset (mem_image_of_mem _ hq)
      exact .inl ⟨n, Subtype.ext hn⟩
    all_goals have hTi : range (φ (f i)) = tori i := by rw [hφf, hψr]
    · have hm : range j₁ ∩ range (g₁ (f i)) = j₁ '' range (φ (f i)) := hmeet (f i)
      rw [hTi] at hm
      ext ⟨z, hz⟩
      refine ⟨fun ⟨⟨n, hn⟩, ⟨q, hq⟩⟩ => ?_, ?_⟩
      · obtain ⟨n', hn', e⟩ :=
          hm.subset ⟨⟨n, congrArg Subtype.val hn⟩, ⟨q, congrArg Subtype.val hq⟩⟩
        exact ⟨n', hn', Subtype.ext e⟩
      · rintro ⟨n, hn, e⟩
        obtain ⟨-, q, hq⟩ := hm.symm.subset (mem_image_of_mem j₁ hn)
        exact ⟨⟨n, e⟩, ⟨q, Subtype.ext (hq.trans (congrArg Subtype.val e))⟩⟩
    · have hb : g₁ (f i) '' _ = j₁ '' range (φ (f i)) := hbdy (f i)
      rw [hTi] at hb
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨q, hq, e⟩
        obtain ⟨n, hn, e'⟩ := hb.subset (mem_image_of_mem _ hq)
        exact ⟨n, hn, Subtype.ext (e'.trans (congrArg Subtype.val e))⟩
      · rintro ⟨n, hn, e⟩
        obtain ⟨q, hq, e'⟩ := hb.symm.subset (mem_image_of_mem j₁ hn)
        exact ⟨q, hq, Subtype.ext (e'.trans (congrArg Subtype.val e))⟩
    · show g₁ (f i) _ = j₁ (slope i u)
      rw [hmer]
      show j₁ (φ (f i) (u, 1)) = _
      rw [hφf, hψs]
  obtain ⟨e, -⟩ := hg.exists_homeomorph hfill
  exact ⟨e⟩

end Manifold3

end
