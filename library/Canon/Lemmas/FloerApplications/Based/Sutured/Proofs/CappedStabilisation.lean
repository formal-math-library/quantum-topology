/-
Cappings of split stabilisations of balanced diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.SplitPair
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.FloerApplications.Sutured.SplitStabilisation
import Canon.Lemmas.Sutured.CappedDiagram.Data

/-!
# Cappings of split stabilisations

On a capped diagram the region of the basepoint holds the cap, and its points in the old surface
are the outer points, when a compact part of the open piece holds all others.  So when two
balanced diagrams form a split stabilisation with a relatively compact new piece, cappings of the
two around large sets form a split stabilisation of based diagrams: outside the cores only the
caps and outer points are left, and these are in the regions of the basepoints.

## Main results

* `FarFloer.Based.map_mem_baseRegion_iff`: the base region of a capped diagram.
* `FarFloer.Based.exists_capped_splitStabilisation`: the capped split stabilisation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} (C : D.Capping K)
  (hs : 0 < D.size)

/-- The base region of a capped diagram is the component of the basepoint off the images of the
circles. -/
theorem baseRegion_cappedDiagram : (cappedDiagram C hs).baseRegion =
    connectedComponentIn (C.map '' (circleSet D.lower ∪ circleSet D.upper))ᶜ C.base := by
  have hoff : offCurves (range ∘ C.lower) (range ∘ C.upper) =
      (C.map '' (circleSet D.lower ∪ circleSet D.upper))ᶜ := by
    simp [offCurves, curveUnion, circleSet, BalancedDiagram.Capping.lower,
      BalancedDiagram.Capping.upper, range_comp, image_union, image_iUnion]
  rw [(cappedDiagram C hs).baseRegion_eq rfl 0, ← hoff]
  rfl

/-- The circles lie in the open piece. -/
theorem circles_subset_source : circleSet D.lower ∪ circleSet D.upper ⊆ C.map.source :=
  union_subset (iUnion_subset C.lower_mem_source) (iUnion_subset C.upper_mem_source)

/-- The cap is in the base region. -/
theorem mem_baseRegion_of_notMem_target {p : C.Closed} (hp : p ∉ C.map.target) :
    p ∈ (cappedDiagram C hs).baseRegion := by
  rw [baseRegion_cappedDiagram]
  refine C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn C.base_notMem
    (fun q hq => ?_) hp
  rintro ⟨r, hr, rfl⟩
  exact hq (C.map.map_source (circles_subset_source C hr))

/-- **The base region in the old surface** consists of the outer points, when a compact part of
the open piece holds all others. -/
theorem map_mem_baseRegion_iff {K₀ : Set D.Surface} (hK₀ : IsCompact K₀)
    (hK₀s : K₀ ⊆ C.map.source) (hout : K₀ᶜ ⊆ D.outerRegions) {p : D.Surface}
    (hp : p ∈ C.map.source) :
    C.map p ∈ (cappedDiagram C hs).baseRegion ↔ p ∈ D.outerRegions := by
  have : T2Space D.Surface := D.t2Space_surface
  have : Nonempty D.Surface := ⟨p⟩
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set T := circleSet D.lower ∪ circleSet D.upper with hT
  have hTc : IsCompact T := (D.isCompact_iUnion_range D.isCurveFamily_lower).union
    (D.isCompact_iUnion_range D.isCurveFamily_upper)
  have hTs : T ⊆ C.map.source := circles_subset_source C
  rw [baseRegion_cappedDiagram]
  constructor
  · intro hb
    have hpT : p ∉ T := fun hpT => connectedComponentIn_subset _ _ hb (mem_image_of_mem _ hpT)
    by_contra hpo
    set R := connectedComponentIn Tᶜ p
    have hRK : R ⊆ K₀ := fun r hr => by_contra fun hrK => hpo <| by
      obtain ⟨-, hr'⟩ := hout hrK
      exact ⟨hpT, by rwa [connectedComponentIn_eq hr]⟩
    have hcl : closure R ⊆ C.map.source :=
      (closure_minimal hRK hK₀.isClosed).trans hK₀s
    have hclc : IsCompact (C.map '' closure R) :=
      (hK₀.of_isClosed_subset isClosed_closure
        (closure_minimal hRK hK₀.isClosed)).image_of_continuousOn (C.map.continuousOn.mono hcl)
    have hRo : IsOpen (C.map '' R) := C.map.isOpen_image_of_subset_source
      hTc.isClosed.isOpen_compl.connectedComponentIn (subset_closure.trans hcl)
    have hrel : ∀ r ∈ closure R, r ∉ T → r ∈ R := fun r hr hrT =>
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert r R)
        (insert_subset hr subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ (mem_connectedComponentIn hpT))
          (insert_subset hrT (connectedComponentIn_subset _ _)) (mem_insert _ _)
    set Y := connectedComponentIn (C.map '' T)ᶜ C.base
    have hY : Y ⊆ C.map '' R := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hRo
        hclc.isClosed.isOpen_compl ?_ (fun x hx => ?_)
        ⟨C.map p, hb, mem_image_of_mem _ (mem_connectedComponentIn hpT)⟩
      · exact disjoint_left.2 fun x hx hx' => hx' (image_mono subset_closure hx)
      · by_cases hx' : x ∈ C.map '' closure R
        · obtain ⟨r, hr, rfl⟩ := hx'
          exact Or.inl (mem_image_of_mem _ (hrel r hr fun hrT =>
            connectedComponentIn_subset _ _ hx (mem_image_of_mem _ hrT)))
        · exact Or.inr hx'
    obtain ⟨r, hr, hrb⟩ := hY (mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨_, hb⟩))
    exact C.base_notMem (hrb ▸ C.map.map_source (hcl (subset_closure hr)))
  · intro hpo
    obtain ⟨q, hq, hpq⟩ := C.exists_notMem_source_of_mem_outerRegions hpo
    rw [← BalancedDiagram.circleSet_union_eq (D := D)] at hpq
    have hR : ¬ connectedComponentIn Tᶜ p ⊆ C.map.source := fun hsub => hq (hsub
      (connectedComponentIn_eq hpq ▸
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨p, hpq⟩)))
    have hb := C.isCapOff.subset_connectedComponentIn hTc hTs hp hpo.1 hR C.base_notMem
    rw [← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn fun ⟨r, hr, he⟩ => hpo.1 (C.map.injOn (hTs hr) hp he ▸ hr)

omit hs

/-- **Cappings of a split stabilisation.**  A split stabilisation with a relatively compact piece
has cappings around any compact sets that form a split stabilisation of based diagrams. -/
theorem exists_capped_splitStabilisation {D D' : BalancedDiagram γ} [Nonempty D.Surface]
    [Nonempty D'.Surface] {e : OpenPartialHomeomorph D.Surface D'.Surface} {W : Set D'.Surface}
    {σ τ : Option (Fin D.size) ≃ Fin D'.size} {c : D'.Surface}
    (h : FarFloer.Sutured.IsSplitStabilisation D D' e W σ τ c) (hW : IsCompact (closure W))
    {K : Set D.Surface} (hK : IsCompact K) {K₁ : Set D'.Surface} (hK₁ : IsCompact K₁)
    (hs : 0 < D.size) (hs' : 0 < D'.size) :
    ∃ (C : D.Capping K) (C' : D'.Capping K₁) (f : OpenPartialHomeomorph C.Closed C'.Closed)
      (W' : Set C'.Closed) (c' : C'.Closed) (K' : Set C.Closed),
      IsSplitStabilisation (cappedDiagram C hs) (cappedDiagram C' hs') f W' σ τ c' K' := by
  have : T2Space D.Surface := D.t2Space_surface
  have : T2Space D'.Surface := D'.t2Space_surface
  obtain ⟨K₀, hK₀, hK₀e, hK₀i, hK₀out, -⟩ := h.exists_core
  have hK₀' : IsCompact (e '' K₀) := hK₀.image_of_continuousOn (e.continuousOn.mono hK₀e)
  obtain ⟨E⟩ := D.exists_capping (hK.union hK₀)
  obtain ⟨E'⟩ := D'.exists_capping (hK₁.union (hK₀'.union hW))
  let C : D.Capping K := cappingOfSubset E subset_union_left
  let C' : D'.Capping K₁ := cappingOfSubset E' subset_union_left
  have hKs : K₀ ⊆ C.map.source := subset_union_right.trans E.subset_source
  have hKs' : e '' K₀ ⊆ C'.map.source :=
    (subset_union_left.trans subset_union_right).trans E'.subset_source
  have hWs : W ⊆ C'.map.source :=
    (subset_closure.trans (subset_union_right.trans subset_union_right)).trans E'.subset_source
  have hKs'' : e '' K₀ ∪ closure W ⊆ C'.map.source :=
    (subset_union_right (s := K₁)).trans E'.subset_source
  have hout' : (e '' K₀ ∪ closure W)ᶜ ⊆ D'.outerRegions := fun q hq => by
    by_cases ht : q ∈ e.target
    · rw [← e.right_inv ht, h.mem_outer_iff _ (e.map_target ht)]
      exact hK₀out fun hk => hq (Or.inl ⟨_, hk, e.right_inv ht⟩)
    · exact h.outer_of_notMem q fun hh => hh.elim ht fun hW => hq (Or.inr (subset_closure hW))
  have hbase : ∀ {p}, p ∈ C.map.source → _ := fun {p} hp =>
    map_mem_baseRegion_iff C hs hK₀ hKs hK₀out (p := p) hp
  have hbase' : ∀ {p}, p ∈ C'.map.source → _ := fun {p} hp =>
    map_mem_baseRegion_iff C' hs' (hK₀'.union hW) hKs'' hout' (p := p) hp
  set f := C.map.symm.trans (e.trans C'.map) with hfdef
  have hsrc : ∀ {p : C.Closed}, p ∈ f.source →
      p ∈ C.map.target ∧ C.map.symm p ∈ e.source ∧ e (C.map.symm p) ∈ C'.map.source :=
    fun {p} hp => by simpa [f] using hp
  have hmap : ∀ {r : D.Surface}, r ∈ C.map.source → f (C.map r) = C'.map (e r) := fun {r} hr => by
    simp [f, C.map.left_inv hr]
  have hmem : ∀ {r : D.Surface}, r ∈ C.map.source → r ∈ e.source → e r ∈ C'.map.source →
      C.map r ∈ f.source := fun {r} h1 h2 h3 => by
    simp [f, C.map.left_inv h1, C.map.map_source h1, h2, h3]
  have htarget : ∀ {q : C'.Closed}, q ∈ f.target →
      ∃ r ∈ e.target, r ∈ C'.map.source ∧ C'.map r = q := fun {q} hq => by
    obtain ⟨p, hp, rfl⟩ := f.image_source_eq_target.symm.subset hq
    obtain ⟨hp1, hp2, hp3⟩ := hsrc hp
    exact ⟨_, e.map_source hp2, hp3, by simp [f]⟩
  have hold : ∀ {a : Circle → D.Surface} {b : Circle → D'.Surface}, range a ⊆ interior K₀ →
      e '' range a = range b → f '' range (C.map ∘ a) = range (C'.map ∘ b) := fun {a b} ha hb => by
    rw [range_comp, range_comp, ← hb, image_image, image_image]
    exact image_congr fun r hr => hmap (hKs (interior_subset (ha hr)))
  have hcl : ∀ k, range (D.lower k) ⊆ interior K₀ := fun k =>
    ((subset_iUnion (fun j => range (D.lower j)) k).trans subset_union_left).trans hK₀i
  have hcu : ∀ k, range (D.upper k) ⊆ interior K₀ := fun k =>
    ((subset_iUnion (fun j => range (D.upper j)) k).trans subset_union_right).trans hK₀i
  set N := range (D'.lower (σ none)) ∪ range (D'.upper (τ none))
  have hNW : N ⊆ W := union_subset h.lower_new h.upper_new
  have hN : range (C'.map ∘ D'.lower (σ none)) ∪ range (C'.map ∘ D'.upper (τ none)) =
      C'.map '' N := by rw [range_comp, range_comp, image_union]
  have hdiff : C'.map '' W \ C'.map '' N = C'.map '' (W \ N) :=
    ((C'.map.injOn.mono hWs).image_sdiff_subset hNW).symm
  obtain ⟨φ, hφ⟩ := h.exists_crossingCoord
  have hcW : c ∈ W := h.lower_new (h.inter_eq.symm.subset rfl).1
  refine ⟨C, C', f, C'.map '' W, C'.map c, C.map '' K₀,
    { k_eq := rfl
      k_eq' := rfl
      contMDiffOn := ?_
      contMDiffOn_symm := ?_
      disjoint := ?_
      isOpen := C'.map.isOpen_image_of_subset_source h.isOpen hWs
      lower_old := fun k => hold (hcl k) (h.lower_old k).2
      upper_old := fun k => hold (hcu k) (h.upper_old k).2
      lower_new := ?_
      upper_new := ?_
      inter_eq := ?_
      interior_eq := ?_
      isPreconnected := ?_
      not_subset_compact := ?_
      exists_crossingCoord := ⟨C'.map.symm.trans φ, ?_⟩
      isCompact := hK₀.image_of_continuousOn (C.map.continuousOn.mono hKs)
      subset_source := ?_
      circles_subset := ?_
      base_of_notMem := fun p hp => ?_
      base_of_notMem' := fun p hp => ?_
      base_iff := fun p hp => ?_ }⟩
  · refine (C'.contMDiffOn_omega.1.comp
      (h.contMDiffOn.comp (C.contMDiffOn_omega.2.mono fun p hp => (hsrc hp).1) fun p hp =>
        (hsrc hp).2.1) fun p hp => (hsrc hp).2.2).congr fun p hp => ?_
    simp [f]
  · have hsymm : ∀ {p : C'.Closed}, p ∈ f.target →
        p ∈ C'.map.target ∧ C'.map.symm p ∈ e.target ∧ e.symm (C'.map.symm p) ∈ C.map.source :=
      fun {p} hp => by simpa [f, and_assoc] using hp
    refine (C.contMDiffOn_omega.1.comp
      (h.contMDiffOn_symm.comp (C'.contMDiffOn_omega.2.mono fun p hp => (hsymm hp).1) fun p hp =>
        (hsymm hp).2.1) fun p hp => (hsymm hp).2.2).congr fun p hp => ?_
    simp [f]
  · refine disjoint_left.2 fun q hq hqW => ?_
    obtain ⟨r, hr, hrs, rfl⟩ := htarget hq
    obtain ⟨r', hr', he⟩ := hqW
    exact disjoint_left.1 h.disjoint hr (C'.map.injOn (hWs hr') hrs he ▸ hr')
  · show range (C'.map ∘ D'.lower (σ none)) ⊆ _
    rw [range_comp]
    exact image_mono h.lower_new
  · show range (C'.map ∘ D'.upper (τ none)) ⊆ _
    rw [range_comp]
    exact image_mono h.upper_new
  · show range (C'.map ∘ D'.lower (σ none)) ∩ range (C'.map ∘ D'.upper (τ none)) = _
    rw [range_comp, range_comp, ← C'.map.injOn.image_inter (h.lower_new.trans hWs)
      (h.upper_new.trans hWs), h.inter_eq, image_singleton]
  · show interior (range (C'.map ∘ D'.lower (σ none)) ∪ range (C'.map ∘ D'.upper (τ none))) = ∅
    rw [hN, eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨r, hr, rfl⟩ := interior_subset hq
    have hopen := C'.map.continuousOn.isOpen_inter_preimage C'.map.open_source
      (isOpen_interior (s := C'.map '' N))
    have hsub : C'.map.source ∩ C'.map ⁻¹' interior (C'.map '' N) ⊆ N := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := interior_subset hx.2
      exact C'.map.injOn (hWs (hNW hy)) hx.1 hxy ▸ hy
    have := interior_maximal hsub hopen ⟨hWs (hNW hr), hq⟩
    rwa [h.interior_eq] at this
  · show IsPreconnected (C'.map '' W \
      (range (C'.map ∘ D'.lower (σ none)) ∪ range (C'.map ∘ D'.upper (τ none))))
    rw [hN, hdiff]
    exact h.isPreconnected.image _ (C'.map.continuousOn.mono (sdiff_subset.trans hWs))
  · show ∀ Z ⊆ C'.map '' W, IsCompact Z → ¬ C'.map '' W \
      (range (C'.map ∘ D'.lower (σ none)) ∪ range (C'.map ∘ D'.upper (τ none))) ⊆ Z
    rw [hN, hdiff]
    intro Z hZ hZc hsub
    have hZt : Z ⊆ C'.map.target := hZ.trans (image_subset_iff.2 fun x hx =>
      C'.map.map_source (hWs hx))
    refine h.not_subset_compact (C'.map.symm '' Z) ?_
      (hZc.image_of_continuousOn (C'.map.continuousOn_symm.mono hZt)) fun x hx =>
        ⟨C'.map x, hsub (mem_image_of_mem _ hx), C'.map.left_inv (hWs hx.1)⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hZ hz
    rwa [C'.map.left_inv (hWs hx)]
  · have hsub : ∀ {z}, z ∈ (C'.map.symm.trans φ).source →
        z ∈ C'.map.target ∧ C'.map.symm z ∈ φ.source := fun {z} hz => by simpa using hz
    have hiff : ∀ {S : Set D'.Surface}, S ⊆ W → ∀ {z}, z ∈ C'.map.target →
        (z ∈ C'.map '' S ↔ C'.map.symm z ∈ S) := fun hS z hz =>
      ⟨fun ⟨x, hx, he⟩ => by rw [← he, C'.map.left_inv (hWs (hS hx))]; exact hx,
        fun hx => ⟨_, hx, C'.map.right_inv hz⟩⟩
    exact
      { mem_source := by
          simp [C'.map.map_source (hWs hcW), C'.map.left_inv (hWs hcW), hφ.mem_source]
        apply_self := by simp [C'.map.left_inv (hWs hcW), hφ.apply_self]
        source_subset := fun z hz =>
          (hiff le_rfl (hsub hz).1).2 (hφ.source_subset (hsub hz).2)
        contMDiffOn := hφ.contMDiffOn.comp (C'.contMDiffOn_omega.2.mono fun z hz => (hsub hz).1)
          fun z hz => (hsub hz).2
        contMDiffOn_symm := C'.contMDiffOn_omega.1.comp
          (hφ.contMDiffOn_symm.mono fun z hz => hz.1) fun z hz =>
            hWs (hφ.source_subset (φ.map_target hz.1))
        mem_left_iff := fun z hz => by
          show z ∈ range (C'.map ∘ D'.lower (σ none)) ↔ _
          rw [range_comp, hiff h.lower_new (hsub hz).1]
          exact hφ.mem_left_iff _ (hsub hz).2
        mem_right_iff := fun z hz => by
          show z ∈ range (C'.map ∘ D'.upper (τ none)) ↔ _
          rw [range_comp, hiff h.upper_new (hsub hz).1]
          exact hφ.mem_right_iff _ (hsub hz).2 }
  · rintro _ ⟨r, hr, rfl⟩
    exact hmem (hKs hr) (hK₀e hr) (hKs' (mem_image_of_mem _ hr))
  · have hsub : C.map '' (circleSet D.lower ∪ circleSet D.upper) ⊆ interior (C.map '' K₀) :=
      (image_mono hK₀i).trans (interior_maximal (image_mono interior_subset)
        (C.map.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKs)))
    simpa [circleSet, BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp,
      image_union, image_iUnion] using hsub
  · by_cases ht : p ∈ C.map.target
    · rw [← C.map.right_inv ht, hbase (C.map.map_target ht)]
      exact hK₀out fun hk => hp ⟨_, hk, C.map.right_inv ht⟩
    · exact mem_baseRegion_of_notMem_target C hs ht
  · by_cases ht : p ∈ C'.map.target
    · set q := C'.map.symm p with hq
      have hqs : q ∈ C'.map.source := C'.map.map_target ht
      have hqp : C'.map q = p := C'.map.right_inv ht
      rw [← hqp, hbase' hqs]
      by_cases hqe : q ∈ e.target
      · rw [← e.right_inv hqe, h.mem_outer_iff _ (e.map_target hqe)]
        refine hK₀out fun hk => hp (Or.inl ?_)
        rw [← hqp, ← e.right_inv hqe, ← hmap (hKs hk)]
        exact f.map_source (hmem (hKs hk) (e.map_target hqe) (by rwa [e.right_inv hqe]))
      · exact h.outer_of_notMem q fun hh => hh.elim hqe fun hw => hp (Or.inr ⟨q, hw, hqp⟩)
    · exact mem_baseRegion_of_notMem_target C' hs' ht
  · obtain ⟨hpt, hpe, hpe'⟩ := hsrc hp
    have hf : f p = C'.map (e (C.map.symm p)) := by simp [f]
    rw [hf, hbase' hpe', h.mem_outer_iff _ hpe, ← hbase (C.map.map_target hpt),
      C.map.right_inv hpt]

end FarFloer.Based

end
