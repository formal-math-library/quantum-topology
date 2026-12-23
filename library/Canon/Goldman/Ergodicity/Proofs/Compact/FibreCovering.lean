/-
Fibres whose components form a covering of a simply connected space.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Descent
import Mathlib.Topology.Homotopy.Lifting

/-!
# Connected fibres from locally connected fibres

Let `f` be a continuous map from a compact connected space to a simply connected space such that
every point of the target has an open neighbourhood `O` of which every component of the preimage
meets each fibre over `O` in one connected set.  The components of the fibres then form a covering
of the target with connected total space, so they are the fibres: each fibre is connected.

The hypothesis holds when the fibre in a component is the zero set of a function without traps
(`isConnected_setOf_eq_zero`).

## Main results

* `Goldman.CompactErgodicity.isConnected_connectedComponentIn_inter_preimage`: one component.
* `Goldman.CompactErgodicity.isConnected_preimage_of_forall_component`: all fibres are connected.
-/

open Set Filter
open scoped Topology

namespace Goldman.CompactErgodicity

variable {M D : Type*} [TopologicalSpace M] [TopologicalSpace D]

omit [TopologicalSpace D] in
/-- A component of an open set meets in a connected set the zero set of a function with compact
sublevels in the open set and connected small traces of strict sublevels. -/
theorem isConnected_connectedComponentIn_inter_preimage [T2Space M] [LocallyConnectedSpace M]
    {f : M → D} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) {y : D} {h : M → ℝ}
    (hh : ContinuousOn h U) (h0 : ∀ z ∈ U, 0 ≤ h z) (hzero : ∀ z ∈ U, h z = 0 ↔ f z = y)
    (hc : ∀ c, IsCompact {z ∈ U | h z ≤ c})
    (hloc : ∀ z ∈ U, 0 < h z → ∀ O ∈ 𝓝 z, ∃ W ∈ 𝓝 z,
      W ⊆ O ∧ IsConnected (W ∩ {z' | h z' < h z})) :
    IsConnected (connectedComponentIn U x ∩ f ⁻¹' {y}) := by
  set C := connectedComponentIn U x
  have hCU : C ⊆ U := connectedComponentIn_subset U x
  have hC : IsOpen C := hU.connectedComponentIn
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have := hC.locallyConnectedSpace
  have : PreconnectedSpace C := Subtype.preconnectedSpace hCc
  have : Nonempty C := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
  have hcl : ∀ z ∈ closure C, z ∈ U → z ∈ C := fun z hz hzU => by
    obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hz _ hU.connectedComponentIn
      (mem_connectedComponentIn hzU)
    rw [show C = connectedComponentIn U x from rfl, connectedComponentIn_eq hwC,
      ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzU
  have htr : ∀ (z : C) (W : Set M), W ⊆ C →
      Subtype.val '' (Subtype.val ⁻¹' W ∩ {z' : C | h z' < h z}) = W ∩ {z' | h z' < h z} :=
    fun z W hW => by
      rw [show {z' : C | h z' < h z} = Subtype.val ⁻¹' {z' | h z' < h z} from rfl, ← preimage_inter,
        Subtype.image_preimage_coe, inter_eq_right.2 (inter_subset_left.trans hW)]
  have key := isConnected_setOf_eq_zero (h := fun z : C => h z)
    (continuousOn_iff_continuous_domRestrict.1 (hh.mono hCU)) (fun z => h0 z (hCU z.2))
    (fun c => ?_) (fun z hz => ?_) (fun z hz => ?_)
  · have himg : C ∩ f ⁻¹' {y} = Subtype.val '' {z : C | h z = 0} := by
      ext z
      constructor
      · exact fun hz => ⟨⟨z, hz.1⟩, (hzero z (hCU hz.1)).2 hz.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, (hzero _ (hCU w.2)).1 hw⟩
    rw [himg]
    exact key.image _ continuous_subtype_val.continuousOn
  · rw [Subtype.isCompact_iff]
    have hsub : Subtype.val '' {z : C | h z ≤ c} ⊆ {z ∈ U | h z ≤ c} :=
      image_subset_iff.2 fun z hz => ⟨hCU z.2, hz⟩
    refine (hc c).of_isClosed_subset (closure_eq_iff_isClosed.1 (subset_antisymm ?_ subset_closure))
      hsub
    intro z hz
    have hzK : z ∈ {z ∈ U | h z ≤ c} := closure_minimal hsub (hc c).isClosed hz
    have hzC : z ∈ C := hcl z (closure_mono (image_subset_iff.2 fun w _ => w.2) hz) hzK.1
    exact ⟨⟨z, hzC⟩, hzK.2, rfl⟩
  · rw [closure_subtype, mem_closure_iff]
    intro N hN hzN
    obtain ⟨W, -, hWN, ⟨w, hwW, hw⟩, -⟩ := hloc z (hCU z.2) hz _
      (inter_mem (hN.mem_nhds hzN) (hC.mem_nhds z.2))
    have hwC : w ∈ C := (hWN hwW).2
    exact ⟨w, (hWN hwW).1, ⟨w, hwC⟩, hw, rfl⟩
  · obtain ⟨W, hW, hWC, hWc⟩ := hloc z (hCU z.2) hz _ (hC.mem_nhds z.2)
    refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, htr z W hWC]
    exact hWc.isPreconnected

/-- **Connected fibres.**  If over an open neighbourhood of each point each component of the
preimage meets each fibre in a connected set, then over a simply connected target all fibres of a
map of a compact connected space are connected. -/
theorem isConnected_preimage_of_forall_component [CompactSpace M] [ConnectedSpace M]
    [LocallyConnectedSpace M] [T2Space D] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    {f : M → D} (hf : Continuous f)
    (hloc : ∀ d, ∃ O : Set D, IsOpen O ∧ d ∈ O ∧ ∀ x, f x ∈ O → ∀ y ∈ O,
      IsConnected (connectedComponentIn (f ⁻¹' O) x ∩ f ⁻¹' {y})) (d : D) :
    IsConnected (f ⁻¹' {d}) := by
  let s : Setoid M := ⟨fun a b => f a = f b ∧ b ∈ connectedComponentIn (f ⁻¹' {f a}) a,
    fun a => ⟨rfl, mem_connectedComponentIn rfl⟩,
    fun {a b} h => ⟨h.1.symm, by
      rw [← h.1, ← connectedComponentIn_eq h.2]
      exact mem_connectedComponentIn rfl⟩,
    fun {a b c} h h' => ⟨h.1.trans h'.1, by
      rw [connectedComponentIn_eq h.2]
      exact h.1 ▸ h'.2⟩⟩
  let π : M → Quotient s := Quotient.mk s
  have hπ : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  let p : Quotient s → D := Quotient.lift f fun a b h => h.1
  have hp : Continuous p := hf.quotient_lift _
  -- the sheets
  have hclass : ∀ {O : Set D} {x a : M}, a ∈ connectedComponentIn (f ⁻¹' O) x → ∀ {b},
      π a = π b → b ∈ connectedComponentIn (f ⁻¹' O) x := by
    intro O x a ha b hab
    obtain ⟨h1, h2⟩ := Quotient.exact hab
    rw [connectedComponentIn_eq ha]
    exact connectedComponentIn_mono a
      (preimage_mono (f := f) (singleton_subset_iff.2 (connectedComponentIn_subset (f ⁻¹' O) x ha)))
      h2
  have hsheet : ∀ {O : Set D}, IsOpen O → ∀ x, f x ∈ O →
      π ⁻¹' (π '' connectedComponentIn (f ⁻¹' O) x) = connectedComponentIn (f ⁻¹' O) x := by
    intro O hO x hx
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro b ⟨a, ha, hab⟩
    exact hclass ha hab
  have hopen : ∀ {O : Set D}, IsOpen O → ∀ x, f x ∈ O →
      IsOpen (π '' connectedComponentIn (f ⁻¹' O) x) := fun hO x hx => by
    rw [← hπ.isOpen_preimage, hsheet hO x hx]
    exact (hO.preimage hf).connectedComponentIn
  have hinj : ∀ {O : Set D}, (∀ x, f x ∈ O → ∀ y ∈ O,
      IsConnected (connectedComponentIn (f ⁻¹' O) x ∩ f ⁻¹' {y})) → ∀ x, f x ∈ O →
      InjOn p (π '' connectedComponentIn (f ⁻¹' O) x) := by
    rintro O hO x hx _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ (hab : f a = f b)
    have haO : f a ∈ O := connectedComponentIn_subset (f ⁻¹' O) x ha
    exact Quotient.sound ⟨hab, (hO x hx (f a) haO).isPreconnected.subset_connectedComponentIn
      ⟨ha, rfl⟩ inter_subset_right ⟨hb, hab.symm⟩⟩
  have : CompactSpace (Quotient s) := Quotient.compactSpace
  have : T2Space (Quotient s) := by
    refine ⟨fun q q' hne => ?_⟩
    rcases ne_or_eq (p q) (p q') with hpq | hpq
    · obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := t2_separation hpq
      exact ⟨p ⁻¹' A, p ⁻¹' B, hA.preimage hp, hB.preimage hp, hqA, hqB, hAB.preimage p⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q'
    obtain ⟨O, hO, haO, hOc⟩ := hloc (f a)
    have hbO : f b ∈ O := (show f a = f b from hpq) ▸ haO
    refine ⟨π '' connectedComponentIn (f ⁻¹' O) a, π '' connectedComponentIn (f ⁻¹' O) b,
      hopen hO a haO, hopen hO b hbO, ⟨a, mem_connectedComponentIn haO, rfl⟩,
      ⟨b, mem_connectedComponentIn hbO, rfl⟩, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', hab⟩
    have hb'' := hclass hb' hab
    refine hne (hinj hOc a haO ⟨a, mem_connectedComponentIn haO, rfl⟩ ⟨b, ?_, rfl⟩ hpq)
    rw [connectedComponentIn_eq ha', ← connectedComponentIn_eq hb'']
    exact mem_connectedComponentIn hbO
  have hlh : IsLocalHomeomorph p := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨O, hO, haO, hOc⟩ := hloc (f a)
    set C := connectedComponentIn (f ⁻¹' O) a
    have hV : IsOpen (π '' C) := hopen hO a haO
    refine ⟨π '' C, hV.mem_nhds ⟨a, mem_connectedComponentIn haO, rfl⟩,
      .of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
        (fun z w h => Subtype.ext (hinj hOc a haO z.2 w.2 h)) fun W hW => ?_⟩
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    have himg : (π '' C).domRestrict p '' (Subtype.val ⁻¹' W') =
        O \ p '' (closure (π '' C) \ W') := by
      ext y
      constructor
      · rintro ⟨⟨_, c, hc, rfl⟩, hcW, rfl⟩
        refine ⟨connectedComponentIn_subset (f ⁻¹' O) a hc, ?_⟩
        rintro ⟨q, ⟨hq, hqW⟩, hqy⟩
        obtain ⟨b, rfl⟩ := Quotient.exists_rep q
        have hbO : f b ∈ O := (show f b = f c from hqy) ▸ connectedComponentIn_subset (f ⁻¹' O) a hc
        -- a point of the closure of a sheet over `O` is in the sheet
        obtain ⟨_, ⟨b', hb', rfl⟩, a', ha', hab⟩ := mem_closure_iff.1 hq _ (hopen hO b hbO)
          ⟨b, mem_connectedComponentIn hbO, rfl⟩
        have ha'' := hclass hb' hab.symm
        have hb : b ∈ C := by
          rw [show C = connectedComponentIn (f ⁻¹' O) a from rfl, connectedComponentIn_eq ha',
            ← connectedComponentIn_eq ha'']
          exact mem_connectedComponentIn hbO
        have heq : π b = π c := hinj hOc a haO ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ hqy
        exact hqW (show π b ∈ W' from heq.symm ▸ hcW)
      · rintro ⟨hy, hn⟩
        obtain ⟨c, hcC, hcy⟩ := (hOc a haO y hy).nonempty
        refine ⟨⟨π c, c, hcC, rfl⟩, ?_, hcy⟩
        by_contra hcW
        exact hn ⟨π c, ⟨subset_closure ⟨c, hcC, rfl⟩, hcW⟩, hcy⟩
    rw [himg]
    exact hO.sdiff ((isClosed_closure.sdiff hW').isCompact.image hp).isClosed
  have hcov : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.1 hlh
  -- a section, so that the covering has one sheet
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨σ, ⟨hσ₀, hσ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) (f x₀)
    (π x₀) rfl
  have hpσ : ∀ y, p (σ y) = y := congrFun hσ
  have hid : σ ∘ p = id := hcov.eq_of_comp_eq (σ.continuous.comp hp) continuous_id
    (funext fun q => hpσ (p q)) (π x₀) hσ₀
  obtain ⟨O, hO, hdO, hOc⟩ := hloc d
  obtain ⟨q, hq⟩ : ∃ q, p q = d := ⟨σ d, hpσ d⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  replace hq : f a = d := hq
  have : f ⁻¹' {d} = connectedComponentIn (f ⁻¹' {d}) a := by
    refine subset_antisymm (fun b hb => ?_) (connectedComponentIn_subset _ _)
    have : π a = π b := (congrFun hid (π a)).symm.trans
      ((congrArg σ (hq.trans hb.out.symm)).trans (congrFun hid (π b)))
    exact hq ▸ (Quotient.exact this).2
  rw [this]
  exact isConnected_connectedComponentIn_iff.2 hq

end Goldman.CompactErgodicity
