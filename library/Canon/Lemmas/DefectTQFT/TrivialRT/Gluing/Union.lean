/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.RenameValid
import Canon.Lemmas.DefectTQFT.Bord.UnionValid
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCongr
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.GlueExponent

/-!
# Bordisms united along their common end

The union of two renamed decorated bordisms along their common end is glued from them; the linear
map of its glued choices is the composite of those of the parts.

## Main results

* `DefectTQFT.Prebordism.isGluing_union`: the union is glued from the parts.
* `DefectTQFT.IsGluing.stateSumMap_eq_comp`: gluing is composition of the linear maps.
* `DefectTQFT.stateSumMap_union_of`: so is uniting decorated bordisms along their common end, if
  the state sum is invariant under isomorphisms relative to the ends.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

namespace Prebordism

variable {M N P : DefectObj (trivialRTData k)} {W : Prebordism M N} {V : Prebordism N P}
  {U : Prebordism M P} {r r' : ℕ → ℕ}

/-- The union of two renamed decorated bordisms along their common end is glued from them. -/
theorem isGluing_union (hW : W.IsDecorated) (hV : V.IsDecorated)
    (hr : Set.InjOn r W.complex.vertices) (hr' : Set.InjOn r' V.complex.vertices)
    (hmid : ∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v))
    (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s)
    (hc : U.complex = (W.complex.map r).union (V.complex.map r'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap v = r (W.inMap v))
    (ho : ∀ v ∈ P.complex.vertices, U.outMap v = r' (V.outMap v)) :
    IsGluing (W.complex.map r) (V.complex.map r') U.complex M.complex N.complex P.complex
      U.inMap (r ∘ W.outMap) U.outMap := by
  have hW' := hW.map hr
  have hV' := hV.map hr'
  have meet := meetAlong_union hW.toHasEnds hV.toHasEnds hr hr' hmid hcap
  have sA : Sub (W.complex.map r) U.complex := hc ▸ Sub.union_left _ _
  have sB : Sub (V.complex.map r') U.complex := hc ▸ Sub.union_right meet.label_eq meet.orient_eq
  have hmidA : ∀ t ∈ N.complex.faces,
      (W.complex.map r).label (t.image (r ∘ W.outMap)) = N.complex.label t := hW'.label_out
  have hmidB : ∀ t ∈ N.complex.faces,
      (V.complex.map r').label (t.image (r ∘ W.outMap)) = N.complex.label t := fun t ht => by
    rw [image_congr (f := r ∘ W.outMap) (g := r' ∘ V.inMap)
      fun v hv => hmid v (mem_vertices_of_mem ht hv)]
    exact hV'.label_in t ht
  have hinj : Set.InjOn (r ∘ W.outMap) N.complex.vertices := hW'.injOn_out
  refine
    { sub_left := sA
      sub_right := sB
      cover := by rw [hc]; exact (faces_union _ _).subset
      not_isTop := fun s hA hB htop => ?_
      exists_common := hcap
      label_mid_left := hmidA
      label_mid_right := hmidB
      injOn_mid := hinj
      in_mem := fun v hv => ?_
      out_mem := fun v hv => ?_
      cone_left := hW'.cone_out
      cone_right := fun v hv => ?_
      exists_edge := fun a σ ha => exists_edge_of_surface_vertex ha }
  · obtain ⟨t, ht, rfl⟩ := hcap s hA hB
    obtain ⟨x, hx, hcard⟩ := htop
    rw [sA.label_eq _ hA, hmidA t ht] at hx
    have := N.complex.card_le hx
    rw [card_image_of_injOn (hinj.mono (coe_subset_vertices ht))] at hcard
    omega
  · rw [hi v hv]
    refine ⟨inMap_mem_vertices hW'.toHasEnds hv, fun hB => ?_⟩
    obtain ⟨a, ha, he⟩ := exists_mid_of_eq hcap (inMap_mem_vertices hW'.toHasEnds hv) hB
    exact Set.disjoint_left.1 hW'.disjoint_ends ⟨v, hv, rfl⟩ ⟨a, ha, he⟩
  · rw [ho v hv]
    refine ⟨outMap_mem_vertices hV'.toHasEnds hv, fun hA => ?_⟩
    obtain ⟨a, ha, he⟩ := exists_mid_of_eq hcap hA (outMap_mem_vertices hV'.toHasEnds hv)
    exact Set.disjoint_left.1 hV'.disjoint_ends ⟨a, ha, (hmid a ha).symm.trans he⟩ ⟨v, hv, rfl⟩
  · have h := hV'.cone_in v hv
    simp only [complex_mk, inMap_mk, Function.comp_apply, ← hmid v hv] at h ⊢
    obtain ⟨e, he⟩ := h
    exact ⟨e, he.congr (fun s hs w hw => (hmid w
      (vertices_link_subset (mem_vertices_of_mem hs hw))).symm) fun _ _ _ _ => rfl⟩

end Prebordism

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P} (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π)

/-- The linear map of the glued choices is the composite of those of the parts. -/
theorem stateSumMap_eq_comp
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' P.faces))
    (hjoin : ∀ v σ (T T' : SurfaceCell K), K.label {v} = some ⟨2, σ⟩ → v ∈ T.cell → v ∈ T'.cell →
      T.label = σ → T'.label = σ → SurfaceJoined K {v} T T')
    (dU : Decoration K fi fo μ π) (hdU : dU.1 = h.choices d d') :
    dU.stateSumMap = d'.stateSumMap ∘ₗ d.stateSumMap := by
  have := Fintype.ofFinite (ObjectColouring M)
  have := Fintype.ofFinite (ObjectColouring C)
  refine LinearMap.ext fun φ => funext fun y => ?_
  change (∑ᶠ x, dU.1.stateSum fi fo x y * φ x) =
    ∑ᶠ b, d'.1.stateSum g fo b y * ∑ᶠ x, d.1.stateSum fi g x b * φ x
  simp only [finsum_eq_sum_of_fintype, hdU, ← h.sum_stateSum_mul_eq d d' hfac hjoin, sum_mul,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun x _ => by ring

end IsGluing

/-- A decoration and one read through end maps that agree on the vertices give one linear map. -/
theorem Decoration.stateSumMap_congr_ends {K : StratifiedComplex (trivialRTLabel k) 0}
    {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo fi' fo' : ℕ → ℕ}
    {μ : ObjectMarking M} {ν : ObjectMarking N} (d : Decoration K fi fo μ ν)
    (d' : Decoration K fi' fo' μ ν) (hd : d'.1 = d.1) (hi : Set.EqOn fi fi' M.vertices)
    (ho : Set.EqOn fo fo' N.vertices) : d'.stateSumMap = d.stateSumMap := by
  refine LinearMap.ext fun φ => funext fun y => finsum_congr fun x => ?_
  rw [hd, d.1.stateSum_congr_ends hi ho]

/-- Uniting decorated bordisms along their common end is composition, given that isomorphisms
relative to the ends keep the linear map. -/
theorem stateSumMap_union_of
    (hinv : ∀ {M N : DefectObj (trivialRTData k)} {W W' : Prebordism M N}, W.IsDecorated →
      W'.IsDecorated → W.IsoRelEnds W' → ∀ {μ : ObjectMarking M.complex}
        {ν : ObjectMarking N.complex} (d : Decoration W.complex W.inMap W.outMap μ ν)
        (d' : Decoration W'.complex W'.inMap W'.outMap μ ν), d.stateSumMap = d'.stateSumMap)
    {M N P : DefectObj (trivialRTData k)} {W : Prebordism M N} {V : Prebordism N P}
    {U : Prebordism M P} (hW : W.IsDecorated) (hV : V.IsDecorated) {r r' : ℕ → ℕ}
    (hr : Set.InjOn r W.complex.vertices) (hr' : Set.InjOn r' V.complex.vertices)
    (hmid : ∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v))
    (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s)
    (hc : U.complex = (W.complex.map r).union (V.complex.map r'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap v = r (W.inMap v))
    (ho : ∀ v ∈ P.complex.vertices, U.outMap v = r' (V.outMap v))
    {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex} {π : ObjectMarking P.complex}
    (d : Decoration W.complex W.inMap W.outMap μ ν)
    (d' : Decoration V.complex V.inMap V.outMap ν π)
    (dU : Decoration U.complex U.inMap U.outMap μ π) :
    dU.stateSumMap = d'.stateSumMap ∘ₗ d.stateSumMap := by
  obtain ⟨d₁⟩ := nonempty_decoration (hW.map hr) μ ν
  obtain ⟨d₂⟩ := nonempty_decoration (hV.map hr') ν π
  have hi' : Set.EqOn (r ∘ W.inMap) U.inMap M.complex.vertices := fun v hv => (hi v hv).symm
  have ho' : Set.EqOn (r' ∘ V.outMap) U.outMap P.complex.vertices := fun v hv => (ho v hv).symm
  have hmid' : Set.EqOn (r' ∘ V.inMap) (r ∘ W.outMap) N.complex.vertices :=
    fun v hv => (hmid v hv).symm
  obtain ⟨dA, hdA⟩ := d₁.exists_congr hi' (Set.eqOn_refl _ _)
  obtain ⟨dB, hdB⟩ := d₂.exists_congr hmid' ho'
  have h := Prebordism.isGluing_union hW hV hr hr' hmid hcap hc hi ho
  obtain ⟨d₀, hd₀⟩ := h.exists_decoration dA dB
  have hU := Prebordism.isDecorated_of_union hW hV hr hr' hmid hcap hc hi ho
  rw [hinv hW (hW.map hr) (Prebordism.isoRelEnds_map hW.toHasEnds hr) d d₁,
    hinv hV (hV.map hr') (Prebordism.isoRelEnds_map hV.toHasEnds hr') d' d₂,
    ← d₁.stateSumMap_congr_ends dA hdA hi' (Set.eqOn_refl _ _),
    ← d₂.stateSumMap_congr_ends dB hdB hmid' ho']
  rw [show dU.stateSumMap = d₀.stateSumMap from LinearMap.ext fun φ => funext fun y =>
    finsum_congr fun x => by rw [congrFun (congrFun (Decoration.stateSum_eq hU dU d₀) x) y]]
  exact h.stateSumMap_eq_comp dA dB hU.hasFacets
    (fun _ _ _ _ h h₁ h₂ h₃ h₄ => hU.surfaceJoined_of_mem h h₁ h₂ h₃ h₄) d₀ hd₀

end DefectTQFT

end
