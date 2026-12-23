/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.RenameValid
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.SeparatedSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.TensorEndParts

/-!
# Disjoint unions of bordisms

The disjoint union of two decorated bordisms consists of two separated parts, so its state sum is
the product of theirs.

## Main results

* `DefectTQFT.Decoration.stateSum_eq_of_stateSumMap_eq`: a linear map has the state sums as
  entries.
* `DefectTQFT.stateSum_tensor_of`: disjoint union is the product.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- Decorations with one linear map have one state sum. -/
theorem Decoration.stateSum_eq_of_stateSumMap_eq {K K' : StratifiedComplex (trivialRTLabel k) 0}
    {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo fi' fo' : ℕ → ℕ}
    {μ μ' : ObjectMarking M} {ν ν' : ObjectMarking N} {d : Decoration K fi fo μ ν}
    {d' : Decoration K' fi' fo' μ' ν'} (h : d.stateSumMap = d'.stateSumMap)
    (a : ObjectColouring M) (b : ObjectColouring N) :
    d.1.stateSum fi fo a b = d'.1.stateSum fi' fo' a b := by
  classical
  have key := congrFun (LinearMap.congr_fun h (Pi.single a 1)) b
  change (∑ᶠ x, d.1.stateSum fi fo x b * (Pi.single a 1 : ObjectColouring M → k) x) =
    ∑ᶠ x, d'.1.stateSum fi' fo' x b * (Pi.single a 1 : ObjectColouring M → k) x at key
  rw [finsum_eq_single _ a fun x hx => by rw [Pi.single_eq_of_ne hx, mul_zero],
    finsum_eq_single _ a fun x hx => by rw [Pi.single_eq_of_ne hx, mul_zero],
    Pi.single_eq_same, mul_one, mul_one] at key
  exact key

variable {M N M' N' : DefectObj (trivialRTData k)} {W : Prebordism M N} {V : Prebordism M' N'}

theorem isEndPart_tensor_left (O P : DefectObj (trivialRTData k)) (g g' : ℕ → ℕ)
    (hg : ∀ v ∈ O.complex.vertices, g v ∈ W.complex.vertices) :
    IsEndPart (W.complex.map (2 * ·)) (O.tensor P).complex O.complex
      (fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * g' (v / 2) + 1) (2 * ·) := by
  refine ⟨isPartAlong_tensor_left O P, fun v hv => ?_, fun s hs hA => ?_⟩
  · exact (vertices_map (P := W.complex) (f := (2 * ·)) (injOn_two_mul _)).ge
      ⟨g v, hg v hv, by simp⟩
  · rcases exists_vertex_of_tensor hs with ⟨v, hv, hvs⟩ | ⟨v, hv, hvs⟩
    · exact (isPartAlong_tensor_left O P).exists_preimage s hs v hv hvs
    · obtain ⟨t, -, he⟩ := exists_of_mem_faces_map hA
      obtain ⟨w, -, hw⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem
        (fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * g' (v / 2) + 1) hvs)
      rw [if_neg (by omega)] at hw
      omega

theorem isEndPart_tensor_right (O P : DefectObj (trivialRTData k)) (g g' : ℕ → ℕ)
    (hg' : ∀ v ∈ P.complex.vertices, g' v ∈ V.complex.vertices) :
    IsEndPart (V.complex.map (2 * · + 1)) (O.tensor P).complex P.complex
      (fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * g' (v / 2) + 1) (2 * · + 1) := by
  refine ⟨isPartAlong_tensor_right O P, fun v hv => ?_, fun s hs hB => ?_⟩
  · refine (vertices_map (P := V.complex) (f := (2 * · + 1)) (injOn_two_mul_add_one _)).ge
      ⟨g' v, hg' v hv, ?_⟩
    simp only [show (2 * v + 1) % 2 = 1 by omega, show (2 * v + 1) / 2 = v by omega]
    simp
  · rcases exists_vertex_of_tensor hs with ⟨v, hv, hvs⟩ | ⟨v, hv, hvs⟩
    · obtain ⟨t, -, he⟩ := exists_of_mem_faces_map hB
      obtain ⟨w, -, hw⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem
        (fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * g' (v / 2) + 1) hvs)
      rw [if_pos (by omega)] at hw
      omega
    · exact (isPartAlong_tensor_right O P).exists_preimage s hs v hv hvs

/-- Every simplex of a disjoint union of surfaces comes from one of them. -/
theorem exists_preimage_tensor (O P : DefectObj (trivialRTData k)) :
    ∀ s ∈ (O.tensor P).complex.faces, (∃ t ∈ O.complex.faces, t.image (2 * ·) = s) ∨
      ∃ t ∈ P.complex.faces, t.image (2 * · + 1) = s := fun s hs => by
  rcases (faces_union _ _).subset hs with h | h
  exacts [.inl (exists_of_mem_faces_map h), .inr (exists_of_mem_faces_map h)]

/-- Disjoint union is the product, given that isomorphisms relative to the ends keep the linear
map. -/
theorem stateSum_tensor_of
    (hinv : ∀ {M N : DefectObj (trivialRTData k)} {W W' : Prebordism M N}, W.IsDecorated →
      W'.IsDecorated → W.IsoRelEnds W' → ∀ {μ : ObjectMarking M.complex}
        {ν : ObjectMarking N.complex} (d : Decoration W.complex W.inMap W.outMap μ ν)
        (d' : Decoration W'.complex W'.inMap W'.outMap μ ν), d.stateSumMap = d'.stateSumMap)
    (hW : W.IsDecorated) (hV : V.IsDecorated)
    {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
    {μ' : ObjectMarking M'.complex} {ν' : ObjectMarking N'.complex}
    {ρ : ObjectMarking (M.tensor M').complex} {σ : ObjectMarking (N.tensor N').complex}
    (d : Decoration W.complex W.inMap W.outMap μ ν)
    (d' : Decoration V.complex V.inMap V.outMap μ' ν')
    (dT : Decoration (W.tensor V).complex (W.tensor V).inMap (W.tensor V).outMap ρ σ)
    {a : ObjectColouring M.complex} {b : ObjectColouring M'.complex}
    {c : ObjectColouring (M.tensor M').complex} {a' : ObjectColouring N.complex}
    {b' : ObjectColouring N'.complex} {c' : ObjectColouring (N.tensor N').complex}
    (hc : RestrictsToParts M M' μ μ' ρ a b c) (hc' : RestrictsToParts N N' ν ν' σ a' b' c') :
    dT.1.stateSum (W.tensor V).inMap (W.tensor V).outMap c c' =
      d.1.stateSum W.inMap W.outMap a a' * d'.1.stateSum V.inMap V.outMap b b' := by
  have h2 : Set.InjOn (2 * ·) W.complex.vertices := injOn_two_mul _
  have h21 : Set.InjOn (2 * · + 1) V.complex.vertices := injOn_two_mul_add_one _
  obtain ⟨d₁⟩ := nonempty_decoration (hW.map h2) μ ν
  obtain ⟨d₂⟩ := nonempty_decoration (hV.map h21) μ' ν'
  rw [Decoration.stateSum_eq_of_stateSumMap_eq
      (hinv hW (hW.map h2) (Prebordism.isoRelEnds_map hW.toHasEnds h2) d d₁),
    Decoration.stateSum_eq_of_stateSumMap_eq
      (hinv hV (hV.map h21) (Prebordism.isoRelEnds_map hV.toHasEnds h21) d' d₂)]
  have hd := disjoint_map_two W.complex V.complex
  have h : IsSeparated (W.complex.map (2 * ·)) (V.complex.map (2 * · + 1))
      (W.tensor V).complex := by
    refine ⟨⟨Sub.union_left _ _, Sub.union_right_of_disjoint hd, (faces_union _ _).subset,
      fun s hA hB _ => ?_⟩, hd⟩
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hA
    exact Set.disjoint_left.1 hd (mem_vertices_of_mem hA hv) (mem_vertices_of_mem hB hv)
  have hin : ∀ v ∈ M.complex.vertices, W.inMap v ∈ W.complex.vertices := fun v hv =>
    Prebordism.inMap_mem_vertices hW.toHasEnds hv
  have hin' : ∀ v ∈ M'.complex.vertices, V.inMap v ∈ V.complex.vertices := fun v hv =>
    Prebordism.inMap_mem_vertices hV.toHasEnds hv
  have hout : ∀ v ∈ N.complex.vertices, W.outMap v ∈ W.complex.vertices := fun v hv =>
    Prebordism.outMap_mem_vertices hW.toHasEnds hv
  have hout' : ∀ v ∈ N'.complex.vertices, V.outMap v ∈ V.complex.vertices := fun v hv =>
    Prebordism.outMap_mem_vertices hV.toHasEnds hv
  have hMA := isEndPart_tensor_left (W := W) M M' W.inMap V.inMap hin
  have hMB := isEndPart_tensor_right (V := V) M M' W.inMap V.inMap hin'
  have hNA := isEndPart_tensor_left (W := W) N N' W.outMap V.outMap hout
  have hNB := isEndPart_tensor_right (V := V) N N' W.outMap V.outMap hout'
  have heven : ∀ g g' : ℕ → ℕ,
      ((fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * g' (v / 2) + 1) ∘ (2 * ·)) =
        (2 * ·) ∘ g := fun g g' => funext fun v => by simp
  have hodd : ∀ g g' : ℕ → ℕ,
      ((fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * g' (v / 2) + 1) ∘ (2 * · + 1)) =
        (2 * · + 1) ∘ g' := fun g g' => funext fun v => by
    simp only [Function.comp_apply, show (2 * v + 1) % 2 = 1 by omega,
      show (2 * v + 1) / 2 = v by omega]
    simp
  obtain ⟨dA, hdA⟩ : ∃ dA : Decoration (W.complex.map (2 * ·))
      ((W.tensor V).inMap ∘ (2 * ·)) ((W.tensor V).outMap ∘ (2 * ·)) μ ν, dA.1 = d₁.1 :=
    d₁.exists_congr (fun v _ => (congrFun (heven W.inMap V.inMap) v).symm)
      fun v _ => (congrFun (heven W.outMap V.outMap) v).symm
  obtain ⟨dB, hdB⟩ : ∃ dB : Decoration (V.complex.map (2 * · + 1))
      ((W.tensor V).inMap ∘ (2 * · + 1)) ((W.tensor V).outMap ∘ (2 * · + 1)) μ' ν',
        dB.1 = d₂.1 :=
    d₂.exists_congr (fun v _ => (congrFun (hodd W.inMap V.inMap) v).symm)
      fun v _ => (congrFun (hodd W.outMap V.outMap) v).symm
  obtain ⟨d₀, hd₀⟩ := h.exists_decoration hMA hMB hNA hNB (exists_preimage_tensor M M')
    (exists_preimage_tensor N N') hc.1 hc.2 hc'.1 hc'.2 dA dB
  rw [congrFun (congrFun (Decoration.stateSum_eq (hW.tensor hV) dT d₀) c) c',
    hd₀]
  refine (h.stateSum_eq hMA hMB hNA hNB dA.1 dB.1 hc.1 hc.2 hc'.1 hc'.2).trans ?_
  rw [heven W.inMap V.inMap, heven W.outMap V.outMap, hodd W.inMap V.inMap,
    hodd W.outMap V.outMap, hdA, hdB]

end DefectTQFT

end
