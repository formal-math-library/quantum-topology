/-
Tagged arcs of a Farey set as a system of exchanges.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem
import Canon.Lemmas.FareySet.ArcSystem
import Canon.Lemmas.FareySet.SignedAdjacency
import Mathlib.Order.Zorn

/-!
# Tagged arcs of a Farey set as a system of exchanges

Compatibility of tagged arcs satisfies the hypotheses of `Cluster.FlipSystem.HasExchanges`: the
maximal sets have one tagged arc for each inner edge index, each member has one exchange, the
exchanges connect them unless all cusps lie over one puncture, and compatible sets extend.

* `FareySet.IdealTriangulation.finite_cuspOrbit`, `exists_enclosing`.
* `FareySet.IdealTriangulation.exists_labelling_tagged`, `hasExchanges_tagged`.
-/

open Set Relation

namespace MarkedSurface.ArcSystem

variable {A V : Type*} {S : ArcSystem A V}

/-- A set of pairwise compatible tagged arcs lies in a maximal one. -/
theorem exists_isTaggedTriangulation_superset {s : Set S.Tagged}
    (hs : s.Pairwise Tagged.Compatible) :
    ∃ T, S.IsTaggedTriangulation T ∧ s ⊆ T := by
  obtain ⟨T, hsT, hT⟩ := zorn_subset_nonempty {X : Set S.Tagged | X.Pairwise Tagged.Compatible}
    (fun c hc hchain _ => ⟨⋃₀ c, (Set.pairwise_sUnion hchain.directedOn).2 fun a ha => hc ha,
      fun a ha => subset_sUnion_of_mem ha⟩) s hs
  refine ⟨T, ⟨hT.prop, fun α hα => ?_⟩, hsT⟩
  exact hT.mem_of_prop_insert (hT.prop.insert fun β hβ _ =>
    ⟨hα β hβ, (hα β hβ |> Tagged.compatible_symm)⟩)

end MarkedSurface.ArcSystem

namespace FareySet.IdealTriangulation

open MarkedSurface

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C] [IsFareyAction G C]
  {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  (T : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)

omit [IsFareyAction G C] in
include T in
/-- Every cusp is a vertex of a face. -/
theorem exists_isCorner (c : C) : ∃ x y, IsCorner T.label c x y := by
  have := T.isFareyAction
  obtain ⟨a, a', a'', h1, h2, h3⟩ := T.exists_three
  obtain ⟨d, hd⟩ : ∃ d, c ≠ d := by
    by_cases e : c = a
    · exact ⟨a', e ▸ h1⟩
    · exact ⟨a, e⟩
  obtain ⟨w, hw⟩ : ∃ w, T.IsEdge s(c, w) := by
    by_cases he : T.IsEdge s(c, d)
    · exact ⟨d, he⟩
    · obtain ⟨w, w', hft⟩ := T.exists_isFirstTriangle hd he
      exact ⟨w, hft.2.2.2.1⟩
  obtain ⟨e, he1, he2⟩ : ∃ e, c ≠ e ∧ w ≠ e := by
    by_cases h4 : c = a ∨ w = a
    · by_cases h5 : c = a' ∨ w = a'
      · exact ⟨a'', by grind, by grind⟩
      · exact ⟨a', by tauto, by tauto⟩
    · exact ⟨a, by tauto, by tauto⟩
  rcases sbtw_or_sbtw he1.symm he2.symm hw.ne with h | h
  · obtain ⟨z, hz, hz1, hz2⟩ := T.exists_face (T.isEdge_comm.1 hw) (sbtw_cyclic_right h)
    exact ⟨w, z, sbtw_cyclic_right hz, hw, hz1, hz2⟩
  · obtain ⟨z, hz, hz1, hz2⟩ := T.exists_face hw (sbtw_cyclic_right h)
    exact ⟨z, w, sbtw_cyclic_left (sbtw_cyclic_left (sbtw_cyclic_left hz)), hz1, hz2,
      T.isEdge_comm.1 hw⟩

omit [IsFareyAction G C] in
include T in
/-- There are finitely many points under the cusps. -/
theorem finite_cuspOrbit : Finite (CuspOrbit C G) := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, -, -, h3, h4⟩ := T.exists_liesOver
  choose v x y hc hπ using h3
  refine Finite.of_surjective (fun c => (CuspOrbit.mk (v c) : CuspOrbit C G)) ?_
  intro q
  induction q using Quotient.ind with
  | _ c =>
    obtain ⟨x', y', hc'⟩ := T.exists_isCorner c
    obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ hc' (hc _)).1 (hπ (π (c, x', y'))).symm
    exact ⟨π (c, x', y'), CuspOrbit.mk_eq_mk_iff.2 ⟨g, congrArg Prod.fst hg⟩⟩

omit [IsFareyAction G C] in
include T in
/-- When not all cusps lie over one point, every point has an edge to another point. -/
theorem exists_isEdge_to_other {b d : C} (hd : ∀ k : G, k • b ≠ d) :
    ∃ w, T.IsEdge s(b, w) ∧ ∀ k : G, k • b ≠ w := by
  have := T.isFareyAction
  by_contra hne
  push Not at hne
  obtain ⟨x, y, hA⟩ := T.exists_isCorner b
  have closed : ∀ {v z : C}, (∃ k : G, k • b = v) → T.IsEdge s(v, z) → ∃ k : G, k • b = z := by
    rintro v z ⟨k, rfl⟩ hz
    have h := (T.isEdge_smul_iff k⁻¹).2 hz
    rw [inv_smul_smul] at h
    obtain ⟨j, hj⟩ := hne _ h
    exact ⟨k * j, by rw [mul_smul, hj, smul_inv_smul]⟩
  obtain ⟨x', y', hc⟩ := T.exists_isCorner d
  have key := T.forall_isCorner hA
    (P := fun v x y => (∃ k : G, k • b = v) ∧ (∃ k : G, k • b = x) ∧ ∃ k : G, k • b = y)
    ⟨⟨1, one_smul _ _⟩, closed ⟨1, one_smul _ _⟩ hA.2.1,
      closed ⟨1, one_smul _ _⟩ (T.isEdge_comm.1 hA.2.2.2)⟩
    (fun _ _ _ _ h => ⟨h.2.1, h.2.2, h.1⟩)
    (fun _ _ _ _ _ hY h => ⟨h.2.1, h.1, closed h.1 hY.2.2.1⟩) hc
  obtain ⟨k, hk⟩ := key.1
  exact hd k hk

/-- Apart from the surfaces with all cusps over one puncture, every puncture is enclosed in some
triangulation. -/
theorem exists_enclosing (h2 : ∀ b : C, IsPunctureCusp G b → ∃ d, ∀ k : G, k • b ≠ d)
    (q : CuspOrbit C G)
    (hq : q.IsPuncture) :
    ∃ X, (T.arcSystem hι).IsTriangulation X ∧ ∃ l ∈ X, ∃ a, IsLoopAround l a q := by
  obtain ⟨b, rfl, hb⟩ := hq
  obtain ⟨d, hd⟩ := h2 b hb
  obtain ⟨w, hw, hne⟩ := T.exists_isEdge_to_other hd
  have hends := ArcOrbit.ends_mk (G := G) (hi := hb.isInnerPair hw.ne)
    (hs := T.isSimplePair_of_isEdge hw)
  obtain ⟨X, hX, l, hl, hla⟩ := T.exists_isTriangulation_enclosing hι
    (q := CuspOrbit.mk b) (p' := CuspOrbit.mk w)
    (a := ArcOrbit.mk s(b, w) (hb.isInnerPair hw.ne) (T.isSimplePair_of_isEdge hw))
    ⟨b, rfl, hb⟩ (hends ▸ mem_insert _ _) (hends ▸ mem_insert_of_mem _ rfl) fun e => by
      obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 e
      exact hne k hk
  exact ⟨X, hX, l, hl, _, hla⟩

/-- The arcs of every triangulation are labelled by the inner indices of the first. -/
theorem exists_labelling_arcs {X : Set (ArcOrbit C G)} (hX : (T.arcSystem hι).IsTriangulation X) :
    ∃ lab : {j // T.IsInnerEdge j} → ArcOrbit C G, Function.Injective lab ∧ range lab = X := by
  obtain ⟨U, hU, rfl⟩ := T.exists_arcs_eq hι hX
  choose t ht using U.exists_label_eq
  refine ⟨fun j => ArcOrbit.mk (t j.1)
    ((U.isInnerPair_iff (ht j.1)).2 ((isInnerEdge_iff_of_reflTransGen_isFlip hU j.1).2 j.2))
    (U.isSimplePair_of_isEdge (U.isEdge_of_label_eq_some (ht j.1))), fun i j h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := ArcOrbit.mk_eq_mk_iff.1 h
    have := ht j.1
    rw [← hg, U.label_smul, ht i.1] at this
    exact Subtype.ext (Option.some_injective _ this)
  · refine Subset.antisymm (range_subset_iff.2 fun j =>
      U.mk_mem_arcs_iff.2 (U.isEdge_of_label_eq_some (ht j.1))) fun a ha => ?_
    obtain ⟨s, hsi, hss, rfl⟩ := a.exists_mk
    obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 ha)
    refine ⟨⟨j, (isInnerEdge_iff_of_reflTransGen_isFlip hU j).1 ((U.isInnerPair_iff hj).1 hsi)⟩,
      ArcOrbit.mk_eq_mk_iff.2 (U.exists_smul_eq _ _ _ (ht j) hj)⟩

/-- Tagged triangulations are labelled by the inner indices of one triangulation. -/
theorem exists_labelling_tagged {X : Set (T.arcSystem hι).Tagged}
    (hX : (T.arcSystem hι).IsTaggedTriangulation X) :
    ∃ lab : {j // T.IsInnerEdge j} → (T.arcSystem hι).Tagged,
      Function.Injective lab ∧ range lab = X := by
  obtain ⟨Y, hY, he⟩ := hX.exists_toggle_image_tag
  obtain ⟨lab, hinj, rfl⟩ := T.exists_labelling_arcs hι hY
  refine ⟨fun j => ((T.arcSystem hι).tag (lab j)).toggle ((T.arcSystem hι).unanimous X),
    (ArcSystem.Tagged.toggle_injective _).comp (ArcSystem.tag_injective.comp hinj), ?_⟩
  rw [← image_univ, ← image_image (g := ArcSystem.Tagged.toggle _),
    ← image_image (g := (T.arcSystem hι).tag), image_univ, ← he, image_image]
  simp

/-- **Tagged arcs form a system of exchanges.** -/
theorem hasExchanges_tagged [DecidableEq {j // T.IsInnerEdge j}]
    (h2 : ∀ b : C, IsPunctureCusp G b → ∃ d, ∀ k : G, k • b ≠ d) :
    Cluster.FlipSystem.HasExchanges
      (ArcSystem.Tagged.Compatible (S := T.arcSystem hι)) {j // T.IsInnerEdge j} where
  refl := ArcSystem.Tagged.compatible_refl
  symm := ArcSystem.Tagged.compatible_symm
  exists_labelling h := T.exists_labelling_tagged hι h
  existsUnique_exchange hT k :=
    (T.hasFlips_arcSystem hι).existsUnique_taggedFlip hT.1 hT.2 k
  connected hX hY := by
    have := T.finite_cuspOrbit
    exact ArcSystem.reflTransGen_isTaggedFlipStep (Set.toFinite _)
      (fun _ _ => T.reflTransGen_isFlipStep hι) (fun q a hq _ => T.exists_enclosing hι h2 q hq)
      hX hY
  exists_superset s hs := ArcSystem.exists_isTaggedTriangulation_superset hs

end FareySet.IdealTriangulation
