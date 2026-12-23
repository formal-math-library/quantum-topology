/-
Piecewise linearly homeomorphic second subdivisions give chains of the four moves.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Pendants
import Canon.Lemmas.Topology.TetrahedralGluing.PendantMoves
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialNames

/-!
# The four-move chain

Gluings of several tetrahedra without reversed edges whose second barycentric subdivisions are
piecewise linearly homeomorphic, original vertices going onto original vertices, are joined by
1–4, 4–1, 2–3 and 3–2 moves that keep the original vertices.  The original vertices get pendant
edges; the stellar moves between the complexes with pendant edges are moves of the gluings.

## Main results

* `TetrahedralGluing.markedEquivalent_of_plHomeomorph`: the chain of moves.
-/

open Finset

namespace TetrahedralGluing

section Pendant

variable {σ : Type} (L : TetrahedralGluing σ)

/-- The complex of a subdivided coloured gluing, without pendant edges. -/
theorem isPendantComplex_simplicialComplex [Fintype σ] [DecidableEq (subdivision L).Vertices]
    (hL : ∀ f, L.vertexMap f = 1) :
    IsPendantComplex (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex
      (univ.image (subdivision L).facet) := by
  let H := subdivision L
  have hR := L.realises_closedPatch hL
  have h4 : ∀ t, (H.facet t).card = 4 := fun t =>
    hR.isRegion.card_four _ (mem_image_of_mem _ (mem_univ t))
  refine ⟨fun s => ⟨fun hs => ?_, ?_⟩, ?_, ?_, hR.isRegion, L.edgesConnected_subdivision hL⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hs
    exact ⟨⟨card_pos.1 (by rw [h4]; omega), t, Subset.rfl⟩, h4 t⟩
  · rintro ⟨⟨-, t, ht⟩, hs⟩
    exact mem_image.2 ⟨t, mem_univ t, (eq_of_subset_of_card_le ht (by rw [h4, hs])).symm⟩
  · rintro s ⟨-, t, ht⟩
    exact (card_le_card ht).trans_eq (h4 t)
  · rintro s ⟨-, t, ht⟩ -
    exact ⟨_, mem_image_of_mem _ (mem_univ t), ht⟩

/-- Pendant edges make the marked vertices the junctions. -/
theorem isPendantComplex_pendant {W : Type} [DecidableEq W] {C : AbstractSimplicialComplex W} (R : Set W)
    {F : Finset (Finset W)} (hC : IsPendantComplex C.toPreAbstractSimplicialComplex F)
    (hall : ∀ t ∈ C.faces, ∃ s ∈ F, t ⊆ s) :
    IsPendantComplex (Canon.pendantComplex C R).toPreAbstractSimplicialComplex
        (F.image (·.image Sum.inl)) ∧
      ∀ w, IsJunction (Canon.pendantComplex C R).toPreAbstractSimplicialComplex (Sum.inl w) ↔
        w ∈ R := by
  set X := (Canon.pendantComplex C R).toPreAbstractSimplicialComplex with hX
  have hgf : ∀ s ∈ C.faces, ∀ u ∈ s,
      Sum.elim id (fun r : R => r.1) (Sum.inl u) = u := fun _ _ _ _ => rfl
  obtain ⟨hI, -⟩ := hC.map hgf
  have hold : ∀ t ∈ C.faces, t.image Sum.inl ∈ X.faces := fun t ht =>
    ⟨(C.isRelLowerSet_faces ht).1.image _, .inl ⟨t, ht, fun x hx =>
      let ⟨w, hw, e⟩ := mem_image.1 hx
      ⟨w, hw, e.symm⟩⟩⟩
  -- a face is in the complex or is small
  have hcases : ∀ s ∈ X.faces, (∃ t ∈ C.faces, t.image Sum.inl = s) ∨
      ∃ r : R, s ⊆ {Sum.inl r.1, Sum.inr r} := by
    rintro s ⟨hne, ⟨t, ht, hst⟩ | ⟨r, hr⟩⟩
    · obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ⊆ t, t₀.image Sum.inl = s :=
        subset_image_iff.1 fun x hx => by
          obtain ⟨w, hw, rfl⟩ := hst x hx
          exact mem_image_of_mem _ hw
      exact .inl ⟨t₀, (C.isRelLowerSet_faces ht).2 ht₀ (image_nonempty.1 hne), rfl⟩
    · exact .inr ⟨r, fun x hx => by simpa using hr x hx⟩
  have hsmall : ∀ (r : R) (s : Finset (W ⊕ R)), s ⊆ {Sum.inl r.1, Sum.inr r} → s.card ≤ 2 :=
    fun r s hs => (card_le_card hs).trans card_le_two
  have hmem : ∀ s, s ∈ F.image (·.image Sum.inl) ↔ s ∈ X.faces ∧ s.card = 4 := by
    refine fun s => ⟨fun hs => ?_, fun ⟨hs, h4⟩ => ?_⟩
    · obtain ⟨⟨t, ht, rfl⟩, h4⟩ := (hI.mem_iff s).1 hs
      exact ⟨hold t ht, h4⟩
    · rcases hcases s hs with ⟨t, ht, rfl⟩ | ⟨r, hr⟩
      · exact (hI.mem_iff _).2 ⟨⟨t, ht, rfl⟩, h4⟩
      · have := hsmall r s hr
        omega
  refine ⟨⟨hmem, fun s hs => ?_, fun s hs h3 => ?_, hI.isRegion, hI.edgesConnected⟩, fun w => ?_⟩
  · rcases hcases s hs with ⟨t, ht, rfl⟩ | ⟨r, hr⟩
    · exact hI.card_le _ ⟨t, ht, rfl⟩
    · exact (hsmall r s hr).trans (by omega)
  · rcases hcases s hs with ⟨t, ht, rfl⟩ | ⟨r, hr⟩
    · exact hI.triangle _ ⟨t, ht, rfl⟩ h3
    · have := hsmall r s hr
      omega
  constructor
  · rintro ⟨-, e, he, he2, hwe, hout⟩
    rcases hcases e he with ⟨t, ht, rfl⟩ | ⟨r, hr⟩
    · exfalso
      rw [card_image_of_injective _ Sum.inl_injective] at he2
      obtain ⟨s, hs, hts⟩ := hall t ht
      exact hout _ ((hmem _).1 (mem_image_of_mem _ hs)).1 ((hmem _).1 (mem_image_of_mem _ hs)).2
        (image_subset_image hts)
    · have := hr hwe
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at this
      exact this ▸ r.2
  · intro hw
    obtain ⟨s, hs, hws⟩ := hall {w} (C.singleton_mem w)
    rw [singleton_subset_iff] at hws
    refine ⟨⟨_, ((hmem _).1 (mem_image_of_mem _ hs)).1, ((hmem _).1 (mem_image_of_mem _ hs)).2,
      mem_image_of_mem _ hws⟩, {Sum.inl w, Sum.inr ⟨w, hw⟩}, ?_, card_pair (by simp), by simp,
      fun t ht h4 hsub => ?_⟩
    · exact ⟨by simp, .inr ⟨⟨w, hw⟩, fun x hx => by simpa using hx⟩⟩
    · obtain ⟨t₀, -, rfl⟩ := mem_image.1 ((hmem t).2 ⟨ht, h4⟩)
      simpa using hsub (mem_insert_of_mem (mem_singleton_self _))

/-- The subdivided coloured gluing, as a patch, realises its complex with pendant edges, the
junctions being the marked vertices, however the vertices are named. -/
theorem exists_realises_pendant [Fintype σ] [Nonempty σ] (hL : ∀ f, L.vertexMap f = 1)
    (R : Set (subdivision L).Vertices) {f : (subdivision L).Vertices ⊕ R → ℕ}
    (hf : Function.Injective f) :
    ∃ F v, IsPendantComplex
        ((Canon.pendantComplex (subdivision L).simplicialComplex R).toPreAbstractSimplicialComplex.map
          f) F ∧
      (closedPatch (subdivision L)).Realises v F noPorts ∧
      ∀ c, IsJunction
        ((Canon.pendantComplex (subdivision L).simplicialComplex R).toPreAbstractSimplicialComplex.map
          f) (v c.1 c.2) ↔ (subdivision L).cornerVertex c ∈ R := by
  classical
  have hH := L.isPendantComplex_simplicialComplex hL
  have hall : ∀ t ∈ (subdivision L).simplicialComplex.faces,
      ∃ s ∈ univ.image (subdivision L).facet, t ⊆ s :=
    fun t ht => let ⟨x, hx⟩ := ht.2; ⟨_, mem_image_of_mem _ (mem_univ x), hx⟩
  obtain ⟨hP, hjun⟩ := isPendantComplex_pendant R hH hall
  have h1 := hH.realises_map (f := (Sum.inl : _ → (subdivision L).Vertices ⊕ R))
    (g := Sum.elim id fun r => r.1) (fun _ _ _ _ => rfl) (L.realises_closedPatch hL)
  have : Nonempty ((subdivision L).Vertices ⊕ R) :=
    ⟨.inl ((subdivision L).cornerVertex ((Classical.arbitrary σ, 1), 0))⟩
  have hgf : ∀ s ∈ (Canon.pendantComplex (subdivision L).simplicialComplex R).faces, ∀ u ∈ s,
      Function.invFun f (f u) = u := fun _ _ u _ => Function.leftInverse_invFun hf u
  refine ⟨_, _, (hP.map hgf).1, hP.realises_map hgf h1, fun c => ?_⟩
  have hc : ({Sum.inl ((subdivision L).cornerVertex c)} : Finset _) ∈
      (Canon.pendantComplex (subdivision L).simplicialComplex R).faces :=
    AbstractSimplicialComplex.singleton_mem _ _
  exact ((hP.map hgf).2 _ hc _ (mem_singleton_self _)).trans (hjun _)

end Pendant

/-- A gluing of several tetrahedra without reversed edges is joined by the four moves to its
second barycentric subdivision, keeping the original vertices. -/
theorem markedEquivalent_secondSubdivision {σ : Type} [Finite σ] [Nontrivial σ]
    {K : TetrahedralGluing σ} (hK : K.HasNoReversedEdge) :
    MarkedEquivalent ⟨K, fun _ => True⟩ ⟨secondSubdivision K, originalMarks⟩ ∧
      (secondSubdivision K).RespectsGluing (originalMarks (σ := σ)) := by
  have h1 := K.markedEquivalent_subdivision (m := fun _ => True) (fun _ _ _ _ => Iff.rfl) hK
  have hm := h1.rootedEquivalent_of_respectsGluing.1.1 fun _ _ _ _ => Iff.rfl
  have : Nontrivial (σ × Equiv.Perm (Fin 4)) :=
    (Function.LeftInverse.injective (g := Prod.fst) (f := fun t : σ => (t, 1)) fun _ => rfl).nontrivial
  have h2 := (subdivision K).markedEquivalent_subdivision hm fun x i j hij h =>
    hij (congrArg Prod.fst (K.label_eq h))
  exact ⟨h1.trans h2, h2.rootedEquivalent_of_respectsGluing.1.1 hm⟩

/-- **The chain of moves.** Gluings of several tetrahedra without reversed edges whose second
barycentric subdivisions are piecewise linearly homeomorphic, original vertices onto original
vertices, are joined by the four moves, keeping their vertices. -/
theorem markedEquivalent_of_plHomeomorph {σ σ' : Type} [Finite σ] [Nontrivial σ] [Finite σ']
    [Nontrivial σ'] {K : TetrahedralGluing σ} {K' : TetrahedralGluing σ'}
    (hK : K.HasNoReversedEdge) (hK' : K'.HasNoReversedEdge)
    [Fintype (secondSubdivision K).Vertices] [Fintype (secondSubdivision K').Vertices]
    [DecidableEq (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K').Vertices]
    (g : Canon.PLHomeomorph (secondSubdivision K).simplicialComplex
      (secondSubdivision K').simplicialComplex)
    (hg : g.toFun '' ((fun v => Pi.single v 1) '' originalVertices K) =
      (fun v => Pi.single v 1) '' originalVertices K') :
    MarkedEquivalent ⟨K, fun _ => True⟩ ⟨K', fun _ => True⟩ := by
  classical
  obtain ⟨hchain, hm⟩ := markedEquivalent_secondSubdivision hK
  obtain ⟨hchain', hm'⟩ := markedEquivalent_secondSubdivision hK'
  refine hchain.trans (.trans ?_ hchain'.symm)
  let := Fintype.ofFinite (σ × Equiv.Perm (Fin 4))
  let := Fintype.ofFinite (σ' × Equiv.Perm (Fin 4))
  obtain ⟨e⟩ : Nonempty ((secondSubdivision K).Vertices ⊕ originalVertices K ↪ ℕ) :=
    ⟨(Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding⟩
  obtain ⟨f', hf', hst⟩ := Canon.exists_stellarEquivalent_pendant g (by convert hg) e.injective
  obtain ⟨F, v, hF, hP, hv⟩ :=
    (subdivision K).exists_realises_pendant (fun _ => rfl) (originalVertices K) e.injective
  obtain ⟨G', v', hG, hQ, hv'⟩ :=
    (subdivision K').exists_realises_pendant (fun _ => rfl) (originalVertices K') hf'
  obtain ⟨G, hG', hJ⟩ := exists_junctionEquivalent_of_stellar hF hst.2
  obtain rfl := hG'.unique hG
  have key : ∀ {τ : Type} (J : TetrahedralGluing τ) (hJ : (secondSubdivision J).RespectsGluing
      (originalMarks (σ := τ))) c,
      (secondSubdivision J).cornerVertex c ∈ originalVertices J ↔ originalMarks c :=
    fun J hJ c => cornerClass_mem_markRoots_iff hJ c
  have h := (hJ F G hF hG _ _ v v' hP hQ).of_closedPatch
  rwa [show (fun c => IsJunction _ (v c.1 c.2)) = originalMarks from
      funext fun c => propext ((hv c).trans (key K hm c)),
    show (fun c => IsJunction _ (v' c.1 c.2)) = originalMarks from
      funext fun c => propext ((hv' c).trans (key K' hm' c))] at h

end TetrahedralGluing
