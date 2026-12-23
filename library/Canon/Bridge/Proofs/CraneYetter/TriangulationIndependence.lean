import Canon.Bridge.Proofs.CraneYetter.Moves.Chain
import Canon.Bridge.Proofs.CraneYetter.Moves.GoodManifold
import Canon.Bridge.Proofs.CraneYetter.Moves.Manifold
import Canon.Bridge.Proofs.StateSum.FourManifold.CommonSubdivision
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main

/-!
# The Crane–Yetter sum does not depend on the triangulation

Two triangulations of class `C¹` of a closed 4-manifold have, up to renaming, a common subdivision
by starrings of edges with one top cycle, which goes to the chains of the fundamental orientations
on both sides. The sum is unchanged along the starrings, so the two triangulations have one sum.

## Main results

* `CraneYetter.Bridge.craneYetterSum_eq_of_isFundamental`: independence of the triangulation.
-/

open CategoryTheory Canon Canon.StateSum Canon.Pachner Function
open scoped Manifold

namespace CraneYetter.Bridge

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [Nonempty ι] [DecidableEq ι] {J : ι → C}

section Base

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The chain of an orientation has its signs on the 4-simplices. -/
theorem isSignChain_topChain (oT : T.Orientation 4) :
    IsSignChain (topFacets T) (facetSign oT) (Stellar.topChain oT) := by
  intro t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨hf, h5⟩ := mem_topFacets.1 ht.2
    obtain ⟨s, π, rfl⟩ := Stellar.exists_vertex_comp_eq ht.1 hf
    have himg := Stellar.image_vertex_comp s π
    rw [Stellar.topChain_vertex_comp, tupleSign_comp s.vertex.injective,
      tupleSign_eq_one_of_strictMono s.vertex.strictMono, mul_one, himg, facetSign, dif_pos s.2,
      Units.val_mul]
  · by_contra h
    have hc := Stellar.isCycle_topChain (by norm_num) oT
    have hs := Finsupp.mem_support_iff.2 h
    have hi := hc.injective_of_mem_support hs
    refine ht ⟨hi, mem_topFacets.2 ⟨(hc.image_mem t hs).resolve_left ?_, ?_⟩⟩
    · exact (Finset.univ_nonempty.image t).ne_empty
    · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- A triangulated combinatorial 4-manifold, with its vertices renamed, has its sum as value over
the chain of its orientation. -/
theorem hasValue_image_baseFaces (hJ : IsCompleteSimpleFamily k J)
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)
    {U : Type*} [LinearOrder U] {g : Fin T.numVertices → U} {φ : U → Fin T.numVertices}
    (hφ : LeftInverse φ g) :
    HasValue k J φ (Stellar.topChain oT)
      (facetSum k J (orientedTuples (topFacets T) (facetSign oT)))
      (Finset.image g '' Stellar.baseFaces T.complex) := by
  have hσ := isSignChain_topChain oT
  have hc : Stellar.IsCycle (complexOf (topFacets T)) (Stellar.topChain oT) := by
    rw [complexOf_topFacets hT oT]
    exact Stellar.isCycle_topChain (by norm_num) oT
  obtain ⟨hgood, hc', σ, hσ', hsum⟩ := facetSum_push hJ (g := g) hφ.injective.injOn
    (isGoodFacets_topFacets hT oT) hc hσ
  have hA : complexOf ((topFacets T).image (Finset.image g)) =
      Finset.image g '' Stellar.baseFaces T.complex := by
    rw [complexOf_image, complexOf_topFacets hT oT]
    rfl
  refine ⟨_, σ, _, hA.symm, hgood, hA ▸ hc', ?_, hσ',
    hsum.trans (by rw [hσ.positiveTuples_eq])⟩
  rw [Stellar.push_push, hφ.comp_eq_id, Stellar.push_id]

end Base

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] [T2Space W]
  [CompactSpace W] [BoundarylessManifold I W] {o : Manifold.Orientation I W}
  {T T' : TriangulationB W} {oT : T.Orientation 4} {oT' : T'.Orientation 4}

/-- The Crane–Yetter sums of two triangulations of class `C¹` with fundamental orientations are
equal. -/
theorem craneYetterSum_eq_of_isFundamental (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I 1)
    (hM : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (hM' : Canon.SimplicialComplex.IsCombinatorialFourManifold T'.complex)
    (ho : oT.IsFundamental o) (ho' : oT'.IsFundamental o) (B : VertexBases k J) :
    craneYetterSum k J (combinatorialFourManifold T hM oT) B =
      craneYetterSum k J (combinatorialFourManifold T' hM' oT') B := by
  obtain ⟨g, G, hGg, hH⟩ := hT'.exists_plHomeomorph hT
  obtain ⟨A, e, -, c, hA', he, hA, -, -, -, hc, hφ', hψ⟩ :=
    ho.exists_common_cycle ho' g G hGg hH
  rw [craneYetterSum_eq_facetSum hM oT hJ B fun s hs => ?_,
    craneYetterSum_eq_facetSum hM' oT' hJ B fun s hs => ?_]
  rotate_left
  · obtain ⟨f, hf, hsf⟩ := ((combinatorialFourManifold T' hM' oT').exists_mem_superset_iff
      (mem_topFacets_iff hM' oT') (T'.nonempty_of_mem s hs)).2 hs
    exact ⟨f, (mem_topFacets.1 hf).1, (mem_topFacets.1 hf).2, hsf⟩
  · obtain ⟨f, hf, hsf⟩ := ((combinatorialFourManifold T hM oT).exists_mem_superset_iff
      (mem_topFacets_iff hM oT) (T.nonempty_of_mem s hs)).2 hs
    exact ⟨f, (mem_topFacets.1 hf).1, (mem_topFacets.1 hf).2, hsf⟩
  let _ := Encodable.ofCountable (Stellar.Label (Fin T.numVertices))
  let L : LinearOrder (Stellar.Label (Fin T.numVertices)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ := Encodable.ofCountable (Stellar.Label (Fin T'.numVertices))
  let L' : LinearOrder (Stellar.Label (Fin T'.numVertices)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let φ : Stellar.Label (Fin T.numVertices) → Fin T.numVertices := fun x =>
    (Stellar.carrier_nonempty x).choose
  have hφ : ∀ x, φ x ∈ Stellar.carrier x := fun x => (Stellar.carrier_nonempty x).choose_spec
  let φ₁ : Stellar.Label (Fin T'.numVertices) → Fin T'.numVertices := fun x =>
    (Stellar.carrier_nonempty x).choose
  have hφ₁ : ∀ x, φ₁ x ∈ Stellar.carrier x := fun x => (Stellar.carrier_nonempty x).choose_spec
  have hK : ∀ {S : TriangulationB W}, S.IsOfClass I 1 →
      ∀ M ∈ Stellar.baseFaces S.complex, M.card ≤ 4 + 1 := fun {S} _ M hM =>
    S.card_le_of_mem_baseFaces ho.1 I hM
  have v := (hasValue_iff_of_linked hJ hN (hK hT) hφ (x := facetSum k J
    (orientedTuples (topFacets T) (facetSign oT))) (z := Stellar.topChain oT)
    (by convert hA)).1 (by
      rw [Stellar.labelledFaces]
      convert hasValue_image_baseFaces hJ hM oT (g := Stellar.baseLabel) fun v =>
        Finset.mem_singleton.1 (Stellar.carrier_baseLabel v ▸ hφ (Stellar.baseLabel v)))
  have v' := (hasValue_iff_of_linked hJ hN (hK hT') hφ₁ (x := facetSum k J
    (orientedTuples (topFacets T') (facetSign oT'))) (z := Stellar.topChain oT')
    (by convert hA')).1 (by
      rw [Stellar.labelledFaces]
      convert hasValue_image_baseFaces hJ hM' oT' (g := Stellar.baseLabel) fun v =>
        Finset.mem_singleton.1 (Stellar.carrier_baseLabel v ▸ hφ₁ (Stellar.baseLabel v)))
  obtain ⟨F, σ, b, hF, hgood, hb, hbz, hσ, hx⟩ := v
  obtain ⟨F', σ', c', rfl, hgood', hc', hcz, hσ', hx'⟩ := v'
  have hcc : c' = c := (hA'.bijOn_push (hK hT') hφ₁).injOn (Set.mem_ofPred.2 (by convert hc'))
    (Set.mem_ofPred.2 (by convert hc))
    (hcz.trans (hφ' φ₁ hφ₁).symm)
  subst hcc
  have heb : b = Stellar.push e c' := (hA.bijOn_push (hK hT) hφ).injOn
    (Set.mem_ofPred.2 (by convert hb))
    (Set.mem_ofPred.2 (by
      convert hc.push e (K := Finset.image e '' complexOf F') fun s hs => ⟨s, hs, rfl⟩))
    (hbz.trans (hψ φ hφ).symm)
  obtain ⟨-, -, -, -, hsum⟩ := facetSum_push hJ (g := e) (by convert he) hgood' hc' hσ'
  rw [← hx, ← hx', heb]
  exact hsum

end CraneYetter.Bridge
