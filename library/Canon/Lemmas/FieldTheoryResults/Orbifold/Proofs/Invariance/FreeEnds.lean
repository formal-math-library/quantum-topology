/-
Systems whose free faces triangulate the ends have smooth ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteUnion
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.EndRim
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedUnstar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Independence

/-!
# Free faces at triangulated ends

Two oriented systems of one bordism agree on whether the strand leaves by a free triangle that
they share: near it both boundaries are fundamental cycles of the end.  So an oriented system
whose free faces are the triangles of triangulated ends, in the reversed order, has the smooth
ends and the matching marks of any triangulated bordism with these ends.

## Main results

* `FieldTheoryResults.Orbifold.outgoing_eq_of_faceMapping_eq`: the sign of a shared free face.
* `FieldTheoryResults.Orbifold.freeFaces_orbifoldSystem`: the free faces of a triangulated bordism.
* `FieldTheoryResults.Orbifold.hasSmoothEnds_of_freeFaces`: smooth ends from the free faces.
-/

open Set Function AlgebraicTopology Module CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.TetraSystem DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}

/-- Near an inner point of a free face the boundary of the chain is that face with its sign. -/
theorem boundary_chain_sub_free_face {W : Type} [TopologicalSpace W] {B : Set W}
    (T : TetraSystem W B) {a : Fin T.card × Fin 4} (ha : T.mate a = none)
    {q : stdSimplex ℝ (Fin 3)}
    (hq : (Finset.univ.filter fun i => stdSimplex.map a.2.succAbove q i = 0).card ≤ 1) :
    singularChainBoundary W 3 T.chain - Finsupp.single (SingularSimplex.ofMap (T.triangle a))
      (if T.outgoing a then (1 : ℤ) else -1) ∈ singularChainsIn W {T.triangle a q}ᶜ 2 := by
  classical
  rw [boundary_chain, ← Finset.add_sum_erase _ _
    (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun b hb => single_mem_singularChainsIn_of_forall_mem _
    (fun q' => mem_compl_singleton_iff.2 fun he => (Finset.mem_erase.1 hb).1 ?_) _
  rw [SingularSimplex.toMap_ofMap] at he
  rcases T.cell_injective a.1 b.1 _ _ hq he.symm with ⟨h₁, h₂⟩ | ⟨j, j', hm, hj, -, -⟩
  · exact Prod.ext h₁.symm ((card_zero_map_succAbove hq a.2).2 b.2 (by
      rw [h₂]; exact stdSimplex.map_succAbove_apply_self _ _))
  · rw [(card_zero_map_succAbove hq a.2).2 j hj, ha] at hm
    cases hm

/-- Near a point of one end a chain on that end is read on the surface. -/
theorem homologousRel_of_push_end {S S' : BordismB.ClosedOrientedManifold 2}
    {j : C(S.carrier, V.carrier)} (hj : Injective j) {j' : C(S'.carrier, V.carrier)}
    (hdisj : ∀ a b, j a ≠ j' b) {D : singularChain V.carrier 2} {y g : singularChain S.carrier 2}
    {y' : singularChain S'.carrier 2} {tri : C(stdSimplex ℝ (Fin 3), V.carrier)} {c e : ℤ}
    (hD : D = e • singularChainPush 2 j y + singularChainPush 2 j' y')
    (hg : singularChainPush 2 j g = Finsupp.single (SingularSimplex.ofMap tri) 1) {x : S.carrier}
    (hrest : D - Finsupp.single (SingularSimplex.ofMap tri) c ∈
      singularChainsIn V.carrier {j x}ᶜ 2) :
    HomologousRel {x}ᶜ (c • g) (e • y) := by
  classical
  have hother : singularChainPush 2 j' y' ∈ singularChainsIn V.carrier {j x}ᶜ 2 :=
    singularChainPush_mem_singularChainsIn_of_forall 2 j' (T := {j x}ᶜ)
      (fun b h => hdisj x b (h : j' b = j x).symm) _
  have hW : singularChainPush 2 j (e • y - c • g) ∈ singularChainsIn V.carrier {j x}ᶜ 2 := by
    rw [map_sub, map_smul, map_smul, hg, Finsupp.smul_single, smul_eq_mul, mul_one,
      show e • singularChainPush 2 j y - Finsupp.single (SingularSimplex.ofMap tri) c =
        D - Finsupp.single (SingularSimplex.ofMap tri) c - singularChainPush 2 j' y' by
          rw [hD]; abel]
    exact Submodule.sub_mem _ hrest hother
  refine .of_sub (.of_mem ((mem_singularChainsIn_iff _).2 fun σ hσ q hq => ?_))
  refine (mem_singularChainsIn_iff _).1 hW (singularSimplexMap 2 j σ) ?_ q ?_
  · rw [Finsupp.mem_support_iff] at hσ ⊢
    rwa [singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply (singularSimplexMap_injective 2 hj)]
  · rw [toMap_singularSimplexMap]
    exact congrArg j hq

/-- Two signs at a point of one end agree when both boundaries are fundamental cycles there. -/
theorem sign_eq_of_ends {S S' : BordismB.ClosedOrientedManifold 2}
    {j : C(S.carrier, V.carrier)} (hj : Topology.IsClosedEmbedding j)
    {j' : C(S'.carrier, V.carrier)}
    (hdisj : ∀ a b, j a ≠ j' b) {D D' : singularChain V.carrier 2} {e : ℤ} (he : e ≠ 0)
    {y z : singularChain S.carrier 2} {y' z' : singularChain S'.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hz : Manifold.IsFundamentalCycle S.orientation z)
    (hD : D = e • singularChainPush 2 j y + singularChainPush 2 j' y')
    (hD' : D' = e • singularChainPush 2 j z + singularChainPush 2 j' z')
    {tri : C(stdSimplex ℝ (Fin 3), V.carrier)} (htri : ∀ q, tri q ∈ range j) {x : S.carrier}
    {u u' : Bool}
    (hrest : D - Finsupp.single (SingularSimplex.ofMap tri) (if u then (1 : ℤ) else -1) ∈
      singularChainsIn V.carrier {j x}ᶜ 2)
    (hrest' : D' - Finsupp.single (SingularSimplex.ofMap tri) (if u' then (1 : ℤ) else -1) ∈
      singularChainsIn V.carrier {j x}ᶜ 2) : u = u' := by
  obtain ⟨g, hg⟩ := exists_singularChainPush_eq_of_isEmbedding (f := j) hj.isEmbedding
    (single_mem_singularChainsIn_of_forall_mem (SingularSimplex.ofMap tri)
      (fun q => by rw [SingularSimplex.toMap_ofMap]; exact htri q) (1 : ℤ))
  have h₁ := homologousRel_of_push_end hj.injective hdisj hD hg hrest
  have h₂ := homologousRel_of_push_end hj.injective hdisj hD' hg hrest'
  have hxi : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hyz : HomologousRel {x}ᶜ y z :=
    Manifold.IsLocalCycleAt.homologousRel hy.1 hxi (hy.2.2 x hxi) (hz.2.2 x hxi)
  by_contra hne
  have hneg : (if u' then (1 : ℤ) else -1) • g = (-1 : ℤ) • (if u then (1 : ℤ) else -1) • g := by
    cases u <;> cases u' <;> simp at hne ⊢
  rw [hneg] at h₂
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1)
    finrank_euclideanSpace_fin hxi (hy.2.2 x hxi) (mul_ne_zero (two_ne_zero (α := ℤ)) he) ?_
  have h₃ := (h₂.symm.trans ((h₁.zsmul (-1)))).symm
  have h₄ := (h₃.trans ((hyz.zsmul e).symm)).add (HomologousRel.refl {x}ᶜ (e • y))
  rw [neg_one_zsmul, neg_add_cancel, ← two_zsmul, smul_smul] at h₄
  exact h₄.symm

/-- **A free triangle shared by two oriented systems has one sign.** -/
theorem outgoing_eq_of_faceMapping_eq
    {T R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (hR : R.IsOriented V.orientation)
    {a : Fin T.card × Fin 4} {b : Fin R.card × Fin 4} (ha : T.mate a = none)
    (hb : R.mate b = none) (e : faceMapping T a = faceMapping R b) :
    T.outgoing a = R.outgoing b := by
  obtain ⟨y, y', hy, hy', hD⟩ := V.exists_isFundamentalCycle_ends hT
  obtain ⟨z, z', hz, hz', hD'⟩ := V.exists_isFundamentalCycle_ends hR
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  have htri : R.triangle b = T.triangle a := ContinuousMap.ext fun w => (congrFun e w).symm
  have hrest := boundary_chain_sub_free_face T ha hq
  have hrest' := boundary_chain_sub_free_face R hb (card_zero_map_succAbove hq b.2).1
  rw [htri] at hrest'
  have hsub : range (T.triangle a) ⊆ range V.inEnd ∪ range V.outEnd := by
    rintro _ ⟨w, rfl⟩
    have hm := T.free_face_mem (isClosed_boundary_bordism V) ha w
    have hm' := (Set.ext_iff.1 (range_endsMap V) _).2 hm
    obtain ⟨s | s, hs⟩ := hm'
    exacts [Or.inl ⟨s, hs⟩, Or.inr ⟨s, hs⟩]
  have hne : ∀ s s', V.inEnd s ≠ V.outEnd s' := fun s s' h => V.inCollar_ne_outCollar _ _ h
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (T.triangle a).continuous) _ _
    V.isClosedEmbedding_inCollar_zero.isClosed_range
    V.isClosedEmbedding_outCollar_zero.isClosed_range hsub
    (eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨-, ⟨s, hs⟩, ⟨s', hs'⟩⟩ := hz
      exact hne s s' (hs.trans hs'.symm)) with h | h
  · obtain ⟨x, hx⟩ := h ⟨q, rfl⟩
    rw [← hx] at hrest hrest'
    refine sign_eq_of_ends (j := V.inEnd) V.isClosedEmbedding_inCollar_zero hne
      (e := -1) (by norm_num) hy hz (by rw [hD, neg_one_zsmul]; exact sub_eq_neg_add _ _)
      (by rw [hD', neg_one_zsmul]; exact sub_eq_neg_add _ _) (fun w => h ⟨w, rfl⟩) hrest hrest'
  · obtain ⟨x, hx⟩ := h ⟨q, rfl⟩
    rw [← hx] at hrest hrest'
    refine sign_eq_of_ends (j := V.outEnd) V.isClosedEmbedding_outCollar_zero
      (fun s s' h => hne s' s h.symm) (e := 1) (y' := -y) (z' := -z) one_ne_zero hy' hz'
      (by rw [hD, one_smul, map_neg, sub_eq_add_neg])
      (by rw [hD', one_smul, map_neg, sub_eq_add_neg]) (fun w => h ⟨w, rfl⟩) hrest hrest'

variable {τ : OrderedTriangulation P} {τ' : OrderedTriangulation Q}
  (t : BordismTriangulation V τ τ')

/-- A face over a triangle of an end is that triangle in the reversed order. -/
theorem faceMapping_orbifoldSystem {Z : BordismB.ClosedOrientedManifold 2}
    {σ : OrderedTriangulation Z}
    {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    (hι : StrictMono ι) {incl : Z.carrier → V.carrier}
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = incl (σ.toTriangulation.toHomeomorph y))
    {a : Fin (orbifoldSystem t).card × Fin 4} {r : σ.toTriangulation.Simplex 2}
    (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image ι) :
    faceMapping (orbifoldSystem t) a = incl ∘ (reversedSimplex r).toSingular := by
  classical
  funext q
  rw [comp_apply, reversedSimplex_toSingular, faceMapping, orbifoldSystem_cell]
  refine happly _ _ fun v => ?_
  show (stdSimplex.map (orbifoldTet t a.1).vertex _ :
    Fin t.toTriangulation.numVertices → ℝ) (ι v) =
      (stdSimplex.map r.vertex (stdSimplex.map Fin.rev q) :
        Fin σ.toTriangulation.numVertices → ℝ) v
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
    stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_congr (Finset.filter_congr fun i _ => by
    simp only [Function.comp_apply, Fin.rev_succAbove, vertex_of_face_eq t hι h,
      hι.injective.eq_iff]) fun _ _ => rfl

/-- **The free faces of a triangulated bordism** are the triangles of its ends, in the reversed
order. -/
theorem freeFaces_orbifoldSystem :
    freeFaces (orbifoldSystem t) = endFaces V (reversedEnd τ) (reversedEnd τ') := by
  have hin : ∀ (y : τ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.inVertex v) =
        (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = V.inEnd (τ.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hout : ∀ (y : τ'.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.outVertex v) =
        (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = V.outEnd (τ'.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    rcases exists_end_triangle t ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨reversedSimplex r,
        (faceMapping_orbifoldSystem t t.strictMono_inVertex hin hr).symm⟩
    · exact Or.inr ⟨reversedSimplex r,
        (faceMapping_orbifoldSystem t t.strictMono_outVertex hout hr).symm⟩
  · rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩) <;>
      obtain ⟨r, rfl⟩ := reversedSimplex.surjective r
    · obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.inVertex)
        (Or.inl ⟨r.1, r.2.1, rfl⟩)
        ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans r.2.2)
      exact ⟨a, ha, faceMapping_orbifoldSystem t t.strictMono_inVertex hin hr⟩
    · obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.outVertex)
        (Or.inr ⟨r.1, r.2.1, rfl⟩)
        ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans r.2.2)
      exact ⟨a, ha, faceMapping_orbifoldSystem t t.strictMono_outVertex hout hr⟩

section Datum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)

/-- **An oriented system whose free faces are the triangles of triangulated ends, in the reversed
order, has smooth ends** at the surfaces dual to the ends. -/
theorem hasSmoothEnds_of_freeFaces
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (hT : T.IsOriented W.orientation)
    (hfree : freeFaces T = endFaces W (reversedEnd τ) (reversedEnd τ'))
    (w : Fin T.card → Fin 4 → Fin 4 → ℕ) :
    HasSmoothEnds (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') (V := W)
      (datumData D T w) := by
  obtain ⟨t, -⟩ := exists_bordismTriangulation W τ τ'
  have hsame : freeFaces (orbifoldSystem t) = freeFaces T :=
    (freeFaces_orbifoldSystem t).trans hfree.symm
  refine HasSmoothEnds.of_faces (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
    (V := W) (fun b hb => ?_) hsame.subset (hasSmoothEnds_datumData D t fun _ _ _ => 0)
  obtain ⟨a, ha, e⟩ := hsame.symm.subset ⟨b, hb, rfl⟩
  exact ⟨a, ha, outgoing_eq_of_faceMapping_eq (isOriented_orbifoldSystem t) hT ha hb e, e⟩

end Datum

end FieldTheoryResults.Orbifold

end
