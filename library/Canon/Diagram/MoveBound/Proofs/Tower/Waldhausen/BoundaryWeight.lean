/-
The weight of the boundary of a listed manifold.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarDisc
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary

/-!
# The weight of the boundary

The boundary of a listed three-manifold is a union of triangles on its labels.  So it has no
more components than labels, and a homomorphism of the group of a component to the group of two
elements is fixed by its values on the pairs of labels.  This bounds the weight of the boundary
by the fifth power of the number of labels.

## Main results

* `LowDimensionalTopology.Tower.homTwoCard_le_of_retract`: the count of a retract of a complex.
* `LowDimensionalTopology.Tower.surfaceWeight_boundary_le`: the weight of the boundary.
-/

open Set Function Topology Canon AbstractSimplicialComplex
open NormalSurfaces NormalSurfaces.Haken Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A retract of a complex has few homomorphisms to the group of two elements**: each is fixed
by its values on the pairs of vertices. -/
theorem homTwoCard_le_of_retract {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι)
    {C : Type*} [TopologicalSpace C] [PathConnectedSpace C] (i : C(C, K.stdRealization))
    (r : C(K.stdRealization, C)) (h : ∀ x, r (i x) = x) :
    homTwoCard C ≤ 2 ^ Fintype.card ι ^ 2 := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := C)
  rw [homTwoCard_eq (r (i x))]
  set x₀ := i x
  let Φ : (FundamentalGroup C (r x₀) →* Multiplicative (ZMod 2)) →
      ι × ι → Multiplicative (ZMod 2) :=
    fun φ p => φ (FundamentalGroup.map r x₀ (EdgeGroup.edgeLoop K x₀ p))
  refine (Nat.card_le_card_of_injective Φ fun φ ψ hφψ => ?_).trans (le_of_eq ?_)
  · -- every loop of the retract comes from the complex
    refine MonoidHom.ext fun a => ?_
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    let δ : Path x₀ x₀ :=
      (γ.map i.continuous).cast (congrArg i (h x)).symm (congrArg i (h x)).symm
    have ha : FundamentalGroup.map r x₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk δ)) = a := by
      show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.map r.continuous)) = a
      have e : δ.map r.continuous = γ := Path.ext (funext fun t => h (γ t))
      rw [e, hγ]
    have hgen : (φ.comp (FundamentalGroup.map r x₀)).comp (EdgeGroup.toFundamentalGroup K x₀) =
        (ψ.comp (FundamentalGroup.map r x₀)).comp (EdgeGroup.toFundamentalGroup K x₀) :=
      PresentedGroup.ext fun p => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
          MonoidHom.comp_apply, show EdgeGroup.toFundamentalGroup K x₀ (PresentedGroup.of p) =
            EdgeGroup.edgeLoop K x₀ p from PresentedGroup.toGroup.of _]
        exact congrFun hφψ p
    obtain ⟨c, -, hc⟩ := EdgeGroup.exists_baseTransport_eq K x₀
    have e := hc δ
    rw [EdgeGroup.baseTransport_loop, inv_eq_iff_eq_inv] at e
    have hval := DFunLike.congr_fun hgen ((EdgeGroup.edgeTransport K).toFun δ)
    simp only [MonoidHom.comp_apply] at hval
    have hconj : ∀ θ : FundamentalGroup C (r x₀) →* Multiplicative (ZMod 2), ∀ u v,
        θ (FundamentalGroup.map r x₀ (u⁻¹ * v * u)⁻¹) =
          (θ (FundamentalGroup.map r x₀ v))⁻¹ := fun θ u v => by
      simp only [map_inv, map_mul]
      rw [mul_right_comm, inv_mul_cancel, one_mul]
    rw [← ha, e, hconj, hconj, hval]
  · rw [Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card, sq]

variable {d : ℕ × List (List ℕ)}

variable (d) in
/-- The complex of the triangles of the boundary of a list on its used labels. -/
def boundaryComplex : AbstractSimplicialComplex (Fin (listTriangulation d).numVertices) where
  faces := {s | s.Nonempty ∧
    (s.card = 1 ∨ ∃ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F ∧ s ⊆ F)}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ => ⟨hs, fun _ hts ht => ⟨ht, h.elim
    (fun h1 => Or.inl (le_antisymm ((Finset.card_le_card hts).trans h1.le) ht.card_pos))
    fun ⟨F, hF, hsF⟩ => Or.inr ⟨F, hF, hts.trans hsF⟩⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inl (Finset.card_singleton v)⟩

/-- The faces of the complex of the boundary. -/
theorem mem_faces_boundaryComplex {s : Finset (Fin (listTriangulation d).numVertices)} :
    s ∈ (boundaryComplex d).faces ↔ s.Nonempty ∧
      (s.card = 1 ∨ ∃ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F ∧ s ⊆ F) :=
  Iff.rfl

/-- A face of one vertex has one point. -/
theorem subsingleton_closedFace {ι : Type*} [Fintype ι] {s : Finset ι} (hs : s.card = 1) :
    (closedFace s).Subsingleton := by
  classical
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
  refine fun x hx y hy => funext fun w => ?_
  by_cases hw : w = v
  · subst hw
    rw [← Fintype.sum_eq_single w fun u hu => hx.2 u (by simpa using hu),
      ← Fintype.sum_eq_single w fun u hu => hy.2 u (by simpa using hu), hx.1.2, hy.1.2]
  · rw [hx.2 w (by simpa using hw), hy.2 w (by simpa using hw)]

/-- **The weight of the boundary of a list.** -/
theorem surfaceWeight_boundary_le
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) {s : ℕ} (hl : d.1 ≤ s) :
    Canon.surfaceWeight (TopManifold.boundary 3 (tetrahedraSpace d)) ≤ (s + 2) ^ 5 := by
  classical
  rw [hman.boundary_eq_other]
  set T := listTriangulation d
  let K := boundaryComplex d
  let n := T.numVertices
  have hM := hman.toOther
  have := compactSpace_tetrahedraSpace (d := d)
  have := hM.t2Space
  have : SecondCountableTopology (tetrahedraSpace d) := inferInstance
  have hX := T.isPLManifoldSet_geometricComplex hM
  set B := manifoldBoundary 3 (tetrahedraSpace d)
  have : CompactSpace B :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary (n := 3)).isCompact
  have hB : IsTopologicalManifoldWithBoundary 2 B :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hM.manifoldInterior_boundary_eq_univ
  have := hB.locallyPathConnectedSpace
  have := hB.finite_connectedComponents
  -- the boundary among the triangles
  let f : B → Fin n → ℝ := fun b => (T.spaceHomeo.symm b.1).1
  have hfc : Continuous f := continuous_subtype_val.comp
    (T.spaceHomeo.symm.continuous.comp continuous_subtype_val)
  have hfinj : Injective f := fun a b e =>
    Subtype.ext (T.spaceHomeo.symm.injective (Subtype.ext e))
  have hfpl : ∀ b, f b ∈ plBoundary 3 T.geometricComplex.space := fun b =>
    (T.mem_plBoundary_iff hM (T.spaceHomeo.symm b.1)).2 (by simp)
  have hftri : ∀ b, ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ f b ∈ closedFace F := fun b =>
    Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary hX (hfpl b)
  have htri : ∀ F, T.tetraComplex.IsBoundaryTriangle F → closedFace F ⊆ range f := by
    intro F hF x hx
    have hxb := Triangulation.closedSimplex_subset_plBoundary hX hF hx
    exact ⟨⟨T.spaceHomeo ⟨x, hxb.1⟩, (T.mem_plBoundary_iff hM ⟨x, hxb.1⟩).1 hxb⟩,
      by simp [f]⟩
  have hfK : ∀ b, f b ∈ K.stdRealization := fun b => by
    obtain ⟨F, hF, hb⟩ := hftri b
    refine closedFace_subset_realization K ?_ hb
    refine mem_faces_boundaryComplex.2
      ⟨Finset.nonempty_iff_ne_empty.2 fun h0 => ?_, Or.inr ⟨F, hF, subset_rfl⟩⟩
    subst h0
    have h1 : ∑ i, f b i = 1 := hb.1.2
    simp [fun i => hb.2 i (Finset.notMem_empty i)] at h1
  let j : B → K.stdRealization := fun b => ⟨f b, hfK b⟩
  have hj : IsClosedEmbedding j :=
    (hfc.subtype_mk hfK).isClosedEmbedding fun a b e => hfinj (congrArg Subtype.val e :)
  -- outside the boundary there are single vertices only
  have hout : (range j)ᶜ.Finite := by
    refine ((Set.finite_range fun v : Fin n => ({v} : Finset (Fin n))).biUnion
      fun t ht => ?_ : (⋃ t ∈ range (fun v : Fin n => ({v} : Finset (Fin n))),
        (Subtype.val ⁻¹' closedFace t : Set K.stdRealization)).Finite).subset fun x hx => ?_
    · obtain ⟨v, rfl⟩ := ht
      exact ((subsingleton_closedFace (Finset.card_singleton v)).preimage
        Subtype.val_injective).finite
    · obtain ⟨t, htK, hxt⟩ := mem_iUnion₂.1 x.2
      obtain ⟨-, ht | ⟨F, hF, htF⟩⟩ := mem_faces_boundaryComplex.1 htK
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 ht
        exact mem_iUnion₂.2 ⟨_, ⟨v, rfl⟩, hxt⟩
      · obtain ⟨b, hb⟩ := htri F hF (closedFace_mono htF hxt)
        exact absurd ⟨b, Subtype.ext hb⟩ hx
  have hjo : IsOpenEmbedding j := ⟨hj.isEmbedding, isClosed_compl_iff.1 hout.isClosed⟩
  have hn_le : n ≤ d.1 + 1 := by
    simpa using Fintype.card_le_of_injective _ (strictMono_labelAt (d := d)).injective
  -- each component has few homomorphisms and no boundary
  have hterm : ∀ c : ConnectedComponents B,
      surfaceComplexity (ConnectedComponents.mk ⁻¹' {c}) ^ 2 ≤ (n ^ 2) ^ 2 := by
    intro c
    obtain ⟨b₀, rfl⟩ := ConnectedComponents.surjective_coe c
    set C : Set B := ConnectedComponents.mk ⁻¹' {(b₀ : ConnectedComponents B)} with hC
    have hCeq : C = connectedComponent b₀ := connectedComponents_preimage_singleton
    have hCo : IsOpen C := hCeq ▸ isOpen_connectedComponent
    have hCc : IsClosed C := hCeq ▸ isClosed_connectedComponent
    have : ConnectedSpace C :=
      isConnected_iff_connectedSpace.1 (hCeq ▸ isConnected_connectedComponent)
    have hCe := hCo.isOpenEmbedding_subtypeVal
    have hCm := hB.of_isOpenEmbedding hCe
    have := hCm.locallyPathConnectedSpace
    have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hCb : manifoldBoundary 2 C = ∅ := manifoldBoundary_eq_empty_iff.2 <|
      eq_univ_of_forall fun p =>
        (OpenPartialHomeomorph.mem_manifoldInterior_iff (hCe.toOpenPartialHomeomorph _)
          (by simp)).2 (hM.manifoldInterior_boundary_eq_univ ▸ mem_univ _)
    let i : C(C, K.stdRealization) := ⟨fun p => j p.1, hj.continuous.comp continuous_subtype_val⟩
    have hio : IsOpenEmbedding i := hjo.comp hCe
    have hic : IsClosed (range i) := by
      rw [show range i = j '' C from (range_comp j Subtype.val).trans (by rw [Subtype.range_coe])]
      exact hj.isClosedMap C hCc
    let p₀ : C := ⟨b₀, rfl⟩
    have hrc : Continuous (Function.extend i id fun _ => p₀) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ range i
      · obtain ⟨p, rfl⟩ := hx
        refine (hio.continuousAt_iff).1 ?_
        rw [show (Function.extend i id fun _ => p₀) ∘ i = id from
          funext fun q => hio.injective.extend_apply id (fun _ => p₀) q]
        exact continuousAt_id
      · refine (continuousAt_const (y := p₀)).congr ?_
        filter_upwards [hic.isOpen_compl.mem_nhds hx] with q hq
        exact (Function.extend_apply' id (fun _ => p₀) q hq).symm
    have hhom : homTwoCard C ≤ 2 ^ n ^ 2 := by
      simpa using homTwoCard_le_of_retract K i ⟨_, hrc⟩ fun p =>
        hio.injective.extend_apply id (fun _ => p₀) p
    have : IsEmpty (manifoldBoundary 2 C) := Set.isEmpty_coe_sort.2 hCb
    have : IsEmpty (ConnectedComponents (manifoldBoundary 2 C)) :=
      ⟨fun q => (ConnectedComponents.surjective_coe q).elim fun a _ => isEmptyElim a⟩
    refine Nat.pow_le_pow_left ?_ 2
    show Nat.log 2 (homTwoCard C) + Nat.card (ConnectedComponents (manifoldBoundary 2 C)) ≤ n ^ 2
    rw [Nat.card_of_isEmpty, add_zero]
    exact (Nat.log_mono_right hhom).trans (Nat.log_pow one_lt_two _).le
  -- every component holds a vertex
  have hcount : Nat.card (ConnectedComponents B) ≤ n := by
    have hvertex : ∀ c : ConnectedComponents B, ∃ (v : Fin n) (b : B),
        (b : ConnectedComponents B) = c ∧ f b = Pi.single v 1 := by
      intro c
      obtain ⟨b₀, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨F, hF, hb₀⟩ := hftri b₀
      obtain ⟨v, hv⟩ : ∃ v, f b₀ v ≠ 0 := by
        by_contra h
        push Not at h
        have h1 : ∑ w, f b₀ w = 1 := hb₀.1.2
        simp [h] at h1
      obtain ⟨b, hb⟩ := htri F hF (single_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hb₀ hv))
      refine ⟨v, b, ConnectedComponents.coe_eq_coe'.2 ?_, hb⟩
      have hconn : IsPreconnected (f ⁻¹' closedFace F) :=
        (hfc.isClosedEmbedding hfinj).isEmbedding.isInducing.isPreconnected_image.1 (by
          rw [image_preimage_eq_of_subset (htri F hF)]
          exact (convex_closedFace F).isPreconnected)
      exact hconn.subset_connectedComponent hb₀ (show f b ∈ closedFace F from hb ▸
        single_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hb₀ hv))
    choose v b hbc hbv using hvertex
    refine (Nat.card_le_card_of_injective v fun c c' e => ?_).trans (Nat.card_fin n).le
    rw [← hbc c, ← hbc c', hfinj ((hbv c).trans (e ▸ (hbv c').symm))]
  have := Fintype.ofFinite (ConnectedComponents B)
  calc Canon.surfaceWeight B
      = ∑ c : ConnectedComponents B,
          surfaceComplexity (ConnectedComponents.mk ⁻¹' {c}) ^ 2 :=
        finsum_eq_sum_of_fintype _
    _ ≤ ∑ _c : ConnectedComponents B, (n ^ 2) ^ 2 := Finset.sum_le_sum fun c _ => hterm c
    _ = Nat.card (ConnectedComponents B) * (n ^ 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ n * (n ^ 2) ^ 2 := Nat.mul_le_mul_right _ hcount
    _ = n ^ 5 := by ring
    _ ≤ (s + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5

end LowDimensionalTopology.Tower
