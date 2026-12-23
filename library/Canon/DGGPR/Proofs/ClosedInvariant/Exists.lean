/-
The closed invariant of decorated cobordisms from the renormalised invariant.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartValue
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Mathlib.Order.CompletePartialOrder

/-!
# The closed invariant

The value of a closed decorated cobordism is `δ ^ weight` times the product over its components
of their renormalised invariants.  It is invariant under diffeomorphisms, is one on the empty
identity, is multiplicative under gluing along the empty surface, and on a connected admissible
cobordism it is `δ ^ weight` times the renormalised invariant of the graph in the manifold.

## Main results

* `DGGPR.ClosedInvariant.exists_closedInvariant`, with the product formula as its last clause.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function TopologicalSpace

noncomputable section

universe w v u

namespace DGGPR.ClosedInvariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)

/-- The components of a closed decorated cobordism, as open sets. -/
def components (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) : Set (Opens X.toBordismB.carrier) :=
  {U | IsClosed (U : Set X.toBordismB.carrier) ∧ IsConnected (U : Set X.toBordismB.carrier)}

open scoped Classical in
/-- The chosen value of a part, and one where there is none. -/
def partValue (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (U : Opens X.toBordismB.carrier) : k :=
  if h : ∃ z, X.IsPartValue θ hF Λ t D δ U z then h.choose else 1

omit [Preadditive C] [BraidedCategory C] in
/-- A closed decorated cobordism has finitely many components. -/
theorem finite_components (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) : (components X).Finite := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  have := Canon.finite_connectedComponents X.toBordismB.carrier
  have hsub : ∀ U ∈ components X, ∀ x ∈ U, (U : Set X.toBordismB.carrier) = connectedComponent x :=
    fun U hU x hx => (hU.2.isPreconnected.subset_connectedComponent hx).antisymm
      (IsClopen.connectedComponent_subset ⟨hU.1, U.isOpen⟩ hx)
  have : Finite (components X) := by
    refine Finite.of_injective (fun U : components X => ConnectedComponents.mk U.2.2.nonempty.some)
      fun U V h => Subtype.ext (Opens.ext ?_)
    rw [hsub _ U.2 _ U.2.2.nonempty.some_mem, hsub _ V.2 _ V.2.2.nonempty.some_mem]
    exact ConnectedComponents.coe_eq_coe.1 h
  exact Set.toFinite _

section Embedding

variable {M X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty} {j : M.toBordismB.carrier → X.toBordismB.carrier}

variable (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)

/-- The image of an open part under a local diffeomorphism. -/
private def image (U : Opens M.toBordismB.carrier) : Opens X.toBordismB.carrier :=
  ⟨j '' U, hl.isLocalHomeomorph.isOpenMap _ U.isOpen⟩

omit [Preadditive C] [BraidedCategory C] in
/-- The image of a component under an injective local diffeomorphism is a component. -/
private theorem image_mem_components {U : Opens M.toBordismB.carrier} (hU : U ∈ components M) :
    image hl U ∈ components X :=
  ⟨(hU.1.isCompact.image hl.contMDiff.continuous).isClosed,
    hU.2.image j hl.contMDiff.continuous.continuousOn⟩

omit [Preadditive C] [BraidedCategory C] in
/-- A component in the range is the image of a component. -/
private theorem exists_image_eq (hinj : Injective j) {V : Opens X.toBordismB.carrier}
    (hV : V ∈ components X) (hr : (V : Set X.toBordismB.carrier) ⊆ range j) :
    ∃ U ∈ components M, image hl U = V := by
  let U : Opens M.toBordismB.carrier :=
    ⟨j ⁻¹' V, V.isOpen.preimage hl.contMDiff.continuous⟩
  refine ⟨U, ⟨hV.1.preimage hl.contMDiff.continuous,
    hV.2.preimage_of_isOpenMap hinj hl.isLocalHomeomorph.isOpenMap hr⟩, Opens.ext ?_⟩
  exact image_preimage_eq_of_subset hr

variable {θ hF Λ t D δ}

/-- Chosen values follow open embeddings that carry the graphs onto one another. -/
private theorem partValue_image (hinj : Injective j)
    (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j)
    {U : Opens M.toBordismB.carrier} (hU : U ∈ components M) :
    partValue θ hF Λ t D δ X (image hl U) = partValue θ hF Λ t D δ M U := by
  have h : M.IsPartValue θ hF Λ t D δ U = X.IsPartValue θ hF Λ t D δ (image hl U) :=
    funext fun z =>
      propext (DecoratedCobordism.isPartValue_image_iff hl hinj hor hfig hU.1 rfl z)
  simp only [partValue]
  split_ifs with h₁ h₂ h₂
  · congr 1
    exact h.symm
  · exact absurd (h ▸ h₁) h₂
  · exact absurd (h ▸ h₂) h₁
  · rfl

/-- The product over the components in the range of an open embedding. -/
private theorem finprod_image (hinj : Injective j)
    (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j) :
    ∏ᶠ V ∈ image hl '' components M, partValue θ hF Λ t D δ X V =
      ∏ᶠ U ∈ components M, partValue θ hF Λ t D δ M U := by
  rw [finprod_mem_image fun U _ V _ h => Opens.ext
    (image_injective.2 hinj (congrArg (fun W : Opens X.toBordismB.carrier =>
      (W : Set X.toBordismB.carrier)) h :))]
  exact finprod_mem_congr rfl fun U hU => partValue_image hl hinj hor hfig hU

end Embedding

variable {θ hF Λ t D δ}

omit [MonoidalCategory C] [RigidCategory C] [Preadditive C] [BraidedCategory C] in
/-- A figure that is the union of the images of two figures has in the range of the first map
the image of the first, when the ranges are disjoint. -/
private theorem part_range_of_union {X M N : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) N] {a : M → X} {b : N → X}
    (hab : Disjoint (range a) (range b)) {T : BordismFigure C X} {S : BordismFigure C M}
    {R : BordismFigure C N} (h₁ : T.1 = (S.map a).1 ∪ (R.map b).1)
    (h₂ : T.2 = (S.map a).2 ∪ (R.map b).2) : T.part (range a) = S.map a := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
  · rintro ⟨hz, hza⟩
    rcases (h₁ ▸ hz : z ∈ (S.map a).1 ∪ (R.map b).1) with h | ⟨z₀, -, rfl⟩
    exacts [h, absurd (mem_range_self _) (disjoint_left.1 hab hza)]
  · refine ⟨h₁ ▸ Or.inl hz, ?_⟩
    obtain ⟨z₀, -, rfl⟩ := hz
    exact mem_range_self _
  · rintro ⟨hw, hwa⟩
    rcases (h₂ ▸ hw : w ∈ (S.map a).2 ∪ (R.map b).2) with h | ⟨w₀, -, rfl⟩
    · exact h
    · exact absurd (mem_range_self _)
        (disjoint_left.1 hab (hwa ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩))
  · refine ⟨h₂ ▸ Or.inl hw, ?_⟩
    obtain ⟨w₀, -, rfl⟩ := hw
    exact fun q => mem_range_self _

/-- **The closed invariant.**  If the renormalised invariant of closed connected manifolds with
a graph with a projective colour exists and is invariant under diffeomorphisms of pairs, there
is a function of closed decorated cobordisms that is invariant under diffeomorphisms, one on the
empty identity, multiplicative, and `δ ^ weight` times the renormalised invariant on connected
admissible cobordisms. -/
theorem exists_closedInvariant (hδ : δ ≠ 0)
    (hex : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      (o : Manifold.Orientation (𝓡 3) N) (T : InManifold C o),
      (∃ e ∈ T.strands, Projective e.2.2.2) → ∀ e ∈ T.strands, Projective e.2.2.2 →
        ∃ z : k, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T e.2.2.2 z)
    (hinv : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      (o : Manifold.Orientation (𝓡 3) N) (T : InManifold C o),
      (∃ e ∈ T.strands, Projective e.2.2.2) →
      ∀ (N' : Type) [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
        [IsManifold (𝓡 3) ∞ N'] [T2Space N'] [CompactSpace N'] [ConnectedSpace N']
        (o' : Manifold.Orientation (𝓡 3) N') (T' : InManifold C o')
        (f : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N'), Lyubashenko.IsPairDiffeomorphism f T T' →
        ∀ (V V' : C) (z z' : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T V z →
          Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T' V' z' → z = z') :
    ∃ Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k,
      (∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' →
          Z X = Z X') ∧
      (∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, I.IsAdmissible →
          I.IsMappingCylinder (Diffeomorph.refl (𝓡 2)
            (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ∞) → Z I = 1) ∧
      (∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X →
          Z X = Z M * Z N) ∧
      (∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty), X.IsAdmissible → ConnectedSpace X.toBordismB.carrier →
          ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
            (∀ e ∈ T.strands, Projective e.2.2.2 →
              ∃ z, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T e.2.2.2 z) ∧
            ∀ (V : C) (z : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T V z →
              Z X = δ ^ X.weight * z) ∧
      ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty,
        Z X = δ ^ X.weight * ∏ᶠ U ∈ components X, partValue θ hF Λ t D δ X U := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  refine ⟨fun X => δ ^ X.weight * ∏ᶠ U ∈ components X, partValue θ hF Λ t D δ X U,
    fun X X' _ _ h => ?_, fun I _ h => ?_, fun M N X _ _ h => ?_, fun X hX hc => ?_,
    fun X => rfl⟩
  · obtain ⟨ψ, hψ, hfig, hw⟩ := h
    have hl := ψ.isLocalDiffeomorph
    have hr : range ψ = univ := ψ.surjective.range_eq
    have himg : components X' = image hl '' components X :=
      Subset.antisymm (fun V hV => exists_image_eq hl ψ.injective hV (hr ▸ subset_univ _))
        (image_subset_iff.2 fun U hU => image_mem_components hl hU)
    simp only [hw, himg]
    rw [finprod_image hl ψ.injective hψ.1 (by rw [hr, BordismFigure.part_univ, hfig])]
  · obtain ⟨ψ, -, -, hw⟩ := h
    have : IsEmpty I.toBordismB.carrier := ψ.toEquiv.isEmpty
    have hI : components I = ∅ := eq_empty_of_forall_notMem fun U hU =>
      isEmptyElim hU.2.nonempty.some
    simp [hw, hI]
  · obtain ⟨j₁, j₂, hg, -, hfig₁, hfig₂, β, -, hw⟩ := h
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
      AlgebraicTopology.singularCohomologyB.subsingleton_of_isEmpty _ _ _
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero] at hw
    obtain ⟨-, ⟨hi₁, hi₂⟩, ⟨huniv, heq⟩, hl₁, hl₂, -⟩ := hg
    have hloc₁ : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ := fun x =>
      (hl₁ x fun ⟨p, _⟩ => isEmptyElim p.2).1
    have hloc₂ : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ := fun x =>
      (hl₂ x fun ⟨p, _⟩ => isEmptyElim p.2).1
    have hdis : Disjoint (range j₁) (range j₂) := disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
      isEmptyElim ((heq a b).1 (ha.trans hb.symm)).choose
    have hseam : range (j₁ ∘ M.toBordismB.outEnd) = ∅ := range_eq_empty _
    simp only [hseam, mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq] at hfig₁
    have hp₁ := part_range_of_union hdis hfig₁ hfig₂
    have hp₂ := part_range_of_union hdis.symm (hfig₁.trans (union_comm _ _))
      (hfig₂.trans (union_comm _ _))
    have himg : components X = image hloc₁ '' components M ∪ image hloc₂ '' components N := by
      refine Subset.antisymm (fun V hV => ?_) (union_subset
        (image_subset_iff.2 fun U hU => image_mem_components hloc₁ hU)
        (image_subset_iff.2 fun U hU => image_mem_components hloc₂ hU))
      by_cases hV₁ : ((V : Set X.toBordismB.carrier) ∩ range j₁).Nonempty
      · exact Or.inl (exists_image_eq hloc₁ hi₁ hV (hV.2.isPreconnected.subset_isClopen
          ⟨(isCompact_range hloc₁.contMDiff.continuous).isClosed,
            hloc₁.isLocalHomeomorph.isOpenMap.isOpen_range⟩ hV₁))
      · refine Or.inr (exists_image_eq hloc₂ hi₂ hV fun x hx => ?_)
        exact (huniv.superset (mem_univ x)).resolve_left fun h => hV₁ ⟨x, hx, h⟩
    have hd : Disjoint (image hloc₁ '' components M) (image hloc₂ '' components N) := by
      rw [disjoint_left]
      rintro _ ⟨U, hU, rfl⟩ ⟨U', -, he⟩
      obtain ⟨x, hx⟩ := hU.2.nonempty
      obtain ⟨y, -, hy⟩ := (congrArg (fun W : Opens X.toBordismB.carrier =>
        (W : Set X.toBordismB.carrier)) he).superset (mem_image_of_mem j₁ hx)
      exact disjoint_left.1 hdis (mem_range_self x) ⟨y, hy⟩
    show δ ^ X.weight * _ = (δ ^ M.weight * _) * (δ ^ N.weight * _)
    rw [hw, zpow_add₀ hδ, himg, finprod_mem_union hd ((finite_components M).image _)
      ((finite_components N).image _),
      finprod_image hloc₁ hi₁ (fun x => (hl₁ x fun ⟨p, _⟩ => isEmptyElim p.2).2) hp₁,
      finprod_image hloc₂ hi₂ (fun x => (hl₂ x fun ⟨p, _⟩ => isEmptyElim p.2).2) hp₂,
      mul_mul_mul_comm]
  · obtain ⟨T, hT, hTex, hv⟩ := DecoratedCobordism.exists_connected_value hex hX hc
    refine ⟨T, hT, hTex, fun V z hz => ?_⟩
    have hcomp : components X = {⊤} := by
      refine Subset.antisymm (fun U hU => Opens.ext ?_) (singleton_subset_iff.2
        ⟨isClosed_univ, isConnected_univ⟩)
      exact IsClopen.eq_univ ⟨hU.1, U.isOpen⟩ hU.2.nonempty
    have hz' := hv V z hz
    show δ ^ X.weight * _ = _
    rw [hcomp, finprod_mem_singleton, partValue, dif_pos ⟨z, hz'⟩]
    exact congrArg _ ((Exists.choose_spec
      (⟨z, hz'⟩ : ∃ z, X.IsPartValue θ hF Λ t D δ ⊤ z)).unique hinv hz')

end DGGPR.ClosedInvariant

end
