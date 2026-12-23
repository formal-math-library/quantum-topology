/-
Products over the components of closed decorated cobordisms.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Exists

/-!
# Products over components

A quantity of the components of closed decorated cobordisms that follows open embeddings gives
a function of closed decorated cobordisms that is invariant under diffeomorphisms and
multiplicative under gluing along the empty surface, with any power of a non-zero number for
the weight.

## Main definitions

* `SkeinStructure.GraphBasis.componentProduct`: the product.

## Main results

* `SkeinStructure.GraphBasis.componentProduct_congr`, `componentProduct_mul`,
  `componentProduct_one`, `componentProduct_connected`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The closed cobordisms. -/
abbrev Closed (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :=
  DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty

/-- The clopen connected parts of a closed cobordism: `ClosedInvariant.components`, stated for
categories with right duals only. -/
def componentSet (X : Closed C) : Set (Opens X.toBordismB.carrier) :=
  {U | IsClosed (U : Set X.toBordismB.carrier) ∧ IsConnected (U : Set X.toBordismB.carrier)}

/-- There are finitely many components. -/
theorem finite_componentSet [BraidedCategory C] (X : Closed C) : (componentSet X).Finite :=
  letI : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  ClosedInvariant.finite_components X

/-- A quantity of parts follows open embeddings that carry the graphs onto one another. -/
def FollowsEmbeddings (p : ∀ X : Closed C, Opens X.toBordismB.carrier → k) : Prop :=
  ∀ (M X : Closed C) (j : M.toBordismB.carrier → X.toBordismB.carrier),
    IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j → Function.Injective j →
    M.toBordismB.orientation.Preserves X.toBordismB.orientation j →
    X.graph.figure.part (range j) = M.graph.figure.map j →
    ∀ (U : Opens M.toBordismB.carrier) (V : Opens X.toBordismB.carrier),
      U ∈ componentSet M → (V : Set X.toBordismB.carrier) = j '' U → p X V = p M U

variable (p : ∀ X : Closed C, Opens X.toBordismB.carrier → k) (δ : k)

/-- A power of `δ` for the weight times the product of `p` over the components. -/
def componentProduct (X : Closed C) : k :=
  δ ^ X.weight * ∏ᶠ U ∈ componentSet X, p X U

variable {p δ}

/-- A connected cobordism has one factor. -/
theorem componentProduct_connected (X : Closed C) [ConnectedSpace X.toBordismB.carrier] :
    componentProduct p δ X = δ ^ X.weight * p X ⊤ := by
  have : componentSet X = {⊤} := by
    refine Subset.antisymm (fun U hU => Opens.ext ?_) (singleton_subset_iff.2
      ⟨isClosed_univ, isConnected_univ⟩)
    exact IsClopen.eq_univ ⟨hU.1, U.isOpen⟩ hU.2.nonempty
  rw [componentProduct, this, finprod_mem_singleton]

/-- A cobordism without points has the value one, at weight zero. -/
theorem componentProduct_one {I : Closed C} [IsEmpty I.toBordismB.carrier] (hw : I.weight = 0) :
    componentProduct p δ I = 1 := by
  have hI : componentSet I = ∅ :=
    eq_empty_of_forall_notMem fun U hU => isEmptyElim hU.2.nonempty.some
  simp [componentProduct, hw, hI]

section Embedding

variable {M X : Closed C} {j : M.toBordismB.carrier → X.toBordismB.carrier}
  (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hinj : Function.Injective j)

/-- The components in the range of an embedding. -/
def imagePart (U : Opens M.toBordismB.carrier) : Opens X.toBordismB.carrier :=
  ⟨j '' U, hl.isLocalHomeomorph.isOpenMap _ U.isOpen⟩

include hl hinj

/-- Components with equal images are equal. -/
theorem imagePart_injective : Function.Injective (imagePart hl) := fun U U' h => by
  refine Opens.ext (image_injective.2 hinj ?_)
  exact congrArg (fun W : Opens X.toBordismB.carrier => (W : Set X.toBordismB.carrier)) h

/-- The components in the range are the images of the components. -/
theorem image_componentSet :
    imagePart hl '' componentSet M =
      {V ∈ componentSet X | (V : Set X.toBordismB.carrier) ⊆ range j} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩
    exact ⟨⟨(hU.1.isCompact.image hl.contMDiff.continuous).isClosed,
      hU.2.image j hl.contMDiff.continuous.continuousOn⟩, image_subset_range j _⟩
  · rintro V ⟨hV, hr⟩
    refine ⟨⟨j ⁻¹' V, V.isOpen.preimage hl.contMDiff.continuous⟩,
      ⟨hV.1.preimage hl.contMDiff.continuous,
        hV.2.preimage_of_isOpenMap hinj hl.isLocalHomeomorph.isOpenMap hr⟩, Opens.ext ?_⟩
    exact image_preimage_eq_of_subset hr

/-- The product over the components in the range. -/
theorem finprod_range (hp : FollowsEmbeddings p)
    (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j) :
    ∏ᶠ V ∈ {V ∈ componentSet X | (V : Set X.toBordismB.carrier) ⊆ range j}, p X V =
      ∏ᶠ U ∈ componentSet M, p M U := by
  rw [← image_componentSet hl hinj, finprod_mem_image ((imagePart_injective hl hinj).injOn)]
  exact finprod_mem_congr rfl fun U hU => hp M X j hl hinj hor hfig U _ hU rfl

end Embedding

/-- Diffeomorphic cobordisms have one product. -/
theorem componentProduct_congr (hp : FollowsEmbeddings p) {X X' : Closed C}
    (h : X.IsDiffeomorphic X') : componentProduct p δ X = componentProduct p δ X' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  have hr : range ψ = univ := ψ.surjective.range_eq
  have e := finprod_range (p := p) ψ.isLocalDiffeomorph ψ.injective hp hψ.1
    (by rw [hr, BordismFigure.part_univ, hfig])
  simp only [hr, subset_univ, and_true, ofPred_mem_eq] at e
  rw [componentProduct, componentProduct, hw, e]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The union of two figures with disjoint carriers has in the carrier of one that one. -/
theorem part_range_left {X M N : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) N] {a : M → X} {b : N → X}
    (hab : Disjoint (range a) (range b)) {T : BordismFigure C X} {S : BordismFigure C M}
    {R : BordismFigure C N} (h : T = S.map a ⊔ R.map b) : T.part (range a) = S.map a := by
  rw [h, BordismFigure.part_sup, BordismFigure.part_eq_self (T := S.map a),
    BordismFigure.part_eq_bot (T := R.map b), sup_bot_eq]
  · rintro _ ⟨z, -, rfl⟩
    exact fun hz => disjoint_left.1 hab hz (mem_range_self _)
  · rintro _ ⟨w, -, rfl⟩ q hq
    exact disjoint_left.1 hab hq (mem_range_self _)
  · rintro _ ⟨z, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨w, -, rfl⟩ q
    exact mem_range_self _

/-- The product of a gluing along the empty surface is that of the products. -/
theorem componentProduct_mul [BraidedCategory C] (hp : FollowsEmbeddings p) (hδ : δ ≠ 0)
    {M N X : Closed C} (h : M.IsGluing N X) :
    componentProduct p δ X = componentProduct p δ M * componentProduct p δ N := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨j₁, j₂, hg, -, hfig₁, hfig₂, β, -, hw⟩ := h
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.subsingleton_of_isEmpty _ _ _
  rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero] at hw
  obtain ⟨-, ⟨hi₁, hi₂⟩, ⟨huniv, heq⟩, hl₁, hl₂, -⟩ := hg
  have hloc₁ : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ := fun x =>
    (hl₁ x fun ⟨q, _⟩ => isEmptyElim q.2).1
  have hloc₂ : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ := fun x =>
    (hl₂ x fun ⟨q, _⟩ => isEmptyElim q.2).1
  have hdis : Disjoint (range j₁) (range j₂) := disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
    isEmptyElim ((heq a b).1 (ha.trans hb.symm)).choose
  have hseam : range (j₁ ∘ M.toBordismB.outEnd) = ∅ := range_eq_empty _
  simp only [hseam, mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq] at hfig₁
  have hsum : X.graph.figure = M.graph.figure.map j₁ ⊔ N.graph.figure.map j₂ :=
    Prod.ext hfig₁ hfig₂
  have hopen₁ : IsClopen (range j₁) :=
    ⟨(isCompact_range hloc₁.contMDiff.continuous).isClosed,
      hloc₁.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  let A := {V ∈ componentSet X | (V : Set X.toBordismB.carrier) ⊆ range j₁}
  let B := {V ∈ componentSet X | (V : Set X.toBordismB.carrier) ⊆ range j₂}
  have hAB : componentSet X = A ∪ B := by
    refine Subset.antisymm (fun V hV => ?_) (union_subset (fun V h => h.1) fun V h => h.1)
    by_cases hne : ((V : Set X.toBordismB.carrier) ∩ range j₁).Nonempty
    · exact Or.inl ⟨hV, hV.2.isPreconnected.subset_isClopen hopen₁ hne⟩
    · exact Or.inr ⟨hV, fun x hx =>
        (huniv.superset (mem_univ x)).resolve_left fun h => hne ⟨x, hx, h⟩⟩
  have hd : Disjoint A B := disjoint_left.2 fun V h₁ h₂ => by
    obtain ⟨x, hx⟩ := h₁.1.2.nonempty
    exact disjoint_left.1 hdis (h₁.2 hx) (h₂.2 hx)
  have e₁ := finprod_range (p := p) hloc₁ hi₁ hp (fun x => (hl₁ x fun ⟨q, _⟩ => isEmptyElim q.2).2)
    (part_range_left hdis hsum)
  have e₂ := finprod_range (p := p) hloc₂ hi₂ hp (fun x => (hl₂ x fun ⟨q, _⟩ => isEmptyElim q.2).2)
    (part_range_left hdis.symm (hsum.trans (sup_comm _ _)))
  rw [componentProduct, componentProduct, componentProduct, hw, zpow_add₀ hδ, hAB,
    finprod_mem_union hd ((finite_componentSet X).subset fun V h => h.1)
      ((finite_componentSet X).subset fun V h => h.1)]
  show _ * ((∏ᶠ V ∈ A, p X V) * ∏ᶠ V ∈ B, p X V) = _
  rw [e₁, e₂, mul_mul_mul_comm]

end SkeinStructure.GraphBasis

end
