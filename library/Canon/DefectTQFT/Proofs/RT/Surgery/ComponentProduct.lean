/-
Multiplicative functions of closed decorated cobordisms from values of their components.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Exists

/-!
# Products over the components of closed decorated cobordisms

A value for the open parts of closed decorated cobordisms that follows open embeddings carrying
the graphs onto one another gives the function `δ ^ weight` times the product over the
components.  It does not change under diffeomorphisms and is multiplicative.

## Main definitions

* `DefectTQFT.RT.componentProduct`: the function.

## Main results

* `DefectTQFT.RT.componentProduct_congr`, `DefectTQFT.RT.componentProduct_mul`,
  `DefectTQFT.RT.componentProduct_one`, `DefectTQFT.RT.componentProduct_connected`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.ClosedInvariant Set Function
  TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {k : Type w} [Field k]

variable (C) in
/-- Decorated cobordisms from the empty surface to itself. -/
abbrev ClosedGraphCobordism :=
  DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty

/-- The value follows open embeddings that carry the graphs onto one another. -/
def IsNaturalValue
    (val : ∀ X : ClosedGraphCobordism C, Opens X.toBordismB.carrier → k) : Prop :=
  ∀ (M X : ClosedGraphCobordism C) (j : M.toBordismB.carrier → X.toBordismB.carrier),
    IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j → Injective j →
    M.toBordismB.orientation.Preserves X.toBordismB.orientation j →
    X.graph.figure.part (range j) = M.graph.figure.map j →
    ∀ U ∈ components M, ∀ V : Opens X.toBordismB.carrier,
      (V : Set X.toBordismB.carrier) = j '' U → val X V = val M U

/-- `δ ^ weight` times the product of the values of the components. -/
def componentProduct (δ : k)
    (val : ∀ X : ClosedGraphCobordism C, Opens X.toBordismB.carrier → k)
    (X : ClosedGraphCobordism C) : k :=
  δ ^ X.weight * ∏ᶠ U ∈ components X, val X U

variable {δ : k} {val : ∀ X : DecoratedCobordism
  (DecoratedSurface.empty : DecoratedSurface C) (DecoratedSurface.empty : DecoratedSurface C),
  Opens X.toBordismB.carrier → k}

section Embedding

variable {M X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
  (DecoratedSurface.empty : DecoratedSurface C)} {j : M.toBordismB.carrier → X.toBordismB.carrier}
  (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)

/-- The image of an open part under a local diffeomorphism. -/
private def partImage (U : Opens M.toBordismB.carrier) : Opens X.toBordismB.carrier :=
  ⟨j '' U, hl.isLocalHomeomorph.isOpenMap _ U.isOpen⟩

/-- The components in the range of an embedding are the images of the components. -/
private theorem image_components (hinj : Injective j) :
    partImage hl '' components M = {V ∈ components X |
      (V : Set X.toBordismB.carrier) ⊆ range j} := by
  refine Subset.antisymm (image_subset_iff.2 fun U hU => ⟨⟨(hU.1.isCompact.image
    hl.contMDiff.continuous).isClosed, hU.2.image j hl.contMDiff.continuous.continuousOn⟩,
    image_subset_range j _⟩) fun V hV => ?_
  exact ⟨⟨j ⁻¹' V, V.isOpen.preimage hl.contMDiff.continuous⟩,
    ⟨hV.1.1.preimage hl.contMDiff.continuous,
      hV.1.2.preimage_of_isOpenMap hinj hl.isLocalHomeomorph.isOpenMap hV.2⟩,
    Opens.ext (image_preimage_eq_of_subset hV.2)⟩

include hl in
/-- The product over the components in the range of an embedding. -/
private theorem finprod_image (hval : IsNaturalValue val) (hinj : Injective j)
    (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j) :
    ∏ᶠ V ∈ {V ∈ components X | (V : Set X.toBordismB.carrier) ⊆ range j}, val X V =
      ∏ᶠ U ∈ components M, val M U := by
  rw [← image_components hl hinj, finprod_mem_image fun U _ V _ h => Opens.ext
    (image_injective.2 hinj (congrArg (fun W : Opens X.toBordismB.carrier =>
      (W : Set X.toBordismB.carrier)) h :))]
  exact finprod_mem_congr rfl fun U hU => hval M X j hl hinj hor hfig U hU _ rfl

end Embedding

/-- Diffeomorphic cobordisms have one value. -/
theorem componentProduct_congr (hval : IsNaturalValue val) {X X' : ClosedGraphCobordism C}
    (h : X.IsDiffeomorphic X') : componentProduct δ val X = componentProduct δ val X' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  have hr : range ψ = univ := ψ.surjective.range_eq
  have e := finprod_image (val := val) ψ.isLocalDiffeomorph hval ψ.injective hψ.1
    (by rw [hr, BordismFigure.part_univ, hfig])
  simp only [hr, subset_univ, and_true, ofPred_mem_eq] at e
  rw [componentProduct, componentProduct, hw, e]

/-- A cylinder on the empty surface has the value one. -/
theorem componentProduct_one {I : ClosedGraphCobordism C}
    (h : I.IsMappingCylinder (Diffeomorph.refl (𝓡 2)
      (DecoratedSurface.empty (C := C)).surface.carrier ∞)) :
    componentProduct δ val I = 1 := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨ψ, -, -, hw⟩ := h
  have : IsEmpty I.toBordismB.carrier := ψ.toEquiv.isEmpty
  have hI : components I = ∅ := eq_empty_of_forall_notMem fun U hU =>
    isEmptyElim hU.2.nonempty.some
  simp [componentProduct, hw, hI]

/-- The value of a connected cobordism. -/
theorem componentProduct_connected (X : ClosedGraphCobordism C)
    [ConnectedSpace X.toBordismB.carrier] :
    componentProduct δ val X = δ ^ X.weight * val X ⊤ := by
  have hcomp : components X = {⊤} := by
    refine Subset.antisymm (fun U hU => Opens.ext ?_) (singleton_subset_iff.2
      ⟨isClosed_univ, isConnected_univ⟩)
    exact IsClopen.eq_univ ⟨hU.1, U.isOpen⟩ hU.2.nonempty
  rw [componentProduct, hcomp, finprod_mem_singleton]

/-- The values of composites along the empty surface are products. -/
theorem componentProduct_mul (hval : IsNaturalValue val) (hδ : δ ≠ 0)
    {M N X : ClosedGraphCobordism C} (h : M.IsGluing N X) :
    componentProduct δ val X = componentProduct δ val M * componentProduct δ val N := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨j₁, j₂, hg, -, hfig₁, hfig₂, β, -, hw⟩ := h
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (DecoratedSurface.empty (C := C)).surface.carrier ℝ 1) :=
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
  have hfig : X.graph.figure = M.graph.figure.map j₁ ⊔ N.graph.figure.map j₂ :=
    Prod.ext hfig₁ hfig₂
  have hp₁ : X.graph.figure.part (range j₁) = M.graph.figure.map j₁ := by
    rw [hfig, BordismFigure.part_sup]
    rw [BordismFigure.part_eq_self, BordismFigure.part_eq_bot, sup_bot_eq]
    · rintro _ ⟨z, -, rfl⟩ hm
      exact disjoint_left.1 hdis hm (mem_range_self _)
    · rintro _ ⟨w, -, rfl⟩ q hm
      exact disjoint_left.1 hdis hm (mem_range_self _)
    · rintro _ ⟨z, -, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨w, -, rfl⟩ q
      exact mem_range_self _
  have hp₂ : X.graph.figure.part (range j₂) = N.graph.figure.map j₂ := by
    rw [hfig, BordismFigure.part_sup]
    rw [BordismFigure.part_eq_bot, BordismFigure.part_eq_self, bot_sup_eq]
    · rintro _ ⟨z, -, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨w, -, rfl⟩ q
      exact mem_range_self _
    · rintro _ ⟨z, -, rfl⟩ hm
      exact disjoint_left.1 hdis (mem_range_self _) hm
    · rintro _ ⟨w, -, rfl⟩ q hm
      exact disjoint_left.1 hdis (mem_range_self _) hm
  let c₁ := {V ∈ components X | (V : Set X.toBordismB.carrier) ⊆ range j₁}
  let c₂ := {V ∈ components X | (V : Set X.toBordismB.carrier) ⊆ range j₂}
  have hsplit : components X = c₁ ∪ c₂ := by
    refine Subset.antisymm (fun V hV => ?_) (union_subset (sep_subset _ _) (sep_subset _ _))
    by_cases hV₁ : ((V : Set X.toBordismB.carrier) ∩ range j₁).Nonempty
    · exact Or.inl ⟨hV, hV.2.isPreconnected.subset_isClopen
        ⟨(isCompact_range hloc₁.contMDiff.continuous).isClosed,
          hloc₁.isLocalHomeomorph.isOpenMap.isOpen_range⟩ hV₁⟩
    · exact Or.inr ⟨hV, fun x hx =>
        (huniv.superset (mem_univ x)).resolve_left fun h => hV₁ ⟨x, hx, h⟩⟩
  have hd : Disjoint c₁ c₂ := disjoint_left.2 fun V h₁ h₂ => by
    obtain ⟨x, hx⟩ := h₁.1.2.nonempty
    exact disjoint_left.1 hdis (h₁.2 hx) (h₂.2 hx)
  simp only [componentProduct]
  rw [hw, zpow_add₀ hδ, hsplit, finprod_mem_union hd ((finite_components X).sep _)
    ((finite_components X).sep _),
    finprod_image hloc₁ hval hi₁ (fun x => (hl₁ x fun ⟨p, _⟩ => isEmptyElim p.2).2) hp₁,
    finprod_image hloc₂ hval hi₂ (fun x => (hl₂ x fun ⟨p, _⟩ => isEmptyElim p.2).2) hp₂,
    mul_mul_mul_comm]

end DefectTQFT.RT

end
