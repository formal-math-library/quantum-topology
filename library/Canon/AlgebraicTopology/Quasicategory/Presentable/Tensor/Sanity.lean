import Canon.AlgebraicTopology.Quasicategory.Presentable.Tensor
import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization.Sanity
import Mathlib.Data.Countable.Small

universe w u

open CategoryTheory Opposite MonoidalClosed Simplicial SSet

noncomputable section

namespace TensorSanity

/-- Agreement: `Ab(X)` (Lurie's `Fun^Π(Lat^op, X)`) is `Fun^Π(N(Lat^op), X)`. -/
theorem abelianGroupObjects_eq_funPreservingFiniteProducts (X : SSet.{u + 1}) :
    abelianGroupObjects X = funPreservingFiniteProducts (nerve AbLattice.{u}ᵒᵖ) X := rfl

/-- Characterisation: a functor preserving small limits preserves finite products,
`Fun^R(C, D) ⊆ Fun^Π(C, D)`. -/
theorem funPreservingSmallLimits_le (C D : SSet.{u}) :
    funPreservingSmallLimits.{w} C D ≤ funPreservingFiniteProducts C D := by
  intro n σ hσ f K _ _ p c hc
  exact hσ f K (fun _ => inferInstance) p c hc

/-- Degenerate: every functor into a terminal ∞-category preserves finite products,
`Fun^Π(C, ∗) = Fun(C, ∗)`. -/
theorem funPreservingFiniteProducts_eq_top {C T : SSet.{u}} (hT : Limits.IsTerminal T) :
    funPreservingFiniteProducts C T = ⊤ := by
  refine eq_top_iff.2 ?_
  intro n σ _ f
  exact CommMonSanity.preservesFiniteProducts_of_isTerminal hT _

/-- Degenerate: every functor into a terminal ∞-category preserves small limits,
`Fun^R(C, ∗) = Fun(C, ∗)`. -/
theorem funPreservingSmallLimits_eq_top {C T : SSet.{u}} (hT : Limits.IsTerminal T) :
    funPreservingSmallLimits.{w} C T = ⊤ := by
  refine eq_top_iff.2 ?_
  intro n σ _ f K _ p c hc
  have hT' := CompactSanity.isTerminalOp hT
  exact ⟨yonedaEquiv ((CompactSanity.isTerminalCoconeSpace hT' _).from Δ[0]),
    CompactSanity.eq_of_isTerminal hT' _ _,
    CompactSanity.eq_of_isTerminal
      (CompactSanity.isTerminalIhom _ (CompactSanity.isTerminalIhom _ hT')) _ _,
    CompactSanity.isColimitCocone_of_isTerminal hT' _⟩

/-- The identity functor of `C` preserves small limits: `id ∈ Fun^R(C, C)`. -/
theorem diagramVertex_id_mem_funPreservingSmallLimits (C : SSet.{u}) :
    diagramVertex (𝟙 C) ∈ (funPreservingSmallLimits.{w} C C).obj (op ⦋0⦌) := by
  rw [funPreservingSmallLimits, StabilizationSanity.mem_fullSubcomplex_zero,
    StabilizationSanity.homOfVertex_diagramVertex]
  intro K _ p c hc
  have key : ∀ G : C.op ⟶ C.op, G = 𝟙 _ → MapsToColimit G c := by
    rintro G rfl
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  exact key _ (by simp)

/-- Non-instance: the vertex `0 : Δ[0] ⟶ Δ[1]` does not preserve finite products, so it is not
in `Fun^Π(Δ[0], Δ[1])`. -/
theorem const_zero_not_mem_funPreservingFiniteProducts :
    diagramVertex (const (X := Δ[0]) (CompactSanity.v.{u} 0)) ∉
      (funPreservingFiniteProducts Δ[0] Δ[1]).obj (op ⦋0⦌) := by
  rw [funPreservingFiniteProducts, StabilizationSanity.mem_fullSubcomplex_zero,
    StabilizationSanity.homOfVertex_diagramVertex]
  exact CommMonSanity.not_preservesFiniteProducts_vertex_zero

/-- Non-instance: the vertex `0 : Δ[0] ⟶ Δ[1]` does not preserve small limits, so it is not in
`Fun^R(Δ[0], Δ[1])` (via `Fun^R ⊆ Fun^Π`). -/
theorem const_zero_not_mem_funPreservingSmallLimits :
    diagramVertex (const (X := Δ[0]) (CompactSanity.v.{u} 0)) ∉
      (funPreservingSmallLimits.{w} Δ[0] Δ[1]).obj (op ⦋0⦌) := fun h =>
  const_zero_not_mem_funPreservingFiniteProducts (funPreservingSmallLimits_le _ _ _ h)

/-- The identity functor preserves product cones. -/
theorem preservesProductCones_id (X : SSet.{u}) : PreservesProductCones (𝟙 X) := by
  intro ι _ D c hc
  rw [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor]
  exact hc

/-- A composite of product-cone-preserving functors preserves product cones. -/
theorem preservesProductCones_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : PreservesProductCones F) (hG : PreservesProductCones G) :
    PreservesProductCones (F ≫ G) := by
  intro ι _ D c hc
  rw [CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor]
  have h := hG ι _ _ (hF ι D c hc)
  exact h

/-- Degenerate: every functor into a terminal ∞-category preserves product cones. -/
theorem preservesProductCones_of_isTerminal {X T : SSet.{u}} (hT : Limits.IsTerminal T)
    (F : X ⟶ T) : PreservesProductCones F :=
  fun _ _ _ _ _ => CommMonSanity.isProductCone_of_isTerminal hT _

/-- Non-instance: the vertex `⊥ : Δ[0] ⟶ N(0 < 1)` does not preserve product cones. The empty
cone at the point of `Δ[0]` is a product cone (`Δ[0]` is terminal); its image at `⊥` is not, as
`⊥` is not terminal in `0 < 1`. -/
theorem not_preservesProductCones_bot :
    ¬ PreservesProductCones (const (X := (Δ[0] : SSet.{0}))
      (show (nerve CommMonSanity.Two.{0}) _⦋0⦌ from
        nerveEquiv.symm (ULift.up 0 : CommMonSanity.Two.{0}))) := by
  intro h
  let D : Discrete (Fin 0) ⥤ hoFunctor.obj (Δ[0] : SSet.{0}) :=
    Discrete.functor Fin.elim0
  let c : Limits.Cone D :=
    { pt := Truncated.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)
      π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }
  exact CommMonSanity.not_isProductCone_bot _ rfl (h (Fin 0) D c
    (CommMonSanity.isProductCone_of_isTerminal stdSimplex.isTerminalObj₀ c))

/-- The extension of the identity functor is the identity of `Mon_{E∞}(X)`. -/
theorem commMonoidObjectsMap_id (X : SSet.{u}) :
    commMonoidObjectsMap (𝟙 X) (preservesProductCones_id X) = 𝟙 _ := by
  rw [← cancel_mono (commMonoidObjects X).ι]
  simp [commMonoidObjectsMap]

/-- The extension is functorial: `(G ∘ F)_* = G_* ∘ F_*`. -/
theorem commMonoidObjectsMap_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : PreservesProductCones F) (hG : PreservesProductCones G) :
    commMonoidObjectsMap (F ≫ G) (preservesProductCones_comp hF hG) =
      commMonoidObjectsMap F hF ≫ commMonoidObjectsMap G hG := by
  have hι : ∀ {A B : SSet.{u}} (H : A ⟶ B) (hH : PreservesProductCones H),
      commMonoidObjectsMap H hH ≫ (commMonoidObjects B).ι =
        (commMonoidObjects A).ι ≫ (ihom (nerve (AsSmall.{u} FinBasedSet.Skel))).map H :=
    fun _ _ => rfl
  rw [← cancel_mono (commMonoidObjects Z).ι, Category.assoc, hι, hι, ← Category.assoc, hι,
    Category.assoc, Functor.map_comp]

/-- The extension of an isomorphism of ∞-categories is an isomorphism
`Mon_{E∞}(X) ≅ Mon_{E∞}(Y)`. -/
theorem isIso_commMonoidObjectsMap {X Y : SSet.{u}} (e : X ≅ Y)
    (h₁ : PreservesProductCones e.hom) (h₂ : PreservesProductCones e.inv) :
    IsIso (commMonoidObjectsMap e.hom h₁) := by
  have key : ∀ {Z : SSet.{u}} (F : Z ⟶ Z) (hF : PreservesProductCones F), F = 𝟙 Z →
      commMonoidObjectsMap F hF = 𝟙 _ := by
    rintro Z F hF rfl
    exact commMonoidObjectsMap_id Z
  refine ⟨⟨commMonoidObjectsMap e.inv h₂, ?_, ?_⟩⟩
  · rw [← commMonoidObjectsMap_comp]
    exact key _ _ e.hom_inv_id
  · rw [← commMonoidObjectsMap_comp]
    exact key _ _ e.inv_hom_id

/-- Agreement with the source: the extension sends the Γ-object `M` to `F ∘ M`. -/
theorem homOfVertex_commMonoidObjectsMap {X Y : SSet.{u}} (F : X ⟶ Y)
    (hF : PreservesProductCones F) (M : (commMonoidObjects X : SSet.{u}) _⦋0⦌) :
    homOfVertex ((commMonoidObjectsMap F hF).app _ M).1 = homOfVertex M.1 ≫ F := by
  change homOfVertex (((ihom (nerve (AsSmall.{u} FinBasedSet.Skel))).map F).app _ M.1) = _
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_right,
    Category.assoc]

end TensorSanity
