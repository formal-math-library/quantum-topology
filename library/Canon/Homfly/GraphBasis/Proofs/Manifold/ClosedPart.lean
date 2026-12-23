/-
A filling as the composite of a closed part with the part that reaches the boundary.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Homfly.GraphBasis.Proofs.Manifold.SidePart
import Canon.Lemmas.Bordism.Colouring

/-!
# Closed parts of fillings

A clopen set that holds the collar of a filling cuts it into a filling and a closed cobordism,
whose composite along the empty surface it is.

## Main results

* `SkeinStructure.GraphBasis.exists_isGluing_closedPart`: the composite.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function
  TopologicalSpace

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (S : DecoratedSurface C)

/-- A surface as the whole of itself. -/
def SurfacePart.refl : SurfacePart S S where
  incl := id
  mark := id
  isLocalDiffeomorph := (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).isLocalDiffeomorph
  injective := injective_id
  preserves x := S.surface.orientation.preservesAt_id x
  pt_mark _ := rfl
  positive_mark _ := rfl
  colour_mark _ := rfl
  vec_mark p := by rw [mfderiv_id]; rfl
  image_marks := by simp

/-- The empty surface as a part of every surface. -/
def SurfacePart.empty : SurfacePart (DecoratedSurface.empty : DecoratedSurface C) S where
  incl := fun x => isEmptyElim x
  mark := fun p => isEmptyElim p.pt
  isLocalDiffeomorph := fun x => isEmptyElim x
  injective := fun x => isEmptyElim x
  preserves x := isEmptyElim x
  pt_mark p := isEmptyElim p.pt
  positive_mark p := isEmptyElim p.pt
  colour_mark p := isEmptyElim p.pt
  vec_mark p := isEmptyElim p.pt
  image_marks := by
    refine (Set.image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => isEmptyElim p.pt)).trans
      (eq_empty_of_forall_notMem fun q hq => ?_).symm
    obtain ⟨x, -⟩ := hq.2
    exact isEmptyElim x

variable {S}

/-- **A filling is a composite with its closed part.** -/
theorem exists_isGluing_closedPart (W : DecoratedCobordism DecoratedSurface.empty S)
    (U : Opens W.toBordismB.carrier) (hU : IsClosed (U : Set W.toBordismB.carrier))
    (hout : range W.toBordismB.outCollar ⊆ U) :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
      (W₀ : DecoratedCobordism DecoratedSurface.empty S),
      (IsConnected (U : Set W.toBordismB.carrier) → ConnectedSpace W₀.toBordismB.carrier) ∧
        X.IsGluing W₀ W := by
  let U' : Opens W.toBordismB.carrier := ⟨(U : Set W.toBordismB.carrier)ᶜ, hU.isOpen_compl⟩
  have hU' : IsClosed (U' : Set W.toBordismB.carrier) := U.isOpen.isClosed_compl
  have hP₀ : W.toBordismB.outEnd ⁻¹' U = range (SurfacePart.refl S).incl :=
    (eq_univ_of_forall (s := W.toBordismB.outEnd ⁻¹' (U : Set W.toBordismB.carrier)) fun y =>
      hout (mem_range_self (Manifold.halfLineMk 0, y))).trans range_id.symm
  have hP₁ : W.toBordismB.outEnd ⁻¹' U' = range (SurfacePart.empty S).incl :=
    (eq_empty_of_forall_notMem fun y (hy : W.toBordismB.outEnd y ∈ U') =>
      hy (hout (mem_range_self _))).trans (range_eq_empty _).symm
  let W₀ := partCobordism W U hU (SurfacePart.refl S) hP₀ W.weight
  let X := partCobordism W U' hU' (SurfacePart.empty S) hP₁ 0
  have hside : ∀ z ∈ W.graph.figure.2, (∀ q, z.1 q ∈ U') ∨ ∀ q, z.1 q ∈ U := fun z hz => by
    by_cases h : ∃ q, z.1 q ∈ U
    · obtain ⟨q, hq⟩ := h
      exact Or.inr fun q' => coupon_mem_of_mem (T := W.graph)
        (U := (U : Set W.toBordismB.carrier)) ⟨hU, U.isOpen⟩ hz q q' hq
    · exact Or.inl fun q hq => h ⟨q, hq⟩
  refine ⟨X, W₀, fun hc => isConnected_iff_connectedSpace.1 hc,
    Subtype.val, Subtype.val, ⟨⟨continuous_subtype_val, continuous_subtype_val⟩,
      ⟨Subtype.val_injective, Subtype.val_injective⟩, ⟨?_, fun a b => ?_⟩,
      fun a _ => ⟨Manifold.isLocalDiffeomorph_subtype_val U' a,
        W.toBordismB.orientation.restrictOpens_preserves U' a⟩,
      fun b _ => ⟨Manifold.isLocalDiffeomorph_subtype_val U b,
        W.toBordismB.orientation.restrictOpens_preserves U b⟩,
      fun y => isEmptyElim y, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [Subtype.range_coe, Subtype.range_coe]
    exact compl_union_self _
  · exact ⟨fun h => absurd b.2 (h ▸ a.2), fun ⟨y, _⟩ => isEmptyElim y⟩
  · rw [image_support_partCobordism W U' hU', image_support_partCobordism W U hU,
      ← inter_union_distrib_left]
    exact (inter_eq_left.2 fun x _ => (em (x ∈ U)).symm).symm
  · have : range (Subtype.val ∘ X.toBordismB.outEnd : _ → W.toBordismB.carrier) = ∅ :=
      range_eq_empty _
    simp only [this, mem_empty_iff_false, not_false_eq_true, and_true, ofPred_mem_eq]
    rw [figure_partCobordism W U' hU', figure_partCobordism W U hU]
    ext z
    exact ⟨fun hz => (em (z.1 ∈ U)).symm.imp (⟨hz, ·⟩) (⟨hz, ·⟩), fun hz => hz.elim (·.1) (·.1)⟩
  · rw [figure_partCobordism W U' hU', figure_partCobordism W U hU]
    ext z
    exact ⟨fun hz => (hside z hz).imp (⟨hz, ·⟩) (⟨hz, ·⟩), fun hz => hz.elim (·.1) (·.1)⟩
  · obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface C).isLagrangian
    refine ⟨β, hβ, ?_⟩
    have : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty _ _ _
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    exact (zero_add _).symm

end SkeinStructure.GraphBasis

end
