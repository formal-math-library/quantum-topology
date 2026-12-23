/-
Relations between decorated cobordisms without ribbons.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Basic
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Cobordisms without ribbons and the relations of decorated cobordisms

Diffeomorphy, gluing, disjoint union and mapping cylinders of cobordisms without ribbons, read
off the relations of their bordisms.  Proofs about such cobordisms reach the four relations only
through these lemmas.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set DGGPR
open DGGPR.DecoratedCobordism (plain)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u}

/-- The empty decorated surface has no marked point. -/
theorem marks_empty : (DecoratedSurface.empty (C := C)).marks = ∅ :=
  rfl

/-- Without marked points a disjoint union has none. -/
theorem marks_sum_eq_empty {A B : DecoratedSurface C} (hA : A.marks = ∅)
    (hB : B.marks = ∅) : (A.sum B).marks = ∅ := by
  show MarkedPoint.inl '' A.marks ∪ MarkedPoint.inr '' B.marks = ∅
  rw [hA, hB, image_empty, image_empty, union_empty]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : DecoratedSurface C}

/-- An empty set is the union of two images of empty sets. -/
theorem eq_union_image_of_empty {α β γ : Type*} {s : Set γ} {a : Set α} {b : Set β}
    (hs : s = ∅) (ha : a = ∅) (hb : b = ∅) (f : α → γ) (g : β → γ) :
    s = f '' a ∪ g '' b := by
  subst hs ha hb
  simp

/-- A gluing of bordisms is one of the cobordisms without ribbons on them. -/
theorem isGluing_plain {T : DecoratedSurface C} (hA : A.marks = ∅) (hB : B.marks = ∅)
    (hT : T.marks = ∅) {W₁ : ExtendedBordismB A.toExtendedSurface B.toExtendedSurface}
    {W₂ : ExtendedBordismB B.toExtendedSurface T.toExtendedSurface}
    {X : ExtendedBordismB A.toExtendedSurface T.toExtendedSurface}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    (plain hA hB W₁.toBordismB W₁.weight).IsGluing (plain hB hT W₂.toBordismB W₂.weight)
      (plain hA hT X.toBordismB X.weight) := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  have hs : ∀ {U V : DecoratedSurface C} (hU : U.marks = ∅) (hV : V.marks = ∅)
      (W : BordismB U.surface V.surface) (n : ℤ), (plain hU hV W n).graph.support = ∅ :=
    fun hU hV W n => CobordismGraph.support_withoutRibbons hU hV W
  have hf : ∀ {U V : DecoratedSurface C} (hU : U.marks = ∅) (hV : V.marks = ∅)
      (W : BordismB U.surface V.surface) (n : ℤ), (plain hU hV W n).graph.figure = (∅, ∅) :=
    fun hU hV W n => CobordismGraph.figure_withoutRibbons hU hV W
  refine ⟨j₁, j₂, hg, ?_, ?_, ?_, β, hβ, hw⟩
  · exact eq_union_image_of_empty (hs _ _ _ _) (hs _ _ _ _) (hs _ _ _ _) _ _
  · refine eq_union_image_of_empty ?_ (congrArg Prod.fst (hf _ _ _ _))
      (congrArg Prod.fst (hf _ _ _ _)) _ _
    exact eq_empty_of_forall_notMem fun z hz => by
      exact notMem_empty z ((congrArg Prod.fst (hf hA hT X.toBordismB X.weight)).subset hz.1)
  · exact eq_union_image_of_empty (congrArg Prod.snd (hf _ _ _ _))
      (congrArg Prod.snd (hf _ _ _ _)) (congrArg Prod.snd (hf _ _ _ _)) _ _

/-- A disjoint union of bordisms is one of the cobordisms without ribbons on them. -/
theorem isDisjointUnion_plain (hA : A.marks = ∅) (hB : B.marks = ∅) (hA' : A'.marks = ∅)
    (hB' : B'.marks = ∅) (W : ExtendedBordismB A.toExtendedSurface B.toExtendedSurface)
    (W' : ExtendedBordismB A'.toExtendedSurface B'.toExtendedSurface) :
    (plain hA hB W.toBordismB W.weight).IsDisjointUnion (plain hA' hB' W'.toBordismB W'.weight)
      (plain (marks_sum_eq_empty hA hA')
        (marks_sum_eq_empty hB hB') (W.sum W').toBordismB (W.sum W').weight) := by
  have hf : ∀ {U V : DecoratedSurface C} (hU : U.marks = ∅) (hV : V.marks = ∅)
      (W : BordismB U.surface V.surface) (n : ℤ), (plain hU hV W n).graph.figure = (∅, ∅) :=
    fun hU hV W n => CobordismGraph.figure_withoutRibbons hU hV W
  exact ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    eq_union_image_of_empty (congrArg Prod.fst (hf _ _ _ _)) (congrArg Prod.fst (hf _ _ _ _))
      (congrArg Prod.fst (hf _ _ _ _)) _ _,
    eq_union_image_of_empty (congrArg Prod.snd (hf _ _ _ _)) (congrArg Prod.snd (hf _ _ _ _))
      (congrArg Prod.snd (hf _ _ _ _)) _ _, rfl⟩

/-- The cylinder read through a diffeomorphism is, without ribbons, its mapping cylinder. -/
theorem isMappingCylinder_plain (hA : A.marks = ∅) (hB : B.marks = ∅)
    (f : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier)
    (hf : A.surface.orientation.Preserves B.surface.orientation f) :
    (plain hA hB ((BordismB.cylinder B.surface).relabelIn f hf) 0).IsMappingCylinder f :=
  ⟨BordismB.cylinderDiffeomorph B.surface, CGP.isCylinderMap_relabelIn_cylinder f hf,
    (CobordismGraph.figure_withoutRibbons hA hB _).trans
      (verticalFigure_of_marks_eq_empty hB _).symm, rfl⟩

/-- Equivalent bordisms of one weight are diffeomorphic as cobordisms without ribbons. -/
theorem isDiffeomorphic_plain_plain (hA : A.marks = ∅) (hB : B.marks = ∅)
    {W W' : BordismB A.surface B.surface} {n n' : ℤ}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : CGP.IsBordismEquiv W W' ψ)
    (hn : n = n') : (plain hA hB W n).IsDiffeomorphic (plain hA hB W' n') :=
  ⟨ψ, hψ, (congrArg (BordismFigure.map ψ) (CobordismGraph.figure_withoutRibbons hA hB W)).trans
    ((Prod.ext (image_empty _) (image_empty _)).trans
      (CobordismGraph.figure_withoutRibbons hA hB W').symm), hn⟩

/-- The cylinder without ribbons is an identity cylinder. -/
theorem isMappingCylinder_plain_cylinder (hA : A.marks = ∅) :
    (plain hA hA (BordismB.cylinder A.surface) 0).IsMappingCylinder
      (Diffeomorph.refl _ A.surface.carrier _) :=
  ⟨BordismB.cylinderDiffeomorph A.surface, CGP.isCylinderMap_cylinder A.surface,
    (CobordismGraph.figure_withoutRibbons hA hA _).trans
      (verticalFigure_of_marks_eq_empty hA _).symm, rfl⟩

end SkeinStructure.GraphBasis

end
