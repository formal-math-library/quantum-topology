import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.Bridge.Proofs.Skein.Ribbon.RelationPictures
import Canon.Bridge.Proofs.Skein.Ribbon.FigureWord
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigure
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Skein.RibbonSkeinModule
import Canon.Lemmas.Skein.RibbonSkein.Basic

/-!
# Pictures carry relations to relations

A straight word is moved, slice after slice, to a graph that shows the figure of the expression of
the word, whose Reshetikhin–Turaev value is that of the word.  So pictures of the graphs of a
relation of drawings are related in the skein module.

## Main results

* `RibbonSkein.OtherBridge.sum_smul_mk_eq_zero_of_drawings`.
-/

universe w v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd
  RibbonCategory)
open Canon.Skein (IsPositiveEmbedding RibbonPicture SpacePicture IsDrawing GraphAgreesWith
  columnBox)
open Canon.Skein.RibbonExamples (Space)

variable {k : Type w} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  [MonoidalLinear k V]
  {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Pictures carry relations to relations.** -/
theorem sum_smul_mk_eq_zero_of_drawings [CompactSpace M] {θ : 𝟭 V ≅ 𝟭 V}
    (hθ : TensorCat.IsRibbon θ) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ {φ : Space → M} {K : RibbonPicture V (CouponColour V) (𝓡 3) M} {n : ℕ}
      {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
      {P : Fin n → SpacePicture V (CouponColour V)}
      {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
      {T' : Fin n → RibbonGraphB.InManifold V o} {c : Fin n → k},
      IsPositiveEmbedding o.toOther φ →
      (∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) →
      ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0 → (∀ i, IsPictureOf (T i) (T' i)) →
      ∑ i, c i • skeinModule.mk k θ (T' i) = 0 := by
  let := TensorCat.toOtherRibbonCategory θ hθ
  intro φ K n s t d P T T' c hφ hT hc hT'
  have : Nonempty M := ⟨φ 0⟩
  obtain ⟨φ', hφ', T₁, h₁, hout⟩ := exists_straightWord hφ hT
  choose T₂ h₂ hE using fun i =>
    exists_showsFigure_word hφ' (fun hab h hc => exists_showsFigure_slice hab hφ' h hc)
      (d i).slices (d i).isPath (by norm_num) (h₁ i).2.1 (h₁ i).2.2
  have hC := exists_isUprightIn (V := V) o
  choose ψ hψ using id hC
  choose pic hpic using fun S => exists_isPictureOf (o := o) (hψ S)
  have hpics : ∀ i, skeinModule.mk k θ (T' i) = skeinModule.mk k θ (pic (T₂ i)) := fun i =>
    skeinModule.mk_eq_of_isotopic (rel_of_isIsotopic
      (Relation.EqvGen.is_equivalence _)
      (fun P P' F hn hc h0 h1 hF =>
        (RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
          ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic)
      hC
      (Relation.EqvGen.trans _ _ _ (h₁ i).1 (h₂ i).1) (hT' i) (hpic _))
  simp only [hpics]
  refine sum_smul_mk_eq_zero_of_showsFigure hφ' hθ hC (fun i j => ?_) hE
    (fun i => (h₂ i).couponsShown (h₁ i).2.2) ?_ fun i => hpic (T₂ i)
  · rw [(h₂ i).2, (h₂ j).2]
    exact hout i j
  · simp only [eval_wordExpression θ (fun _ => rfl)]
    have key : ∀ {A X Y B : V} (f : A ⟶ X) (g : Y ⟶ B) (h : Fin n → (X ⟶ Y)),
        ∑ i, c i • h i = 0 → ∑ i, c i • (f ≫ h i ≫ g) = 0 := fun f g h he => by
      simp only [← Linear.comp_smul, ← Preadditive.comp_sum]
      simp only [Linear.comp_smul, ← Linear.smul_comp, ← Preadditive.sum_comp, he,
        Limits.zero_comp, Limits.comp_zero]
    exact key _ _ _ hc

end RibbonSkein.OtherBridge
