/-
A common source for two sections over finite pointed sets, in any universe.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.CommonSource
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections

/-!
# Transformations from a common source over finite pointed sets

The transformations from a common source to two sections agreeing on some vertices, read in the
relative nerve over finite pointed sets of a diagram there.

## Main results

* `InfinityCat.Rectification.exists_commonSource`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace InfinityCat.Rectification

variable {X : SSet.{u}} {p : X ⟶ NFin.{u}} {G : FinPtd.{u} ⥤ SSet.{u}} {P : X _⦋0⦌ → Prop}

/-- A map over the nerve of Segal's category gives one over finite pointed sets. -/
theorem segalReindexIso_hom_base {Y : SSet.{u}} {r : Y ⟶ NFin.{u}}
    (f : Y ⟶ Canon.relativeNerve (FinPtd.ofSegal.{u} ⋙ G))
    (hf : f ≫ Canon.RelativeNerve.baseNerve _ = r ≫ toSegalNerve) :
    (f ≫ (segalReindexIso G).hom) ≫ relativeNerveBase G = r :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext (C := Type u) _ _ fun y =>
    congrArg (fun k : Y ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve SegalGamma) =>
      ((k.app m y).down : ComposableArrows SegalGamma m.unop.len) ⋙ FinPtd.ofSegal.{u}) hf

/-- Two sections of a diagram on finite pointed sets agreeing at the vertices with a property, the
second with colimit cocones at the others, receive transformations over finite pointed sets from
one map: an invertible one to the second, one to the first which is invertible at the vertices
with the property and those where the first has a colimit cocone. -/
theorem exists_commonSource [SSet.Quasicategory X] (hG : ∀ i, SSet.Quasicategory (G.obj i))
    (Φs Φt : PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ G) fun {_} _ => True)
    (hagree : ∀ {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
      (x : (over (p ≫ toSegalNerve) c : SSet.{u}).obj m),
      under x ∈ (X.fullSubcomplex_o P).obj m → Φs.val c x trivial = Φt.val c x trivial)
    (hcol : ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : SegalGamma) (h : vertexObj (p ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := P) Φt x h) (vertexValue _ Φt x h)) :
    ∃ Hs Ht : X ⊗ Δ[1] ⟶ Canon.relativeNerve G,
      ι₀ ≫ Hs = ι₀ ≫ Ht ∧ ι₁ ≫ Hs = mapOfSection Φs ∧ ι₁ ≫ Ht = mapOfSection Φt ∧
      Hs ≫ relativeNerveBase G = fst _ _ ≫ p ∧ Ht ≫ relativeNerveBase G = fst _ _ ≫ p ∧
      IsInvertibleTransformation Ht ∧
      ∀ x : X _⦋0⦌, (¬ P x → SSet.IsColimitCylinder (sliceCocone _ (P := P) Φs x (𝟙 _))
          (vertexValue _ Φs x (𝟙 _))) →
        IsEquivalenceEdge_o (Edge.mk'
          (Hs.app (op ⦋1⦌) (X.σ 0 x, SSet.stdSimplex.objMk₁ 1))) := by
  have : ∀ i, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ G).obj i) := fun _ => hG _
  have := quasicategory_relativeNerve_finPtd G hG
  have : SSet.Quasicategory (Canon.relativeNerve (FinPtd.ofSegal.{u} ⋙ G)) :=
    Canon.RelativeNerve.quasicategory_relativeNerve _ fun _ => hG _
  obtain ⟨Hs, Ht, h₀, hs, ht, bs, bt, hinv, hsinv⟩ :=
    Span.exists_commonSource Φs Φt hagree hcol
  let e := (segalReindexIso G).hom
  refine ⟨Hs ≫ e, Ht ≫ e, ?_, ?_, ?_, segalReindexIso_hom_base Hs bs,
    segalReindexIso_hom_base Ht bt, ?_, fun x hx => isEquivalenceEdge_mk'_app (hsinv x hx) e⟩
  · rw [reassoc_of% h₀]
  · rw [reassoc_of% hs]
    rfl
  · rw [reassoc_of% ht]
    rfl
  · exact (isInvertibleTransformation_iff_edges _).2 fun x =>
      isEquivalenceEdge_mk'_app ((isInvertibleTransformation_iff_edges _).1 hinv x) e

end InfinityCat.Rectification
