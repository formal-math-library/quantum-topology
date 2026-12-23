import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.Surjection
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ColourSpanning
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Manifold
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbesExist
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Skein modules of ribbon categories with colours for counting are finite

Over the field `K`, the skein module of a closed oriented three-manifold is the image of the one
of the other part of the library, which is finite-dimensional as soon as the category has colours for
counting. In a manifold without points every graph is the empty one.

## Main results

* `RibbonSkein.OtherBridge.finite_baseChange_skeinModule`.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour RibbonSkeinModule SlicedTangle TangleEnd)

variable {k : Type w} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- A manifold without points has the empty ribbon graph only. -/
theorem subsingleton_inManifold [IsEmpty M] (o : Manifold.Orientation (𝓡 3) M) :
    Subsingleton (RibbonGraphB.InManifold V o) :=
  have : Nonempty RibbonGraphB.unitSquare := ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
  ⟨fun _ _ => RibbonGraphB.InManifold.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)⟩

/-- In a manifold without points the skein module is spanned by the class of the empty graph. -/
theorem finite_skeinModule_of_isEmpty [IsEmpty M] (θ : 𝟭 V ≅ 𝟭 V)
    (o : Manifold.Orientation (𝓡 3) M) : Module.Finite k (skeinModule k θ o) :=
  have := subsingleton_inManifold (V := V) o
  have : Subsingleton (EmbeddedRibbonGraph.Class V o) :=
    inferInstanceAs (Subsingleton (Quotient _))
  have : Finite (EmbeddedRibbonGraph.Class V o) := Finite.of_subsingleton
  Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- **Finiteness.** If the category of a ribbon structure has colours for counting and pictures
carry relations to relations, then over a field into which the scalars embed the skein module of
a closed oriented three-manifold is finite-dimensional. -/
theorem finite_baseChange_skeinModule [IsNoetherianRing k] [IsDomain k] {K : Type*} [Field K]
    [Algebra k K] (hK : Function.Injective (algebraMap k K)) {θ : 𝟭 V ≅ 𝟭 V}
    (hθ : TensorCat.IsRibbon θ) [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ (_ : Canon.Skein.SkeinColours V k)
      (_ : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M}
        {X : Canon.Skein.RibbonPicture V (CouponColour V) (𝓡 3) M} {n : ℕ}
        {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
        {P : Fin n → Canon.Skein.SpacePicture V (CouponColour V)}
        {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
        {T' : Fin n → RibbonGraphB.InManifold V o} {c : Fin n → k},
        Canon.Skein.IsPositiveEmbedding o.toOther φ →
        (∀ i, Canon.Skein.IsDrawing (P i) (d i) ∧
          Canon.Skein.GraphAgreesWith φ X (P i) (T i)) →
        ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0 → (∀ i, IsPictureOf (T i) (T' i)) →
        ∑ i, c i • skeinModule.mk k θ (T' i) = 0),
      Module.Finite K (K ⊗[k] skeinModule k θ o) := by
  let := TensorCat.toOtherRibbonCategory θ hθ
  intro C hrelation
  rcases isEmpty_or_nonempty M with hM | hM
  · have := finite_skeinModule_of_isEmpty (k := k) θ o
    infer_instance
  · obtain ⟨F, hF⟩ :=
      exists_surjective_of_pictures θ o (exists_isUprightIn o)
        (fun P P' F hn hc h0 h1 hF =>
          (RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
            ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic)
        hrelation
    have := RibbonSkeinModule.finite_of_hasColours K C M o.toOther
      (fun _ Γ _ _ => Γ.hasColourSpanning C hK) fun _ Γ _ => Γ.hasColourProbes C hK
    exact Module.Finite.of_surjective (F.baseChange K) (LinearMap.lTensor_surjective K hF)

end RibbonSkein.OtherBridge
