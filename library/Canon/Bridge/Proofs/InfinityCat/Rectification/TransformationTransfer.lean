/-
Transformations in relative nerves and transformations of maps over finite pointed sets.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionTransfer
import Canon.Bridge.Proofs.InfinityCat.Rectification.TransformationComposite

/-!
# Transformations from transformations in relative nerves

A transformation, over finite pointed sets, between the images in the relative nerve of the
straightened diagram of two lifts to the simplices with slice sections gives a transformation
over finite pointed sets between the maps of the two lifts.  It is invertible at the vertices at
which the given one is.

## Main results

* `InfinityCat.Rectification.exists_transformation_of_relativeNerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {V B : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A transformation over finite pointed sets of images in the relative nerve gives one of the
maps of the lifts, invertible at the same vertices. -/
theorem exists_transformation_of_relativeNerve (hq : IsSymmetricMonoidal q)
    {a b : B ⟶ elements q} (k : B ⊗ Δ[1] ⟶ Canon.relativeNerve (straighten q))
    (k₀ : ι₀ ≫ k = a ≫ elementsToRelativeNerve q) (k₁ : ι₁ ≫ k = b ≫ elementsToRelativeNerve q)
    (hk : k ≫ relativeNerveBase (straighten q) = fst _ _ ≫ a ≫ elementsBase q) :
    ∃ h : B ⊗ Δ[1] ⟶ V, ι₀ ≫ h = a ≫ elementsToTotal q ∧ ι₁ ≫ h = b ≫ elementsToTotal q ∧
      h ≫ q = fst _ _ ≫ (a ≫ elementsToTotal q) ≫ q ∧
      ∀ v, IsEquivalenceEdge_o (Edge.mk' (track k v)) →
        IsEquivalenceEdge_o (Edge.mk' (track h v)) := by
  have hc := hq.isCoCartesianFibration
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hc _
  have := quasicategory_elements (I := FinPtd.{u}) hc
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hc.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have hV := hasVerticalLifts_elementsToRelativeNerve (I := FinPtd.{u}) hc
  obtain ⟨k', e⟩ := hV.exists_lift k
  have hTq : elementsToTotal q ≫ q = elementsBase q := elementsToTotal_comp (I := FinPtd.{u})
  have hRb : elementsToRelativeNerve q ≫ relativeNerveBase (straighten q) = elementsBase q :=
    elementsToRelativeNerve_base (I := FinPtd.{u})
  obtain ⟨H, H₀, H₁, Hπ, hH⟩ := e.exists_invertibleTransformation
  have hk' : k' ≫ elementsBase q = fst _ _ ≫ a ≫ elementsBase q := by
    refine Eq.trans ?_ hk
    rw [← H₁, Category.assoc, Hπ, ι₁_fst_assoc, Category.assoc, hRb]
  have e₀ := e.precomp_of_quasicategory ι₀
  have e₁ := e.precomp_of_quasicategory ι₁
  rw [← Category.assoc, k₀] at e₀
  rw [← Category.assoc, k₁] at e₁
  obtain ⟨A, A₀, A₁, Aq, hA⟩ := (areNaturallyEquivalentOver_of_lifts hq
    (AreNaturallyEquivalentOver.symm_of_nerve e₀)).exists_invertibleTransformation
  obtain ⟨B', B₀, B₁, Bq, hB⟩ :=
    (areNaturallyEquivalentOver_of_lifts hq e₁).exists_invertibleTransformation
  let f₀ : B ⟶ V := a ≫ elementsToTotal q
  have hf₀ : f₀ ≫ q = a ≫ elementsBase q := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hTq)
  have Bq' : B' ≫ q = fst _ _ ≫ f₀ ≫ q := by
    refine Bq.trans (congrArg (fst _ _ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hTq).trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hk').trans (by rw [ι₁_fst_assoc]; exact hf₀.symm))))
  obtain ⟨L, L₀, L₁, Lq, hL⟩ := exists_composite_transformation (π := q) (f := f₀) A
    (k' ≫ elementsToTotal q) A₀ (by rw [A₁, Category.assoc]) Aq
    ((Category.assoc _ _ _).trans ((congrArg (k' ≫ ·) hTq).trans
      (hk'.trans (congrArg (fst _ _ ≫ ·) hf₀.symm))))
  obtain ⟨M, M₀, M₁, Mq, hM⟩ := exists_composite_transformation (π := q) (f := f₀) L B' L₀
    (by rw [L₁, B₀, Category.assoc]) Lq Bq'
  refine ⟨M, M₀, M₁.trans B₁, Mq, fun v hv => hM v (hL v ?_ ?_) ?_⟩
  · exact (isInvertibleTransformation_iff_edges A).1 hA v
  · refine isEquivalenceEdge_mk'_app ?_ (elementsToTotal q)
    refine (hV.isCategoricalEquivalence.isEquivalenceEdge_app_iff
      (track k' v)).1 ?_
    exact (((isInvertibleTransformation_iff_isInvertible (Homotopy.ofCylinder H H₀ H₁)).1
      hH).isEquivalenceEdge_iff
        ((B.σ 0 v, stdSimplex.objMk₁ (n := 1) 1) : (B ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).2 hv
  · exact (isInvertibleTransformation_iff_edges B').1 hB v

end

end InfinityCat.Rectification
