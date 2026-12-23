/-
Transformations out of extensions with colimit cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.FinPtdCommonSource
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalenceStrict
import Canon.Bridge.Proofs.InfinityCat.Rectification.TransformationTransfer
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Transformations out of extensions with colimit cocones

Let a map over finite pointed sets into a symmetric monoidal infinity-category have, up to
equivalence, a section with colimit cocones at the vertices outside a part on some vertices of
its source.  Then every map equivalent to it on that part receives a transformation from it
over finite pointed sets.  The transformation is invertible on the part, and wherever the other
map has colimit cocones.

## Main definitions

* `FactorizationHomology.Bridge.HasSectionColimit`

## Main results

* `FactorizationHomology.Bridge.exists_transformation_of_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace FactorizationHomology.Bridge

noncomputable section

variable {X V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}}

/-- The section of the lift `l` has a colimit cocone at the vertex `x` on the slice on the vertices
with the property. -/
def HasSectionColimit (P : X _⦋0⦌ → Prop) (l : X ⟶ elements q)
    (hl : (l ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (x : X _⦋0⦌) : Prop :=
  SSet.IsColimitCylinder
    (sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hl) x (𝟙 _))
    (vertexValue (π ≫ toSegalNerve) (sectionOfMap _ hl) x (𝟙 _))

variable {P : X _⦋0⦌ → Prop}

/-- A map that is, up to equivalence, given by an extension with colimit cocones has a
transformation to every map with an equivalent restriction, invertible on the part and where
the other map has colimit cocones. -/
theorem exists_transformation_of_extension [Quasicategory X] (hq : IsSymmetricMonoidal q)
    {l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q}
    (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π)
    (Φ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
      fun {_} _ => True)
    (hΦ : ∀ (c : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m)
      (h : under y ∈ (X.fullSubcomplex_o P).obj m),
        Φ.val c y trivial = (liftPartialSection π l hl).val c y h)
    (hΦc : ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h))
    {g : X ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
    {G : X ⟶ V} (hG : G ≫ q = π)
    (α : AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ≫ G) (l ≫ elementsToTotal q)) :
    ∃ h : X ⊗ Δ[1] ⟶ V, ι₀ ≫ h = g ≫ elementsToTotal q ∧ ι₁ ≫ h = G ∧
      h ≫ q = fst _ _ ≫ π ∧
      ∃ (b : X ⟶ elements q)
        (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π),
        AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) G ∧
        ∀ x, (¬ P x → HasSectionColimit P b hb x) → IsEquivalenceEdge_o (Edge.mk' (track h x)) := by
  have hc := hq.isCoCartesianFibration
  have hF : ∀ i, Quasicategory ((straighten q).obj i) := fun _ => quasicategory_straightenObj hc _
  have := quasicategory_relativeNerve_finPtd (straighten q) hF
  have := quasicategory_elements (I := FinPtd.{u}) hc
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let W := X.fullSubcomplex_o P
  obtain ⟨G', hGG', hWG'⟩ := α.exists_extension
  obtain ⟨b, hbl, hbG⟩ : ∃ b : X ⟶ elements q, W.ι ≫ b = l ∧ b ≫ elementsToTotal q = G' := by
    have := rlp_elementsToTotal (I := FinPtd.{u}) hc W.ι (inferInstanceAs (Mono W.ι))
    have sq : CommSq l W.ι (elementsToTotal q) G' := ⟨hWG'.symm⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hG' : G' ≫ q = π := by
    obtain ⟨-, H, -, h₁, hH, -⟩ := id hGG'
    exact (congrArg (· ≫ q) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hH).trans (by rw [ι₁_fst_assoc]; exact hG)))
  have hTq : elementsToTotal q ≫ q = elementsBase q := elementsToTotal_comp (I := FinPtd.{u})
  have hRb : elementsToRelativeNerve q ≫ relativeNerveBase (straighten q) = elementsBase q :=
    elementsToRelativeNerve_base (I := FinPtd.{u})
  have hbb : b ≫ elementsBase q = π :=
    (congrArg (b ≫ ·) hTq).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q) hbG).trans hG'))
  have hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hRb).trans hbb)
  obtain ⟨Hs, Ht, h₀, hs, ht, hsb, htb, hti, hsi⟩ :=
    InfinityCat.Rectification.exists_commonSource (P := P) hF (sectionOfMap _ hb) Φ
      (fun {c m} x hx => by
      refine Eq.trans ?_ (hΦ c x hx).symm
      refine congrArg (((FinPtd.ofSegal.{u} ⋙ straighten q).map (lastHom x)).app m)
        (Canon.RelativeNerve.lastValue_congr ?_ _ _)
      exact congrArg (fun k : (W : SSet.{u}) ⟶ elements q =>
        (elementsToRelativeNerve q ≫ (segalReindexIso (straighten q)).inv).app m
          (k.app m ⟨under x, hx⟩)) hbl) hΦc
  have et : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (ι₀ ≫ Ht) := by
    have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
    refine hg.trans_of_nerve (AreNaturallyEquivalentOver.symm_of_nerve
      (areNaturallyEquivalentOver_of_transformation Ht rfl ht ?_ hti))
    exact htb.trans (congrArg (fst _ _ ≫ ·) (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) htb).trans (ι₀_fst_assoc _ _)))))
  obtain ⟨K, hK₀, hK₁, hKb, hKi⟩ := et.exists_invertibleTransformation
  have hgb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π := by
    obtain ⟨-, M, -, hM₁, hMb, -⟩ := hg
    refine Eq.trans ?_ (mapOfSection_base Φ)
    exact Eq.symm ((congrArg (· ≫ _) hM₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hMb).trans (ι₁_fst_assoc _ _))))
  replace hKb := hKb.trans (congrArg (fst _ _ ≫ ·) hgb)
  obtain ⟨k, k₀, k₁, kb, ki⟩ := exists_composite_transformation
    (π := relativeNerveBase (straighten q)) K Hs hK₀ (hK₁.trans h₀.symm)
    (hKb.trans (congrArg (fst _ _ ≫ ·) hgb.symm))
    (hsb.trans (congrArg (fst _ _ ≫ ·) hgb.symm))
  replace kb := kb.trans (congrArg (fst _ _ ≫ ·) hgb)
  have hgb' : g ≫ elementsBase q = π :=
    (congrArg (g ≫ ·) hRb).symm.trans ((Category.assoc _ _ _).symm.trans hgb)
  obtain ⟨h, hh₀, hh₁, hhq, hhi⟩ := exists_transformation_of_relativeNerve hq k k₀
    (k₁.trans (hs.trans (mapOfSection_sectionOfMap _ hb)))
    (kb.trans (congrArg (fst _ _ ≫ ·) hgb'.symm))
  have hbase' : (g ≫ elementsToTotal q) ≫ q = π :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hTq).trans hgb')
  replace hhq := hhq.trans (congrArg (fst _ _ ≫ ·) hbase')
  obtain ⟨E, hE₀, hE₁, hEq, hEi⟩ :=
    (AreNaturallyEquivalentOver.symm_of_nerve hGG').exists_invertibleTransformation
  replace hEq := hEq.trans (congrArg (fst _ _ ≫ ·) hG')
  obtain ⟨L, hL₀, hL₁, hLq, hLi⟩ := exists_composite_transformation (π := q) h E hh₀
    (by rw [hh₁, hbG, hE₀]) (hhq.trans (congrArg (fst _ _ ≫ ·) hbase'.symm))
    (hEq.trans (congrArg (fst _ _ ≫ ·) hbase'.symm))
  refine ⟨L, hL₀, hL₁.trans hE₁, hLq.trans (congrArg (fst _ _ ≫ ·) hbase'), b, hb, ?_,
    fun x hx => ?_⟩
  · rw [hbG]
    exact AreNaturallyEquivalentOver.symm_of_nerve hGG'
  refine hLi x (hhi x (ki x ((isInvertibleTransformation_iff_edges K).1 hKi x) ?_))
    ((isInvertibleTransformation_iff_edges E).1 hEi x)
  exact hsi x hx

end

end FactorizationHomology.Bridge
