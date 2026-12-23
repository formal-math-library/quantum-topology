/-
Extensions of maps into a symmetric monoidal infinity-category from part of their source.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.RelativeNerve

/-!
# Extensions over finite pointed sets

Let `π : X ⟶ N(Fin_*)` be a quasicategory over finite pointed sets and `W` its part on some of
the vertices.  A map over finite pointed sets from `W` into a symmetric monoidal infinity-category
gives a partial section of the straightened diagram.  If this has colimit cocones, kept by all
maps of the diagram, on the slices over the other vertices, then the map extends to `X` up to
natural equivalence over finite pointed sets, by a map whose section has these colimit cocones.
The simplicial set `X` may lie in the universe of the values.

## Main definitions

* `InfinityCat.Rectification.toSegalNerve`
* `InfinityCat.Rectification.liftPartialSection`

## Main results

* `InfinityCat.Rectification.exists_extension_over`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace InfinityCat.Rectification

noncomputable section

variable {X V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Chains of finite pointed sets as chains in Segal's category. -/
def toSegalNerve : NFin.{u} ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve SegalGamma) where
  app _ := ↾fun c ↦ ⟨c ⋙ FinPtd.toSegal⟩
  naturality _ _ _ := rfl

variable (π : X ⟶ NFin.{u}) {P : X _⦋0⦌ → Prop}

/-- The map into the relative nerve over Segal's category of a lift to the simplices with slice
sections. -/
abbrev liftToRelative {Y : SSet.{u}} (l : Y ⟶ elements q) :
    Y ⟶ Canon.relativeNerve (FinPtd.ofSegal.{u} ⋙ straighten q) :=
  l ≫ elementsToRelativeNerve q ≫ (segalReindexIso (straighten q)).inv

theorem base_liftToRelative {l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q}
    (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π) {m : SimplexCategoryᵒᵖ}
    (σ : (X.fullSubcomplex_o P : SSet.{u}).obj m) :
    ((liftToRelative l).app m σ).base = baseChain (π ≫ toSegalNerve) σ.1 := by
  have e : (l ≫ elementsBase q).app m σ = ((X.fullSubcomplex_o P).ι ≫ π).app m σ :=
    congrArg (fun k ↦ k.app m σ) hl
  exact congrArg (fun c : ComposableArrows FinPtd.{u} m.unop.len ↦ c ⋙ FinPtd.toSegal) e

/-- The partial section of the straightened diagram given by a lift on the part on some
vertices. -/
def liftPartialSection (l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q)
    (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π) :
    PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
      fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m :=
  PartialSection.ofMap (liftToRelative l) fun σ ↦ base_liftToRelative π hl σ

variable {π}

/-- A map over finite pointed sets on the part on some vertices extends, up to natural
equivalence, to all of the source, with colimit cocones at the other vertices, as soon as its
partial section has colimit cocones there which all maps of the diagram keep. -/
theorem exists_extension_over [SSet.Quasicategory X] (hq : IsSymmetricMonoidal q)
    (g₀ : (X.fullSubcomplex_o P : SSet.{u}) ⟶ V)
    (hg₀ : g₀ ≫ q = (X.fullSubcomplex_o P).ι ≫ π)
    (hcol : ∀ (l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q)
      (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π),
      l ≫ elementsToTotal q = g₀ → ∀ x : X _⦋0⦌, ¬ P x →
      ∃ (k : (Canon.RelativeExtension.slice P x : SSet.{u}) ⊗ Δ[1] ⟶
          (straighten q).obj (FinPtd.ofSegal.obj (vertexObj (π ≫ toSegalNerve) x)))
        (z : ((straighten q).obj (FinPtd.ofSegal.obj (vertexObj (π ≫ toSegalNerve) x))) _⦋0⦌),
        SSet.ι₀ ≫ k = sliceDiagram _ (liftPartialSection π l hl) x (𝟙 _) ∧
          ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
            SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
              (((straighten q).map (FinPtd.ofSegal.map h)).app _ z)) :
    ∃ (l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q)
      (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π)
      (Φ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
        fun {_} _ ↦ True) (g : X ⟶ elements q),
      (∀ (c : SegalGamma) {m : SimplexCategoryᵒᵖ}
        (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m)
        (h : under y ∈ (X.fullSubcomplex_o P).obj m),
          Φ.val c y trivial = (liftPartialSection π l hl).val c y h) ∧
      (∀ x : X _⦋0⦌, ¬ P x → ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
        SSet.IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h)) ∧
      (g ≫ elementsToTotal q) ≫ q = π ∧
      AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
        (g ≫ elementsToRelativeNerve q)
        (Φ.toMap ≫ (segalReindexIso (straighten q)).hom) ∧
      AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ≫ g ≫ elementsToTotal q) g₀ := by
  have hc := hq.isCoCartesianFibration
  have hG : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hc _
  have hF : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj c) := fun _ ↦ hG _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have := quasicategory_elements (I := FinPtd.{u}) hc
  obtain ⟨l, hl₀⟩ := exists_liftTotal hq g₀
  have hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π :=
    (lift_elementsBase hl₀).trans hg₀
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_extension (liftPartialSection π l hl) (hcol l hl hl₀)
  obtain ⟨g, hg⟩ := (hasVerticalLifts_elementsToRelativeNerve (I := FinPtd.{u}) hc).exists_lift
    (Φ.toMap ≫ (segalReindexIso (straighten q)).hom)
  have hbase : (Φ.toMap ≫ (segalReindexIso (straighten q)).hom) ≫
      relativeNerveBase (straighten q) = π :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hgb : g ≫ elementsBase q = π := by
    obtain ⟨-, K, h₀, h₁, hK, -⟩ := hg
    refine Eq.trans ?_ hbase
    rw [← h₁, Category.assoc, hK, SSet.ι₁_fst_assoc, Category.assoc]
    exact congrArg (g ≫ ·) (elementsToRelativeNerve_base (p := q)).symm
  refine ⟨l, hl, Φ, g, hΦ, hΦc, ?_, hg, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u}) (p := q))).trans hgb)
  refine (congrArg (AreNaturallyEquivalentOver q _) hl₀).mp ?_
  rw [← Category.assoc]
  refine areNaturallyEquivalentOver_of_lifts hq ?_
  have e : (X.fullSubcomplex_o P).ι ≫ Φ.toMap ≫ (segalReindexIso (straighten q)).hom =
      l ≫ elementsToRelativeNerve q := by
    rw [← Category.assoc, PartialSection.ι_toMap Φ (liftToRelative l)
      (fun σ ↦ base_liftToRelative π hl σ) hΦ]
    simp [liftToRelative]
  have h := hg.precomp_of_quasicategory (X.fullSubcomplex_o P).ι
  rwa [e, ← Category.assoc] at h

end

end InfinityCat.Rectification
