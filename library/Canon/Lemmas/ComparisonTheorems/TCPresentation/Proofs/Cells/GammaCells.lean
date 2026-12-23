import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Anchor
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Exhaustion
import Canon.TensorCat.TC.Presentation.Proofs.Strings.Globular

/-!
# Cells of finite tensor categories in larger universes

Cells of finite tensor categories are labelled cells of the space over one point.  A natural family
of maps from the anchored vertices of a diagram over finite pointed sets to a diagram of another
universe lands in the globular part.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.moritaLabels`, `ofMorita`: cells of finite tensor categories as
  labelled cells.
* `ComparisonTheorems.TCPresentation.globularTrans`: the family to the globular part.
-/

universe w a b

noncomputable section

open CategoryTheory Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open BraidedDualizability.BrTensModel (globularGamma globularSubcomplex collapseAfter)
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

attribute [local instance] BimoduleCategory.regular

section Labels

variable (k : Type w) [Field k]

/-- Finite tensor categories, their finite bimodule categories, the right exact functors of these
and the transformations of these as labels. -/
def moritaLabels : CellLabels.{w + 2} 3 :=
  .cons (FiniteTensorCat.{w, w, w + 1} k) fun C D ↦
    .cons (FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) fun M N ↦
      .cons (ULift.{w + 2} (BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)) fun F G ↦
        .last (ULift.{w + 2} (F.down ⟶ G.down))

variable {k} {Y : GammaSpace.{w} 3}

/-- Cells of finite tensor categories as labelled cells. -/
def ofMorita (A : TensorMoritaCells k Y) : Cells (moritaLabels k) (Y.level 1) :=
  ⟨A.obj, fun _ _ ↦ ⟨fun M ↦ A.bimodule M, fun _ _ ↦
    ⟨fun F ↦ A.functor F.down, fun _ _ t ↦ A.transformation t.down⟩⟩⟩

/-- The images of cells of finite tensor categories as labelled cells. -/
theorem ofMorita_map {Z : GammaSpace.{w} 3} (F : Y ⟶ Z) (A : TensorMoritaCells k Y) :
    ofMorita (A.map F) = (ofMorita A).map (ofHom (TensorMoritaCells.mapLevel F 1)) :=
  (rfl)

/-- Cells of finite tensor categories exhaust a space when they do so as labelled cells. -/
theorem isExhaustive_of_ofMorita {A : TensorMoritaCells k Y} (h : (ofMorita A).IsExhaustive) :
    A.IsExhaustive := by
  refine ⟨h.1, fun C D ↦ (h.2 C D).1, fun {C D} M N c ↦ ?_, fun {C D M N} F G ↦ ?_,
    fun {C D M N F G} t ↦ ((((h.2 C D).2 M N).2 ⟨F⟩ ⟨G⟩).2 ⟨t⟩)⟩
  · obtain ⟨F, hF⟩ := ((h.2 C D).2 M N).1 c
    exact ⟨F.down, hF⟩
  · exact (((h.2 C D).2 M N).2 ⟨F⟩ ⟨G⟩).1.comp Equiv.ulift.symm.bijective

end Labels

section Gamma

variable {n : ℕ}

/-- The family over one finite pointed set. -/
def levelTrans {X : GammaSpace.{a} n} {Y : GammaSpace.{b} n} (U : UTrans X Y) (m : ℕ) :
    UTrans (X.level m) (Y.level m) where
  app k := U.app (SegalGamma.mk m, k)
  natural {j j'} φ := U.natural (j := (SegalGamma.mk m, j)) (j' := (SegalGamma.mk m, j')) (𝟙 _, φ)

variable {S : GammaSpace.{a} 3} {X : GammaSpace.{b} 3} (U : UTrans S.anchored X)

/-- The images of anchored vertices are globular. -/
theorem app_mem_globularSubcomplex (p : SegalGamma × (MultiSimplex 3)ᵒᵖ) {d : SimplexCategoryᵒᵖ}
    (x : (S.anchored.obj p).obj d) :
    (U.app p).app d x ∈ (globularSubcomplex (X.level p.1.card) p.2).obj d := by
  intro i j g hj
  have hj' : j i = .mk 0 := SimplexCategory.ext hj
  have key := constantPart_map_collapseAfter S.vertexSets (s := {0, 1}) (γ := p.1) (k := p.2.unop)
    (fun i ⟨j, h⟩ ↦ by fin_cases i <;> fin_cases j <;> simp_all) x i hj' g
  have nat : ∀ {k k' : MultiSimplex 3} (u : k' ⟶ k) (z : (S.anchored.obj (p.1, op k)).obj d),
      (X.map (X := (p.1, op k)) (Y := (p.1, op k')) (𝟙 p.1, u.op)).app d
        ((U.app (p.1, op k)).app d z) = (U.app (p.1, op k')).app d
          ((S.anchored.map (X := (p.1, op k)) (Y := (p.1, op k')) (𝟙 p.1, u.op)).app d z) :=
    fun {k k'} u z ↦ (U.natural (j := (p.1, op k)) (j' := (p.1, op k')) (𝟙 p.1, u.op) d z).symm
  refine (congrArg _ (nat g x)).trans ((nat _ _).trans (Eq.trans ?_ (nat g x).symm))
  exact congrArg ((U.app (p.1, op j)).app d) key

/-- The family from the anchored vertices to the globular part. -/
def globularTrans : UTrans S.anchored (globularGamma X) where
  app p :=
    { app d x := ⟨(U.app p).app d x, app_mem_globularSubcomplex U p x⟩
      naturality g x := Subtype.ext ((U.app p).naturality g x) }
  natural f d x := Subtype.ext (U.natural f d x)

end Gamma

end ComparisonTheorems.TCPresentation
