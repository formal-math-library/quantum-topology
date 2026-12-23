import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.EdgeSegal
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaExhaustive
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaIdentities
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.PipelineComplete
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.PipelineProperties
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.ReflectEquivalences
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StageSpaces

/-!
# A model from cell data

Cell data in a diagram of strings that glues and splits make the space of the diagram a model of
the Morita 3-category: the space is a symmetric monoidal complete 3-fold Segal space and the
cells exhaust it; composites and products are on the nose, identities and the unit follow from
exhaustion, and so does the reflection of equivalences.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory

namespace Canon

open MultiSimplicialSpace

attribute [local instance] BimoduleCategory.regular

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

/-- The model of the Morita 3-category given by cell data whose cells exhaust the space of a
diagram of strings. -/
noncomputable def tensorMoritaModelOfIsExhaustive (h : P.IsStringDiagram)
    (h₀ : ∀ m, IsSegalAlong 0 (P.replacedColumns.level m))
    (hsym : P.moritaSpace.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hE : d.moritaCells.IsExhaustive) : TensorMoritaModel k :=
  have hZ : IsInjectivelyFibrant P.moritaSpace :=
    InjectiveReplacement.isInjectivelyFibrant (GammaSpace.kanComplex_classify_obj 0 h₀)
  have hc := hsym.isComplete 1
  have hF := d.composesFunctors_moritaCells h (d.identity_bimodule_moritaCells h hZ hc hE)
  have hB := d.composesBimodules_moritaCells (d.identity_obj_moritaCells hZ hc hE)
  { category := ⟨P.moritaSpace, hsym⟩
    cells := d.moritaCells
    exhaustive := ⟨hZ, hE, TensorMoritaCells.reflectsEquivalences hZ hc hE hF hB⟩
    functorComposition := hF
    bimoduleComposition := hB
    monoidalProduct := d.hasDeligneProduct_moritaCells (d.unit_moritaCells h
      (GammaSpace.kanComplex_classify_obj 1 h.isSegalAlong_replacedStrings)
      (h.isSegalAlong_replacedStrings 1) (h₀ 1)
      hsym.toIsSymmetricMonoidalNFoldSegalSpace) }

/-- The model of the Morita 3-category given by cell data in a diagram of strings that glues and
splits: the space of the diagram, with the cells of the data. -/
noncomputable def tensorMoritaModel (h : P.IsStringDiagram) (hs : P.IsSegalDiagram) :
    TensorMoritaModel k :=
  have h₀ (m : ℕ) : IsSegalAlong 0 (P.replacedColumns.level m) :=
    hs.isSegalAlong_replacedColumns h m 0
  d.tensorMoritaModelOfIsExhaustive h h₀
    (hs.isSymmetricMonoidalComplete_moritaSpace h h₀ (hs.isSymmetricMonoidal_moritaSpace h))
    (d.isExhaustive_moritaCells h hs h₀)

include d in
/-- Cell data in a diagram of strings give a model of the Morita 3-category. -/
theorem nonempty_tensorMoritaModel (h : P.IsStringDiagram) (hs : P.IsSegalDiagram) :
    Nonempty (TensorMoritaModel k) :=
  ⟨d.tensorMoritaModel h hs⟩

end TensorMoritaCellData

end Canon
