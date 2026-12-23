import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Classification.FirstLine
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.IdentityCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaObjects

/-!
# Identities and unit in the space of a diagram of strings

Exhaustive cells of cell data have the identity functors and the regular bimodule categories as
identities, and vector spaces as unit, up to paths.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Limits Simplicial Opposite

namespace Canon

open MultiSimplicialSpace GammaSpace TensorMoritaDiagram

attribute [local instance] BimoduleCategory.regular

/-- Over no point the objects of a symmetric monoidal space form one component. -/
theorem GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.subsingleton_π₀_zero {n : ℕ}
    {Z : GammaSpace.{w} n} (hZ : Z.IsSymmetricMonoidalNFoldSegalSpace)
    (k : (MultiSimplex n)ᵒᵖ) : Subsingleton (SSet.π₀ ((Z.level 0).obj k)) := by
  refine ⟨fun a b ↦ (hZ.segal 0 k).bijective_mapπ₀.1 ?_⟩
  obtain ⟨v, rfl⟩ := a.mk_surjective
  obtain ⟨w, rfl⟩ := b.mk_surjective
  exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i ↦ i.elim0))

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

/-- The identity of a bimodule category is the identity functor up to paths. -/
theorem identity_bimodule_moritaCells (h : P.IsStringDiagram)
    (hZ : IsInjectivelyFibrant P.moritaSpace)
    (hc : (P.moritaSpace.level 1).IsCompleteNFoldSegalSpace) (hE : d.moritaCells.IsExhaustive)
    {C D : FiniteTensorCat.{w, w, w + 1} k}
        (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    SSet.π₀.mk (identity (d.moritaCells.bimodule M)) =
      SSet.π₀.mk (d.moritaCells.functor (M := M) (N := M)
        (BimoduleFunctor.id k C.carrier D.carrier M.carrier)) := by
  have fib : IsInjectivelyFibrant (P.moritaSpace.level 1) := hZ.gammaLevel (SegalGamma.mk 1)
  have line := isCompleteSegalSpace_firstLine (isInjectivelyFibrant_hom _ _ fib)
    (isCompleteSegalSpace_direction_hom_of_forall fib (hc.isCompleteSegalSpace_direction fib)
      (d.moritaCells.obj C) (d.moritaCells.obj D))
  exact d.moritaCells.identity_bimodule_eq hZ line.toIsSegalSpace M (hE.2.2.1 M M)
    fun F G ↦ ⟨_, ((d.functorComposites h).anchor.isComposite_comp F G).map _⟩

/-- The identity of a finite tensor category is its regular bimodule category up to paths. -/
theorem identity_obj_moritaCells (hZ : IsInjectivelyFibrant P.moritaSpace)
    (hc : (P.moritaSpace.level 1).IsCompleteNFoldSegalSpace) (hE : d.moritaCells.IsExhaustive)
    (C : FiniteTensorCat.{w, w, w + 1} k) :
    SSet.π₀.mk (identity (d.moritaCells.obj C)) =
      SSet.π₀.mk (d.moritaCells.bimodule (FiniteTensorCat.regularBimodule k C)) := by
  have fib : IsInjectivelyFibrant (P.moritaSpace.level 1) := hZ.gammaLevel (SegalGamma.mk 1)
  have line := isCompleteSegalSpace_firstLine fib (hc.isCompleteSegalSpace_direction fib)
  exact d.moritaCells.identity_obj_eq hZ line.toIsSegalSpace C (hE.2.1 C C)
    fun B hB ↦ ⟨_, (d.bimoduleComposites.anchor.isComposite_comp B hB).map _⟩

/-- The unit is vector spaces up to paths. -/
theorem unit_moritaCells (h : P.IsStringDiagram)
    (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p))
    (hS₁ : IsSegalAlong 1 (P.replacedStrings.level 1))
    (hS₀ : IsSegalAlong 0 (P.replacedColumns.level 1))
    (hsym : P.moritaSpace.IsSymmetricMonoidalNFoldSegalSpace)
    (u : (P.moritaSpace.level 0).Object) :
    SSet.π₀.mk (Object.map (P.moritaSpace.levelMap ⟨fun i : Fin 0 ↦ i.elim0⟩) u) =
      SSet.π₀.mk (d.moritaCells.obj (FiniteTensorCat.vect k)) := by
  -- one object over no point
  let x₀ : P.cat 0 0 0 :=
    (P.restrGamma ⟨fun _ : Fin 1 ↦ none⟩ 0 0).obj (d.obj (FiniteTensorCat.vect k))
  let L := Functor.curry.map P.anchoredMap
  let a₀ : (P.stringSpace.anchored.level 0).Object :=
    anchorObj (objPoint x₀ : (P.stringSpace.level 0).Object)
  obtain ⟨f, hf₁, hf₀⟩ := d.exists_unit x₀
  have := π₀_mk_anchoredMap_string hS₁ hS₀ h hK f
  rw [hf₁, hf₀] at this
  have h₀ := hsym.subsingleton_π₀_zero (op (MultiSimplex.zero 3))
  refine Eq.trans ?_ this
  refine (congrArg (SSet.mapπ₀ ((P.moritaSpace.levelMap unitMap).app (op (MultiSimplex.zero 3))))
    (Subsingleton.elim (SSet.π₀.mk u)
      (SSet.π₀.mk (Object.map (L.app (SegalGamma.mk 0)) a₀)))).trans (congrArg SSet.π₀.mk ?_)
  exact (congrArg (fun G ↦ Object.map G a₀) (L.naturality unitMap).symm).trans
    (congrArg (Object.map (L.app (SegalGamma.mk 1))) ((map_anchorObj _ _).trans
      (congrArg anchorObj (coreNerve_map_objPoint _ _ _))))

end TensorMoritaCellData

end Canon
