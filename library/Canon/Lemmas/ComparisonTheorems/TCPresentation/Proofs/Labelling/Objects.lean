/-
The finite tensor categories and the finite bimodule categories exhaust the objects and the
1-morphisms of their part of the space of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.FirstLevels
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.MoritaReadings
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Lift
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Segal
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Full

/-!
# The objects and the 1-morphisms of the part on the finite tensor categories

A natural family of maps from the anchored strings to the `Γ`-object of composite algebras that
writes level diagrams lands in the part on the finite tensor categories.  Every object of this part
lies in the component of the image of a finite tensor category, and every 1-morphism in that of a
finite bimodule category.  The ends of a string over a point go to one component.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.tensorPartTrans`: the family of maps to the part.
* `ComparisonTheorems.TCPresentation.π₀_mk_ends_eq`: the ends of a string over a point.
* `ComparisonTheorems.TCPresentation.exists_π₀_mk_obj_eq`, `exists_edge_bimodule`: the objects and the
  1-morphisms of the part.
* `ComparisonTheorems.TCPresentation.mem_range_of_tensorAlgebra`, `mem_range_of_bimoduleAlgebra`: the
  algebras of finite tensor categories and their bimodules lie in the part.
-/

universe w

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge TensorCat
open Published2.DuskinNerve
open BraidedDualizability.BrTensModel.Small (UTrans)
open Canon (fullColour objPoint)
open Canon.GammaSpace Canon.MultiSimplicialSpace
open FurtherTheory.FusionLoops.CobordismLow.DimensionTwo.DualPart

namespace ComparisonTheorems.TCPresentation

/-- The multi-index of an edge. -/
theorem cellIndexFunctor_eq_cons : (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) =
    (Canon.MultiSimplex.cons 2).obj (⦋1⦌, Canon.MultiSimplex.zero 2) :=
  funext fun i => by fin_cases i <;> rfl

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}

/-- A point is equivalent to an algebra if its image at an equal multi-index is so. -/
theorem IsEquivalentToAlgebra.of_part {K K' : Fin (1 + 1 + 1) → SimplexCategory} (h : K' = K)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {J : Fin 1 → SimplexCategory}
    {a : RexAlgebra.{w} k J}
    (hy : IsEquivalentToAlgebra ι
      (picardSubgroupoid.part Y (m := op K) (Δ := op ⦋0⦌) (𝟙 _) (eqToHom h) (𝟙 _) y) a) :
    IsEquivalentToAlgebra ι y a := by
  subst h
  exact part_id (m := op K') y ▸ hy

variable (hι : IsAlgRowsEmbedding (rexProj k) ι)

include hι

/-- Points of the part on the finite tensor categories lie in one component if their images do. -/
theorem π₀_mk_eq_of_tensorPart {K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ}
    {z z' : (((tensorPart ι).obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : SSet.π₀.mk (z.1 : ((Y.obj (1 : ℕ)).obj K) _⦋0⦌) = SSet.π₀.mk z'.1) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  have := kanComplex_of_isAlgRowsEmbedding hι (1 : ℕ) K
  exact injective_mapπ₀_of_componentInclusion (isComponentInclusion_tensorPart ι (1 : ℕ) K) h

variable {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)}
  (hU : WritesLevels ι U)

include hU

section

attribute [local instance] preadditiveCollageHom linearCollageHom

/-- The images of points at `(0, 0, 0)` are equivalent to the algebras of finite tensor
categories. -/
theorem exists_tensorAlgebra
    (x : ((normalMorita k).stringSpace.anchored.obj
      (Canon.SegalGamma.mk 1, op (zeroIndex 3))) _⦋0⦌) :
    ∃ C : FinTensorCat.{w, w, w + 1} k, IsEquivalentToAlgebra ι
      ((U.app (Canon.SegalGamma.mk 1, op (zeroIndex 3))).app _ x) (tensorAlgebra C) := by
  obtain ⟨C, ⟨ρ⟩⟩ := exists_tensorReading ((firstLevel x).1.collage (fullColour 1))
    ((firstLevel x).2.1.isMoritaDiagram _)
  exact ⟨C, (isEquivalentToAlgebra_iff_of_reading hι hU rfl rfl ρ _).2 rfl⟩

/-- Points with equivalent level diagrams have images in one component. -/
theorem π₀_mk_eq_of_collageHom {x x' : ((normalMorita k).stringSpace.anchored.obj
      (Canon.SegalGamma.mk 1, op (zeroIndex 3))) _⦋0⦌}
    (G : Canon.CollageHom ((firstLevel x).1.collage (fullColour 1))
      ((firstLevel x').1.collage (fullColour 1))) :
    SSet.π₀.mk ((U.app (Canon.SegalGamma.mk 1, op (zeroIndex 3))).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((U.app (Canon.SegalGamma.mk 1, op (zeroIndex 3))).app (op ⦋0⦌) x') := by
  obtain ⟨C, ⟨ρ⟩⟩ := exists_tensorReading ((firstLevel x').1.collage (fullColour 1))
    ((firstLevel x').2.1.isMoritaDiagram _)
  refine ((isEquivalentToAlgebra_iff_of_reading hι hU rfl rfl (ρ.precomp G fun i j h => ?_) _).1
    ((isEquivalentToAlgebra_iff_of_reading hι hU rfl rfl ρ _).2 rfl)).symm
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  exact G.isEquivalence i

/-- The points whose algebra is equivalent to that of a finite tensor category form the component of
the image of this category. -/
theorem isEquivalentToAlgebra_tensorAlgebra_iff [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k)
    (y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌) :
    IsEquivalentToAlgebra ι y (tensorAlgebra C) ↔ SSet.π₀.mk y = SSet.π₀.mk
      ((U.app (Canon.SegalGamma.mk 1, op (zeroIndex 3))).app (op ⦋0⦌)
        ((normalMoritaCellData k).cells.anchor.obj C.toOther)) :=
  isEquivalentToAlgebra_iff_of_reading hι hU
    (x := (normalMoritaCellData k).cells.anchor.obj C.toOther) rfl rfl (tensorReading C) y

end

section

attribute [local instance] preadditiveCollageHom linearCollageHom

/-- The images of points at `(1, 0, 0)` are equivalent to finite bimodule categories. -/
theorem exists_bimoduleAlgebra
    (x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1,
      op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌) :
    ∃ (C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D), IsEquivalentToAlgebra ι
      ((U.app (Canon.SegalGamma.mk 1, op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))).app _ x)
        (bimoduleAlgebra M) := by
  obtain ⟨C, D, M, ⟨ρ⟩⟩ := exists_bimoduleReading ((firstLevel x).1.collage (fullColour 1))
    ((firstLevel x).2.1.isMoritaDiagram _)
  exact ⟨C, D, M, (isEquivalentToAlgebra_iff_of_reading hι hU rfl rfl ρ _).2 rfl⟩

end

/-- The family of maps from the anchored strings to the part on the finite tensor categories. -/
def tensorPartTrans : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace (tensorPart ι)) :=
  cellPartTrans U (exists_tensorAlgebra hι hU) (exists_bimoduleAlgebra hι hU)

/-- The ends of a string over a point go to one component. -/
theorem π₀_mk_ends_eq (f : (normalMorita k).cat 1 0 1) :
    SSet.π₀.mk (onObject (levelTrans (tensorPartTrans hι hU) 1) (anchorObj
      (objPoint (((normalMorita k).restrB 1 0 (SimplexCategory.δ 1)).obj f) :
        ((normalMorita k).stringSpace.level 1).Object))) =
    SSet.π₀.mk (onObject (levelTrans (tensorPartTrans hι hU) 1) (anchorObj
      (objPoint (((normalMorita k).restrB 1 0 (SimplexCategory.δ 0)).obj f) :
        ((normalMorita k).stringSpace.level 1).Object))) :=
  π₀_mk_eq_of_tensorPart hι
    (π₀_mk_eq_of_collageHom hι hU ((f.1.2.map (zero_le_one (α := Fin 2))).hom (fullColour 1)))

variable [PerfectField k]

/-- Every object of the part lies in the component of a finite tensor category. -/
theorem exists_π₀_mk_obj_eq (z : ((toGammaSpace (tensorPart ι)).level 1).Object) :
    ∃ C, SSet.π₀.mk (onObject (levelTrans (tensorPartTrans hι hU) 1)
      ((normalMoritaCellData k).cells.anchor.obj C)) = SSet.π₀.mk z := by
  obtain ⟨C, hC⟩ := prop_of_mem_range_object ⟨z, rfl⟩
  exact ⟨C.toOther, (π₀_mk_eq_of_tensorPart hι
    ((isEquivalentToAlgebra_tensorAlgebra_iff hι hU C _).1 hC)).symm⟩

/-- The algebras of finite tensor categories lie in the part. -/
theorem mem_range_of_tensorAlgebra {C : FinTensorCat.{w, w, w + 1} k}
    {y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌}
    (hy : IsEquivalentToAlgebra ι y (tensorAlgebra C)) :
    y ∈ Set.range (((tensorPart.inclusion ι).app (1 : ℕ)).app _ |>.app (op ⦋0⦌)) :=
  ((isComponentInclusion_tensorPart ι (1 : ℕ) _).mem_range_of_π₀_eq
    ((isEquivalentToAlgebra_tensorAlgebra_iff hι hU C y).1 hy)).2
      ⟨((tensorPartTrans hι hU).app (Canon.SegalGamma.mk 1, op (zeroIndex 3))).app _ _, rfl⟩

attribute [local instance] preadditiveCollageHom linearCollageHom

/-- Every 1-morphism of the part is joined by an edge to a finite bimodule category. -/
theorem exists_edge_bimodule (z : ((toGammaSpace (tensorPart ι)).level 1).Simplices 1) :
    ∃ (C D : Canon.FiniteTensorCat.{w, w, w + 1} k)
      (M : Canon.FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      Nonempty (Edge (((levelTrans (tensorPartTrans hι hU) 1).app _).app (op ⦋0⦌)
        ((normalMoritaCellData k).cells.anchor.bimodule M).1) z) := by
  obtain ⟨C, D, M, hM⟩ := (z.2 (𝟙 _) (𝟙 _)).2 (eqToHom cellIndexFunctor_eq_cons)
  exact ⟨C.toOther, D.toOther, M.toOther, @nonempty_edge_of_π₀_mk_eq _
    (kanComplex_tensorPart hι (1 : ℕ) (op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, _)))) _ _
    (π₀_mk_eq_of_tensorPart hι ((isEquivalentToAlgebra_iff_of_reading hι hU
      (x := ((normalMoritaCellData k).cells.anchor.bimodule M.toOther).1) rfl rfl
        (bimoduleReading M) _).1 (hM.of_part cellIndexFunctor_eq_cons))).symm⟩

/-- The finite bimodule categories lie in the part. -/
theorem mem_range_of_bimoduleAlgebra {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}
    {y : ((Y.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    (hy : IsEquivalentToAlgebra ι y (bimoduleAlgebra M)) :
    y ∈ Set.range (((tensorPart.inclusion ι).app (1 : ℕ)).app _ |>.app (op ⦋0⦌)) := by
  let x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1,
      op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ :=
    ⟨objPoint ((normalMoritaCellData k).bimodule M.toOther), isAnchored_of_vanishing _ rfl rfl⟩
  exact ((isComponentInclusion_tensorPart ι (1 : ℕ) _).mem_range_of_π₀_eq
    ((isEquivalentToAlgebra_iff_of_reading hι hU (x := x) rfl rfl (bimoduleReading M) y).1 hy)).2
      ⟨((tensorPartTrans hι hU).app _).app _ x, rfl⟩

end ComparisonTheorems.TCPresentation
