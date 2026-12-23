/-
Vectors of fillings that differ in one cube.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Vectors of fillings that differ in one cube

In a Reshetikhin–Turaev theory the vector of a filling is determined by the numbers of the closed
cobordisms completing it.  Hence a linear relation between the numbers of all closed cube families
with given expressions holds between the vectors of every cube family of fillings with them.

## Main results

* `DefectTQFT.RTTheory.vector_of_isGluing`: vectors are carried by gluing.
* `DefectTQFT.RTTheory.sum_smul_vector_eq_zero`: relations hold between vectors.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB

noncomputable section

universe w v u

namespace DefectTQFT.RTTheory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D) {S T : DecoratedSurface C}

/-- The map of the second cobordism carries the vector of the first to that of the composite. -/
theorem vector_of_isGluing {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism S T} {X : DecoratedCobordism DecoratedSurface.empty T}
    (h : M.IsGluing N X) :
    fillingVector Z.map Z.unit X = (Z.map N).hom (fillingVector Z.map Z.unit M) := by
  have e : Z.map X = Z.map M ≫ Z.map N := Z.isGraphTQFT.1.map_comp M N X h
  rw [fillingVector, fillingVector, e]
  rfl

/-- A vector is zero when every cobordism into the empty surface gives it the number zero. -/
theorem eq_zero_of_forall_value (x : Z.obj S)
    (h : ∀ N : DecoratedCobordism S DecoratedSurface.empty,
      Z.unit.inv.hom ((Z.map N).hom x) = 0) : x = 0 := by
  refine SkeinStructure.GraphBasis.IsUniversalConstruction.separates Z.isGraphTQFT.2.1 x fun N => ?_
  have e : Z.unit.hom.hom (Z.unit.inv.hom ((Z.map N).hom x)) = (Z.map N).hom x :=
    congrArg (fun f => f.hom ((Z.map N).hom x)) Z.unit.inv_hom_id
  rw [← e, h N, map_zero]

variable {ι : Type w} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
  {E : ι → RibbonDiagramB C X Y}

/-- **Vectors of cube families.** A relation between the numbers of all closed cube families with
the expressions `E` holds between the vectors of every cube family of fillings with them. -/
theorem sum_smul_vector_eq_zero {W : ι → DecoratedCobordism DecoratedSurface.empty S}
    (h : IsCubeFamily W E) (c : ι → k)
    (hclosed : ∀ V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsCubeFamily V E → ∑ i, c i * closedValue Z.map Z.unit (V i) = 0) :
    ∑ i, c i • fillingVector Z.map Z.unit (W i) = 0 := by
  refine Z.eq_zero_of_forall_value _ fun N => ?_
  choose V hV using fun i => DecoratedCobordism.exists_isGluing (W i) N
  obtain ⟨B, χ, U, rest, n, hin⟩ := h
  rw [← hclosed V (hin.glued_left hV)]
  simp only [map_sum, map_smul, smul_eq_mul, closedValue]
  exact Finset.sum_congr rfl fun i _ => by rw [Z.vector_of_isGluing (hV i)]

end DefectTQFT.RTTheory

end
