import Canon.FactorizationHomology.ChiralHomology
import Canon.FactorizationHomology.Grid
import Canon.InfinityCat.CutPullback
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes

/-!
# The iterated algebra of an algebra over the little cubes

An algebra over the little `n`-cubes has `n` compatible multiplications: cubes side by side in
the `d`-th direction give the `d`-th one.  All of them at once are read off from the grids of
boxes in the standard cube.

## Main definitions

* `FactorizationHomology.CubeGrid.toCubeFamilies n`: the grids in the standard cube as families
  of cubes, inside the families of unions of cubes.
* `FactorizationHomology.IsIteratedAlgebraOf q p t 𝔸 A`: the algebra `A` with `n` compatible
  multiplications is the one of the algebra `𝔸` over the little cubes.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The morphism of families of cubes of a morphism of grids is rectilinear. -/
theorem CubeGrid.isRectilinear_cubesMap {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    FrFam.Hom.IsRectilinear ((CubeGrid.toCubes n).map f) := fun i => by
  change (FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _).IsRect
  cases hf : Grid.cells.map f i with
  | none => exact trivial
  | some j => exact Emb1.isRect_ofRect _

/-- The families of cubes of grids in the standard cube, with the morphisms of grids, are
families of unions of cubes with rectilinear morphisms. -/
theorem CubeGrid.range_toCubes_le (n : ℕ) :
    Subcomplex.range (nerveMap (CubeGrid.toCubes.{w} n) ≫ FrOp.ofNerve n) ≤ cubeFamilies n := by
  rintro Δ _ ⟨y, rfl⟩
  exact (FrOp.ofNerve_app_mem_rectilinearPart_iff _).2 fun a b h =>
    CubeGrid.isRectilinear_cubesMap (y.map (homOfLE h))

/-- The map from the grids in the standard cube to the families of unions of cubes that sends
a grid to one standard cube for each of its boxes, and a morphism of grids to the rectilinear
embeddings that describe the boxes of the first inside those of the second. -/
def CubeGrid.toCubeFamilies (n : ℕ) :
    nerve (CubeGrid.{w} n) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  Subcomplex.lift _ (CubeGrid.range_toCubes_le n)

/-- The algebra `A` with `n` compatible multiplications in `p : C ⟶ N((Δⁿ)ᵒᵖ)`, where
`t : C ⟶ V` exhibits `p` as the pullback of `q : V ⟶ N(Fin_*)`, which is to be a symmetric
monoidal ∞-category, *is the iterated algebra of* the algebra `𝔸` over the little `n`-cubes in
`q`, given as a symmetric monoidal functor on the disjoint unions of cubes: on the grids of
boxes in the standard cube the value of `A` at the shape of a grid, moved to `V` by `t`, and
the value of `𝔸` at the family of the boxes, one cube for each, are naturally equivalent over
the nerve of pointed finite sets.  So the `d`-th multiplication of `A` is the operation of `𝔸`
given by two boxes side by side in the `d`-th direction.  There is at least one direction:
`n` is positive.

See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the identification of the two kinds of Eₙ-algebras, which the source claims without a construction, is restriction along the grids of boxes, the product over the directions of the map from the associative operad to the little intervals; it is made for n ≥ 1 only, since for n = 0 an algebra over the little cubes has a unit, which A, with no multiplications, does not carry. -/
def IsIteratedAlgebraOf {V C : SSet.{w}} (q : V ⟶ NFin.{w}) (p : C ⟶ NDelta.{w} n) (t : C ⟶ V)
    (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V) (A : NDelta.{w} n ⟶ C) : Prop :=
  0 < n ∧ InfinityCat.IsSymmetricMonoidal q ∧ IsCutPullback q p t ∧
    IsSymMonFunctor (cubeFamilies.proj n) q 𝔸 ∧ IsDeltaAlg (𝟙 (NDelta.{w} n)) p A ∧
    AreNaturallyEquivalentOver q
      (nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫ A ≫ t)
      (CubeGrid.toCubeFamilies n ≫ 𝔸)

end FactorizationHomology
