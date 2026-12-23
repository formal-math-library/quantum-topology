/-
The entries of the chain map of a whole movie.
-/
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.BracketMapHom
import Canon.Lemmas.BarNatan.LocalEquivComp

/-!
# The entries of the chain map of a movie

The chain map of a movie is the composite of the chain maps of its steps.  Its entry between two
states is a sum over paths of states through the steps, all of one homological degree.

## Main definitions

* `BarNatan.compEntry`: the product of two matrices of entries within a homological degree.
* `BarNatan.Movie.entry`: the entries of the chain map of a movie.

## Main results

* `BarNatan.Movie.map_eq_bracketMap`: the chain map of a movie has these entries.
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

/-- The product of two matrices of entries, over the states of the middle diagram that have the
homological degree of the first state. -/
noncomputable def compEntry
    (m : ∀ (a : X.State) (b : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b))
    (m' : ∀ (b : Y.State) (c : Z.State), Cob3l.of (Y.smoothing b) ⟶ Cob3l.of (Z.smoothing c))
    (a : X.State) (c : Z.State) : Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Z.smoothing c) :=
  ∑ b ∈ cubeLayer Y.Crossing Y.numNegative ((cubeHeight a : ℤ) - X.numNegative),
    m a b ≫ m' b c

variable
  {m : ∀ (a : X.State) (b : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b)}
  {m' : ∀ (b : Y.State) (c : Z.State), Cob3l.of (Y.smoothing b) ⟶ Cob3l.of (Z.smoothing c)}

/-- In each degree the matrix of the product is the product of the matrices. -/
theorem cubeMatrix_compEntry (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (so'' : LinearOrder Z.State) (j : ℤ) :
    cubeMatrix m so X.numNegative j so' Y.numNegative j ≫
        cubeMatrix m' so' Y.numNegative j so'' Z.numNegative j =
      cubeMatrix (compEntry m m') so X.numNegative j so'' Z.numNegative j :=
  (cubeMatrix_comp m m' so X.numNegative j so' Y.numNegative j so'' Z.numNegative j).trans
    (cubeMatrix_congr fun a ha c _ => by
      rw [mem_cubeLayer_iff] at ha
      have e : (cubeHeight a : ℤ) - X.numNegative = j := by omega
      rw [compEntry, e])

/-- Products of entries that commute with the differentials commute with the differentials. -/
theorem IsChainMap.compEntry (hm : IsChainMap X Y m) (hm' : IsChainMap Y Z m') :
    IsChainMap X Z (BarNatan.compEntry m m') := by
  intro j a ha c hc
  have hX := (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram).map_functor
    (Cob3l.quotient s.length)
  have hY := (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Y.toTangleDiagram).map_functor
    (Cob3l.quotient s.length)
  have hZ := (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Z.toTangleDiagram).map_functor
    (Cob3l.quotient s.length)
  let so : LinearOrder X.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so' : LinearOrder Y.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so'' : LinearOrder Z.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact comm_of_cubeMatrix_eq
    (cubeComplexHom hX hY inferInstance so X.numNegative inferInstance so' Y.numNegative m hm ≫
      cubeComplexHom hY hZ inferInstance so' Y.numNegative inferInstance so'' Z.numNegative m' hm')
    _ (fun j => cubeMatrix_compEntry so so' so'' j) j ha hc

/-- **Chain maps with given entries compose to the chain map with the products.** -/
theorem bracketMap_comp (hm : IsChainMap X Y m) (hm' : IsChainMap Y Z m')
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) (so'' : LinearOrder Z.State) :
    bracketMap X Y so so' m hm ≫ bracketMap Y Z so' so'' m' hm' =
      bracketMap X Z so so'' (BarNatan.compEntry m m') (hm.compEntry hm') := by
  refine ObjectProperty.hom_ext _ ?_
  ext j : 1
  rw [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, bracketMap_hom_f,
    bracketMap_hom_f, bracketMap_hom_f]
  exact (eqToHom_conj_comp _ _ _ _ _ _).trans
    (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) (cubeMatrix_compEntry so so' so'' j))

/-- The entries of the identity give the identity. -/
theorem bracketMap_cubeDelta (so : LinearOrder X.State)
    (h : IsChainMap X X (cubeDelta fun u => Cob3l.of (X.smoothing u))) :
    bracketMap X X so so (cubeDelta fun u => Cob3l.of (X.smoothing u)) h = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  ext j : 1
  rw [bracketMap_hom_f, cubeMatrix_cubeDelta]
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- The **entries of the chain map of a movie**: those of the identity for the movie without
steps, and the product with the entries of the last step otherwise. -/
noncomputable def Movie.entry {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y →
      ∀ (a : X.State) (b : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b)
  | _, @Quiver.Path.nil _ movieQuiver _ => cubeDelta fun u => Cob3l.of (X.smoothing u)
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => BarNatan.compEntry (Movie.entry m) σ.entry

/-- The entries of a movie commute with the differentials. -/
theorem Movie.isChainMap_entry {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []} (m : Movie X Y), IsChainMap X Y m.entry
  | _, @Quiver.Path.nil _ movieQuiver _ => isChainMap_cubeDelta_self X
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ =>
    (Movie.isChainMap_entry m).compEntry σ.isChainMap_entry

/-- **The chain map of a movie has the entries of the movie.** -/
theorem Movie.map_eq_bracketMap
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []} (m : Movie X Y),
      m.map so = bracketMap X Y (so X) (so Y) m.entry m.isChainMap_entry
  | _, @Quiver.Path.nil _ movieQuiver _ => (bracketMap_cubeDelta (so X) _).symm
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ =>
    (congrArg (· ≫ σ.map (so _) (so _)) (Movie.map_eq_bracketMap so m)).trans
      (bracketMap_comp _ σ.isChainMap_entry _ _ _)

end BarNatan
