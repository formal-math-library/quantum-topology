/-
The chain maps with given entries between brackets whose states are listed in different orders.
-/
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.BracketMap
import Canon.Lemmas.BarNatan.KhSimple

/-!
# Reordering the states of a bracket

The Khovanov bracket of a diagram is formed with an order of its states.  The chain map with
the entries of the identity matrix between the brackets for two orders is an isomorphism, the
reordering isomorphism, and the chain maps with given entries between the brackets of two
diagrams correspond under the reordering isomorphisms of the two brackets.  So do the chain
maps of the steps of a movie and of the movies.
-/

open CategoryTheory

namespace BarNatan

section Reorder

variable {s : List Bool} {X Y : OrientedTangleDiagram s}

/-- The chain map with the entries of the identity matrix between the brackets of a diagram
with its states listed in two orders, followed by the chain map with the entries `m` onto the
bracket of a second diagram, is the chain map with the entries `m`. -/
theorem bracketHom_cubeDelta_comp' (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap)
    (so so' : LinearOrder X.State) (so'' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) :
    bracketHom X X so so' (cubeDelta fun u => Cob3l.of (X.smoothing u)) ≫
        bracketHom X Y so' so'' m = bracketHom X Y so so'' m := by
  unfold bracketHom
  rw [dif_pos ⟨hX, hX, isChainMap_cubeDelta_self X⟩, dif_pos ⟨hX, hY, hm⟩,
    dif_pos ⟨hX, hY, hm⟩]
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  refine ObjectProperty.hom_ext _ ?_
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  ext j : 1
  exact cubeMatrix_cubeDelta_comp m so X.numNegative j so' X.numNegative j so'' Y.numNegative j
    fun _ h => h

/-- The chain map with the entries `m` between the brackets of two diagrams, followed by the
chain map with the entries of the identity matrix between the brackets of the second diagram
with its states listed in two orders, is the chain map with the entries `m`. -/
theorem bracketHom_comp_cubeDelta' (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap)
    (so : LinearOrder X.State) (so' so'' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) :
    bracketHom X Y so so' m ≫
        bracketHom Y Y so' so'' (cubeDelta fun u => Cob3l.of (Y.smoothing u)) =
      bracketHom X Y so so'' m := by
  unfold bracketHom
  rw [dif_pos ⟨hX, hY, hm⟩, dif_pos ⟨hY, hY, isChainMap_cubeDelta_self Y⟩,
    dif_pos ⟨hX, hY, hm⟩]
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  refine ObjectProperty.hom_ext _ ?_
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  ext j : 1
  exact cubeMatrix_comp_cubeDelta m so X.numNegative j so' Y.numNegative j so'' Y.numNegative j
    fun _ h => h

/-- The **reordering isomorphism** between the brackets, regarded within `Kob`, of an oriented
tangle diagram with its states listed in the orders `so` and `so'`: the chain map with the
entries of the identity matrix. -/
noncomputable def bracketMapReorderIso (X : OrientedTangleDiagram s) (so so' : LinearOrder X.State) :
    (toKob s.length).obj (khovanovBracket X inferInstance so) ≅
      (toKob s.length).obj (khovanovBracket X inferInstance so') where
  hom := bracketMap X X so so' (cubeDelta fun u => Cob3l.of (X.smoothing u))
    (isChainMap_cubeDelta_self X)
  inv := bracketMap X X so' so (cubeDelta fun u => Cob3l.of (X.smoothing u))
    (isChainMap_cubeDelta_self X)
  hom_inv_id := by
    have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram
    rw [bracketMap_eq_bracketHom, bracketMap_eq_bracketHom,
      bracketHom_cubeDelta_comp hX so so' so _ (isChainMap_cubeDelta_self X),
      bracketHom_cubeDelta_eq_id hX]
  inv_hom_id := by
    have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram
    rw [bracketMap_eq_bracketHom, bracketMap_eq_bracketHom,
      bracketHom_cubeDelta_comp hX so' so so' _ (isChainMap_cubeDelta_self X),
      bracketHom_cubeDelta_eq_id hX]

/-- **Chain maps with given entries correspond under the reordering isomorphisms**: the chain
map with the entries `m` between the brackets of two diagrams for the orders `so₁`, `so₁'` of
their states is the chain map with the same entries for the orders `so`, `so'`, between the
reordering isomorphisms of the two brackets. -/
theorem bracketMap_reorder (so so₁ : LinearOrder X.State) (so' so₁' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) :
    bracketMap X Y so₁ so₁' m hm =
      (bracketMapReorderIso X so so₁).inv ≫ bracketMap X Y so so' m hm ≫
        (bracketMapReorderIso Y so' so₁').hom := by
  have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram
  have hY := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Y.toTangleDiagram
  change _ = bracketMap X X so₁ so _ _ ≫ bracketMap X Y so so' m hm ≫ bracketMap Y Y so' so₁' _ _
  rw [bracketMap_eq_bracketHom, bracketMap_eq_bracketHom, bracketMap_eq_bracketHom,
    bracketMap_eq_bracketHom, bracketHom_comp_cubeDelta' hX hY so so' so₁' m hm,
    bracketHom_cubeDelta_comp' hX hY so₁ so so₁' m hm]

end Reorder

/-- **The chain map of a movie depends on the orders of the states only up to the reordering
isomorphisms**: for two choices `so`, `so'` of the orders of the states of all diagrams, the
chain map of a movie formed with `so'` is the chain map formed with `so`, between the
reordering isomorphisms of the brackets of its first and of its last diagram. -/
theorem Movie.map_reorder
    (so so' : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []} (m : Movie X Y),
    Movie.map so' m =
      (bracketMapReorderIso X (so X) (so' X)).inv ≫ Movie.map so m ≫
        (bracketMapReorderIso Y (so Y) (so' Y)).hom
  | _, @Quiver.Path.nil _ movieQuiver _ =>
    ((congrArg ((bracketMapReorderIso X (so X) (so' X)).inv ≫ ·) (Category.id_comp _)).trans
      (Iso.inv_hom_id _)).symm
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => by
    change Movie.map so' m ≫ bracketMap _ _ (so' _) (so' _) σ.entry σ.isChainMap_entry =
      _ ≫ (Movie.map so m ≫ bracketMap _ _ (so _) (so _) σ.entry σ.isChainMap_entry) ≫ _
    rw [Movie.map_reorder so so' m,
      bracketMap_reorder (so _) (so' _) (so _) (so' _) σ.entry σ.isChainMap_entry]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end BarNatan
