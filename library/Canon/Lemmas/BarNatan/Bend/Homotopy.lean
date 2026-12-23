/-
Homotopies between chain maps of brackets, by their entries.
-/
import Canon.Lemmas.BarNatan.BracketHom
import Canon.Lemmas.BarNatan.CubeEntries

/-!
# Homotopies between chain maps of brackets

Let `G` be an additive functor on the cobordism category.  The images under `G` of two chain maps
between the brackets of two oriented tangle diagrams, given by their entries, are homotopic exactly
when their entries differ by those of a homotopy.
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool} {X Y : OrientedTangleDiagram s} {𝒟 : Type 1} [Category.{0} 𝒟]
  [Preadditive 𝒟] (G : Cob3l s.length ⥤ 𝒟) [G.Additive]

/-- The image of the bracket of a diagram under an additive functor is the formal complex of the
image of its cube. -/
noncomputable def mapBracketIso (X : OrientedTangleDiagram s) (so : LinearOrder X.State) :
    (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((toKob s.length).obj (khovanovBracket X inferInstance so)).obj ≅
      cubeComplex (X := fun a => G.obj (Cob3l.of (X.smoothing a)))
        (fun a a' => G.map (X.cubeEdgeMap a a'))
        ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1.map G)
        inferInstance so X.numNegative :=
  (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (eqToIso (toKob_obj_khovanovBracket_obj X inferInstance so)) ≪≫
    mapCubeComplexIso _ _ G _ _ _

/-- Entries that commute with the differentials do so after an additive functor. -/
theorem IsChainMap.map {m : ∀ (a : X.State) (a' : Y.State),
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')} (hm : IsChainMap X Y m) (j : ℤ)
    (a : X.State) (ha : a ∈ cubeLayer X.Crossing X.numNegative j) (a' : Y.State)
    (ha' : a' ∈ cubeLayer Y.Crossing Y.numNegative (j + 1)) :
    ∑ b', G.map (m a b') ≫ cubeEdge (X := fun a => G.obj (Cob3l.of (Y.smoothing a)))
        (fun a a' => G.map (Y.cubeEdgeMap a a')) inferInstance b' a' =
      ∑ b, cubeEdge (X := fun a => G.obj (Cob3l.of (X.smoothing a)))
        (fun a a' => G.map (X.cubeEdgeMap a a')) inferInstance a b ≫ G.map (m b a') := by
  have h := congrArg G.map (hm j a ha a' ha')
  rw [Functor.map_sum, Functor.map_sum] at h
  refine (Finset.sum_congr rfl fun b' _ => ?_).trans (h.trans (Finset.sum_congr rfl fun b _ => ?_))
  · rw [G.map_comp, map_cubeEdge]
  · rw [G.map_comp, map_cubeEdge]

/-- The image of a chain map between brackets under an additive functor, by its entries. -/
theorem map_bracketMap (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    {m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (hm : IsChainMap X Y m) :
    (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map (bracketMap X Y so so' m hm).hom =
      (mapBracketIso G X so).hom ≫
        cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so' Y.numNegative
          (fun a a' => G.map (m a a')) (hm.map G) ≫ (mapBracketIso G Y so').inv := by
  let Ψ := G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
  have cX := (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
  have cY := (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable Y.toTangleDiagram).1
  have h : Ψ.map (cubeComplexHom cX cY inferInstance so X.numNegative inferInstance so'
      Y.numNegative m hm) ≫ (mapCubeComplexIso _ cY G _ _ _).hom =
      (mapCubeComplexIso _ cX G _ _ _).hom ≫ cubeComplexHom (cX.map G) (cY.map G) inferInstance so
        X.numNegative inferInstance so' Y.numNegative (fun a a' => G.map (m a a')) (hm.map G) := by
    ext1 j
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  change Ψ.map (eqToHom _ ≫ cubeComplexHom cX cY inferInstance so X.numNegative inferInstance so'
    Y.numNegative m hm ≫ eqToHom _) = _
  unfold mapBracketIso
  simp only [Functor.map_comp, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    eqToIso.hom, eqToIso.inv, Category.assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc]

/-- Two states have the same homological degree. -/
theorem cubeHeight_add_iff_mem_cubeLayer (a : X.State) (a' : Y.State) :
    (cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative) ↔
      a' ∈ cubeLayer Y.Crossing Y.numNegative ((cubeHeight a : ℤ) - X.numNegative) := by
  rw [mem_cubeLayer_iff]
  omega

/-- The entries of a homotopy between the images of two chain maps between brackets, the second one
multiplied by an integer. -/
theorem exists_entries_of_homotopy {so : LinearOrder X.State} {so' : LinearOrder Y.State}
    {m m' : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {hm : IsChainMap X Y m} {hm' : IsChainMap X Y m'} {ε : ℤ}
    (H : Homotopy ((G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (bracketMap X Y so so' m hm).hom)
      (ε • (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (bracketMap X Y so so' m' hm').hom)) :
    ∃ K : ∀ (a : X.State) (a' : Y.State),
        G.obj (Cob3l.of (X.smoothing a)) ⟶ G.obj (Cob3l.of (Y.smoothing a')),
      ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
        G.map (m a a') = ∑ b, G.map (cubeEdge X.cubeEdgeMap inferInstance a b) ≫ K b a' +
          ∑ b', K a b' ≫ G.map (cubeEdge Y.cubeEdgeMap inferInstance b' a') +
          ε • G.map (m' a a') := by
  let φ := cubeComplexHom ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G)
    ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G) inferInstance so X.numNegative
    inferInstance so' Y.numNegative (fun a a' => G.map (m a a')) (hm.map G)
  let φ' := cubeComplexHom ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G)
    ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G) inferInstance so X.numNegative
    inferInstance so' Y.numNegative (fun a a' => G.map (m' a a')) (hm'.map G)
  have e1 : φ = (mapBracketIso G X so).inv ≫ (G.mapMat_.mapHomologicalComplex
      (ComplexShape.up ℤ)).map (bracketMap X Y so so' m hm).hom ≫ (mapBracketIso G Y so').hom := by
    rw [map_bracketMap]
    simp [φ]
  have e2 : (mapBracketIso G X so).inv ≫ (ε • (G.mapMat_.mapHomologicalComplex
      (ComplexShape.up ℤ)).map (bracketMap X Y so so' m' hm').hom) ≫ (mapBracketIso G Y so').hom =
      ε • φ' := by
    rw [map_bracketMap]
    simp [φ']
  let H' : Homotopy φ (ε • φ') := (Homotopy.ofEq e1).trans
    (((H.compRight _).compLeft _).trans (Homotopy.ofEq e2))
  obtain ⟨K, hK⟩ := exists_cubeMatrix_eq (X := fun a => G.obj (Cob3l.of (X.smoothing a)))
    (Y := fun a' => G.obj (Cob3l.of (Y.smoothing a'))) so X.numNegative so' Y.numNegative
    (fun j => j - 1) fun j => H'.hom j (j - 1)
  have e3 : ∀ j, (ε • φ').f j = cubeMatrix (fun a a' => ε • G.map (m' a a')) so X.numNegative j so'
      Y.numNegative j := fun j =>
    (cubeMatrix_zsmul (X := fun a => G.obj (Cob3l.of (X.smoothing a)))
      (Y := fun a' => G.obj (Cob3l.of (Y.smoothing a'))) ε (fun a a' => G.map (m' a a')) so
      X.numNegative j so' Y.numNegative j).symm
  refine ⟨K, fun a a' h => ?_⟩
  have key := entry_eq_of_homotopy H' (fun a a' => G.map (m a a'))
    (fun a a' => ε • G.map (m' a a')) K ((cubeHeight a : ℤ) - X.numNegative) rfl (e3 _) hK
    (s := a) ((mem_cubeLayer_iff _ _ _).2 (by omega)) ((cubeHeight_add_iff_mem_cubeLayer a a').1 h)
  simp only [map_cubeEdge]
  exact key

/-- Two chain maps between brackets whose entries differ, after an additive functor, by those of a
homotopy have homotopic images under this functor, the second one multiplied by an integer. -/
theorem nonempty_homotopy_of_entries {so : LinearOrder X.State} {so' : LinearOrder Y.State}
    {m m' : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {hm : IsChainMap X Y m} {hm' : IsChainMap X Y m'} {ε : ℤ}
    (K : ∀ (a : X.State) (a' : Y.State),
      G.obj (Cob3l.of (X.smoothing a)) ⟶ G.obj (Cob3l.of (Y.smoothing a')))
    (hK : ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
      G.map (m a a') = ∑ b, G.map (cubeEdge X.cubeEdgeMap inferInstance a b) ≫ K b a' +
        ∑ b', K a b' ≫ G.map (cubeEdge Y.cubeEdgeMap inferInstance b' a') +
        ε • G.map (m' a a')) :
    Nonempty (Homotopy ((G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (bracketMap X Y so so' m hm).hom)
      (ε • (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (bracketMap X Y so so' m' hm').hom)) := by
  let φ := cubeComplexHom ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G)
    ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G) inferInstance so X.numNegative
    inferInstance so' Y.numNegative (fun a a' => G.map (m a a')) (hm.map G)
  let φ' := cubeComplexHom ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G)
    ((TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable _).1.map G) inferInstance so X.numNegative
    inferInstance so' Y.numNegative (fun a a' => G.map (m' a a')) (hm'.map G)
  have e3 : ∀ j, (ε • φ').f j = cubeMatrix (fun a a' => ε • G.map (m' a a')) so X.numNegative j so'
      Y.numNegative j := fun j =>
    (cubeMatrix_zsmul (X := fun a => G.obj (Cob3l.of (X.smoothing a)))
      (Y := fun a' => G.obj (Cob3l.of (Y.smoothing a'))) ε (fun a a' => G.map (m' a a')) so
      X.numNegative j so' Y.numNegative j).symm
  have H : Homotopy φ (ε • φ') := cubeHomotopy (fun a a' => G.map (m a a'))
    (fun a a' => ε • G.map (m' a a')) K (fun _ => rfl) e3 fun j a ha a' ha' => by
      rw [mem_cubeLayer_iff] at ha ha'
      have h := hK a a' (by omega)
      simp only [map_cubeEdge] at h
      exact h
  have e1 := map_bracketMap G so so' hm
  have e2 := congrArg (ε • ·) (map_bracketMap G so so' hm')
  refine ⟨(Homotopy.ofEq e1).trans ((((H.compRight _).compLeft _).trans (Homotopy.ofEq ?_)).trans
    (Homotopy.ofEq e2.symm))⟩
  simp [φ']

end BarNatan
