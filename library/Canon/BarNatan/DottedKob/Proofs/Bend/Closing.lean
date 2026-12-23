/-
Chain maps between tangle diagrams, up to homotopy, read off link diagrams.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.Duality
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.Bend.Homotopy
import Canon.Lemmas.BarNatan.EntryLinear

/-!
# Homotopic chain maps of tangles, read off link diagrams

The planar arc diagram `BarNatan.closingCode` joins the ends of an oriented tangle diagram to those
of a diagram drawn outside of it.  Two chain maps between the brackets of two tangle diagrams are
homotopic over the dotted cobordisms, up to an integer multiple, as soon as the chain maps are that
they induce between the two diagrams joined to a mirror image
(`BarNatan.nonempty_homotopy_of_closing`).
-/

open CategoryTheory

namespace BarNatan

section Dotted

variable {s : List Bool} {X Y : OrientedTangleDiagram s} (R : Type) [CommRing R]

/-- The entries of a homotopy over the dotted cobordisms between two chain maps between brackets. -/
theorem exists_dotted_entries_of_homotopy {so : LinearOrder X.State} {so' : LinearOrder Y.State}
    {m m' : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {hm : IsChainMap X Y m} {hm' : IsChainMap X Y m'} {ε : ℤ}
    (H : Homotopy (((Cob3l.toDotted R s.length).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (bracketMap X Y so so' m hm).hom)
      (ε • ((Cob3l.toDotted R s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (bracketMap X Y so so' m' hm').hom)) :
    ∃ K : ∀ (a : X.State) (a' : Y.State),
        Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a'),
      ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
        Cob3l.toDottedHom R (m a a') = ∑ b, dottedCubeEdge R X.toTangleDiagram a b ≫ K b a' +
          ∑ b', K a b' ≫ dottedCubeEdge R Y.toTangleDiagram b' a' +
          ε • Cob3l.toDottedHom R (m' a a') :=
  exists_entries_of_homotopy (Cob3l.toDotted R s.length) H

end Dotted

section Act

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  {T T' : ∀ j, OrientedTangleDiagram (ss j)} (R : Type) [CommRing R]

/-- The entries of a homotopy over the dotted cobordisms between two chain maps between composite
diagrams, written on the wiring diagram of the planar arc diagram. -/
theorem OrientedPlanarArcCode.exists_dotted_entries_of_homotopy
    {m : ℕ} (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
    {m' : ℕ} (J' : D.PieceRegion T' → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') (hJ' : D.IsRegionGluing T' J')
    {so : LinearOrder (D.composite T J ν hJ).State}
    {so' : LinearOrder (D.composite T' J' ν' hJ').State}
    {f g : ∀ (a : (D.toPlanarArcCode.toArcDiagram.wireAct D.toPlanarArcCode.isRegions.1
          fun j => (T j).toTangleDiagram).State)
        (a' : (D.toPlanarArcCode.toArcDiagram.wireAct D.toPlanarArcCode.isRegions.1
          fun j => (T' j).toTangleDiagram).State),
      Cob3l.of ((D.toPlanarArcCode.toArcDiagram.wireAct D.toPlanarArcCode.isRegions.1
          fun j => (T j).toTangleDiagram).smoothing a) ⟶
        Cob3l.of ((D.toPlanarArcCode.toArcDiagram.wireAct D.toPlanarArcCode.isRegions.1
          fun j => (T' j).toTangleDiagram).smoothing a')}
    {hf : IsChainMap (D.composite T J ν hJ) (D.composite T' J' ν' hJ') f}
    {hg : IsChainMap (D.composite T J ν hJ) (D.composite T' J' ν' hJ') g} {ε : ℤ}
    (H : Homotopy (((Cob3l.toDotted R ([] : List Bool).length).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (bracketMap _ _ so so' f hf).hom)
      (ε • ((Cob3l.toDotted R ([] : List Bool).length).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (bracketMap _ _ so so' g hg).hom)) :
    let C := D.toPlanarArcCode.toArcDiagram.wireAct D.toPlanarArcCode.isRegions.1
      fun j => (T j).toTangleDiagram
    let C' := D.toPlanarArcCode.toArcDiagram.wireAct D.toPlanarArcCode.isRegions.1
      fun j => (T' j).toTangleDiagram
    ∃ K : ∀ (a : C.State) (a' : C'.State),
        Cob3Dotl.of R (C.smoothing a) ⟶ Cob3Dotl.of R (C'.smoothing a'),
      ∀ a a', cubeHeight a' + ∑ j, (T j).numNegative = cubeHeight a + ∑ j, (T' j).numNegative →
        Cob3l.toDottedHom R (f a a') = ∑ b, dottedCubeEdge R C a b ≫ K b a' +
          ∑ b', K a b' ≫ dottedCubeEdge R C' b' a' + ε • Cob3l.toDottedHom R (g a a') := by
  obtain ⟨K, hK⟩ := BarNatan.exists_dotted_entries_of_homotopy R H
  have hn : (D.composite T J ν hJ).numNegative = ∑ j, (T j).numNegative :=
    D.toPlanarArcCode.toArcDiagram.numNegative_wireActOriented D.toPlanarArcCode.isRegions.1
      D.oriented T
  have hn' : (D.composite T' J' ν' hJ').numNegative = ∑ j, (T' j).numNegative :=
    D.toPlanarArcCode.toArcDiagram.numNegative_wireActOriented D.toPlanarArcCode.isRegions.1
      D.oriented T'
  rw [hn, hn'] at hK
  exact ⟨K, hK⟩

end Act

variable {s : List Bool} {X Y : OrientedTangleDiagram s} (R : Type) [CommRing R]

/-- Let `f` and `g` be families of morphisms between the smoothings of `X` and of `Y`, and let `ε`
be an integer.  If the families that `f` and `g` induce between `X` and `Y` joined to the mirror
image of `X` differ, the second one being multiplied by `ε`, by the entries of a homotopy over the
dotted cobordisms, then so do `f` and `g`. -/
theorem exists_homotopy_zsmul_of_closing
    (f g : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (ε : ℤ)
    (ν : Fin (Fintype.card ((closing s).SubstLoop fun j =>
        (pieces X (fun _ : Fin 1 => X.mirrored) j).arcs)) ≃
      (closing s).SubstLoop fun j => (pieces X (fun _ : Fin 1 => X.mirrored) j).arcs)
    (ν' : Fin (Fintype.card ((closing s).SubstLoop fun j =>
        (pieces Y (fun _ : Fin 1 => X.mirrored) j).arcs)) ≃
      (closing s).SubstLoop fun j => (pieces Y (fun _ : Fin 1 => X.mirrored) j).arcs)
    (K : ∀ (a : ((closing s).wireAct (isDrawable_closing s)
          (pieces X fun _ : Fin 1 => X.mirrored)).State)
        (a' : ((closing s).wireAct (isDrawable_closing s)
          (pieces Y fun _ : Fin 1 => X.mirrored)).State),
      Cob3Dotl.of R (((closing s).wireAct (isDrawable_closing s)
          (pieces X fun _ : Fin 1 => X.mirrored)).smoothing a) ⟶
        Cob3Dotl.of R (((closing s).wireAct (isDrawable_closing s)
          (pieces Y fun _ : Fin 1 => X.mirrored)).smoothing a'))
    (hK : ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
      Cob3l.toDottedHom R (wireActEntry (closing s) (isDrawable_closing s) f
          (fun _ : Fin 1 => X.mirrored) ν ν' a a') =
        ∑ b, dottedCubeEdge R _ a b ≫ K b a' + ∑ b', K a b' ≫ dottedCubeEdge R _ b' a' +
          ε • Cob3l.toDottedHom R (wireActEntry (closing s) (isDrawable_closing s) g
            (fun _ : Fin 1 => X.mirrored) ν ν' a a')) :
    ∃ H : ∀ (a : X.State) (a' : Y.State),
      Cob3Dotl.of R (X.smoothing a) ⟶ Cob3Dotl.of R (Y.smoothing a'),
    ∀ a a', cubeHeight a' + X.numNegative = cubeHeight a + Y.numNegative →
      Cob3l.toDottedHom R (f a a') = ∑ a₂, dottedCubeEdge R X.toTangleDiagram a a₂ ≫ H a₂ a' +
        ∑ a₂, H a a₂ ≫ dottedCubeEdge R Y.toTangleDiagram a₂ a' +
          ε • Cob3l.toDottedHom R (g a a') := by
  obtain ⟨H, hH⟩ := exists_homotopy_of_closing R (fun a a' => f a a' + (-ε) • g a a') ν ν' K
    fun a a' h => by
      rw [wireActEntry_add _ _ _ _ ν ν', wireActEntry_zsmul, map_add, map_zsmul, hK a a' h,
        add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  refine ⟨H, fun a a' h => ?_⟩
  have h1 := hH a a' h
  rw [map_add, map_zsmul] at h1
  rw [← h1, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

/-- **Homotopies of chain maps of tangles are seen on link diagrams.**  If the chain maps that two
chain maps between the brackets of `X` and `Y` induce between `X` and `Y` joined to the mirror image
of `X` are homotopic over the dotted cobordisms, the second one being multiplied by an integer, then
so are the two chain maps. -/
theorem nonempty_homotopy_of_closing (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    {f g : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (hf : IsChainMap X Y f) (hg : IsChainMap X Y g) (ε : ℤ)
    {n : ℕ} (J : (closingCode s).PieceRegion (withActive X fun _ => X.mirrored) → Fin n)
    (ν : Fin (Fintype.card ((closingCode s).SeamLoop (withActive X fun _ => X.mirrored))) ≃
      (closingCode s).SeamLoop (withActive X fun _ => X.mirrored))
    (hJ : (closingCode s).IsRegionGluing (withActive X fun _ => X.mirrored) J)
    {n' : ℕ} (J' : (closingCode s).PieceRegion (withActive Y fun _ => X.mirrored) → Fin n')
    (ν' : Fin (Fintype.card ((closingCode s).SeamLoop (withActive Y fun _ => X.mirrored))) ≃
      (closingCode s).SeamLoop (withActive Y fun _ => X.mirrored))
    (hJ' : (closingCode s).IsRegionGluing (withActive Y fun _ => X.mirrored) J')
    (so₀ : LinearOrder ((closingCode s).composite _ J ν hJ).State)
    (so₀' : LinearOrder ((closingCode s).composite _ J' ν' hJ').State)
    (H : Homotopy (((Cob3l.toDotted R ([] : List Bool).length).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (bracketMap _ _ so₀ so₀' _
          ((closingCode s).isChainMap_actEntry f _ J ν hJ J' ν' hJ' hf)).hom)
      (ε • ((Cob3l.toDotted R ([] : List Bool).length).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (bracketMap _ _ so₀ so₀' _
          ((closingCode s).isChainMap_actEntry g _ J ν hJ J' ν' hJ' hg)).hom)) :
    Nonempty (Homotopy (((Cob3l.toDotted R _).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (bracketMap X Y so so' f hf).hom)
      (ε • ((Cob3l.toDotted R _).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (bracketMap X Y so so' g hg).hom)) := by
  obtain ⟨K, hK⟩ := (closingCode s).exists_dotted_entries_of_homotopy R J ν hJ J' ν' hJ' H
  have e : ∀ f, (closingCode s).actEntry f (fun _ => X.mirrored) J ν hJ J' ν' hJ' =
      wireActEntry (closing s) (isDrawable_closing s) f (fun _ : Fin 1 => X.mirrored) ν ν' :=
    fun f => funext fun a => funext fun a' => (closingCode s).actEntry_eq f _ J ν hJ J' ν' hJ' a a'
  rw [e f, e g] at hK
  have hs : ∀ W : OrientedTangleDiagram s, ∑ j,
      (withActive W (fun _ : Fin 1 => X.mirrored) j).numNegative =
        W.numNegative + X.mirrored.numNegative := fun W => Fin.sum_univ_two _
  obtain ⟨H', hH'⟩ := exists_homotopy_zsmul_of_closing R f g ε ν ν' K fun a a' h =>
    hK a a' (by
      rw [hs X, hs Y, ← add_assoc, ← add_assoc]
      exact congrArg (· + _) h)
  exact nonempty_homotopy_of_entries (Cob3l.toDotted R s.length) H' hH'

end BarNatan
