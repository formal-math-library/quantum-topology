/-
The complexes of the cubes of drawn tangle diagrams, modulo the local relations.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.DiskCob3.PlanarFunctors

/-!
# The complexes of drawn tangle diagrams modulo the local relations

## Main definitions

* `BarNatan.TangleDiagram.Drawing.complex`: the formal complex of the cube of a drawn tangle
  diagram, with the cobordisms taken modulo the local relations.

## Main results

* `BarNatan.toDiskKob_obj_diskBracket`: it is the Khovanov bracket, regarded within `Kob`.
* `BarNatan.TangleDiagram.Drawing.nonempty_complex_iso`: two drawings have isomorphic complexes.
* `BarNatan.TangleDiagram.Drawing.nonempty_complex_iso_complexOp`: the complex of a composite tangle
  diagram is composed of the complexes of the pieces.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan

namespace TangleDiagram.Drawing

variable {k : ℕ} {T T' : TangleDiagram k} (P : T.Drawing)

/-- The cube of a drawn tangle diagram, modulo the local relations. -/
def cubeClass (s s' : T.State) :
    (DiskCob3l.proj (circlePoints k)).obj (P.smoothing s) ⟶
      (DiskCob3l.proj (circlePoints k)).obj (P.smoothing s') :=
  (DiskCob3l.proj (circlePoints k)).map (P.cubeCob s s')

theorem isCommCube_cubeClass : IsCommCube P.cubeClass := fun s s₁ s₂ t h₁ h₂ h₃ h₄ => by
  unfold cubeClass
  rw [← Functor.map_comp, ← Functor.map_comp, P.isCommCube_cubeCob s s₁ s₂ t h₁ h₂ h₃ h₄]

/-- The formal complex of the cube of a drawn tangle diagram, modulo the local relations. -/
def complex (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (shift : ℤ) :
    DiskKob k :=
  ⟨cubeComplex P.cubeClass P.isCommCube_cubeClass lo so shift,
    finiteLength_cubeComplex _ P.isCommCube_cubeClass lo so _⟩

/-- The complexes of drawings of two records of a tangle diagram are isomorphic. -/
theorem nonempty_complex_iso (h : T.Iso T') (P' : T'.Drawing) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State)
    (shift : ℤ) : Nonempty (P.complex lo so shift ≅ P'.complex lo' so' shift) := by
  obtain ⟨e, θ, hθ⟩ := P.exists_iso_of_iso h P'
  obtain ⟨α⟩ := nonempty_cubeComplex_iso_of_reindex e P.isCommCube_cubeClass P'.isCommCube_cubeClass
    (fun s => (DiskCob3l.proj (circlePoints k)).mapIso (θ s)) (fun s s' => by
      rw [Functor.mapIso_hom, Functor.mapIso_hom, cubeClass, cubeClass, ← Functor.map_comp,
        ← Functor.map_comp, hθ]) lo so lo' so' shift
  exact ⟨ObjectProperty.isoMk _ α⟩

theorem cubeClass_self (s : T.State) : P.cubeClass s s = 𝟙 _ := by
  have h : P.cubeCob s s = 𝟙 _ := (congrArg P.cobOp.map (funext fun c =>
    DiskCob3.crossingCob_self (T.oddOver c) (s c))).trans (P.cobOp.map_id _)
  rw [cubeClass, h, (DiskCob3l.proj (circlePoints k)).map_id]

end TangleDiagram.Drawing

/-- The Khovanov bracket of a drawn tangle diagram modulo the local relations. -/
theorem toDiskKob_obj_diskBracket {s : List Bool} (T : OrientedTangleDiagram s)
    (P : T.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (toDiskKob s.length).obj (diskBracket T P lo so) = P.complex lo so T.numNegative :=
  ObjectProperty.FullSubcategory.ext (mapHomologicalComplex_cubeComplex
    (CategoryTheory.Quotient.functor
      (Preadditive.idealRel (DiskCob3.LocalRelation (circlePoints s.length)))) _
    P.isCommCube_map_cubeCob lo so _)

section Placing

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcCode (Fin d) ks k}
  {T : ∀ i, TangleDiagram (ks i)} {U : TangleDiagram k}

/-- **The complex of a composite tangle diagram** is the operation of the planar arc diagram applied
to the complexes of the pieces. -/
theorem TangleDiagram.Drawing.nonempty_complex_iso_complexOp (h : D.IsPlacement T U)
    (Q : (PlanarArcDiagram.mk D).Drawing) (P : ∀ i, (T i).Drawing) (R : U.Drawing)
    (lo : LinearOrder U.Crossing) (so : LinearOrder U.State) (lo' : ∀ i, LinearOrder (T i).Crossing)
    (so' : ∀ i, LinearOrder (T i).State) (shift : Fin d → ℤ) :
    Nonempty (R.complex lo so (∑ i, shift i) ≅
      Q.complexOp fun i => (P i).complex (lo' i) (so' i) (shift i)) := by
  have hG := Q.isSlotAdditive_coblOp
  have hT := fun i => (P i).isCommCube_cubeClass
  have hdiag := fun i => (P i).cubeClass_self
  have hE := isCommCube_operationCubeEdge Q.coblOp (fun i => (P i).cubeClass) hT hdiag
  obtain ⟨e, θ, hθ⟩ := exists_iso_of_isPlacement h Q P R
  let so₁ : LinearOrder ((Σ i, (T i).Crossing) → Bool) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  let F := DiskCob3l.proj (circlePoints k)
  obtain ⟨β, hβ⟩ : ∃ β : ∀ s : (Σ i, (T i).Crossing) → Bool, operationCubeObj Q.coblOp
      (fun i s => (DiskCob3l.proj (circlePoints (ks i))).obj ((P i).smoothing s)) s ≅
        F.obj (operationCubeObj Q.cobOp (fun i => (P i).smoothing) s),
      ∀ s s', operationCubeEdge Q.coblOp (fun i => (P i).cubeClass) s s' ≫ (β s').hom =
        (β s).hom ≫ F.map (operationCubeEdge Q.cobOp (fun i => (P i).cubeCob) s s') :=
    ⟨fun s => Q.projCompCoblOp.app fun i => (P i).smoothing (cubeSlice s i), fun s s' =>
      Q.projCompCoblOp.hom.naturality fun i => (P i).cubeCob (cubeSlice s i) (cubeSlice s' i)⟩
  obtain ⟨α⟩ := nonempty_cubeComplex_iso_of_reindex e hE R.isCommCube_cubeClass
    (fun s => β s ≪≫ F.mapIso (θ s)) (fun s s' => by
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Functor.mapIso_hom,
        TangleDiagram.Drawing.cubeClass, ← Functor.map_comp, hθ, Functor.map_comp,
        ← Category.assoc, ← hβ, Category.assoc]) (sigmaLexOrder lo') so₁ lo so (∑ i, shift i)
  have γ := complexOperationCubeIso (fun i => (P i).cubeClass) hT lo' so' shift hG hdiag hE
    (sigmaLexOrder lo') (sigmaLexOrder_lt_of_lt lo') (sigmaLexOrder_lt_iff lo') so₁
    (fun i => finiteLength_cubeComplex _ (hT i) (lo' i) (so' i) _)
    (finiteLength_cubeComplex _ hE _ so₁ _)
  exact ⟨(ObjectProperty.isoMk _ α).symm ≪≫ γ.symm⟩

end Placing

end BarNatan
