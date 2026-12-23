import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Fold
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.ActiveDiscs
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Manifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedContractible

/-!
# The active cubes over a family of pieces are sifted

A family folds to one framed manifold, that of a framed submanifold.  In the parts over the maps
sending no point to the base point the cubes and the discs both map to the families of cubes and
balls as equivalences, so the active cubes over the manifold have the diagonal property which the
discs over it have.  So they are sifted.

See more: Lurie, *Higher algebra*, Proposition 5.5.2.15.

## Main results

* `FactorizationHomology.CubeCollage.isSifted_activeSlice`
* `FactorizationHomology.CubeCollage.isWeakEquivalence_terminal_activeSlice`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

noncomputable section

namespace FactorizationHomology.CubeCollage

open Canon Canon.coherentNerve

variable {n : ℕ}

/-- A vertex of the active part. -/
abbrev activeVertex (X : FrFam.{0} n) :
    (SSet.widePart (toPointed n) totalArrows : SSet.{0}) _⦋0⦌ :=
  ⟨familyVertex X, SSet.vertex_mem_widePart _⟩

/-- The vertices of the active part which are numbers of cubes. -/
abbrev IsActiveCubes (a : (SSet.widePart (toPointed n) totalArrows : SSet.{0}) _⦋0⦌) : Prop :=
  IsCubesVertex a.1

/-- The active cubes over a manifold have the diagonal property over the active cubes. -/
theorem isDiagonalEquivalence_activeCubes {r : ℕ}
    (M : FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ))) :
    SSet.IsDiagonalEquivalence (SSet.sliceToPart IsActiveCubes (activeVertex
      (FrFam.single (Sum.inr
        (M.toFramedManifold (ContinuousLinearMap.id ℝ _) Function.injective_id))))) := by
  let L := ContinuousLinearMap.id ℝ ((Fin r → ℝ) × (Fin n → ℝ))
  have hL : Function.Injective L := Function.injective_id
  have hp₁ := toFrOp_comp_proj (n := n)
  have hp₂ : DiscsAndOpens.toFrOp M L hL ≫ FrOp.proj n = DiscsAndOpens.toPointed M :=
    DiscsAndOpens.toFrOp_comp_proj L hL
  let xC := activeVertex (FrFam.single (Sum.inr (M.toFramedManifold L hL)))
  let xM := DiscsAndOpens.activeOpen M ⊤
  have himage : (SSet.widePartMap totalArrows (toFrOp n) (FrOp.proj n) hp₁).app _ xC =
      (SSet.widePartMap totalArrows (DiscsAndOpens.toFrOp M L hL) (FrOp.proj n) hp₂).app _ xM :=
    Subtype.ext (CoherentNerve.vertex_ext (congrArg
      (fun G => FrFam.single.{0} (Sum.inr G : Piece n)) (M.openPiece_top L hL).symm))
  refine (SSet.isDiagonalEquivalence_widePart_iff (P := IsCubesVertex) (Q := IsCubeOrBallVertex)
    (toFrOp n) hp₁ totalArrows_of_comp_eq_id (fun _ ha => isCubeOrBallVertex_toFrOp ha)
    (fun _ b ha => isWeakEquivalence_fibreMap_toFrOp ha b)
    (fun _ hz => exists_isEquivalenceEdge_toFrOp hz) xC).2 ?_
  rw [himage]
  refine (SSet.isDiagonalEquivalence_widePart_iff (X := DiscsAndOpens.nerve M)
    (P := fun a => DiscsAndOpens.IsDiscsObj (point a)) (Q := IsCubeOrBallVertex)
    (DiscsAndOpens.toFrOp M L hL) hp₂ totalArrows_of_comp_eq_id
    (fun a ha => DiscsAndOpens.isCubeOrBallVertex_toFrOp L hL
      ((DiscsAndOpens.isDiscs_toFamilies_iff a).2 ha))
    (fun a b ha => DiscsAndOpens.isWeakEquivalence_fibreMap_toFrOp L hL
      ((DiscsAndOpens.isDiscs_toFamilies_iff a).2 ha) b)
    (fun z hz => ?_) xM).1 (DiscsAndOpens.isDiagonalEquivalence_activeDiscs M ⊤)
  obtain ⟨a, ha, he⟩ := DiscsAndOpens.exists_isEquivalenceEdge_toFrOp L hL hz
  exact ⟨a, (DiscsAndOpens.isDiscs_toFamilies_iff a).1 ha, he⟩

/-- The active cubes over a family as the slice of the active part. -/
def toActivePart (X : FrFam.{0} n) : (activeSlice X : SSet.{0}) ⟶
    (SSet.overVertex.fullSlice (activeVertex X) IsActiveCubes : SSet.{0}) where
  app _ := ↾fun x => ⟨⟨⟨x.1.1, ((mem_activeSlice_iff X x.1).1 x.2).1⟩, Subtype.ext x.1.2⟩,
    fun i => (congrArg IsCubesVertex (SSet.overVertex.forget_map_const x.1 i)).mpr
      (((mem_activeSlice_iff X x.1).1 x.2).2 i)⟩
  naturality _ _ _ := rfl

instance isIso_toActivePart (X : FrFam.{0} n) : IsIso (toActivePart X) := by
  have : ∀ m, IsIso ((toActivePart X).app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun x x' h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1.1) h :)),
      fun ⟨τ, hτ⟩ => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · let x : (SSet.overVertex (familyVertex X)).obj m := ⟨τ.1.1, congrArg Subtype.val τ.2⟩
    exact ⟨⟨x, (mem_activeSlice_iff X x).2 ⟨τ.1.2, fun i =>
      (congrArg IsCubesVertex (SSet.overVertex.forget_map_const x i)).mp (hτ i)⟩⟩, rfl⟩

/-- The empty number of cubes over a family, forgetting none. -/
theorem nonempty_activeSlice (X : FrFam.{0} n) :
    Nonempty ((activeSlice X : SSet.{0}) _⦋0⦌) := by
  let f : cubesObj n 0 ⟶ familyObj X :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ h => absurd h (not_isCubes_familyObj X),
      fun h => absurd h (not_isCubes_familyObj X)⟩
  let σ : (nerve n).obj (op ⦋1⦌) := coherentEdge (C := CubeCollage n) (homVertex f)
  let x : (SSet.overVertex (familyVertex X)).obj (op ⦋0⦌) := ⟨σ, coherentNerve.vertex_ext rfl⟩
  refine ⟨⟨x, (mem_activeSlice_iff X x).2 ⟨SSet.map_mem_of_succ _ fun i a => ?_, fun i => ?_⟩⟩⟩
  · obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact (show Fin 0 from a).elim0
  · obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact isCubes_cubesObj 0

/-- The active cubes over a family are sifted, in every universe. -/
theorem isSifted_activeSlice (X : FrFam.{0} n) :
    SSet.IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (activeSlice X : SSet.{0})) := by
  obtain ⟨U, ⟨e⟩⟩ := exists_activeSlice_iso X
  obtain ⟨r, M, rfl⟩ := U.exists_framedSubmanifold
  let Y := FrFam.single.{0}
    (Sum.inr (M.toFramedManifold (ContinuousLinearMap.id ℝ _) Function.injective_id) : Piece n)
  have := SSet.quasicategory_widePart (toPointed n) totalArrows
  have := SSet.quasicategory_fullSubcomplex
    (X := (SSet.widePart (toPointed n) totalArrows : SSet.{0})) IsActiveCubes
  obtain ⟨x⟩ := nonempty_activeSlice X
  have hY := (isDiagonalEquivalence_activeCubes M).isSifted.{u}
    (SSet.isRightFibration_sliceToPart _) ⟨(toActivePart Y).app _ (e.hom.app _ x)⟩
  exact hY.of_rightAnodyne
    (SSet.rightAnodyne.of_isIso (SSet.uliftFunctor.map (inv (toActivePart Y) ≫ e.inv)))

/-- The active cubes over a family are weakly contractible. -/
theorem isWeakEquivalence_terminal_activeSlice (X : FrFam.{0} n) :
    Canon.IsWeakEquivalence (terminal.from (activeSlice X : SSet.{0})) := by
  let e : (activeSlice X : SSet.{0}) ⟶ SSet.uliftFunctor.{0, 0}.obj (activeSlice X : SSet.{0}) :=
    { app := fun _ => ↾ULift.up, naturality := fun _ _ _ => rfl }
  have : IsIso e := ⟨{ app := fun _ => ↾ULift.down, naturality := fun _ _ _ => rfl }, rfl, rfl⟩
  rw [← terminal.comp_from e]
  exact (IsWeakEquivalence.of_isIso e).comp (isSifted_activeSlice X).isWeakEquivalence_terminal

end FactorizationHomology.CubeCollage
