/-
The unit and loop laws of the shift between two sites.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftSites

/-!
# The unit and the loops of a shift

When the unit paths and the loops of the two sites, put beside the other object and glued, differ by
the path of the shift up to homotopy, the shift respects units and loops.

* `DiskFunctor.ShiftSite.UnitPaths`, `ShiftSite.shift_unit`: the unit law.
* `DiskFunctor.ShiftSite.LoopPaths`, `ShiftSite.shift_loop`: the loop law.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.ShiftSite

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {O N : AttachSite D} (G : ShiftSite O N)

/-- The unit paths beside the other object, with their homotopy. -/
structure UnitPaths where
  /-- No disc added. -/
  add : G.both.1 ⟶ G.source.1
  add_fst : add ≫ G.split.fst = G.pairBoth.fst ≫ O.addNone
  add_snd : add ≫ G.split.snd = G.pairBoth.snd
  /-- The unit path of the first site. -/
  outUnit : Path (add ≫ G.outMap) (𝟙 G.both.1)
  outUnit_fst : ∀ t, outUnit t ≫ G.pairBoth.fst = G.pairBoth.fst ≫ O.unitPath t
  outUnit_snd : ∀ t, outUnit t ≫ G.pairBoth.snd = G.pairBoth.snd
  /-- The unit path of the second site. -/
  inUnit : Path (add ≫ G.inMap) (𝟙 G.both.1)
  inUnit_fst : ∀ t, inUnit t ≫ G.pairBoth.fst = G.pairBoth.fst
  inUnit_snd : ∀ t, inUnit t ≫ G.pairBoth.snd = G.pairBoth.snd ≫ N.unitPath t
  homotopic : ((pathPrecomp hC add G.shiftPath (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm).trans
        (pathPostcomp hC outUnit G.glue rfl rfl)).Homotopic
    (pathPostcomp hC inUnit G.glue rfl rfl)

/-- The loops beside the other object, with their homotopy. -/
structure LoopPaths where
  /-- The loop of the first site. -/
  outLoop : Path G.outMap G.outMap
  outLoop_fst : ∀ t, outLoop t ≫ G.pairBoth.fst = G.split.fst ≫ O.loopPath t
  outLoop_snd : ∀ t, outLoop t ≫ G.pairBoth.snd = G.split.snd
  /-- The loop of the second site. -/
  inLoop : Path G.inMap G.inMap
  inLoop_fst : ∀ t, inLoop t ≫ G.pairBoth.fst = G.split.fst ≫ O.pair.fst
  inLoop_snd : ∀ t, inLoop t ≫ G.pairBoth.snd = G.inDisc ≫ N.loopPath t
  homotopic : ((pathPostcomp hC inLoop G.glue rfl rfl).trans G.shiftPath).Homotopic
    (G.shiftPath.trans (pathPostcomp hC outLoop G.glue rfl rfl))

variable {G}

/-- The shift respects no disc. -/
theorem shift_unit (U : UnitPaths G) (x : F.obj O.base) (m : F.obj N.base) :
    (G.shift x D.one m).hom ≫ (G.bifunctor.map (O.unit x).hom).app m =
      (G.bifunctor.obj x).map (N.unit m).hom := by
  let q := G.pairBoth.pt x m
  let X₁ := G.pairBoth.proj₁ x m
  let X₂ := G.pairBoth.proj₂ x m
  let l : q ⟶ G.sourcePt x D.one m :=
    G.split.toPair _ m (X₁ ≫ O.addNoneMor x) X₂ U.add U.add_fst U.add_snd
  have : IsIso (Hom.fibre l) := G.split.isIso_toPair _ _ _ _ _ _ _
  have hl₁ : l ≫ G.outPart x D.one m = X₁ ≫ O.addNoneMor x := G.split.toPair_proj₁ _ _ _ _ _ _ _
  have hl₂ : l ≫ G.split.proj₂ _ m = X₂ := G.split.toPair_proj₂ _ _ _ _ _ _ _
  have hN : l ≫ G.inDiscMor x D.one m = X₂ ≫ N.addNoneMor m := by
    refine (N.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, inDiscMor_proj₁, hl₂]
      exact ((congrArg (X₂ ≫ ·) (N.pair.toPair_proj₁ _ _ _ _ _ _ _)).trans
        (Category.comp_id _)).symm
    · rw [Category.assoc, Category.assoc, inDiscMor_proj₂, ← Category.assoc, hl₁, Category.assoc]
      refine (congrArg (X₁ ≫ ·) (O.pair.toPair_proj₂ _ _ _ _ _ _ _)).trans
        (Eq.trans ?_ (congrArg (X₂ ≫ ·) (N.pair.toPair_proj₂ _ _ _ _ _ _ _)).symm)
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ D.toOne) (D.point_ext _ _)
  have hout₁ : move (l ≫ G.outMor x D.one m) U.outUnit ≫ G.pairBoth.proj₁ _ m ≫
      lift (O.unit x).hom = X₁ := by
    rw [← Category.assoc, move_comp_of_eq (q := l ≫ G.outMor x D.one m) (G.pairBoth.proj₁ _ m) X₁
      (m := O.addNoneMor x ≫ O.toAct x D.one)
      (by rw [Category.assoc, outMor_proj₁, ← Category.assoc, hl₁, Category.assoc])
      U.outUnit O.unitPath U.outUnit_fst, Category.assoc]
    exact (congrArg (X₁ ≫ ·) (move_comp_lift_pathCompare (n := O.addNoneMor x ≫ O.toAct x D.one)
      (n' := 𝟙 (⟨O.base, x⟩ : F.Elements)) O.unitPath)).trans (Category.comp_id X₁)
  have hout₂ : move (l ≫ G.outMor x D.one m) U.outUnit ≫ G.pairBoth.proj₂ _ m ≫ lift (𝟙 m) =
      X₂ := by
    rw [lift_id, Category.comp_id, move_comp_of_eq (q := l ≫ G.outMor x D.one m)
      (G.pairBoth.proj₂ _ m) X₂ (m := 𝟙 _)
      (by rw [Category.assoc, outMor_proj₂, hl₂, Category.comp_id])
      U.outUnit (Path.refl _) (fun t => (U.outUnit_snd t).trans (Category.comp_id _).symm),
      move_refl, Category.comp_id]
  have hin₁ : move (l ≫ G.inMor x D.one m) U.inUnit ≫ G.pairBoth.proj₁ x _ ≫ lift (𝟙 x) = X₁ := by
    rw [lift_id, Category.comp_id, move_comp_of_eq (q := l ≫ G.inMor x D.one m)
      (G.pairBoth.proj₁ x _) X₁ (m := 𝟙 _)
      (by
        rw [Category.assoc, inMor_proj₁, ← Category.assoc, hl₁, Category.assoc]
        exact congrArg (X₁ ≫ ·) (O.pair.toPair_proj₁ _ _ _ _ _ _ _))
      U.inUnit (Path.refl _) (fun t => (U.inUnit_fst t).trans (Category.comp_id _).symm),
      move_refl, Category.comp_id]
  have hin₂ : move (l ≫ G.inMor x D.one m) U.inUnit ≫ G.pairBoth.proj₂ x _ ≫ lift (N.unit m).hom =
      X₂ := by
    rw [← Category.assoc, move_comp_of_eq (q := l ≫ G.inMor x D.one m) (G.pairBoth.proj₂ x _) X₂
      (m := N.addNoneMor m ≫ N.toAct m D.one)
      (by rw [Category.assoc, inMor_proj₂, ← Category.assoc, hN, Category.assoc])
      U.inUnit N.unitPath U.inUnit_snd, Category.assoc]
    exact (congrArg (X₂ ≫ ·) (move_comp_lift_pathCompare (n := N.addNoneMor m ≫ N.toAct m D.one)
      (n' := 𝟙 (⟨N.base, m⟩ : F.Elements)) N.unitPath)).trans (Category.comp_id X₂)
  have eout := G.pairBoth.pathCompare_toAlong (n := l ≫ G.outMor x D.one m) (n' := 𝟙 q) U.outUnit
    G.glue (pathPostcomp hC U.outUnit G.glue rfl rfl) (pathPostcomp_apply hC _ _ _ _)
    (hout₁.trans (Category.id_comp X₁).symm) (hout₂.trans (Category.id_comp X₂).symm)
  have ein := G.pairBoth.pathCompare_toAlong (n := l ≫ G.inMor x D.one m) (n' := 𝟙 q) U.inUnit
    G.glue (pathPostcomp hC U.inUnit G.glue rfl rfl) (pathPostcomp_apply hC _ _ _ _)
    (hin₁.trans (Category.id_comp X₁).symm) (hin₂.trans (Category.id_comp X₂).symm)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at eout
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at ein
  refine ((congrArg₂ (· ≫ ·) ?_ eout.symm).trans ((pathCompare_trans
    (n := (l ≫ G.inMor x D.one m) ≫ G.pairBoth.toAlong x _ G.glue)
    (n' := (l ≫ G.outMor x D.one m) ≫ G.pairBoth.toAlong _ m G.glue)
    (n'' := 𝟙 q ≫ G.pairBoth.toAlong x m G.glue)
    (pathPrecomp hC U.add G.shiftPath (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
    _).trans ((congrArg Iso.hom (pathCompare_homotopic U.homotopic)).trans ein)))
  exact (G.shift_hom_eq x D.one m l _ fun t => pathPrecomp_apply hC _ _ _ _ t).symm

/-- The shift carries the loop at the second object to the loop at the first. -/
theorem shift_loop (L : LoopPaths G) (x : F.obj O.base) (a : F.obj D.disc) (m : F.obj N.base) :
    (G.bifunctor.obj x).map (N.loop m a).hom ≫ (G.shift x a m).hom =
      (G.shift x a m).hom ≫ (G.bifunctor.map (O.loop x a).hom).app m := by
  have hout₁ : move (G.outMor x a m) L.outLoop ≫ G.pairBoth.proj₁ _ m ≫ lift (O.loop x a).hom =
      G.outMor x a m ≫ G.pairBoth.proj₁ _ m := by
    rw [← Category.assoc, move_comp_of_eq (q := G.outMor x a m) (G.pairBoth.proj₁ _ m)
      (G.outPart x a m) (m := O.toAct x a) (G.outMor_proj₁ x a m) L.outLoop O.loopPath
      L.outLoop_fst,
      Category.assoc, outMor_proj₁]
    exact congrArg (G.outPart x a m ≫ ·)
      (move_comp_lift_pathCompare (n := O.toAct x a) (n' := O.toAct x a) O.loopPath)
  have hout₂ : move (G.outMor x a m) L.outLoop ≫ G.pairBoth.proj₂ _ m ≫ lift (𝟙 m) =
      G.outMor x a m ≫ G.pairBoth.proj₂ _ m := by
    rw [lift_id, Category.comp_id, move_comp_of_eq (q := G.outMor x a m) (G.pairBoth.proj₂ _ m)
      (G.split.proj₂ _ m) (m := 𝟙 _) (by rw [outMor_proj₂, Category.comp_id])
      L.outLoop (Path.refl _) (fun t => (L.outLoop_snd t).trans (Category.comp_id _).symm),
      move_refl, Category.comp_id, outMor_proj₂]
  have hin₁ : move (G.inMor x a m) L.inLoop ≫ G.pairBoth.proj₁ x _ ≫ lift (𝟙 x) =
      G.inMor x a m ≫ G.pairBoth.proj₁ x _ := by
    rw [lift_id, Category.comp_id, move_comp_of_eq (q := G.inMor x a m) (G.pairBoth.proj₁ x _)
      (G.outPart x a m ≫ O.pair.proj₁ x a) (m := 𝟙 _) (by rw [inMor_proj₁, Category.comp_id])
      L.inLoop (Path.refl _) (fun t => (L.inLoop_fst t).trans (Category.comp_id _).symm),
      move_refl, Category.comp_id, inMor_proj₁]
  have hin₂ : move (G.inMor x a m) L.inLoop ≫ G.pairBoth.proj₂ x _ ≫ lift (N.loop m a).hom =
      G.inMor x a m ≫ G.pairBoth.proj₂ x _ := by
    rw [← Category.assoc, move_comp_of_eq (q := G.inMor x a m) (G.pairBoth.proj₂ x _)
      (G.inDiscMor x a m) (m := N.toAct m a) (G.inMor_proj₂ x a m) L.inLoop N.loopPath L.inLoop_snd,
      Category.assoc, inMor_proj₂]
    exact congrArg (G.inDiscMor x a m ≫ ·)
      (move_comp_lift_pathCompare (n := N.toAct m a) (n' := N.toAct m a) N.loopPath)
  have eout := G.pairBoth.pathCompare_toAlong (n := G.outMor x a m) (n' := G.outMor x a m) L.outLoop
    G.glue (pathPostcomp hC L.outLoop G.glue rfl rfl) (pathPostcomp_apply hC _ _ _ _) hout₁ hout₂
  have ein := G.pairBoth.pathCompare_toAlong (n := G.inMor x a m) (n' := G.inMor x a m) L.inLoop
    G.glue (pathPostcomp hC L.inLoop G.glue rfl rfl) (pathPostcomp_apply hC _ _ _ _) hin₁ hin₂
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at eout
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at ein
  exact ((congrArg (· ≫ _) ein.symm).trans (pathCompare_trans
    (n := G.inMor x a m ≫ G.toTarget x _) (n' := G.inMor x a m ≫ G.toTarget x _)
    (n'' := G.outMor x a m ≫ G.toTarget _ m) _ G.shiftPath)).trans
      ((congrArg Iso.hom (pathCompare_homotopic L.homotopic)).trans
        ((pathCompare_trans (n := G.inMor x a m ≫ G.toTarget x _)
          (n' := G.outMor x a m ≫ G.toTarget _ m) (n'' := G.outMor x a m ≫ G.toTarget _ m)
          G.shiftPath _).symm.trans (congrArg ((G.shift x a m).hom ≫ ·) eout)))

end FactorizationHomology.Bridge.DiskFunctor.ShiftSite

end
