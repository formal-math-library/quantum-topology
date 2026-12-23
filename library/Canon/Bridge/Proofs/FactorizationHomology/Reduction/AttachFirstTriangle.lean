/-
The coherence of attaching no disc and then a disc, from one homotopy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachPentagon

/-!
# A disc attached after no disc

At a site where a disc attaches, no disc and then a disc attached agree with the disc attached as
soon as the two isotopies between them are homotopic.

* `DiskFunctor.AttachSite.FirstNoneData`: no disc before a disc, with the paths.
* `DiskFunctor.AttachSite.FirstNoneData.unitDisc`: no disc is a unit of the product on the left.
* `DiskFunctor.AttachSite.FirstNoneData.triangle`: the coherence.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}

/-- No disc followed by a disc, beside the object and alone, with the isotopies. -/
structure AttachSite.FirstNoneData (O : AttachSite D) where
  /-- The disc forgotten. -/
  forget : D.disc.1 ⟶ D.none.1
  /-- No disc added before a disc. -/
  addOne : D.disc.1 ⟶ D.two.1
  addOne_fst : addOne ≫ D.pair.fst = forget ≫ D.oneMap
  addOne_snd : addOne ≫ D.pair.snd = 𝟙 D.disc.1
  /-- No disc is a unit of the product. -/
  unitDiscPath : Path (addOne ≫ D.mulMap) (𝟙 D.disc.1)
  /-- No disc added between the object and the disc. -/
  addMiddle : O.withDisc.1 ⟶ O.withTwo.1
  addMiddle_fst : addMiddle ≫ O.twice.fst = O.pair.fst ≫ O.addNone
  addMiddle_snd : addMiddle ≫ O.twice.snd = O.pair.snd
  /-- The isotopy of the disc, beside the object. -/
  multipliedUnit : Path (addMiddle ≫ O.product) (𝟙 O.withDisc.1)
  multipliedUnit_fst : ∀ t, multipliedUnit t ≫ O.pair.fst = O.pair.fst
  multipliedUnit_snd : ∀ t, multipliedUnit t ≫ O.pair.snd = O.pair.snd ≫ unitDiscPath t
  /-- The isotopy of the object, beside the disc. -/
  attachedUnit : Path (addMiddle ≫ O.first) (𝟙 O.withDisc.1)
  attachedUnit_fst : ∀ t, attachedUnit t ≫ O.pair.fst = O.pair.fst ≫ O.unitPath t
  attachedUnit_snd : ∀ t, attachedUnit t ≫ O.pair.snd = O.pair.snd

namespace AttachSite.FirstNoneData

variable {O : AttachSite D} (T : O.FirstNoneData)

/-- No disc and the disc multiplied. -/
def leftPath : Path ((T.addMiddle ≫ O.first) ≫ O.attach) (𝟙 O.withDisc.1 ≫ O.attach) :=
  (pathPrecomp hC T.addMiddle O.assocPath (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm).trans
    (pathPostcomp hC T.multipliedUnit O.attach rfl rfl)

/-- The disc attached after no disc. -/
def rightPath : Path ((T.addMiddle ≫ O.first) ≫ O.attach) (𝟙 O.withDisc.1 ≫ O.attach) :=
  pathPostcomp hC T.attachedUnit O.attach rfl rfl

variable (x : F.obj O.base) (b : F.obj D.disc)

/-- No disc before a disc, as a morphism of elements. -/
def addOneMor : (⟨D.disc, b⟩ : F.Elements) ⟶ D.pair.pt D.one b :=
  D.pair.toPair D.one b (D.toPoint T.forget ≫ D.toOne) (𝟙 _) T.addOne T.addOne_fst T.addOne_snd

instance isIso_addOneMor : IsIso (Hom.fibre (T.addOneMor b)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

/-- No disc is a unit of the product of discs on the left. -/
def unitDisc : (D.mul.obj D.one).obj b ≅ b :=
  pathCompare (T.addOneMor b ≫ D.toMul D.one b) (𝟙 (⟨D.disc, b⟩ : F.Elements)) T.unitDiscPath

/-- No disc between the object and a disc, as a morphism of elements. -/
def addMiddleMor : O.pair.pt x b ⟶ O.twicePt x D.one b :=
  O.twice.toPair _ b (O.pair.proj₁ x b ≫ O.addNoneMor x) (O.pair.proj₂ x b) T.addMiddle
    T.addMiddle_fst T.addMiddle_snd

instance isIso_addMiddleMor : IsIso (Hom.fibre (T.addMiddleMor x b)) :=
  O.twice.isIso_toPair _ _ _ _ _ _ _

theorem addMiddleMor_initPart :
    T.addMiddleMor x b ≫ O.initPart x D.one b = O.pair.proj₁ x b ≫ O.addNoneMor x :=
  O.twice.toPair_proj₁ _ _ _ _ _ _ _

theorem addMiddleMor_proj₂ :
    T.addMiddleMor x b ≫ O.twice.proj₂ _ b = O.pair.proj₂ x b :=
  O.twice.toPair_proj₂ _ _ _ _ _ _ _

theorem addOneMor_proj₁ :
    T.addOneMor b ≫ D.pair.proj₁ D.one b = D.toPoint T.forget ≫ D.toOne :=
  D.pair.toPair_proj₁ _ _ _ _ _ _ _

theorem addOneMor_proj₂ : T.addOneMor b ≫ D.pair.proj₂ D.one b = 𝟙 _ :=
  D.pair.toPair_proj₂ _ _ _ _ _ _ _

theorem addMiddleMor_discsMor :
    T.addMiddleMor x b ≫ O.discsMor x D.one b = O.pair.proj₂ x b ≫ T.addOneMor b := by
  refine (D.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, discsMor_proj₁, T.addOneMor_proj₁,
      ← Category.assoc, T.addMiddleMor_initPart, Category.assoc, addNoneMor_proj₂]
    simp only [← Category.assoc]
    exact congrArg (· ≫ D.toOne) (D.point_ext _ _)
  · rw [Category.assoc, Category.assoc, discsMor_proj₂, T.addMiddleMor_proj₂, T.addOneMor_proj₂]
    exact (Category.comp_id _).symm

/-- Associativity after no disc is added, as one comparison. -/
theorem assoc_first :
    (pathCompare ((T.addMiddleMor x b ≫ O.firstMor x D.one b) ≫ O.toAct _ b)
      ((T.addMiddleMor x b ≫ O.productMor x D.one b) ≫ O.toAct x _)
      (pathPrecomp hC T.addMiddle O.assocPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm)).hom = (O.assoc x D.one b).hom :=
  O.assoc_hom_eq x D.one b (T.addMiddleMor x b) _ (Category.assoc _ _ _) (Category.assoc _ _ _)
    fun t => pathPrecomp_apply hC _ _ _ _ t

/-- Attaching the product of no disc and the disc compared with attaching the disc. -/
theorem map_unitDisc :
    (pathCompare ((T.addMiddleMor x b ≫ O.productMor x D.one b) ≫ O.toAct x _)
      (𝟙 (O.pair.pt x b) ≫ O.toAct x b)
      (pathPostcomp hC T.multipliedUnit O.attach rfl rfl)).hom =
      (O.act.map (T.unitDisc b).hom).app x := by
  have h := O.pathCompare_attach (n := T.addMiddleMor x b ≫ O.productMor x D.one b)
    (n' := 𝟙 (O.pair.pt x b)) T.multipliedUnit (f := 𝟙 x) (g := (T.unitDisc b).hom) ?_ ?_
  · exact h.trans (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  · rw [lift_id, Category.comp_id, Category.id_comp]
    refine (move_comp_of_eq (q := T.addMiddleMor x b ≫ O.productMor x D.one b)
      (O.pair.proj₁ x _) (O.pair.proj₁ x b) (m := 𝟙 _) ?_ T.multipliedUnit (Path.refl _)
      fun t => (T.multipliedUnit_fst t).trans (Category.comp_id _).symm).trans ?_
    swap
    · rw [move_refl, Category.comp_id]
    · rw [Category.assoc, productMor_proj₁, ← Category.assoc, T.addMiddleMor_initPart,
        Category.assoc, addNoneMor_proj₁]
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq
      (q := T.addMiddleMor x b ≫ O.productMor x D.one b) (O.pair.proj₂ x _) (O.pair.proj₂ x b)
      (m := T.addOneMor b ≫ D.toMul D.one b) ?_ T.multipliedUnit T.unitDiscPath
      T.multipliedUnit_snd)).trans (Category.assoc _ _ _)).trans ?_
    swap
    · refine (congrArg (O.pair.proj₂ x b ≫ ·) (move_comp_lift_pathCompare
        (n := T.addOneMor b ≫ D.toMul D.one b) (n' := 𝟙 (⟨D.disc, b⟩ : F.Elements))
        T.unitDiscPath)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, productMor_proj₂, ← Category.assoc, T.addMiddleMor_discsMor,
        Category.assoc]

/-- The disc attached to no disc attached compared with the disc attached. -/
theorem map_unit :
    (pathCompare ((T.addMiddleMor x b ≫ O.firstMor x D.one b) ≫ O.toAct _ b)
      (𝟙 (O.pair.pt x b) ≫ O.toAct x b) T.rightPath).hom =
      (O.act.obj b).map (O.unit x).hom := by
  have h := O.pathCompare_attach (n := T.addMiddleMor x b ≫ O.firstMor x D.one b)
    (n' := 𝟙 (O.pair.pt x b)) T.attachedUnit (f := (O.unit x).hom) (g := 𝟙 b) ?_ ?_
  · exact h.trans (by rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id])
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq
      (q := T.addMiddleMor x b ≫ O.firstMor x D.one b) (O.pair.proj₁ _ b) (O.pair.proj₁ x b)
      (m := O.addNoneMor x ≫ O.toAct x D.one) ?_ T.attachedUnit O.unitPath
      T.attachedUnit_fst)).trans (Category.assoc _ _ _)).trans ?_
    swap
    · refine (congrArg (O.pair.proj₁ x b ≫ ·) (move_comp_lift_pathCompare
        (n := O.addNoneMor x ≫ O.toAct x D.one) (n' := 𝟙 (⟨O.base, x⟩ : F.Elements))
        O.unitPath)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, firstMor_proj₁, ← Category.assoc, T.addMiddleMor_initPart,
        Category.assoc]
  · rw [lift_id, Category.comp_id, Category.id_comp]
    refine (move_comp_of_eq (q := T.addMiddleMor x b ≫ O.firstMor x D.one b)
      (O.pair.proj₂ _ b) (O.pair.proj₂ x b) (m := 𝟙 _) ?_ T.attachedUnit (Path.refl _)
      fun t => (T.attachedUnit_snd t).trans (Category.comp_id _).symm).trans ?_
    swap
    · rw [move_refl, Category.comp_id]
    · rw [Category.assoc, firstMor_proj₂, T.addMiddleMor_proj₂, Category.comp_id]

/-- **No disc and then a disc attached agree with the disc attached.** -/
theorem triangle (h : T.leftPath.Homotopic T.rightPath) :
    (O.assoc x D.one b).hom ≫ (O.act.map (T.unitDisc b).hom).app x =
      (O.act.obj b).map (O.unit x).hom := by
  rw [← T.assoc_first x b, ← T.map_unitDisc x b, ← T.map_unit x b]
  exact (pathCompare_trans _ _).trans (congrArg Iso.hom (pathCompare_homotopic h))

end AttachSite.FirstNoneData

end FactorizationHomology.Bridge.DiskFunctor

end
