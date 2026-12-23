/-
The coherence of attaching a disc and then no disc, from one homotopy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachPentagon

/-!
# No disc attached after a disc

At a site where a disc attaches, a disc and then no disc attached agree with the disc attached as
soon as the two isotopies between them are homotopic.

* `DiskFunctor.AttachSite.LastNoneData`: no disc after a disc, with the paths.
* `DiskFunctor.AttachSite.LastNoneData.unitDisc`: no disc is a unit of the product of discs.
* `DiskFunctor.AttachSite.LastNoneData.triangle`: the coherence.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}

/-- A disc followed by no disc, beside the object and alone, with the isotopies. -/
structure AttachSite.LastNoneData (O : AttachSite D) where
  /-- The disc forgotten. -/
  forget : D.disc.1 ⟶ D.none.1
  /-- No disc added after a disc. -/
  addOne : D.disc.1 ⟶ D.two.1
  addOne_fst : addOne ≫ D.pair.fst = 𝟙 D.disc.1
  addOne_snd : addOne ≫ D.pair.snd = forget ≫ D.oneMap
  /-- No disc is a unit of the product. -/
  unitDiscPath : Path (addOne ≫ D.mulMap) (𝟙 D.disc.1)
  /-- No disc added after the disc beside the object. -/
  addLast : O.withDisc.1 ⟶ O.withTwo.1
  addLast_fst : addLast ≫ O.twice.fst = 𝟙 O.withDisc.1
  addLast_snd : addLast ≫ O.twice.snd = O.pair.snd ≫ addOne ≫ D.pair.snd
  /-- The isotopy of the disc, beside the object. -/
  multipliedUnit : Path (addLast ≫ O.product) (𝟙 O.withDisc.1)
  multipliedUnit_fst : ∀ t, multipliedUnit t ≫ O.pair.fst = O.pair.fst
  multipliedUnit_snd : ∀ t, multipliedUnit t ≫ O.pair.snd = O.pair.snd ≫ unitDiscPath t

namespace AttachSite.LastNoneData

variable {O : AttachSite D} (T : O.LastNoneData)

theorem addLast_first : T.addLast ≫ O.first = O.attach ≫ O.addNone := by
  refine O.pair.base_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, O.first_fst, O.addNone_fst, reassoc_of% T.addLast_fst,
      Category.comp_id]
  · rw [Category.assoc, Category.assoc, O.first_snd, O.addNone_snd, T.addLast_snd, T.addOne_snd]
    simp only [← Category.assoc]
    exact congrArg (· ≫ D.oneMap) (D.none_ext _ _)

/-- The disc and no disc multiplied. -/
def leftPath : Path ((T.addLast ≫ O.first) ≫ O.attach) (𝟙 O.withDisc.1 ≫ O.attach) :=
  (pathPrecomp hC T.addLast O.assocPath (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm).trans
    (pathPostcomp hC T.multipliedUnit O.attach rfl rfl)

/-- No disc attached to the attached disc. -/
def rightPath : Path ((T.addLast ≫ O.first) ≫ O.attach) (𝟙 O.withDisc.1 ≫ O.attach) :=
  (pathPrecomp hC O.attach O.unitPath (Category.assoc _ _ _).symm rfl).cast
    (congrArg (· ≫ O.attach) T.addLast_first) ((Category.id_comp _).trans (Category.comp_id _).symm)

variable (x : F.obj O.base) (a : F.obj D.disc)

/-- No disc after a disc, as a morphism of elements. -/
def addOneMor : (⟨D.disc, a⟩ : F.Elements) ⟶ D.pair.pt a D.one :=
  D.pair.toPair a D.one (𝟙 _) (D.toPoint T.forget ≫ D.toOne) T.addOne T.addOne_fst T.addOne_snd

instance isIso_addOneMor : IsIso (Hom.fibre (T.addOneMor a)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

/-- No disc is a unit of the product of discs. -/
def unitDisc : (D.mul.obj a).obj D.one ≅ a :=
  pathCompare (T.addOneMor a ≫ D.toMul a D.one) (𝟙 (⟨D.disc, a⟩ : F.Elements)) T.unitDiscPath

/-- No disc after the disc beside the object, as a morphism of elements. -/
def addLastMor : O.pair.pt x a ⟶ O.twicePt x a D.one :=
  O.twice.toPair _ D.one (𝟙 _) (O.pair.proj₂ x a ≫ T.addOneMor a ≫ D.pair.proj₂ a D.one) T.addLast
    T.addLast_fst T.addLast_snd

instance isIso_addLastMor : IsIso (Hom.fibre (T.addLastMor x a)) :=
  O.twice.isIso_toPair _ _ _ _ _ _ _

theorem addOneMor_proj₁ : T.addOneMor a ≫ D.pair.proj₁ a D.one = 𝟙 _ :=
  D.pair.toPair_proj₁ _ _ _ _ _ _ _

theorem addOneMor_proj₂ :
    T.addOneMor a ≫ D.pair.proj₂ a D.one = D.toPoint T.forget ≫ D.toOne :=
  D.pair.toPair_proj₂ _ _ _ _ _ _ _

theorem addLastMor_initPart : T.addLastMor x a ≫ O.initPart x a D.one = 𝟙 _ :=
  O.twice.toPair_proj₁ _ _ _ _ _ _ _

theorem addLastMor_proj₂ :
    T.addLastMor x a ≫ O.twice.proj₂ _ D.one =
      O.pair.proj₂ x a ≫ T.addOneMor a ≫ D.pair.proj₂ a D.one :=
  O.twice.toPair_proj₂ _ _ _ _ _ _ _

theorem addLastMor_discsMor :
    T.addLastMor x a ≫ O.discsMor x a D.one = O.pair.proj₂ x a ≫ T.addOneMor a := by
  refine (D.pair.isPairing a _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, discsMor_proj₁, T.addOneMor_proj₁, ← Category.assoc,
      T.addLastMor_initPart, Category.comp_id]
    exact Category.id_comp _
  · rw [Category.assoc, Category.assoc, discsMor_proj₂, T.addLastMor_proj₂]

theorem addLastMor_firstMor :
    T.addLastMor x a ≫ O.firstMor x a D.one =
      O.toAct x a ≫ O.addNoneMor ((O.act.obj a).obj x) := by
  refine (O.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, firstMor_proj₁, addNoneMor_proj₁, ← Category.assoc,
      T.addLastMor_initPart, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, firstMor_proj₂, addNoneMor_proj₂, T.addLastMor_proj₂,
      T.addOneMor_proj₂]
    simp only [← Category.assoc]
    exact congrArg (· ≫ D.toOne) (D.point_ext _ _)

/-- Associativity after no disc is added, as one comparison. -/
theorem assoc_last :
    (pathCompare ((T.addLastMor x a ≫ O.firstMor x a D.one) ≫ O.toAct _ D.one)
      ((T.addLastMor x a ≫ O.productMor x a D.one) ≫ O.toAct x _)
      (pathPrecomp hC T.addLast O.assocPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm)).hom = (O.assoc x a D.one).hom :=
  O.assoc_hom_eq x a D.one (T.addLastMor x a) _ (Category.assoc _ _ _) (Category.assoc _ _ _)
    fun t => pathPrecomp_apply hC _ _ _ _ t

/-- Attaching the product with no disc compared with attaching the disc. -/
theorem map_unitDisc :
    (pathCompare ((T.addLastMor x a ≫ O.productMor x a D.one) ≫ O.toAct x _)
      (𝟙 (O.pair.pt x a) ≫ O.toAct x a)
      (pathPostcomp hC T.multipliedUnit O.attach rfl rfl)).hom =
      (O.act.map (T.unitDisc a).hom).app x := by
  have h := O.pathCompare_attach (n := T.addLastMor x a ≫ O.productMor x a D.one)
    (n' := 𝟙 (O.pair.pt x a)) T.multipliedUnit (f := 𝟙 x) (g := (T.unitDisc a).hom) ?_ ?_
  · exact h.trans (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  · rw [lift_id, Category.comp_id, Category.id_comp]
    refine (move_comp_of_eq (q := T.addLastMor x a ≫ O.productMor x a D.one)
      (O.pair.proj₁ x _) (O.pair.proj₁ x a) (m := 𝟙 _) ?_ T.multipliedUnit (Path.refl _)
      fun t => (T.multipliedUnit_fst t).trans (Category.comp_id _).symm).trans ?_
    swap
    · rw [move_refl, Category.comp_id]
    · rw [Category.assoc, productMor_proj₁, ← Category.assoc, T.addLastMor_initPart,
        Category.id_comp, Category.comp_id]
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq
      (q := T.addLastMor x a ≫ O.productMor x a D.one) (O.pair.proj₂ x _) (O.pair.proj₂ x a)
      (m := T.addOneMor a ≫ D.toMul a D.one) ?_ T.multipliedUnit T.unitDiscPath
      T.multipliedUnit_snd)).trans (Category.assoc _ _ _)).trans ?_
    swap
    · refine (congrArg (O.pair.proj₂ x a ≫ ·) (move_comp_lift_pathCompare
        (n := T.addOneMor a ≫ D.toMul a D.one) (n' := 𝟙 (⟨D.disc, a⟩ : F.Elements))
        T.unitDiscPath)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, productMor_proj₂, ← Category.assoc, T.addLastMor_discsMor,
        Category.assoc]

/-- No disc attached after a disc, as one comparison. -/
theorem unit_attach :
    (pathCompare ((T.addLastMor x a ≫ O.firstMor x a D.one) ≫ O.toAct _ D.one)
      (𝟙 (O.pair.pt x a) ≫ O.toAct x a) T.rightPath).hom =
      (O.unit ((O.act.obj a).obj x)).hom :=
  congrArg Iso.hom (pathCompare_precomp (O.toAct x a) T.rightPath O.unitPath
    ((congrArg (· ≫ O.toAct _ D.one) (T.addLastMor_firstMor x a)).trans (Category.assoc _ _ _))
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    fun t => pathPrecomp_apply hC O.attach O.unitPath (Category.assoc _ _ _).symm rfl t)

/-- **A disc and then no disc attached agree with the disc attached.** -/
theorem triangle (h : T.leftPath.Homotopic T.rightPath) :
    (O.assoc x a D.one).hom ≫ (O.act.map (T.unitDisc a).hom).app x =
      (O.unit ((O.act.obj a).obj x)).hom := by
  rw [← T.assoc_last x a, ← T.map_unitDisc x a, ← T.unit_attach x a]
  exact (pathCompare_trans _ _).trans (congrArg Iso.hom (pathCompare_homotopic h))

end AttachSite.LastNoneData

end FactorizationHomology.Bridge.DiskFunctor

end
