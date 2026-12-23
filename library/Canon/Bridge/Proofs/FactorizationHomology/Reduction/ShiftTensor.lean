/-
The tensor law of the shift between two sites.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftSites

/-!
# The shift of a product of two discs

When shifting two discs in turn and then multiplying them is, up to homotopy of the glued paths,
multiplying and exchanging them at the second site and then shifting the product, the shift respects
products.

* `DiskFunctor.ShiftSite.TensorPaths`: the paths and the homotopy.
* `DiskFunctor.ShiftSite.shift_tensor`: the law.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.ShiftSite

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {O N : AttachSite D} (G : ShiftSite O N)

/-- The two objects beside two discs, with the paths of the tensor law. -/
structure TensorPaths where
  /-- The two objects and two discs. -/
  quad : {D : C // P D}
  /-- They stand for the first object beside two discs, and the second. -/
  spread : F.Pairing O.withTwo N.base quad
  /-- The second object beside the later disc. -/
  discB : quad.1 ⟶ N.withDisc.1
  discB_fst : discB ≫ N.pair.fst = spread.snd
  discB_snd : discB ≫ N.pair.snd = spread.fst ≫ O.twice.snd
  /-- The earlier disc to shift. -/
  first : quad.1 ⟶ G.source.1
  first_fst : first ≫ G.split.fst = spread.fst ≫ O.twice.fst
  first_snd : first ≫ G.split.snd = discB ≫ N.attach
  /-- The later disc to shift. -/
  second : quad.1 ⟶ G.source.1
  second_fst : second ≫ G.split.fst = spread.fst ≫ O.first
  second_snd : second ≫ G.split.snd = spread.snd
  /-- The product to shift. -/
  product : quad.1 ⟶ G.source.1
  product_fst : product ≫ G.split.fst = spread.fst ≫ O.product
  product_snd : product ≫ G.split.snd = spread.snd
  /-- Both discs beside the second object. -/
  twoIn : quad.1 ⟶ N.withTwo.1
  twoIn_fst : twoIn ≫ N.twice.fst = discB
  twoIn_snd : twoIn ≫ N.twice.snd = spread.fst ≫ O.twice.fst ≫ O.pair.snd
  meet : first ≫ G.outMap = second ≫ G.inMap
  /-- The product at the first site. -/
  outAssoc : Path (second ≫ G.outMap) (product ≫ G.outMap)
  outAssoc_fst : ∀ t, outAssoc t ≫ G.pairBoth.fst = spread.fst ≫ O.assocPath t
  outAssoc_snd : ∀ t, outAssoc t ≫ G.pairBoth.snd = spread.snd
  /-- The reversed product at the second site. -/
  mid : quad.1 ⟶ G.both.1
  /-- The product at the second site. -/
  inAssoc : Path (first ≫ G.inMap) mid
  inAssoc_fst : ∀ t, inAssoc t ≫ G.pairBoth.fst = spread.fst ≫ O.twice.fst ≫ O.pair.fst
  inAssoc_snd : ∀ t, inAssoc t ≫ G.pairBoth.snd = twoIn ≫ N.assocPath t
  /-- The exchange beside the second object. -/
  braidLift : Path (twoIn ≫ N.product) (product ≫ G.inDisc)
  braidLift_fst : ∀ t, braidLift t ≫ N.pair.fst = spread.snd
  braidLift_snd : ∀ t, braidLift t ≫ N.pair.snd = spread.fst ≫ O.discs ≫ D.braidPath.symm t
  /-- The exchange at the second site. -/
  inBraid : Path mid (product ≫ G.inMap)
  inBraid_fst : ∀ t, inBraid t ≫ G.pairBoth.fst = spread.fst ≫ O.twice.fst ≫ O.pair.fst
  inBraid_snd : ∀ t, inBraid t ≫ G.pairBoth.snd = braidLift t ≫ N.attach
  homotopic :
    ((pathPrecomp hC first G.shiftPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm).trans
      ((pathPrecomp hC second G.shiftPath
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.glue) meet.symm))
          (Category.assoc _ _ _).symm).trans
        (pathPostcomp hC outAssoc G.glue rfl rfl))).Homotopic
    ((pathPostcomp hC inAssoc G.glue rfl rfl).trans
      ((pathPostcomp hC inBraid G.glue rfl rfl).trans
        (pathPrecomp hC product G.shiftPath (Category.assoc _ _ _).symm
          (Category.assoc _ _ _).symm)))

variable {G}

namespace TensorPaths

variable (U : TensorPaths G) (x : F.obj O.base) (a b : F.obj D.disc) (m : F.obj N.base)

theorem mid_fst : U.mid ≫ G.pairBoth.fst = U.spread.fst ≫ O.twice.fst ≫ O.pair.fst :=
  (congrArg (· ≫ G.pairBoth.fst) U.inAssoc.target.symm).trans (U.inAssoc_fst 1)

theorem mid_snd : U.mid ≫ G.pairBoth.snd = (U.twoIn ≫ N.product) ≫ N.attach :=
  (congrArg (· ≫ G.pairBoth.snd) U.inAssoc.target.symm).trans ((U.inAssoc_snd 1).trans
    ((congrArg (U.twoIn ≫ ·) N.assocPath.target).trans (Category.assoc _ _ _).symm))

/-- The element of all four. -/
abbrev quadPt : F.Elements :=
  U.spread.pt (O.twice.value.obj (O.pair.value.obj (x, a), b)) m

/-- The two discs beside the first object. -/
abbrev left : U.quadPt x a b m ⟶ O.twicePt x a b :=
  U.spread.proj₁ _ m

/-- The later disc beside the second object. -/
def discBMor : U.quadPt x a b m ⟶ N.pair.pt m b :=
  N.pair.toPair m b (U.spread.proj₂ _ m) (U.left x a b m ≫ O.twice.proj₂ _ b) U.discB U.discB_fst
    U.discB_snd

instance isIso_discBMor : IsIso (Hom.fibre (U.discBMor x a b m)) :=
  N.pair.isIso_toPair _ _ _ _ _ _ _

/-- The earlier disc to shift. -/
def firstPart : U.quadPt x a b m ⟶ G.sourcePt x a ((N.act.obj b).obj m) :=
  G.split.toPair _ _ (U.left x a b m ≫ O.initPart x a b) (U.discBMor x a b m ≫ N.toAct m b)
    U.first U.first_fst U.first_snd

/-- The later disc to shift. -/
def secondPart : U.quadPt x a b m ⟶ G.sourcePt ((O.act.obj a).obj x) b m :=
  G.split.toPair _ _ (U.left x a b m ≫ O.firstMor x a b) (U.spread.proj₂ _ m) U.second U.second_fst
    U.second_snd

/-- The product to shift. -/
def productPart : U.quadPt x a b m ⟶ G.sourcePt x ((D.mul.obj a).obj b) m :=
  G.split.toPair _ _ (U.left x a b m ≫ O.productMor x a b) (U.spread.proj₂ _ m) U.product
    U.product_fst U.product_snd

/-- Both discs beside the second object. -/
def twoInMor : U.quadPt x a b m ⟶ N.twicePt m b a :=
  N.twice.toPair _ a (U.discBMor x a b m) (U.left x a b m ≫ O.initPart x a b ≫ O.pair.proj₂ x a)
    U.twoIn U.twoIn_fst U.twoIn_snd

/-- The reversed product at the second site. -/
def midMor : U.quadPt x a b m ⟶ G.pairBoth.pt x ((N.act.obj ((D.mul.obj b).obj a)).obj m) :=
  G.pairBoth.toPair x _ (U.left x a b m ≫ O.initPart x a b ≫ O.pair.proj₁ x a)
    ((U.twoInMor x a b m ≫ N.productMor m b a) ≫ N.toAct m _) U.mid U.mid_fst U.mid_snd

instance isIso_firstPart : IsIso (Hom.fibre (U.firstPart x a b m)) :=
  G.split.isIso_toPair _ _ _ _ _ _ _

instance isIso_secondPart : IsIso (Hom.fibre (U.secondPart x a b m)) :=
  G.split.isIso_toPair _ _ _ _ _ _ _

instance isIso_productPart : IsIso (Hom.fibre (U.productPart x a b m)) :=
  G.split.isIso_toPair _ _ _ _ _ _ _

instance isIso_twoInMor : IsIso (Hom.fibre (U.twoInMor x a b m)) :=
  N.twice.isIso_toPair _ _ _ _ _ _ _

instance isIso_midMor : IsIso (Hom.fibre (U.midMor x a b m)) :=
  G.pairBoth.isIso_toPair _ _ _ _ _ _ _

theorem secondPart_inDiscMor :
    U.secondPart x a b m ≫ G.inDiscMor _ b m = U.discBMor x a b m := by
  refine (N.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, inDiscMor_proj₁]
    exact (G.split.toPair_proj₂ _ _ _ _ _ _ _).trans (N.pair.toPair_proj₁ _ _ _ _ _ _ _).symm
  · rw [Category.assoc, inDiscMor_proj₂, ← Category.assoc]
    refine (congrArg (· ≫ O.pair.proj₂ _ b) (G.split.toPair_proj₁ _ _ _ _ _ _ _)).trans ?_
    rw [Category.assoc]
    exact (congrArg (U.left x a b m ≫ ·) (O.pair.toPair_proj₂ _ _ _ _ _ _ _)).trans
      (N.pair.toPair_proj₂ _ _ _ _ _ _ _).symm

theorem firstPart_inDiscMor :
    U.firstPart x a b m ≫ G.inDiscMor x a _ = U.twoInMor x a b m ≫ N.firstMor m b a := by
  refine (N.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, inDiscMor_proj₁]
    refine (G.split.toPair_proj₂ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (U.twoInMor x a b m ≫ ·) (N.pair.toPair_proj₁ _ _ _ _ _ _ _)).symm
    rw [← Category.assoc]
    exact congrArg (· ≫ N.toAct m b) (N.twice.toPair_proj₁ _ _ _ _ _ _ _).symm
  · rw [Category.assoc, Category.assoc, inDiscMor_proj₂, ← Category.assoc]
    refine (congrArg (· ≫ O.pair.proj₂ x a) (G.split.toPair_proj₁ _ _ _ _ _ _ _)).trans ?_
    rw [Category.assoc]
    exact ((congrArg (U.twoInMor x a b m ≫ ·) (N.pair.toPair_proj₂ _ _ _ _ _ _ _)).trans
      (N.twice.toPair_proj₂ _ _ _ _ _ _ _)).symm

theorem twoInMor_discsMor :
    U.twoInMor x a b m ≫ N.discsMor m b a =
      (U.left x a b m ≫ O.discsMor x a b) ≫ D.swapMor a b := by
  refine (D.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (U.twoInMor x a b m ≫ ·) (D.pair.toPair_proj₁ _ _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg ((U.left x a b m ≫ O.discsMor x a b) ≫ ·)
      (D.pair.toPair_proj₁ _ _ _ _ _ _ _)).symm
    rw [← Category.assoc, Category.assoc (U.left x a b m)]
    refine (congrArg (· ≫ N.pair.proj₂ m b) (N.twice.toPair_proj₁ _ _ _ _ _ _ _)).trans ?_
    exact (N.pair.toPair_proj₂ _ _ _ _ _ _ _).trans
      (congrArg (U.left x a b m ≫ ·) (D.pair.toPair_proj₂ _ _ _ _ _ _ _)).symm
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (U.twoInMor x a b m ≫ ·) (D.pair.toPair_proj₂ _ _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg ((U.left x a b m ≫ O.discsMor x a b) ≫ ·)
      (D.pair.toPair_proj₂ _ _ _ _ _ _ _)).symm
    rw [Category.assoc]
    exact (N.twice.toPair_proj₂ _ _ _ _ _ _ _).trans
      (congrArg (U.left x a b m ≫ ·) (D.pair.toPair_proj₁ _ _ _ _ _ _ _)).symm

theorem meet_mor :
    U.firstPart x a b m ≫ G.outMor x a _ = U.secondPart x a b m ≫ G.inMor _ b m := by
  refine (G.pairBoth.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, outMor_proj₁, inMor_proj₁, ← Category.assoc,
      ← Category.assoc]
    refine (congrArg (· ≫ O.toAct x a) (G.split.toPair_proj₁ _ _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ O.pair.proj₁ _ b) (G.split.toPair_proj₁ _ _ _ _ _ _ _)).symm
    rw [Category.assoc, Category.assoc]
    exact congrArg (U.left x a b m ≫ ·) (O.pair.toPair_proj₁ _ _ _ _ _ _ _).symm
  · rw [Category.assoc, Category.assoc, outMor_proj₂, inMor_proj₂, ← Category.assoc,
      U.secondPart_inDiscMor]
    exact G.split.toPair_proj₂ _ _ _ _ _ _ _

/-- The map of the product at the first site. -/
theorem map_assocOut :
    (pathCompare ((U.secondPart x a b m ≫ G.outMor _ b m) ≫ G.toTarget _ m)
      ((U.productPart x a b m ≫ G.outMor x _ m) ≫ G.toTarget _ m)
      (pathPostcomp hC U.outAssoc G.glue rfl rfl)).hom =
      (G.bifunctor.map (O.assoc x a b).hom).app m := by
  have h := G.pairBoth.pathCompare_toAlong (n := U.secondPart x a b m ≫ G.outMor _ b m)
    (n' := U.productPart x a b m ≫ G.outMor x _ m) U.outAssoc G.glue
    (pathPostcomp hC U.outAssoc G.glue rfl rfl) (pathPostcomp_apply hC _ _ _ _)
    (f := (O.assoc x a b).hom) (g := 𝟙 m) ?_ ?_
  · simpa using h
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq (q := U.secondPart x a b m ≫ G.outMor _ b m)
      (G.pairBoth.proj₁ _ m) (U.left x a b m) (m := O.firstMor x a b ≫ O.toAct _ b) ?_ U.outAssoc
      O.assocPath U.outAssoc_fst)).trans (Category.assoc _ _ _)).trans ?_
    swap
    · rw [Category.assoc, outMor_proj₁, ← Category.assoc (U.productPart x a b m)]
      refine (congrArg (U.left x a b m ≫ ·) (move_comp_lift_pathCompare
        (n := O.firstMor x a b ≫ O.toAct _ b) (n' := O.productMor x a b ≫ O.toAct x _)
        O.assocPath)).trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ O.toAct x _) (G.split.toPair_proj₁ _ _ _ _ _ _ _).symm
    · rw [Category.assoc, outMor_proj₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ O.toAct _ b) (G.split.toPair_proj₁ _ _ _ _ _ _ _)
  · rw [lift_id, Category.comp_id]
    refine (move_comp_of_eq (q := U.secondPart x a b m ≫ G.outMor _ b m)
      (G.pairBoth.proj₂ _ m) (U.spread.proj₂ _ m) (m := 𝟙 _) ?_ U.outAssoc (Path.refl _)
      fun t => (U.outAssoc_snd t).trans (Category.comp_id _).symm).trans ?_
    swap
    · rw [move_refl, Category.comp_id, Category.assoc, outMor_proj₂]
      exact (G.split.toPair_proj₂ _ _ _ _ _ _ _).symm
    · rw [Category.assoc, outMor_proj₂, Category.comp_id]
      exact G.split.toPair_proj₂ _ _ _ _ _ _ _

theorem firstPart_inMor_proj₁ :
    (U.firstPart x a b m ≫ G.inMor x a _) ≫ G.pairBoth.proj₁ x _ =
      U.left x a b m ≫ O.initPart x a b ≫ O.pair.proj₁ x a := by
  rw [Category.assoc, inMor_proj₁, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ O.pair.proj₁ x a) (G.split.toPair_proj₁ _ _ _ _ _ _ _)

/-- The map of the product at the second site. -/
theorem map_assocIn :
    (pathCompare ((U.firstPart x a b m ≫ G.inMor x a _) ≫ G.toTarget x _)
      (U.midMor x a b m ≫ G.toTarget x _) (pathPostcomp hC U.inAssoc G.glue rfl rfl)).hom =
      (G.bifunctor.obj x).map (N.assoc m b a).hom := by
  have h := G.pairBoth.pathCompare_toAlong (n := U.firstPart x a b m ≫ G.inMor x a _)
    (n' := U.midMor x a b m) U.inAssoc G.glue (pathPostcomp hC U.inAssoc G.glue rfl rfl)
    (pathPostcomp_apply hC _ _ _ _) (f := 𝟙 x) (g := (N.assoc m b a).hom) ?_ ?_
  · simpa using h
  · rw [lift_id, Category.comp_id]
    refine (move_comp_of_eq (q := U.firstPart x a b m ≫ G.inMor x a _)
      (G.pairBoth.proj₁ x _) (U.left x a b m ≫ O.initPart x a b ≫ O.pair.proj₁ x a) (m := 𝟙 _)
      ((U.firstPart_inMor_proj₁ x a b m).trans (Category.comp_id _).symm) U.inAssoc (Path.refl _)
      fun t => (U.inAssoc_fst t).trans (Category.comp_id _).symm).trans ?_
    rw [move_refl, Category.comp_id]
    exact (G.pairBoth.toPair_proj₁ _ _ _ _ _ _ _).symm
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq (q := U.firstPart x a b m ≫ G.inMor x a _)
      (G.pairBoth.proj₂ x _) (U.twoInMor x a b m) (m := N.firstMor m b a ≫ N.toAct _ a)
      (by rw [Category.assoc, inMor_proj₂, ← Category.assoc, U.firstPart_inDiscMor, Category.assoc])
      U.inAssoc N.assocPath U.inAssoc_snd)).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (U.twoInMor x a b m ≫ ·) (move_comp_lift_pathCompare
      (n := N.firstMor m b a ≫ N.toAct _ a) (n' := N.productMor m b a ≫ N.toAct m _)
      N.assocPath)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (G.pairBoth.toPair_proj₂ _ _ _ _ _ _ _).symm

/-- The exchange beside the second object. -/
theorem move_braidLift :
    move (U.twoInMor x a b m ≫ N.productMor m b a) U.braidLift ≫
        N.pair.liftMap (𝟙 m) (D.braid a b).inv =
      U.productPart x a b m ≫ G.inDiscMor x _ m := by
  refine (N.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, lift_id, Category.comp_id,
      inDiscMor_proj₁, move_comp_of_eq (q := U.twoInMor x a b m ≫ N.productMor m b a)
        (N.pair.proj₁ m _) (U.spread.proj₂ _ m) (m := 𝟙 _) ?_ U.braidLift (Path.refl _)
        (fun t => (U.braidLift_fst t).trans (Category.comp_id _).symm), move_refl, Category.comp_id]
    · exact (G.split.toPair_proj₂ _ _ _ _ _ _ _).symm
    · rw [Category.assoc, Category.comp_id]
      refine (congrArg (U.twoInMor x a b m ≫ ·) (N.pair.toPair_proj₁ _ _ _ _ _ _ _)).trans ?_
      rw [← Category.assoc]
      exact (congrArg (· ≫ N.pair.proj₁ m b) (N.twice.toPair_proj₁ _ _ _ _ _ _ _)).trans
        (N.pair.toPair_proj₁ _ _ _ _ _ _ _)
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, inDiscMor_proj₂, ← Category.assoc,
      move_comp_of_eq (q := U.twoInMor x a b m ≫ N.productMor m b a) (N.pair.proj₂ m _)
        (U.left x a b m ≫ O.discsMor x a b) (m := D.swapMor a b ≫ D.toMul b a) ?_ U.braidLift
        D.braidPath.symm (fun t => (U.braidLift_snd t).trans (Category.assoc _ _ _).symm),
      Category.assoc]
    · refine (congrArg ((U.left x a b m ≫ O.discsMor x a b) ≫ ·) ((congrArg (move _ _ ≫ lift ·)
        (pathCompare_inv (n := D.toMul a b) (n' := D.swapMor a b ≫ D.toMul b a)
          D.braidPath)).trans (move_comp_lift_pathCompare (n := D.swapMor a b ≫ D.toMul b a)
            (n' := D.toMul a b) D.braidPath.symm))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ O.pair.proj₂ x _) (G.split.toPair_proj₁ _ _ _ _ _ _ _))).symm
      rw [Category.assoc, Category.assoc]
      exact congrArg (U.left x a b m ≫ ·) (O.pair.toPair_proj₂ _ _ _ _ _ _ _).symm
    · rw [Category.assoc]
      refine (congrArg (U.twoInMor x a b m ≫ ·) (N.pair.toPair_proj₂ _ _ _ _ _ _ _)).trans ?_
      rw [← Category.assoc, U.twoInMor_discsMor, Category.assoc]

/-- The map of the exchange at the second site. -/
theorem map_braid :
    (pathCompare (U.midMor x a b m ≫ G.toTarget x _)
      ((U.productPart x a b m ≫ G.inMor x _ m) ≫ G.toTarget x _)
      (pathPostcomp hC U.inBraid G.glue rfl rfl)).hom =
      (G.bifunctor.obj x).map ((N.act.map (D.braid a b).inv).app m) := by
  have h := G.pairBoth.pathCompare_toAlong (n := U.midMor x a b m)
    (n' := U.productPart x a b m ≫ G.inMor x _ m) U.inBraid G.glue
    (pathPostcomp hC U.inBraid G.glue rfl rfl) (pathPostcomp_apply hC _ _ _ _)
    (f := 𝟙 x) (g := (N.act.map (D.braid a b).inv).app m) ?_ ?_
  · simpa using h
  · rw [lift_id, Category.comp_id]
    refine (move_comp_of_eq (q := U.midMor x a b m)
      (G.pairBoth.proj₁ x _) (U.left x a b m ≫ O.initPart x a b ≫ O.pair.proj₁ x a) (m := 𝟙 _)
      ((G.pairBoth.toPair_proj₁ _ _ _ _ _ _ _).trans (Category.comp_id _).symm) U.inBraid
      (Path.refl _) fun t => (U.inBraid_fst t).trans (Category.comp_id _).symm).trans ?_
    rw [move_refl, Category.comp_id, Category.assoc, inMor_proj₁,
      ← Category.assoc (U.productPart x a b m)]
    refine Eq.trans ?_
      (congrArg (· ≫ O.pair.proj₁ x _) (G.split.toPair_proj₁ _ _ _ _ _ _ _)).symm
    rw [Category.assoc]
    exact congrArg (U.left x a b m ≫ ·) (O.pair.toPair_proj₁ _ _ _ _ _ _ _).symm
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_eq_move_comp (q := U.midMor x a b m)
      (r := U.twoInMor x a b m ≫ N.productMor m b a) (G.pairBoth.proj₂ x _) (N.toAct m _)
      (G.pairBoth.toPair_proj₂ _ _ _ _ _ _ _) U.inBraid U.braidLift U.inBraid_snd)).trans
        (Category.assoc _ _ _)).trans ?_
    rw [Category.assoc, inMor_proj₂]
    refine (congrArg (move (U.twoInMor x a b m ≫ N.productMor m b a)
      (g := U.product ≫ G.inDisc) U.braidLift ≫ ·)
      (N.pair.liftMap_id_toAlong N.attach (D.braid a b).inv).symm).trans ?_
    rw [← Category.assoc, U.move_braidLift, Category.assoc]
    rfl

end TensorPaths

/-- The shift respects products. -/
theorem shift_tensor (U : TensorPaths G) (x : F.obj O.base) (a b : F.obj D.disc)
    (m : F.obj N.base) :
    (G.shift x a ((N.act.obj b).obj m)).hom ≫ (G.shift ((O.act.obj a).obj x) b m).hom ≫
        (G.bifunctor.map (O.assoc x a b).hom).app m =
      (G.bifunctor.obj x).map ((N.assoc m b a).hom ≫ (N.act.map (D.braid a b).inv).app m) ≫
        (G.shift x ((D.mul.obj a).obj b) m).hom := by
  have h₁ := G.shift_hom_eq x a _ (U.firstPart x a b m) (pathPrecomp hC U.first G.shiftPath
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
    fun t => pathPrecomp_apply hC _ _ _ _ t
  have h₂ : (pathCompare ((U.firstPart x a b m ≫ G.outMor x a _) ≫ G.toTarget _ _)
      ((U.secondPart x a b m ≫ G.outMor _ b m) ≫ G.toTarget _ m)
      (pathPrecomp hC U.second G.shiftPath
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.glue) U.meet.symm))
        (Category.assoc _ _ _).symm)).hom = (G.shift _ b m).hom :=
    (congrArg Iso.hom (pathCompare_congr
      (δ := pathPrecomp hC U.second G.shiftPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm)
      (congrArg (· ≫ G.toTarget _ _) (U.meet_mor x a b m)) rfl fun t => rfl)).trans
      (G.shift_hom_eq _ b m (U.secondPart x a b m) _ fun t => pathPrecomp_apply hC _ _ _ _ t)
  have h₃ := G.shift_hom_eq x _ m (U.productPart x a b m) (pathPrecomp hC U.product G.shiftPath
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
    fun t => pathPrecomp_apply hC _ _ _ _ t
  rw [Functor.map_comp, Category.assoc, ← h₁, ← h₂, ← h₃, ← U.map_assocOut, ← U.map_assocIn,
    ← U.map_braid]
  refine ((congrArg (_ ≫ ·) (pathCompare_trans _ _)).trans (pathCompare_trans _ _)).trans ?_
  exact (congrArg Iso.hom (pathCompare_homotopic U.homotopic)).trans
    ((congrArg (_ ≫ ·) (pathCompare_trans _ _)).trans (pathCompare_trans _ _)).symm


end FactorizationHomology.Bridge.DiskFunctor.ShiftSite

end
