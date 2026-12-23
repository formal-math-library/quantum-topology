/-
Attachments of discs read from paired objects and paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementPairs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData

/-!
# Attachments from morphisms and paths

A functor on objects and isotopies gives a pair of attachments from discs with a product, an
exchange and an empty disc, and from two objects to which a disc attaches, with paths for
associativity, the unit and the loop.

* `DiskFunctor.DiscOperations`: the operations of discs; `mul`, `one`, `braid`.
* `DiskFunctor.AttachSite`: an object to which a disc attaches; `act`, `assoc`, `unit`, `loop`.
* `DiskFunctor.attachmentPair`: the pair of attachments of two sites.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

/-- Discs with a product, an exchange and an empty disc. -/
structure DiscOperations where
  /-- The disc. -/
  disc : {D : C // P D}
  /-- Two discs. -/
  two : {D : C // P D}
  /-- Two discs stand for pairs. -/
  pair : F.Pairing disc disc two
  /-- The product. -/
  mulMap : two.1 ⟶ disc.1
  /-- The exchange of the two discs. -/
  swap : two.1 ⟶ two.1
  swap_fst : swap ≫ pair.fst = pair.snd
  swap_snd : swap ≫ pair.snd = pair.fst
  /-- The exchange moves the product. -/
  braidPath : Path mulMap (swap ≫ mulMap)
  /-- No disc. -/
  none : {D : C // P D}
  /-- The object of the value at no disc. -/
  point : F.obj none
  /-- The value at no disc is a point. -/
  pointHom : ∀ u v : F.obj none, Unique (u ⟶ v)
  none_ext : ∀ {X : C} (f g : X ⟶ none.1), f = g
  /-- The empty disc. -/
  oneMap : none.1 ⟶ disc.1

variable {F}

namespace DiscOperations

variable (D : F.DiscOperations)

/-- The product of two discs. -/
def mul : F.obj D.disc ⥤ F.obj D.disc ⥤ F.obj D.disc :=
  D.pair.along D.mulMap

/-- The empty disc, as an object. -/
def one : F.obj D.disc :=
  (F.app D.oneMap).obj D.point

/-- The morphism to the point over a given one. -/
def toPoint {W : F.Elements} (f : W.base.1 ⟶ D.none.1) : W ⟶ ⟨D.none, D.point⟩ :=
  ⟨f, (D.pointHom _ _).default⟩

instance isIso_toPoint {W : F.Elements} (f : W.base.1 ⟶ D.none.1) :
    @IsIso _ _ (no_index ((F.app (Hom.base (D.toPoint f))).obj W.fibre)) (no_index D.point)
      (Hom.fibre (D.toPoint f)) :=
  have : ∀ u v : F.obj D.none, Subsingleton (u ⟶ v) := fun u v =>
    @Unique.instSubsingleton _ (D.pointHom u v)
  ⟨(D.pointHom _ _).default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Morphisms to the point are equal. -/
theorem point_ext {W : F.Elements} (f g : W ⟶ ⟨D.none, D.point⟩) : f = g := by
  obtain ⟨f, a⟩ := f
  obtain ⟨g, b⟩ := g
  obtain rfl := D.none_ext f g
  exact congrArg (Hom.mk f) (@Subsingleton.elim _ (@Unique.instSubsingleton _ (D.pointHom _ _)) a b)

/-- The element of the empty disc. -/
def toOne : (⟨D.none, D.point⟩ : F.Elements) ⟶ ⟨D.disc, D.one⟩ :=
  ⟨D.oneMap, 𝟙 _⟩

instance isIso_toOne : IsIso (Hom.fibre D.toOne) :=
  inferInstanceAs (IsIso (𝟙 ((F.app D.oneMap).obj D.point)))

/-- The product, as a morphism of elements. -/
def toMul (a b : F.obj D.disc) : D.pair.pt a b ⟶ ⟨D.disc, (D.mul.obj a).obj b⟩ :=
  D.pair.toAlong a b D.mulMap

instance isIso_toMul (a b : F.obj D.disc) : IsIso (Hom.fibre (D.toMul a b)) :=
  D.pair.isIso_toAlong D.mulMap

/-- Two discs exchanged. -/
def swapMor (a b : F.obj D.disc) : D.pair.pt a b ⟶ D.pair.pt b a :=
  D.pair.toPair b a (D.pair.proj₂ a b) (D.pair.proj₁ a b) D.swap D.swap_fst D.swap_snd

instance isIso_swapMor (a b : F.obj D.disc) : IsIso (Hom.fibre (D.swapMor a b)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

/-- The exchange of two discs. -/
def braid (a b : F.obj D.disc) : (D.mul.obj a).obj b ≅ (D.mul.obj b).obj a :=
  pathCompare (D.toMul a b) (D.swapMor a b ≫ D.toMul b a) D.braidPath

end DiscOperations

/-- An object to which a disc attaches, with the paths of associativity, unit and loop. -/
structure AttachSite (D : F.DiscOperations) where
  /-- The object. -/
  base : {D : C // P D}
  /-- The object and a disc. -/
  withDisc : {D : C // P D}
  /-- They stand for pairs. -/
  pair : F.Pairing base D.disc withDisc
  /-- The disc attached. -/
  attach : withDisc.1 ⟶ base.1
  /-- The object and two discs. -/
  withTwo : {D : C // P D}
  /-- They stand for an object beside a disc, and a further disc. -/
  twice : F.Pairing withDisc D.disc withTwo
  /-- The first disc attached. -/
  first : withTwo.1 ⟶ withDisc.1
  /-- The two discs alone. -/
  discs : withTwo.1 ⟶ D.two.1
  /-- The two discs multiplied. -/
  product : withTwo.1 ⟶ withDisc.1
  first_fst : first ≫ pair.fst = twice.fst ≫ attach
  first_snd : first ≫ pair.snd = twice.snd
  discs_fst : discs ≫ D.pair.fst = twice.fst ≫ pair.snd
  discs_snd : discs ≫ D.pair.snd = twice.snd
  product_fst : product ≫ pair.fst = twice.fst ≫ pair.fst
  product_snd : product ≫ pair.snd = discs ≫ D.mulMap
  /-- Two discs in turn move to their product. -/
  assocPath : Path (first ≫ attach) (product ≫ attach)
  /-- The object forgotten. -/
  toNone : base.1 ⟶ D.none.1
  /-- No disc added. -/
  addNone : base.1 ⟶ withDisc.1
  addNone_fst : addNone ≫ pair.fst = 𝟙 base.1
  addNone_snd : addNone ≫ pair.snd = toNone ≫ D.oneMap
  /-- Attaching no disc moves to the identity. -/
  unitPath : Path (addNone ≫ attach) (𝟙 base.1)
  /-- The loop of an attached disc. -/
  loopPath : Path attach attach

namespace AttachSite

variable {D : F.DiscOperations} (O : AttachSite D) (x : F.obj O.base) (a b : F.obj D.disc)

/-- Attaching a disc. -/
def act : F.obj D.disc ⥤ F.obj O.base ⥤ F.obj O.base :=
  (O.pair.along O.attach).flip

/-- Attaching, as a morphism of elements. -/
def toAct : O.pair.pt x a ⟶ ⟨O.base, (O.act.obj a).obj x⟩ :=
  O.pair.toAlong x a O.attach

instance isIso_toAct : IsIso (Hom.fibre (O.toAct x a)) :=
  O.pair.isIso_toAlong O.attach

/-- An object beside two discs. -/
abbrev twicePt : F.Elements :=
  O.twice.pt (O.pair.value.obj (x, a)) b

/-- An object beside two discs, without the last. -/
abbrev initPart : O.twicePt x a b ⟶ O.pair.pt x a :=
  O.twice.proj₁ _ b

/-- The first disc attached. -/
def firstMor : O.twicePt x a b ⟶ O.pair.pt ((O.act.obj a).obj x) b :=
  O.pair.toPair _ b (O.initPart x a b ≫ O.toAct x a) (O.twice.proj₂ _ b) O.first O.first_fst
    O.first_snd

/-- The two discs alone. -/
def discsMor : O.twicePt x a b ⟶ D.pair.pt a b :=
  D.pair.toPair a b (O.initPart x a b ≫ O.pair.proj₂ x a) (O.twice.proj₂ _ b) O.discs
    O.discs_fst O.discs_snd

/-- The two discs multiplied. -/
def productMor : O.twicePt x a b ⟶ O.pair.pt x ((D.mul.obj a).obj b) :=
  O.pair.toPair x _ (O.initPart x a b ≫ O.pair.proj₁ x a)
    (O.discsMor x a b ≫ D.toMul a b) O.product O.product_fst O.product_snd

/-- No disc added. -/
def addNoneMor : (⟨O.base, x⟩ : F.Elements) ⟶ O.pair.pt x D.one :=
  O.pair.toPair x D.one (𝟙 _) (D.toPoint O.toNone ≫ D.toOne) O.addNone O.addNone_fst O.addNone_snd

@[reassoc]
theorem firstMor_proj₁ :
    O.firstMor x a b ≫ O.pair.proj₁ _ b = O.initPart x a b ≫ O.toAct x a :=
  O.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem firstMor_proj₂ : O.firstMor x a b ≫ O.pair.proj₂ _ b = O.twice.proj₂ _ b :=
  O.pair.toPair_proj₂ _ _ _ _ _ _ _

@[reassoc]
theorem discsMor_proj₁ :
    O.discsMor x a b ≫ D.pair.proj₁ a b = O.initPart x a b ≫ O.pair.proj₂ x a :=
  D.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem discsMor_proj₂ : O.discsMor x a b ≫ D.pair.proj₂ a b = O.twice.proj₂ _ b :=
  D.pair.toPair_proj₂ _ _ _ _ _ _ _

@[reassoc]
theorem productMor_proj₁ :
    O.productMor x a b ≫ O.pair.proj₁ x _ = O.initPart x a b ≫ O.pair.proj₁ x a :=
  O.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem productMor_proj₂ :
    O.productMor x a b ≫ O.pair.proj₂ x _ = O.discsMor x a b ≫ D.toMul a b :=
  O.pair.toPair_proj₂ _ _ _ _ _ _ _

@[reassoc]
theorem addNoneMor_proj₁ : O.addNoneMor x ≫ O.pair.proj₁ x D.one = 𝟙 _ :=
  O.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem addNoneMor_proj₂ :
    O.addNoneMor x ≫ O.pair.proj₂ x D.one = D.toPoint O.toNone ≫ D.toOne :=
  O.pair.toPair_proj₂ _ _ _ _ _ _ _

instance isIso_firstMor : IsIso (Hom.fibre (O.firstMor x a b)) :=
  O.pair.isIso_toPair _ _ _ _ _ _ _

instance isIso_discsMor : IsIso (Hom.fibre (O.discsMor x a b)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

instance isIso_productMor : IsIso (Hom.fibre (O.productMor x a b)) :=
  O.pair.isIso_toPair _ _ _ _ _ _ _

instance isIso_addNoneMor : IsIso (Hom.fibre (O.addNoneMor x)) :=
  O.pair.isIso_toPair _ _ _ _ _ _ _

/-- Two discs attached in turn are their product attached. -/
def assoc : (O.act.obj b).obj ((O.act.obj a).obj x) ≅ (O.act.obj ((D.mul.obj a).obj b)).obj x :=
  pathCompare (O.firstMor x a b ≫ O.toAct _ b) (O.productMor x a b ≫ O.toAct x _) O.assocPath

/-- No disc attached changes nothing. -/
def unit : (O.act.obj D.one).obj x ≅ x :=
  pathCompare (O.addNoneMor x ≫ O.toAct x D.one) (𝟙 (⟨O.base, x⟩ : F.Elements)) O.unitPath

/-- The loop of an attached disc. -/
def loop : (O.act.obj a).obj x ≅ (O.act.obj a).obj x :=
  pathCompare (O.toAct x a) (O.toAct x a) O.loopPath

end AttachSite

/-- The pair of attachments of two sites. -/
@[simps mul one braid out into]
def attachmentPair {D : F.DiscOperations} (O N : AttachSite D) :
    AttachmentPair (F.obj D.disc) (F.obj O.base) (F.obj N.base) where
  mul := D.mul
  one := D.one
  braid := D.braid
  out := O.act
  into := N.act
  assocOut := O.assoc
  assocIn := N.assoc
  unitOut := O.unit
  unitIn := N.unit
  loopOut := O.loop
  loopIn := N.loop

end FactorizationHomology.Bridge.DiskFunctor

end
