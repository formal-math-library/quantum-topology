import Canon.CategoryTheory.Monoidal.Frobenius.Serre

namespace CategoryTheory.Bicategory.MonoidalBicategory

namespace E1Object.RelationWitness

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

/-- An object of the bicategory of relations: a set. -/
structure RelSet where
  /-- The underlying type. -/
  carrier : Type

/-- A 1-cell `a → b` of the bicategory of relations: a relation. -/
structure Relation (a b : RelSet) where
  /-- The relation. -/
  rel : a.carrier → b.carrier → Prop

/-- The 2-cells between relations: inclusions. -/
instance relationCategory (a b : RelSet) : Category (Relation a b) where
  Hom f g := PLift (∀ x y, f.rel x y → g.rel x y)
  id _ := ⟨fun _ _ h => h⟩
  comp α β := ⟨fun x y h => β.down x y (α.down x y h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- An invertible 2-cell from an equivalence of relations. -/
def relIso {a b : RelSet} {f g : Relation a b} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f ≅ g where
  hom := ⟨fun x y => (h x y).1⟩
  inv := ⟨fun x y => (h x y).2⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The bicategory of relations: composition of relations, identity the equality, 2-cells the
inclusions. -/
instance relBicategory : Bicategory.{0, 0} RelSet where
  Hom a b := Relation a b
  id _ := ⟨fun x y => x = y⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
  homCategory a b := relationCategory a b
  whiskerLeft _ _ _ η := ⟨fun _ z ⟨y, h₁, h₂⟩ => ⟨y, h₁, η.down y z h₂⟩⟩
  whiskerRight η _ := ⟨fun x _ ⟨y, h₁, h₂⟩ => ⟨y, η.down x y h₁, h₂⟩⟩
  associator _ _ _ := relIso fun _ _ =>
    ⟨fun ⟨z, ⟨y, h₁, h₂⟩, h₃⟩ => ⟨y, h₁, z, h₂, h₃⟩,
      fun ⟨y, h₁, z, h₂, h₃⟩ => ⟨z, ⟨y, h₁, h₂⟩, h₃⟩⟩
  leftUnitor _ := relIso fun x _ =>
    ⟨fun ⟨_, h₁, h₂⟩ => by subst h₁; exact h₂, fun h => ⟨x, rfl, h⟩⟩
  rightUnitor _ := relIso fun _ y =>
    ⟨fun ⟨_, h₁, h₂⟩ => by subst h₂; exact h₁, fun h => ⟨y, h, rfl⟩⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The composite of relations, unfolded. -/
@[simp] theorem rel_comp {a b c : RelSet} (f : a ⟶ b) (g : b ⟶ c) (x : a.carrier)
    (z : c.carrier) : (f ≫ g).rel x z ↔ ∃ y, f.rel x y ∧ g.rel y z := Iff.rfl

/-- The identity relation, unfolded. -/
@[simp] theorem rel_id (a : RelSet) (x y : a.carrier) : (𝟙 a : a ⟶ a).rel x y ↔ x = y :=
  Iff.rfl

/-- The tensor `(a, b) ↦ a × b`, `(f, g) ↦ f × g` of the bicategory of relations. -/
@[reducible] def relTensor : RelSet × RelSet ⥤ᵖ RelSet where
  obj p := ⟨p.1.carrier × p.2.carrier⟩
  map f := ⟨fun x y => f.1.rel x.1 y.1 ∧ f.2.rel x.2 y.2⟩
  map₂ η := ⟨fun _ _ h => ⟨η.1.down _ _ h.1, η.2.down _ _ h.2⟩⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := relIso fun _ _ =>
    ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  mapComp _ _ := relIso fun _ _ =>
    ⟨fun ⟨⟨y₁, h₁, h₂⟩, ⟨y₂, h₃, h₄⟩⟩ => ⟨(y₁, y₂), ⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩,
      fun ⟨y, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ => ⟨⟨y.1, h₁, h₃⟩, ⟨y.2, h₂, h₄⟩⟩⟩
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The graph of a map, as a relation. -/
def graph {a b : RelSet} (φ : a.carrier → b.carrier) : a ⟶ b := ⟨fun x y => φ x = y⟩

/-- A strong transformation into the bicategory of relations whose components are the graphs
of bijections, natural in the sense that each relation is carried to the next. -/
def relTrans {C : Type*} [Bicategory C] {F G : C ⥤ᵖ RelSet}
    (e : ∀ c, (F.obj c).carrier ≃ (G.obj c).carrier)
    (nat : ∀ {c d : C} (f : c ⟶ d) x y, (F.map f).rel x y ↔ (G.map f).rel (e c x) (e d y)) :
    F ⟶ G where
  app c := graph (e c)
  naturality f := relIso fun x y =>
    ⟨fun ⟨z, h₁, h₂⟩ => ⟨e _ x, rfl, by subst h₂; exact (nat f x z).1 h₁⟩,
      fun ⟨z, h₁, h₂⟩ => ⟨(e _).symm y, (nat f x _).2 (by
        rw [Equiv.apply_symm_apply]; subst h₁; exact h₂), Equiv.apply_symm_apply _ _⟩⟩
  naturality_naturality _ := rfl
  naturality_id _ := rfl
  naturality_comp _ _ := rfl

/-- The adjoint equivalence of two pseudofunctors into the bicategory of relations given by
natural bijections. -/
def relEquiv {C : Type*} [Bicategory C] (F G : C ⥤ᵖ RelSet)
    (e : ∀ c, (F.obj c).carrier ≃ (G.obj c).carrier)
    (nat : ∀ {c d : C} (f : c ⟶ d) x y, (F.map f).rel x y ↔ (G.map f).rel (e c x) (e d y)) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := relTrans e nat)
    (g := relTrans (fun c => (e c).symm) fun f x y => by
      rw [nat f]; simp only [Equiv.apply_symm_apply])
    (Pseudofunctor.StrongTrans.isoMk (fun c => relIso fun x y =>
      ⟨fun h => ⟨e c x, rfl, by subst h; exact Equiv.symm_apply_apply _ _⟩,
        fun ⟨z, h₁, h₂⟩ => by subst h₁ h₂; exact (Equiv.symm_apply_apply _ _).symm⟩)
      fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun c => relIso fun x y =>
      ⟨fun ⟨z, h₁, h₂⟩ => by subst h₁ h₂; exact (Equiv.apply_symm_apply _ _).symm,
        fun h => ⟨(e c).symm x, rfl, by subst h; exact Equiv.apply_symm_apply _ _⟩⟩)
      fun _ => rfl)

/-- A relation under `id`, unfolded. -/
@[simp] theorem rel_id_wrap {a b : RelSet} (f : a ⟶ b) (x : a.carrier) (y : b.carrier) :
    (@id (a ⟶ b) f).rel x y ↔ f.rel x y := Iff.rfl

/-- The inverse components of `relEquiv`, unfolded. -/
@[simp] theorem rel_relEquiv_inv_app {C : Type*} [Bicategory C] (F G : C ⥤ᵖ RelSet)
    (e : ∀ c, (F.obj c).carrier ≃ (G.obj c).carrier)
    (nat : ∀ {c d : C} (f : c ⟶ d) x y, (F.map f).rel x y ↔ (G.map f).rel (e c x) (e d y))
    (c : C) (x : (G.obj c).carrier) (y : (F.obj c).carrier) :
    ((relEquiv F G e nat).inv.app c).rel x y ↔ (e c).symm x = y := Iff.rfl

/-- Tensor and associator `((a × b) × c ≅ a × (b × c))` of the bicategory of relations. -/
@[reducible] def relS : TensorAssociator RelSet :=
  ⟨relTensor, relEquiv _ _ (fun c => Equiv.prodAssoc c.1.1.carrier c.1.2.carrier c.2.carrier)
    fun _ _ _ => and_assoc⟩

/-- The unit object: a point. -/
@[reducible] def relPoint : RelSet := ⟨Unit⟩

/-- Unit (a point) and unitors `1 × a ≅ a`, `a × 1 ≅ a` of the bicategory of relations. -/
@[reducible] def relU : TensorUnit relS :=
  ⟨relPoint, relEquiv _ _ (fun a => Equiv.uniqueProd a.carrier Unit)
      fun _ _ _ => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩,
    relEquiv _ _ (fun a => Equiv.prodUnique a.carrier Unit)
      fun _ _ _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩⟩

/-- The tensor of relations, unfolded. -/
@[simp] theorem rel_tensorHom {a a' b b' : RelSet} (f : a ⟶ a') (g : b ⟶ b')
    (x : (relS.tensorObj a b).carrier) (y : (relS.tensorObj a' b').carrier) :
    (relS.tensorHom f g).rel x y ↔ f.rel x.1 y.1 ∧ g.rel x.2 y.2 := Iff.rfl

/-- The associator of relations, unfolded. -/
@[simp] theorem rel_assocApp (a b c : RelSet) (x : (relS.tensorObj (relS.tensorObj a b) c).carrier)
    (y : (relS.tensorObj a (relS.tensorObj b c)).carrier) :
    (relS.assocApp a b c).rel x y ↔ (x.1.1, x.1.2, x.2) = y := Iff.rfl

/-- The inverse associator of relations, unfolded. -/
@[simp] theorem rel_assocInvApp (a b c : RelSet)
    (x : (relS.tensorObj a (relS.tensorObj b c)).carrier)
    (y : (relS.tensorObj (relS.tensorObj a b) c).carrier) :
    (relS.assocInvApp a b c).rel x y ↔ ((x.1, x.2.1), x.2.2) = y := Iff.rfl

/-- The left unitor of relations, unfolded. -/
@[simp] theorem rel_lApp (a : RelSet) (x : (relS.tensorObj relU.unit a).carrier)
    (y : a.carrier) : (relU.lApp a).rel x y ↔ x.2 = y := Iff.rfl

/-- The right unitor of relations, unfolded. -/
@[simp] theorem rel_rApp (a : RelSet) (x : (relS.tensorObj a relU.unit).carrier)
    (y : a.carrier) : (relU.rApp a).rel x y ↔ x.1 = y := Iff.rfl

/-- The inverse left unitor of relations, unfolded. -/
@[simp] theorem rel_lInv (a : RelSet) (x : a.carrier) (y : (relS.tensorObj relU.unit a).carrier) :
    (relU.leftUnitor.inv.app a).rel x y ↔ ((), x) = y := Iff.rfl

/-- The inverse right unitor of relations, unfolded. -/
@[simp] theorem rel_rInv (a : RelSet) (x : a.carrier) (y : (relS.tensorObj a relU.unit).carrier) :
    (relU.rightUnitor.inv.app a).rel x y ↔ (x, ()) = y := Iff.rfl

/-- The tensor of objects, unfolded. -/
@[simp] theorem tensorObj_carrier (a b : RelSet) :
    (relS.tensorObj a b).carrier = (a.carrier × b.carrier) := rfl

/-- The pentagonator of relations: the two reassociations `((ab)c)d → a(b(cd))` agree. -/
def relPentagonator : Pentagonator relS :=
  ⟨fun _ _ _ _ => relIso fun _ _ => by simp [Prod.ext_iff, and_assoc], fun _ _ _ _ => rfl⟩

/-- The 2-unitors of relations. -/
def relTwoUnitors : TwoUnitors relU :=
  ⟨fun _ _ => relIso fun _ _ => by simp [Prod.ext_iff, and_assoc], fun _ _ => rfl,
    fun _ _ => relIso fun _ _ => by simp [Prod.ext_iff, and_assoc], fun _ _ => rfl,
    fun _ _ => relIso fun _ _ => by simp [Prod.ext_iff, and_assoc], fun _ _ => rfl⟩

/-- The monoidal bicategory of relations under the cartesian product. -/
@[reducible] def relM : MonoidalBicategory RelSet where
  toTensorAssociator := relS
  pentagonator := relPentagonator
  associahedron _ _ _ _ _ := rfl
  tensorUnit := relU
  twoUnitors := relTwoUnitors
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The braiding `a × b ≅ b × a` of relations. -/
@[reducible] def relβ : Braiding relS :=
  relEquiv _ _ (fun p => Equiv.prodComm p.1.carrier p.2.carrier) fun _ _ _ => and_comm

/-- The braiding of relations, unfolded. -/
@[simp] theorem rel_bApp (a b : RelSet) (x : (relS.tensorObj a b).carrier)
    (y : (relS.tensorObj b a).carrier) : (relβ.bApp a b).rel x y ↔ (x.2, x.1) = y := Iff.rfl

/-- The inverse braiding of relations, unfolded. -/
@[simp] theorem rel_bInvApp (a b : RelSet) (x : (relS.tensorObj b a).carrier)
    (y : (relS.tensorObj a b).carrier) : (relβ.bInvApp a b).rel x y ↔ (x.2, x.1) = y := Iff.rfl

/-- The hexagonators of relations. -/
def relHexagonators : Hexagonators relβ where
  hexR _ _ _ := relIso fun _ _ => by simp [Prod.ext_iff, and_assoc]
  hexR_naturality _ _ _ := rfl
  hexS _ _ _ := relIso fun _ _ => by simp [Prod.ext_iff, and_assoc]
  hexS_naturality _ _ _ := rfl

/-- The syllepsis of relations: `b_{a,b}` is `b•_{b,a}`. -/
def relSyllepsis : Syllepsis relβ where
  app _ _ := relIso fun _ _ => by simp [Prod.ext_iff]
  naturality _ _ := rfl

/-- The symmetric monoidal bicategory of relations. -/
@[reducible] def relSm : SymmetricMonoidalBicategory relM.toTensorAssociator relM.pentagonator
    relM.associahedron relM.tensorUnit relM.twoUnitors where
  braiding := relβ
  hexagonators := relHexagonators
  shuffleOneThree _ _ _ _ := rfl
  shuffleThreeOne _ _ _ _ := rfl
  shuffleTwoTwo _ _ _ _ := rfl
  breenPolytope _ _ _ := rfl
  syllepsis := relSyllepsis
  compatR _ _ _ := rfl
  compatS _ _ _ := rfl
  symmetric _ _ := rfl

/-- Every set is dual to itself in the bicategory of relations: `ev` and `coev` are the
diagonal. -/
@[reducible] def relSelfDual (a : RelSet) : relM.DualPair where
  left := a
  right := a
  ev := ⟨fun x _ => x.1 = x.2⟩
  coev := ⟨fun _ y => y.1 = y.2⟩
  cuspLeft := relIso fun _ _ => by
    simp [Prod.ext_iff]
    exact ⟨fun ⟨_, h⟩ => (Prod.ext_iff.1 h).1, fun h => ⟨(), by subst h; rfl⟩⟩
  cuspRight := relIso fun _ _ => by
    simp [Prod.ext_iff]
    exact ⟨fun ⟨_, h⟩ => (Prod.ext_iff.1 h).2, fun h => ⟨(), by subst h; rfl⟩⟩

/-- The evaluation of `relSelfDual`, unfolded. -/
@[simp] theorem rel_ev (a : RelSet) (x : (relS.tensorObj a a).carrier) (u : relPoint.carrier) :
    (relSelfDual a).ev.rel x u ↔ x.1 = x.2 := Iff.rfl

/-- The coevaluation of `relSelfDual`, unfolded. -/
@[simp] theorem rel_coev (a : RelSet) (u : relPoint.carrier) (y : (relS.tensorObj a a).carrier) :
    (relSelfDual a).coev.rel u y ↔ y.1 = y.2 := Iff.rfl

/-- The set `{0, 1}`, written `Bool` with `0 = false`. -/
@[reducible] def relBool : RelSet := ⟨Bool⟩

/-- The multiplication of the hypergroup on `{0, 1}`: `0 · y = {y}`, `x · 0 = {x}`,
`1 · 1 = {0, 1}`. -/
def hyperMul (p : Bool × Bool) (c : Bool) : Prop :=
  (p.1 = false ∧ c = p.2) ∨ (p.2 = false ∧ c = p.1) ∨ (p.1 = true ∧ p.2 = true)

/-- The hypergroup `{0, 1}` with `1 · 1 = {0, 1}` as an E1 object of the bicategory of relations:
unit `0`, multiplication `hyperMul`; associative and unital on the nose, so the 2-cells are the
equalities of relations. -/
def hyperE1 : relM.E1Object (relSelfDual relBool).right where
  unit := ⟨fun _ y => y = false⟩
  mul := ⟨fun p c => hyperMul p c⟩
  assoc := relIso fun x y => by
    obtain ⟨⟨a, b⟩, c⟩ := x
    cases a <;> cases b <;> cases c <;> cases y <;> simp [hyperMul, Bool.exists_bool]
  unitLeft := relIso fun x y => by
    obtain ⟨u, a⟩ := x
    cases a <;> cases y <;> simp [hyperMul, Bool.exists_bool]
  unitRight := relIso fun x y => by
    obtain ⟨a, u⟩ := x
    cases a <;> cases y <;> simp [hyperMul, Bool.exists_bool]
  pentagon := rfl
  triangle := rfl

/-- The unit of `hyperE1`, unfolded. -/
@[simp] theorem hyperE1_unit_rel (u : relPoint.carrier) (y : relBool.carrier) :
    hyperE1.unit.rel u y ↔ y = false := Iff.rfl

/-- The multiplication of `hyperE1`, unfolded. -/
@[simp] theorem hyperE1_mul_rel (p : (relS.tensorObj relBool relBool).carrier)
    (c : relBool.carrier) : hyperE1.mul.rel p c ↔ hyperMul p c := Iff.rfl

/-- The converse of the unit `0 : 1 → {0, 1}`. -/
def hyperCounit : relBool ⟶ relPoint := ⟨fun x _ => x = false⟩

/-- The unit `0` of `hyperE1` is left adjoint to its converse (it is a map). -/
def hyperUnitAdjunction : hyperE1.unit ⊣ hyperCounit where
  unit := ⟨fun _ _ _ => ⟨false, rfl, rfl⟩⟩
  counit := ⟨fun _ _ ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm⟩
  left_triangle := rfl
  right_triangle := rfl

/-- The unit of `hyperE1` is a left adjoint. -/
instance : IsLeftAdjoint hyperE1.unit := IsLeftAdjoint.mk hyperUnitAdjunction

/-- The counit `ε = η^R` of `hyperE1` is the converse of the unit: `ε(x)` holds iff `x = 0`. -/
@[simp] theorem hyperE1_counit_rel (x : relBool.carrier) (u : relPoint.carrier) :
    hyperE1.counit.rel x u ↔ x = false := by
  have adj := Adjunction.ofIsLeftAdjoint hyperE1.unit
  refine ⟨fun h => adj.counit.down x false ⟨u, h, rfl⟩, fun h => ?_⟩
  obtain ⟨b, hb, hc⟩ := adj.unit.down u u rfl
  subst h
  simp only [hyperE1_unit_rel] at hb
  subst hb
  exact hc

/-- The pairing `B(x, y) = ε(x · y)` of `hyperE1` is the diagonal, so `f` is the identity. -/
theorem hyperE1_pairingTranspose_rel (x y : relBool.carrier) :
    hyperE1.pairingTranspose.rel x y ↔ x = y := by
  cases x <;> cases y <;>
    simp [E1Object.pairingTranspose, E1Object.pairing, dualizeRight, hyperMul, Bool.exists_bool] <;>
    first
      | exact ⟨(), rfl⟩
      | exact fun _ h => Bool.false_ne_true (Prod.ext_iff.1 h).1
      | exact fun _ h => Bool.false_ne_true (Prod.ext_iff.1 h).1.symm

/-- The flipped transpose `f∨` of `hyperE1` is the identity as well. -/
theorem hyperE1_pairingTransposeFlip_rel (x y : relBool.carrier) :
    (hyperE1.pairingTransposeFlip relSm).rel x y ↔ x = y := by
  cases x <;> cases y <;>
    simp [E1Object.pairingTransposeFlip, E1Object.pairing, dualizeRight, hyperMul,
      Bool.exists_bool] <;>
    first
      | exact ⟨(), rfl⟩
      | exact fun _ h => Bool.false_ne_true (Prod.ext_iff.1 h).1
      | exact fun _ h => Bool.false_ne_true (Prod.ext_iff.1 h).1.symm

/-- A relation `{0, 1} → {0, 1}` that is the identity is an equivalence. -/
theorem mem_equivalenceClass_of_rel {f : relBool ⟶ relBool} (hf : ∀ x y, f.rel x y ↔ x = y) :
    (equivalenceClass RelSet).mem f :=
  ⟨𝟙 _, ⟨relIso fun _ _ => by simp [hf]⟩, ⟨relIso fun _ _ => by simp [hf]⟩⟩

/-- `hyperE1` satisfies the adjoint Frobenius condition. -/
theorem hyperE1_isAdjointFrobenius : hyperE1.IsAdjointFrobenius relSm :=
  ⟨mem_equivalenceClass_of_rel hyperE1_pairingTranspose_rel,
    mem_equivalenceClass_of_rel hyperE1_pairingTransposeFlip_rel⟩

/-- The declaration at the instance: `hyperE1` is adjoint Frobenius in the symmetric monoidal
bicategory of relations, and its Serre automorphism is trivial, `S^b ≅ 1`. -/
theorem hyperE1_serreAutomorphism :
    ∃ h : hyperE1.IsAdjointFrobenius relSm,
      Nonempty (hyperE1.serreAutomorphism relSm h ≅ 𝟙 _) := by
  refine ⟨hyperE1_isAdjointFrobenius, ⟨relIso fun x y => ?_⟩⟩
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := Classical.choose_spec hyperE1_isAdjointFrobenius.2
  have hg : ∀ a b, (Classical.choose hyperE1_isAdjointFrobenius.2).rel a b ↔ a = b := by
    intro a b
    refine ⟨fun h => e₂.hom.down a b ⟨b, h, (hyperE1_pairingTransposeFlip_rel b b).2 rfl⟩,
      fun h => ?_⟩
    obtain ⟨z, hz, hg⟩ := e₁.hom.down a b h
    rw [hyperE1_pairingTransposeFlip_rel] at hz
    subst hz
    exact hg
  change (∃ z, hyperE1.pairingTranspose.rel x z ∧
    (Classical.choose hyperE1_isAdjointFrobenius.2).rel z y) ↔ x = y
  simp [hyperE1_pairingTranspose_rel, hg]

/-- The dropped assumption fails at the instance: the multiplication of `hyperE1` has no right
adjoint (`1 · 1 = {0, 1}` is not single-valued), so `Δ = ∇^R` does not exist. -/
theorem hyperE1_mul_not_isLeftAdjoint : ¬ IsLeftAdjoint hyperE1.mul := by
  intro hl
  have adj := Adjunction.ofIsLeftAdjoint hyperE1.mul
  obtain ⟨w, -, hg⟩ := adj.unit.down (true, true) (true, true) rfl
  have h₀ : w = false :=
    adj.counit.down w false ⟨(true, true), hg, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have h₁ : w = true :=
    adj.counit.down w true ⟨(true, true), hg, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- The group `ℤ/2` (`Bool` under `xor`, unit `0`) as an E1 object of the bicategory of
relations; its multiplication is a map. -/
def xorE1 : relM.E1Object (relSelfDual relBool).right where
  unit := ⟨fun _ y => y = false⟩
  mul := ⟨fun p c => c = xor p.1 p.2⟩
  assoc := relIso fun x y => by
    obtain ⟨⟨a, b⟩, c⟩ := x
    cases a <;> cases b <;> cases c <;> cases y <;> simp [Bool.exists_bool]
  unitLeft := relIso fun x y => by
    obtain ⟨u, a⟩ := x
    cases a <;> cases y <;> simp [Bool.exists_bool]
  unitRight := relIso fun x y => by
    obtain ⟨a, u⟩ := x
    cases a <;> cases y <;> simp [Bool.exists_bool]
  pentagon := rfl
  triangle := rfl

/-- The assumption is not empty in this bicategory (the declaration at `xorE1` is not shown here):
the multiplication of `xorE1` is a map, hence left adjoint to its
converse, so `Δ = ∇^R` exists there. -/
theorem xorE1_mul_isLeftAdjoint : IsLeftAdjoint xorE1.mul :=
  IsLeftAdjoint.mk (g := ⟨fun c p => c = xor p.1 p.2⟩)
    { unit := ⟨fun p _ h => ⟨xor p.1 p.2, rfl, by subst h; rfl⟩⟩
      counit := ⟨fun _ _ ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm⟩
      left_triangle := rfl
      right_triangle := rfl }

end E1Object.RelationWitness

end CategoryTheory.Bicategory.MonoidalBicategory
