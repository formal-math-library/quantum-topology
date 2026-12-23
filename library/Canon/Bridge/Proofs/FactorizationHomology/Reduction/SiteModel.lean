/-
A right action as the value of a functor at a site where a disc attaches.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachPentagon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachNatural
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Sites modelled by a right action

A model of a site by an action of a monoidal category on a category gives the values at the object
beside one and two discs and the functors of the morphisms between them as those of the action.
Then attaching is acting, the product is the tensor product and the loop is the one of the model.

* `DiskFunctor.AttachSite.Model`: the data; `Model.intoIso`, `Model.mulIso`, both natural.
* `DiskFunctor.AttachSite.Model.toTwice`: the values beside two discs as pairs of pairs.
* `DiskFunctor.AttachSite.Model.loop_intoIso`: the loop.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

section Family

variable {J : Type*} [Category J] {X Y : {D : C // P D}} {f : X.1 ⟶ Y.1} {S : J ⥤ F.obj X}
  {T : J ⥤ F.obj Y} (κ : S ⋙ F.app f ≅ T)

/-- The morphisms of elements of a natural family of isomorphisms over a morphism. -/
def familyMor (x : J) : (⟨X, S.obj x⟩ : F.Elements) ⟶ ⟨Y, T.obj x⟩ :=
  ⟨f, κ.hom.app x⟩

instance isIso_familyMor (x : J) : IsIso (Hom.fibre (familyMor κ x)) :=
  inferInstanceAs (IsIso (κ.hom.app x))

/-- A natural family of morphisms of elements is natural. -/
@[reassoc]
theorem lift_familyMor {x y : J} (g : x ⟶ y) :
    lift (S.map g) ≫ familyMor κ y = familyMor κ x ≫ lift (T.map g) :=
  ((lift_comp (S.map g) (familyMor κ y)).trans
    (congrArg (Hom.mk (X := ⟨X, S.obj x⟩) (Y := ⟨Y, T.obj y⟩) f) (κ.hom.naturality g))).trans
      (comp_lift (familyMor κ x) (T.map g)).symm

end Family

variable {D : F.DiscOperations} {A : Type*} [Category A] [MonoidalCategory A] {M : Type*}
  [Category M] [MonoidalRightAction A M]

variable (A M) in
/-- Acting, as a functor of pairs. -/
abbrev actPair : M × A ⥤ M :=
  Functor.uncurry.obj (curriedAction A M).flip

variable (A M) in
/-- Acting by the first of two. -/
abbrev actFirst : (M × A) × A ⥤ M × A :=
  (actPair A M).prod (𝟭 A)

variable (A M) in
/-- Multiplying the last two. -/
abbrev mulLast : (M × A) × A ⥤ M × A :=
  prod.associator M A A ⋙ (𝟭 M).prod (tensor A)

variable (A M) in
/-- Keeping the last two. -/
abbrev lastTwo : (M × A) × A ⥤ A × A :=
  (CategoryTheory.Prod.snd M A).prod (𝟭 A)

/-- A model of a site by a right action: the values and the morphisms between them. -/
structure AttachSite.Model (N : AttachSite D) (eA : A ⥤ F.obj D.disc) (eM : M ⥤ F.obj N.base) where
  /-- The values at the object beside a disc. -/
  pairModel : M × A ⥤ F.obj N.withDisc
  /-- The values at the object beside two discs. -/
  tripleModel : (M × A) × A ⥤ F.obj N.withTwo
  /-- The values at two discs. -/
  discsModel : A × A ⥤ F.obj D.two
  /-- They are the pairs. -/
  coord : eM.prod eA ⋙ N.pair.value ≅ pairModel
  /-- They are the pairs of discs. -/
  discCoord : eA.prod eA ⋙ D.pair.value ≅ discsModel
  /-- Attaching acts. -/
  attachIso : pairModel ⋙ F.app N.attach ≅ actPair A M ⋙ eM
  /-- The product multiplies. -/
  mulMapIso : discsModel ⋙ F.app D.mulMap ≅ tensor A ⋙ eA
  /-- Attaching the first acts by the first. -/
  firstIso : tripleModel ⋙ F.app N.first ≅ actFirst A M ⋙ pairModel
  /-- The product beside the object multiplies the last two. -/
  productIso : tripleModel ⋙ F.app N.product ≅ mulLast A M ⋙ pairModel
  /-- The discs alone are the last two. -/
  discsIso : tripleModel ⋙ F.app N.discs ≅ lastTwo A M ⋙ discsModel
  /-- The product beside the object is the product of the two discs alone. -/
  product_snd : ∀ (m : M) (a b : A),
    (familyMor productIso ((m, a), b) :
          (⟨N.withTwo, tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
            ⟨N.withDisc, pairModel.obj (m, a ⊗ b)⟩) ≫
        lift (coord.inv.app (m, a ⊗ b)) ≫ N.pair.proj₂ (eM.obj m) (eA.obj (a ⊗ b)) =
      (familyMor discsIso ((m, a), b) :
          (⟨N.withTwo, tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
            ⟨D.two, discsModel.obj (a, b)⟩) ≫ familyMor mulMapIso (a, b)
  /-- Associativity is the associator. -/
  assoc_eq : ∀ (m : M) (a b : A),
    move ((familyMor firstIso ((m, a), b) :
          (⟨N.withTwo, tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
            ⟨N.withDisc, pairModel.obj (m ⊙ᵣ a, b)⟩) ≫
          (familyMor attachIso (m ⊙ᵣ a, b) :
            _ ⟶ (⟨N.base, eM.obj ((m ⊙ᵣ a) ⊙ᵣ b)⟩ : F.Elements))) N.assocPath ≫
        lift (eM.map (αᵣ m a b).inv) =
      (familyMor productIso ((m, a), b) :
          (⟨N.withTwo, tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
            ⟨N.withDisc, pairModel.obj (m, a ⊗ b)⟩) ≫
        (familyMor attachIso (m, a ⊗ b) : _ ⟶ (⟨N.base, eM.obj (m ⊙ᵣ a ⊗ b)⟩ : F.Elements))

namespace AttachSite.Model

variable {N : AttachSite D} {eA : A ⥤ F.obj D.disc} {eM : M ⥤ F.obj N.base}
  (W : N.Model eA eM)

section Mor

variable (m : M) (a b : A)

/-- The first attached, on values. -/
abbrev firstF : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨N.withDisc, W.pairModel.obj (m ⊙ᵣ a, b)⟩ :=
  familyMor W.firstIso ((m, a), b)

/-- The product beside the object, on values. -/
abbrev productF : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨N.withDisc, W.pairModel.obj (m, a ⊗ b)⟩ :=
  familyMor W.productIso ((m, a), b)

/-- The discs alone, on values. -/
abbrev discsF : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨D.two, W.discsModel.obj (a, b)⟩ :=
  familyMor W.discsIso ((m, a), b)

/-- Attaching, on values. -/
abbrev attachF : (⟨N.withDisc, W.pairModel.obj (m, a)⟩ : F.Elements) ⟶
    ⟨N.base, eM.obj (m ⊙ᵣ a)⟩ :=
  familyMor W.attachIso (m, a)

/-- Multiplying two discs, on values. -/
abbrev mulMapF : (⟨D.two, W.discsModel.obj (a, b)⟩ : F.Elements) ⟶ ⟨D.disc, eA.obj (a ⊗ b)⟩ :=
  familyMor W.mulMapIso (a, b)

/-- The values at the object beside a disc, as pairs. -/
abbrev toPt : (⟨N.withDisc, W.pairModel.obj (m, a)⟩ : F.Elements) ⟶
    N.pair.pt (eM.obj m) (eA.obj a) :=
  lift (W.coord.inv.app (m, a))

/-- The values at two discs, as pairs. -/
abbrev toDiscs : (⟨D.two, W.discsModel.obj (a, b)⟩ : F.Elements) ⟶
    D.pair.pt (eA.obj a) (eA.obj b) :=
  lift (W.discCoord.inv.app (a, b))

/-- Attaching is acting. -/
def intoIso : (N.act.obj (eA.obj a)).obj (eM.obj m) ≅ eM.obj (m ⊙ᵣ a) :=
  (F.app N.attach).mapIso (W.coord.app (m, a)) ≪≫ W.attachIso.app (m, a)

/-- The product of discs is the tensor product. -/
def mulIso : (D.mul.obj (eA.obj a)).obj (eA.obj b) ≅ eA.obj (a ⊗ b) :=
  (F.app D.mulMap).mapIso (W.discCoord.app (a, b)) ≪≫ W.mulMapIso.app (a, b)

theorem toAct_intoIso :
    N.toAct (eM.obj m) (eA.obj a) ≫ lift (W.intoIso m a).hom =
      lift (W.coord.hom.app (m, a)) ≫ W.attachF m a :=
  ((comp_lift _ _).trans (congrArg
    (Hom.mk (X := N.pair.pt (eM.obj m) (eA.obj a)) (Y := ⟨N.base, eM.obj (m ⊙ᵣ a)⟩) N.attach)
    (Category.id_comp (W.intoIso m a).hom))).trans (lift_comp _ _).symm

theorem toMul_mulIso :
    D.toMul (eA.obj a) (eA.obj b) ≫ lift (W.mulIso a b).hom =
      lift (W.discCoord.hom.app (a, b)) ≫ W.mulMapF a b :=
  ((comp_lift _ _).trans (congrArg
    (Hom.mk (X := D.pair.pt (eA.obj a) (eA.obj b)) (Y := ⟨D.disc, eA.obj (a ⊗ b)⟩) D.mulMap)
    (Category.id_comp (W.mulIso a b).hom))).trans (lift_comp _ _).symm

end Mor

section Instances

variable (m : M) (a b : A)

instance isIso_firstF : IsIso (Hom.fibre (W.firstF m a b)) :=
  isIso_familyMor W.firstIso ((m, a), b)

instance isIso_productF : IsIso (Hom.fibre (W.productF m a b)) :=
  isIso_familyMor W.productIso ((m, a), b)

instance isIso_discsF : IsIso (Hom.fibre (W.discsF m a b)) :=
  isIso_familyMor W.discsIso ((m, a), b)

instance isIso_attachF : IsIso (Hom.fibre (W.attachF m a)) :=
  isIso_familyMor W.attachIso (m, a)

end Instances

/-- Attaching is acting, naturally in the pair. -/
def intoNatIso : eM.prod eA ⋙ N.pair.value ⋙ F.app N.attach ≅ actPair A M ⋙ eM :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight W.coord (F.app N.attach) ≪≫
    W.attachIso

theorem intoNatIso_app (m : M) (a : A) : W.intoNatIso.app (m, a) = W.intoIso m a := by
  ext
  exact Category.id_comp _

/-- Attaching is acting, naturally in the object. -/
theorem intoIso_natural {m m' : M} (f : m ⟶ m') (a : A) :
    (N.act.obj (eA.obj a)).map (eM.map f) ≫ (W.intoIso m' a).hom =
      (W.intoIso m a).hom ≫ eM.map (f ⊵ᵣ a) := by
  have h := W.intoNatIso.hom.naturality
    (X := (m, a)) (Y := (m', a)) (show (m, a) ⟶ (m', a) from (f, 𝟙 a))
  rw [← W.intoNatIso_app m a, ← W.intoNatIso_app m' a]
  refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) ?_))
  · refine congrArg (· ≫ _) (congrArg (fun g => (F.app N.attach).map (N.pair.value.map g)) ?_)
    exact Prod.ext rfl (eA.map_id a).symm
  · refine congrArg eM.map ?_
    change f ⊵ᵣ a ≫ m' ⊴ᵣ 𝟙 a = f ⊵ᵣ a
    rw [actionHomRight_id, Category.comp_id]

/-- Attaching is acting, naturally in the disc. -/
theorem intoIso_natural_disc (m : M) {a a' : A} (h : a ⟶ a') :
    (N.act.map (eA.map h)).app (eM.obj m) ≫ (W.intoIso m a').hom =
      (W.intoIso m a).hom ≫ eM.map (m ⊴ᵣ h) := by
  have H := W.intoNatIso.hom.naturality
    (X := (m, a)) (Y := (m, a')) (show (m, a) ⟶ (m, a') from (𝟙 m, h))
  rw [← W.intoNatIso_app m a, ← W.intoNatIso_app m a']
  refine Eq.trans ?_ (H.trans (congrArg (_ ≫ ·) ?_))
  · refine congrArg (· ≫ _) (congrArg (fun g => (F.app N.attach).map (N.pair.value.map g)) ?_)
    exact Prod.ext (eM.map_id m).symm rfl
  · refine congrArg eM.map ?_
    change 𝟙 m ⊵ᵣ a ≫ m ⊴ᵣ h = m ⊴ᵣ h
    rw [id_actionHomLeft, Category.id_comp]

variable (m : M) (a b : A)

/-- The values at the object beside two discs, without the last, as pairs. -/
def toInit : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    N.pair.pt (eM.obj m) (eA.obj a) :=
  N.pair.toPair _ _ (W.productF m a b ≫ W.toPt m (a ⊗ b) ≫ N.pair.proj₁ _ _)
    (W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₁ _ _) N.twice.fst
    (show N.twice.fst ≫ N.pair.fst = N.product ≫ 𝟙 _ ≫ N.pair.fst by
      rw [Category.id_comp, N.product_fst])
    (show N.twice.fst ≫ N.pair.snd = N.discs ≫ 𝟙 _ ≫ D.pair.fst by
      rw [Category.id_comp, N.discs_fst])

@[reassoc]
theorem toInit_proj₁ : W.toInit m a b ≫ N.pair.proj₁ (eM.obj m) (eA.obj a) =
    W.productF m a b ≫ W.toPt m (a ⊗ b) ≫ N.pair.proj₁ _ _ :=
  N.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem toInit_proj₂ : W.toInit m a b ≫ N.pair.proj₂ (eM.obj m) (eA.obj a) =
    W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₁ _ _ :=
  N.pair.toPair_proj₂ _ _ _ _ _ _ _

/-- The values at two discs beside the object, as pairs of pairs. -/
def toTwice : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    N.twicePt (eM.obj m) (eA.obj a) (eA.obj b) :=
  N.twice.toPair _ _ (W.toInit m a b) (W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₂ _ _)
    (𝟙 N.withTwo.1) (Category.id_comp _)
    (show 𝟙 N.withTwo.1 ≫ N.twice.snd = N.discs ≫ 𝟙 _ ≫ D.pair.snd by
      rw [Category.id_comp, Category.id_comp, N.discs_snd])

instance isIso_toTwice : IsIso (Hom.fibre (W.toTwice m a b)) :=
  have : IsIso (Hom.fibre (W.toPt m (a ⊗ b) ≫ N.pair.proj₁ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.toDiscs a b ≫ D.pair.proj₁ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.toDiscs a b ≫ D.pair.proj₂ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.productF m a b ≫ W.toPt m (a ⊗ b) ≫ N.pair.proj₁ _ _)) :=
    isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₁ _ _)) :=
    isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₂ _ _)) :=
    isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.toInit m a b)) := N.pair.isIso_toPair _ _ _ _ _ _ _
  N.twice.isIso_toPair _ _ _ _ _ _ _

@[reassoc]
theorem toTwice_initPart :
    W.toTwice m a b ≫ N.initPart (eM.obj m) (eA.obj a) (eA.obj b) = W.toInit m a b :=
  N.twice.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem toTwice_proj₂ :
    W.toTwice m a b ≫ N.twice.proj₂ (N.pair.value.obj (eM.obj m, eA.obj a)) (eA.obj b) =
      W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₂ _ _ :=
  N.twice.toPair_proj₂ _ _ _ _ _ _ _

/-- The discs of the pairs of pairs are the discs of the values. -/
theorem toTwice_discsMor :
    W.toTwice m a b ≫ N.discsMor (eM.obj m) (eA.obj a) (eA.obj b) =
      W.discsF m a b ≫ W.toDiscs a b := by
  refine (D.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, discsMor_proj₁, toTwice_initPart_assoc]
    exact (N.pair.toPair_proj₂ _ _ _ _ _ _ _).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, discsMor_proj₂, toTwice_proj₂]
    exact (Category.assoc _ _ _).symm

/-- The product of the pairs of pairs is the product of the values. -/
theorem toTwice_productMor :
    W.toTwice m a b ≫ N.productMor (eM.obj m) (eA.obj a) (eA.obj b) ≫
        N.pair.liftMap (𝟙 (eM.obj m)) (W.mulIso a b).hom =
      W.productF m a b ≫ W.toPt m (a ⊗ b) := by
  refine (N.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, productMor_proj₁_assoc,
      toTwice_initPart_assoc, lift_id]
    refine (congrArg (W.toInit m a b ≫ ·) (Category.comp_id _)).trans ?_
    exact (N.pair.toPair_proj₁ _ _ _ _ _ _ _).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, productMor_proj₂_assoc,
      ← Category.assoc, W.toTwice_discsMor m a b, W.toMul_mulIso a b]
    simp only [Category.assoc]
    rw [lift_comp_lift_assoc, Iso.inv_hom_id_app, lift_id]
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (W.product_snd m a b).symm)

end AttachSite.Model

/-- The loop is that of the model. -/
theorem AttachSite.Model.loop_intoIso {N : AttachSite D} {eA : A ⥤ F.obj D.disc}
    {eM : M ⥤ F.obj N.base} (W : N.Model eA eM) {m : M} {a : A} {e : m ⊙ᵣ a ⟶ m ⊙ᵣ a}
    (h : move (W.attachF m a) N.loopPath ≫ lift (eM.map e) = W.attachF m a) :
    (N.loop (eM.obj m) (eA.obj a)).hom ≫ (W.intoIso m a).hom =
      (W.intoIso m a).hom ≫ eM.map e := by
  have := isIso_move (N.toAct (eM.obj m) (eA.obj a)) N.loopPath
  refine lift_injective_comp (move (N.toAct (eM.obj m) (eA.obj a)) N.loopPath) ?_
  rw [← lift_comp_lift, ← Category.assoc]
  refine (congrArg (· ≫ _) (move_comp_lift_pathCompare (n := N.toAct (eM.obj m) (eA.obj a))
    (n' := N.toAct (eM.obj m) (eA.obj a)) N.loopPath)).trans ?_
  rw [← lift_comp_lift, ← Category.assoc]
  have hmove : move (N.toAct (eM.obj m) (eA.obj a)) N.loopPath ≫ lift (W.intoIso m a).hom =
      lift (W.coord.hom.app (m, a)) ≫ move (W.attachF m a) N.loopPath :=
    move_comp_of_eq (q := N.toAct (eM.obj m) (eA.obj a)) (lift (W.intoIso m a).hom)
      (lift (W.coord.hom.app (m, a))) (m := W.attachF m a) (W.toAct_intoIso m a) N.loopPath
      N.loopPath fun t => (Category.comp_id _).trans (Category.id_comp _).symm
  rw [W.toAct_intoIso m a, hmove, Category.assoc]
  exact congrArg (lift (W.coord.hom.app (m, a)) ≫ ·) h.symm

end FactorizationHomology.Bridge.DiskFunctor

end
