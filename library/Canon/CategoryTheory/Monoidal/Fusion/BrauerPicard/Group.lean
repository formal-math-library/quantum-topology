import Canon.CategoryTheory.Monoidal.Braided.AbelianCohomology
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Data.Finsupp.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.SetTheory.Cardinal.Finite


universe w v u v₂ u₂

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction Functor.LaxMonoidal

section Picard

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Limits.HasCoequalizers C]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)]

def _root_.Bimod.IsInvertible {S : Mon C} (M : Bimod S S) : Prop :=
  ∃ N : Bimod S S, Nonempty (M.tensorBimod N ≅ Bimod.regular S) ∧
    Nonempty (N.tensorBimod M ≅ Bimod.regular S)

attribute [local instance] Bimod.monBicategory

def _root_.Bimod.isInvertible (S : Mon C) : ObjectProperty (EndMonoidal S) :=
  fun M => Bimod.IsInvertible (S := S) M

instance _root_.Bimod.isInvertible_isMonoidal (S : Mon C) : (Bimod.isInvertible S).IsMonoidal where
  prop_unit := ⟨Bimod.regular S, ⟨Bimod.leftUnitorBimod _⟩, ⟨Bimod.leftUnitorBimod _⟩⟩
  prop_tensor M M' hM hM' := by
    obtain ⟨N, ⟨e₁⟩, ⟨e₂⟩⟩ := hM
    obtain ⟨N', ⟨e₁'⟩, ⟨e₂'⟩⟩ := hM'
    let m : EndMonoidal S := M
    let m' : EndMonoidal S := M'
    let n : EndMonoidal S := N
    let n' : EndMonoidal S := N'
    have e₁ : m ⊗ n ≅ 𝟙_ (EndMonoidal S) := e₁
    have e₂ : n ⊗ m ≅ 𝟙_ (EndMonoidal S) := e₂
    have e₁' : m' ⊗ n' ≅ 𝟙_ (EndMonoidal S) := e₁'
    have e₂' : n' ⊗ m' ≅ 𝟙_ (EndMonoidal S) := e₂'
    let p : EndMonoidal S := n' ⊗ n
    exact ⟨p,
      ⟨α_ m m' (n' ⊗ n) ≪≫ whiskerLeftIso m ((α_ m' n' n).symm ≪≫ whiskerRightIso e₁' n ≪≫
        λ_ n) ≪≫ e₁⟩,
      ⟨α_ n' n (m ⊗ m') ≪≫ whiskerLeftIso n' ((α_ n m m').symm ≪≫ whiskerRightIso e₂ m' ≪≫
        λ_ m') ≪≫ e₂'⟩⟩

noncomputable abbrev _root_.Bimod.PicardGroupoid (S : Mon C) : Type _ :=
  Core (Bimod.isInvertible S).FullSubcategory

end Picard

section Centre

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory D] (M : Type*) [Category M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleAction C D M]

structure BimoduleAction.CenterTransport where
  functor : Center C ⥤ Center D
  iso (z : Center C) (m : M) : z.1 ⊙ₗ m ≅ m ⊙ᵣ (functor.obj z).1
  naturality_left {z z' : Center C} (f : z ⟶ z') (m : M) :
    f.f ⊵ₗ m ≫ (iso z' m).hom = (iso z m).hom ≫ m ⊴ᵣ (functor.map f).f
  naturality_right (z : Center C) {m m' : M} (g : m ⟶ m') :
    z.1 ⊴ₗ g ≫ (iso z m').hom = (iso z m).hom ≫ g ⊵ᵣ (functor.obj z).1
  iso_left (z : Center C) (c : C) (m : M) :
    (αₗ z.1 c m).inv ≫ (z.2.β c).hom ⊵ₗ m ≫ (αₗ c z.1 m).hom ≫ c ⊴ₗ (iso z m).hom =
      (iso z (c ⊙ₗ m)).hom ≫ (middleAssoc c m (functor.obj z).1).hom
  iso_right (z : Center C) (m : M) (d : D) :
    (middleAssoc z.1 m d).inv ≫ (iso z m).hom ⊵ᵣ d ≫ (αᵣ m (functor.obj z).1 d).inv ≫
      m ⊴ᵣ ((functor.obj z).2.β d).hom ≫ (αᵣ m d (functor.obj z).1).hom = (iso z (m ⊙ᵣ d)).hom

end Centre

section CentreLinear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

structure BimoduleAction.CenterAutoequivalence (N : PicardObj.{w, v, u, v₂, u₂} k C) extends
    BimoduleAction.CenterTransport C C N.carrier where
  [braided : functor.Braided]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [isEquivalence : functor.IsEquivalence]
  iso_tensor (z z' : Center C) (m : N.carrier) :
    (iso (z ⊗ z') m).hom = (αₗ z.1 z'.1 m).hom ≫ z.1 ⊴ₗ (iso z' m).hom ≫
      (middleAssoc z.1 m (functor.obj z').1).inv ≫ (iso z m).hom ⊵ᵣ (functor.obj z').1 ≫
      (αᵣ m (functor.obj z).1 (functor.obj z').1).inv ≫ m ⊴ᵣ (μ functor z z').f
  iso_unit (m : N.carrier) :
    (iso (𝟙_ (Center C)) m).hom = (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ (ε functor).f

attribute [instance] BimoduleAction.CenterAutoequivalence.braided
  BimoduleAction.CenterAutoequivalence.additive BimoduleAction.CenterAutoequivalence.linear
  BimoduleAction.CenterAutoequivalence.isEquivalence

set_option linter.checkUnivs false in
structure Center.BimoduleRealization (α : BraidedEquivalenceGroupoid k (Center C) (Center C)) where
  carrier : PicardObj.{w, v, u, v₂, u₂} k C
  transport : BimoduleAction.CenterAutoequivalence k C carrier
  iso : transport.functor ≅ α.of.obj.toFunctor
  isMonoidal : NatTrans.IsMonoidal iso.hom

end CentreLinear

section Alpha

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {M : Type u₂}
  [Category.{v₂} M] [MonoidalLeftAction B M]

def MonoidalLeftAction.alphaPlusLineator (b c : B) (m : M) : c ⊙ₗ b ⊙ₗ m ≅ b ⊙ₗ c ⊙ₗ m :=
  (αₗ c b m).symm ≪≫ ((curriedAction B M).flip.obj m).mapIso (β_ b c).symm ≪≫ αₗ b c m

def MonoidalLeftAction.alphaMinusLineator (b c : B) (m : M) : c ⊙ₗ b ⊙ₗ m ≅ b ⊙ₗ c ⊙ₗ m :=
  (αₗ c b m).symm ≪≫ ((curriedAction B M).flip.obj m).mapIso (β_ c b) ≪≫ αₗ b c m

variable (B M) in
def MonoidalLeftAction.alphaPlus : B ⥤ LeftModuleEndofunctor B M where
  obj b := { toFunctor := actionLeft M b
             leftLinear := hPlusLeftLinear b }
  map {b b'} f := ⟨(curriedAction B M).map f, fun c m => by
    change c ⊴ₗ f ⊵ₗ m ≫ (αₗ c b' m).inv ≫ (β_ b' c).inv ⊵ₗ m ≫ (αₗ b' c m).hom =
      ((αₗ c b m).inv ≫ (β_ b c).inv ⊵ₗ m ≫ (αₗ b c m).hom) ≫ f ⊵ₗ (c ⊙ₗ m)
    have h : c ⊴ₗ f ⊵ₗ m ≫ (αₗ c b' m).inv = (αₗ c b m).inv ≫ (c ◁ f) ⊵ₗ m := by
      simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      BraidedCategory.braiding_inv_naturality_right]
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      MonoidalLeftAction.actionHomLeft_action, Iso.hom_inv_id_assoc]⟩
  map_id _ := LeftModuleEndofunctor.hom_ext ((curriedAction B M).map_id _)
  map_comp _ _ := LeftModuleEndofunctor.hom_ext ((curriedAction B M).map_comp _ _)

variable (B M) in
def MonoidalLeftAction.alphaMinus : B ⥤ LeftModuleEndofunctor B M where
  obj b := { toFunctor := actionLeft M b
             leftLinear := hMinusLeftLinear b }
  map {b b'} f := ⟨(curriedAction B M).map f, fun c m => by
    change c ⊴ₗ f ⊵ₗ m ≫ (αₗ c b' m).inv ≫ (β_ c b').hom ⊵ₗ m ≫ (αₗ b' c m).hom =
      ((αₗ c b m).inv ≫ (β_ c b).hom ⊵ₗ m ≫ (αₗ b c m).hom) ≫ f ⊵ₗ (c ⊙ₗ m)
    have h : c ⊴ₗ f ⊵ₗ m ≫ (αₗ c b' m).inv = (αₗ c b m).inv ≫ (c ◁ f) ⊵ₗ m := by
      simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      BraidedCategory.braiding_naturality_right]
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      MonoidalLeftAction.actionHomLeft_action, Iso.hom_inv_id_assoc]⟩
  map_id _ := LeftModuleEndofunctor.hom_ext ((curriedAction B M).map_id _)
  map_comp _ _ := LeftModuleEndofunctor.hom_ext ((curriedAction B M).map_comp _ _)

variable (B M) in
structure MonoidalLeftAction.AlphaTwist where
  θ : B ⥤ B
  [monoidal : θ.Monoidal]
  e (b : B) (m : M) : b ⊙ₗ m ≅ θ.obj b ⊙ₗ m
  naturality_left {b b' : B} (f : b ⟶ b') (m : M) :
    f ⊵ₗ m ≫ (e b' m).hom = (e b m).hom ≫ θ.map f ⊵ₗ m
  naturality_right (b : B) {m m' : M} (g : m ⟶ m') :
    b ⊴ₗ g ≫ (e b m').hom = (e b m).hom ≫ θ.obj b ⊴ₗ g
  compat (b c : B) (m : M) : (alphaPlusLineator b c m).hom ≫ (e b (c ⊙ₗ m)).hom =
    c ⊴ₗ (e b m).hom ≫ (alphaMinusLineator (θ.obj b) c m).hom
  e_tensor (b b' : B) (m : M) :
    (e (b ⊗ b') m).hom = (αₗ b b' m).hom ≫ b ⊴ₗ (e b' m).hom ≫ (e b (θ.obj b' ⊙ₗ m)).hom ≫
      (αₗ (θ.obj b) (θ.obj b') m).inv ≫ (μ θ b b') ⊵ₗ m
  e_unit (m : M) : (e (𝟙_ B) m).hom = (ε θ) ⊵ₗ m

attribute [instance] MonoidalLeftAction.AlphaTwist.monoidal

end Alpha

def Bicategory.GrayMonoid.conjugation {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    (A : Bicategory.GrayMonoid B) (X Y : B)
    (e : Bicategory.Equivalence (A.tensorObj X (A.tensorObj A.tensorUnit Y)) A.tensorUnit)
    (_e' : Bicategory.Equivalence (A.tensorObj Y X) A.tensorUnit) :
    (A.tensorUnit ⟶ A.tensorUnit) ⥤ (A.tensorUnit ⟶ A.tensorUnit) :=
  A.rightTensor Y ⋙ A.leftTensor X ⋙ (Bicategory.precomposing _ _ _).obj e.inv ⋙
    (Bicategory.postcomposing _ _ _).obj e.hom

structure NormalizedTwoCocycle (H : Type*) [Monoid H] (M : Type*) [CommGroup M] where
  toFun : H → H → M
  cocycle (a b c : H) : toFun (a * b) c * toFun a b = toFun b c * toFun a (b * c)
  one_left (a : H) : toFun 1 a = 1
  one_right (a : H) : toFun a 1 = 1

variable (k : Type u) [Field k] {H : Type*} [Monoid H]

def TwistedVec (_φ : NormalizedTwoCocycle H kˣ) : Type (u + 1) := FGModuleCat.{u} k

variable {k} (φ : NormalizedTwoCocycle H kˣ)

instance : Category (TwistedVec k φ) := inferInstanceAs (Category (FGModuleCat.{u} k))
instance : Preadditive (TwistedVec k φ) := inferInstanceAs (Preadditive (FGModuleCat.{u} k))
instance : Linear k (TwistedVec k φ) := inferInstanceAs (Linear k (FGModuleCat.{u} k))

instance : MonoidalLeftAction (Discrete H) (TwistedVec k φ) where
  actionObj _ V := V
  actionHomLeft _ V := 𝟙 V
  actionHomRight _ _ _ g := g
  actionAssocIso a b V :=
    { hom := (φ.toFun a.as b.as : k) • 𝟙 V
      inv := (((φ.toFun a.as b.as)⁻¹ : kˣ) : k) • 𝟙 V
      hom_inv_id := by
        simp only [Units.val_inv_eq_inv_val, Linear.comp_smul, Category.comp_id, smul_smul, ne_eq,
          Units.ne_zero, not_false_eq_true, inv_mul_cancel₀, one_smul]
      inv_hom_id := by
        simp only [Units.val_inv_eq_inv_val, Linear.comp_smul, Category.comp_id, smul_smul, ne_eq,
          Units.ne_zero, not_false_eq_true, mul_inv_cancel₀, one_smul] }
  actionUnitIso V := Iso.refl V
  actionAssocIso_hom_naturality f g _ := by
    simp only [Category.id_comp, Linear.comp_smul, Category.comp_id, Discrete.eq_of_hom f,
      Discrete.eq_of_hom g, Linear.smul_comp]
  whiskerLeft_actionHomLeft _ _ _ f _ := by
    simp only [Discrete.eq_of_hom f, Units.val_inv_eq_inv_val, Linear.comp_smul, Category.comp_id,
      smul_smul, ne_eq,
      Units.ne_zero, not_false_eq_true, inv_mul_cancel₀, one_smul]
  whiskerRight_actionHomLeft _ f _ := by
    simp only [Discrete.eq_of_hom f, Units.val_inv_eq_inv_val, Linear.comp_smul, Category.comp_id,
      smul_smul, ne_eq,
      Units.ne_zero, not_false_eq_true, inv_mul_cancel₀, one_smul]
  associator_actionHom := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ V
    change 𝟙 V ≫ ((φ.toFun a (b * c) : k) • 𝟙 V) ≫ ((φ.toFun b c : k) • 𝟙 V) =
      ((φ.toFun (a * b) c : k) • 𝟙 V) ≫ ((φ.toFun a b : k) • 𝟙 V)
    have h := congrArg Units.val (φ.cocycle a b c)
    simp only [Units.val_mul] at h
    simp only [Category.id_comp, Linear.smul_comp, Linear.comp_smul, smul_smul]
    congr 1
    first | linear_combination h | linear_combination -h
  leftUnitor_actionHom := by
    rintro ⟨a⟩ V
    simp only [Discrete.monoidal_tensorUnit_as, φ.one_left, Units.val_one, one_smul, Iso.refl_hom,
      Category.comp_id]
  rightUnitor_actionHom := by
    rintro ⟨a⟩ V
    simp only [Discrete.monoidal_tensorUnit_as, φ.one_right, Units.val_one, one_smul, Iso.refl_hom,
      Category.comp_id]

namespace LagHyp

variable (k) (A : Type*) [AddCommGroup A]

abbrev Hyperbolic [IsAlgClosed k] [CharZero k] [Finite A] : Type _ := A × Additive (AddChar A kˣ)

def form [IsAlgClosed k] [CharZero k] [Finite A] (x : Hyperbolic k A) : kˣ := x.2.toMul x.1

variable {k A} [IsAlgClosed k] [CharZero k] [Finite A] {B : Type*} [AddCommGroup B] [Finite B]

def IsLagrangian (L : AddSubgroup (Hyperbolic k A × Hyperbolic k B)) : Prop :=
  (∀ x ∈ L, form k A x.1 = form k B x.2) ∧
    Nat.card L ^ 2 = Nat.card (Hyperbolic k A × Hyperbolic k B)

abbrev Hom : Type _ := {L : AddSubgroup (Hyperbolic k A × Hyperbolic k B) // IsLagrangian L} →₀ ℕ

def relComp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (L : AddSubgroup (X × Y)) (M : AddSubgroup (Y × Z)) : AddSubgroup (X × Z) where
  carrier := {p | ∃ y, (p.1, y) ∈ L ∧ (y, p.2) ∈ M}
  zero_mem' := ⟨0, L.zero_mem, M.zero_mem⟩
  add_mem' := fun ⟨y, h, h'⟩ ⟨y', g, g'⟩ => ⟨y + y', L.add_mem h g, M.add_mem h' g'⟩
  neg_mem' := fun ⟨y, h, h'⟩ => ⟨-y, L.neg_mem h, M.neg_mem h'⟩

noncomputable def compMultiplicity {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (L : AddSubgroup (X × Y)) (M : AddSubgroup (Y × Z)) : ℕ :=
  Nat.card {y : Y // ((0 : X), y) ∈ L ∧ (y, (0 : Z)) ∈ M}

@[simp] lemma mem_relComp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (L : AddSubgroup (X × Y)) (M : AddSubgroup (Y × Z)) (p : X × Z) :
    p ∈ relComp L M ↔ ∃ y, (p.1, y) ∈ L ∧ (y, p.2) ∈ M := Iff.rfl

variable (k) in
def ofSkewPair (H : AddSubgroup (A × B)) (ψ : AddChar H (AddChar H kˣ)) :
    AddSubgroup (Hyperbolic k A × Hyperbolic k B) where
  carrier := {x | ∃ h : (x.1.1, x.2.1) ∈ H,
    ∀ y : H, x.1.2.toMul y.1.1 * (x.2.2.toMul y.1.2)⁻¹ = ψ ⟨_, h⟩ y}
  zero_mem' := ⟨H.zero_mem, fun y => by
    show _ = ψ 0 y
    simp only [Prod.fst_zero, Prod.snd_zero, toMul_zero, AddChar.one_apply, inv_one, mul_one,
      AddChar.map_zero_eq_one]⟩
  add_mem' := fun {x x'} ⟨h, hx⟩ ⟨h', hx'⟩ => ⟨H.add_mem h h', fun y => by
    show _ = ψ (⟨_, h⟩ + ⟨_, h'⟩) y
    rw [AddChar.map_add_eq_mul, AddChar.mul_apply, ← hx y, ← hx' y]
    simp only [Prod.fst_add, Prod.snd_add, toMul_add, AddChar.mul_apply, mul_inv]
    ac_rfl⟩
  neg_mem' := fun {x} ⟨h, hx⟩ => ⟨H.neg_mem h, fun y => by
    have hψ : ψ (-⟨_, h⟩) = (ψ ⟨_, h⟩)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])
    show _ = ψ (-⟨_, h⟩) y
    rw [hψ, AddChar.inv_apply', ← hx y]
    simp only [Prod.fst_neg, Prod.snd_neg, toMul_neg, AddChar.inv_apply', mul_inv, inv_inv]⟩

end LagHyp

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

noncomputable abbrev TensorAut.rep (F : TensorAut D) : LaxMonoidalFunctor D D :=
  ((fromSkeleton (LaxMonoidalFunctor.isStrong D).FullSubcategory).obj F.1).obj

noncomputable abbrev Center.InvGroup.centralRep (z : Center.InvGroup D) : Center D :=
  (fromSkeleton (Center D)).obj z.1

structure Center.OuterAction where
  act : OuterTensorAut D →* MulAut (Center.InvGroup D)
  iso (F : TensorAut D) (z : Center.InvGroup D) :
    (Center.InvGroup.centralRep D (act (TensorAut.toOuter D F) z)).1 ≅
      (TensorAut.rep D F).obj (Center.InvGroup.centralRep D z).1
  braiding (F : TensorAut D) (z : Center.InvGroup D) (Y : D) :
    ((Center.InvGroup.centralRep D (act (TensorAut.toOuter D F) z)).2.β
        ((TensorAut.rep D F).obj Y)).hom ≫ (TensorAut.rep D F).obj Y ◁ (iso F z).hom ≫
      μ (TensorAut.rep D F).toFunctor Y (Center.InvGroup.centralRep D z).1 =
    (iso F z).hom ▷ (TensorAut.rep D F).obj Y ≫
      μ (TensorAut.rep D F).toFunctor (Center.InvGroup.centralRep D z).1 Y ≫
      (TensorAut.rep D F).map ((Center.InvGroup.centralRep D z).2.β Y).hom

end CategoryTheory
