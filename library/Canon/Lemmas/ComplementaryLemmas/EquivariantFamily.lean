/-
Equivariant objects over a set with the action of a group.
-/
import Canon.CategoryTheory.Sites.Descent.Equivariant
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Equivariant families over a set

Let `𝒱` be a category.  The families of objects of `𝒱` over a set form a prestack on sets.  For a
group `K` acting on a set `X`, an equivariant object of this prestack on `X` is a functor from the
action groupoid of `X` to `𝒱` (`equivalence`).  If the action is transitive, it is a representation
in `𝒱` of the stabilizer of a point (`stabilizerEquivalence`).

So the isomorphisms of an equivariant object carry more than the family does.  For the group with
two elements acting on a point, the trivial character and the sign have the same family of vector
spaces, and they are not isomorphic (`isEmpty_character_iso`).
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v w u

namespace ComplementaryLemmas.EquivariantFamily

/-- Families of objects of `𝒱` over sets, with inverse image by composition. -/
def familiesFunctor (𝒱 : Type w) [Category.{v} 𝒱] : (Type u)ᵒᵖ ⥤ Cat.{max u v, max u w} where
  obj Y := Cat.of (Y.unop → 𝒱)
  map f := (Pi.comap (fun _ => 𝒱) (fun y => f.unop y)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The prestack on sets of the families of objects of `𝒱`. -/
def families (𝒱 : Type w) [Category.{v} 𝒱] :
    Pseudofunctor (LocallyDiscrete (Type u)ᵒᵖ) Cat.{max u v, max u w} :=
  (familiesFunctor 𝒱).toPseudofunctor'

/-- The action of a group on a set that a module object of the category of sets is. -/
@[instance_reducible]
def mulAction (K : Type u) [GrpObj K] (X : Type u) [ModObj K X] : MulAction K X where
  smul a x := γ[K, X] (a, x)
  one_smul x := ConcreteCategory.congr_hom (CC := fun X ↦ X) (ModObj.one_smul (M := K) X)
    (PUnit.unit, x)
  mul_smul a b x := ConcreteCategory.congr_hom (CC := fun X ↦ X) (ModObj.mul_smul (M := K) X)
    ((a, b), x)

attribute [local instance] mulAction

variable (𝒱 : Type w) [Category.{v} 𝒱] (K : Type u) [GrpObj K] (X : Type u) [ModObj K X]

/-- The action on maps of sets is pointwise. -/
theorem hom_smul_apply {Y : Type u} (g : Y ⟶ K) (x : Y ⟶ X) (y : Y) :
    (g • x) y = g y • x y := by
  rfl

variable {𝒱 K X}

/-- The map from the fibre of an equivariant family at `x` to the one at `a • x`. -/
def toHom (D : (families 𝒱).EquivariantObject K X) (a : K) (x x' : X) (h : a • x = x') :
    (show X → 𝒱 from D.obj) x ⟶ (show X → 𝒱 from D.obj) x' :=
  D.hom (Y := PUnit) (↾fun _ => a) (↾fun _ => x) (↾fun _ => x') (by ext; exact h) PUnit.unit

/-- The inverse image of a map of families is its composition with the map of sets. -/
theorem pullHom_apply {X₁ X₂ Y Y' : Type u} {M₁ : X₁ → 𝒱} {M₂ : X₂ → 𝒱}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (((families 𝒱).map f₁.op.toLoc).toFunctor.obj M₁ : (families 𝒱).obj (.mk (op Y))) ⟶
      ((families 𝒱).map f₂.op.toLoc).toFunctor.obj M₂) (g : Y' ⟶ Y) (y : Y') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ g (g ≫ f₁) (g ≫ f₂) rfl rfl y = φ (g y) := by
  have h {X : Type u} (f : Y ⟶ X) := (families 𝒱).mapComp'_eq_mapComp f.op.toLoc g.op.toLoc
  have e : Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ g (g ≫ f₁) (g ≫ f₂) rfl rfl =
      ((families 𝒱).mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app M₁ ≫
        ((families 𝒱).map g.op.toLoc).toFunctor.map φ ≫
          ((families 𝒱).mapComp f₂.op.toLoc g.op.toLoc).inv.toNatTrans.app M₂ := by
    rw [← h, ← h]
    rfl
  rw [e]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The isomorphisms of an equivariant family are determined by their values at the points. -/
theorem hom_apply (D : (families 𝒱).EquivariantObject K X) {Y : Type u} (g : Y ⟶ K)
    (x x' : Y ⟶ X) (h : g • x = x') (y : Y) :
    D.hom g x x' h y = toHom D (g y) (x y) (x' y) (by rw [← h]; rfl) := by
  have := D.pullHom_hom (↾fun _ : PUnit.{u + 1} => y) g x x' h (↾fun _ => g y) (↾fun _ => x y)
    (↾fun _ => x' y) rfl rfl rfl (by rw [← h]; rfl)
  exact (pullHom_apply _ _ _).symm.trans (congr_fun this PUnit.unit)

/-- An equivariant family as a functor on the action groupoid. -/
def toFunctor (D : (families 𝒱).EquivariantObject K X) : ActionCategory K X ⥤ 𝒱 where
  obj p := (show X → 𝒱 from D.obj) p.back
  map {p q} f := toHom D f.1 p.back q.back f.2
  map_id p := congr_fun (D.hom_one (↾fun _ : PUnit.{u + 1} => p.back) (one_smul _ _)) PUnit.unit
  map_comp {p q r} f g := (congr_fun (D.hom_comp (Y := PUnit.{u + 1}) (↾fun _ => f.1)
    (↾fun _ => g.1) (↾fun _ => p.back) (↾fun _ => q.back) (↾fun _ => r.back)
    (by ext; exact f.2) (by ext; exact g.2) (by ext; exact (f ≫ g).2)) PUnit.unit).symm

/-- A functor on the action groupoid as an equivariant family. -/
def ofFunctor (Φ : ActionCategory K X ⥤ 𝒱) : (families 𝒱).EquivariantObject K X where
  obj := fun x : X => Φ.obj (x : ActionCategory K X)
  hom _ g x x' h := fun y => Φ.map (X := (x y : ActionCategory K X))
    (Y := (x' y : ActionCategory K X)) ⟨g y, by rw [← h]; rfl⟩
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    subst_vars
    exact funext fun y => pullHom_apply _ _ y
  hom_one _ x _ := funext fun y => Φ.map_id (x y : ActionCategory K X)
  hom_comp _ _ _ _ _ _ _ _ _ := funext fun y => (Φ.map_comp _ _).symm

/-- An equivariant family is the one of its functor on the action groupoid. -/
def unitIso (D : (families 𝒱).EquivariantObject K X) : D ≅ ofFunctor (toFunctor D) where
  hom :=
    { hom := fun x : X => 𝟙 ((show X → 𝒱 from D.obj) x)
      comm _ g x x' h := funext fun y => (Category.id_comp _).trans
        ((hom_apply D g x x' h y).symm.trans (Category.comp_id _).symm) }
  inv :=
    { hom := fun x : X => 𝟙 ((show X → 𝒱 from D.obj) x)
      comm _ g x x' h := funext fun y => (Category.id_comp _).trans
        ((hom_apply D g x x' h y).trans (Category.comp_id _).symm) }
  hom_inv_id := Pseudofunctor.EquivariantObject.Hom.ext (funext fun _ => Category.comp_id _)
  inv_hom_id := Pseudofunctor.EquivariantObject.Hom.ext (funext fun _ => Category.comp_id _)

/-- **Equivariant families are functors on the action groupoid.** -/
def equivalence : (families 𝒱).EquivariantObject K X ≌ (ActionCategory K X ⥤ 𝒱) where
  functor :=
    { obj := toFunctor
      map {D E} φ :=
        { app p := (show ∀ x : X, (show X → 𝒱 from D.obj) x ⟶ (show X → 𝒱 from E.obj) x from
            Pseudofunctor.EquivariantObject.Hom.hom φ) p.back
          naturality p q f := (congr_fun (Pseudofunctor.EquivariantObject.Hom.comm φ
            (Y := PUnit.{u + 1}) (↾fun _ => f.1) (↾fun _ => p.back) (↾fun _ => q.back)
            (by ext; exact f.2)) PUnit.unit).symm } }
  inverse :=
    { obj := ofFunctor
      map {Φ Ψ} α :=
        { hom := fun x : X => α.app (x : ActionCategory K X)
          comm _ _ _ _ _ := funext fun y => (α.naturality _).symm } }
  unitIso := NatIso.ofComponents unitIso fun _ => Pseudofunctor.EquivariantObject.Hom.ext
    (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun Φ => NatIso.ofComponents (fun p => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) fun _ => NatTrans.ext
      (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := NatTrans.ext (funext fun _ => Category.comp_id _)

/-- The stabilizer of a point, mapped to the action groupoid. -/
def stabilizerFunctor (x : X) :
    SingleObj (MulAction.stabilizerSubmonoid K x) ⥤ ActionCategory K X where
  obj _ := ActionCategory.objEquiv K X x
  map a := ⟨a.1, a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Over an orbit, the stabilizer of a point is equivalent to the action groupoid. -/
theorem isEquivalence_stabilizerFunctor (x : X) [MulAction.IsPretransitive K X] :
    (stabilizerFunctor x : _ ⥤ ActionCategory K X).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congr_arg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨a, h⟩ := MulAction.exists_smul_eq K x y.back
    have h' : a⁻¹ • y.back = x := by rw [← h, smul_smul, inv_mul_cancel, one_smul]
    exact ⟨SingleObj.star _, ⟨{
      hom := ⟨a, h⟩
      inv := ⟨a⁻¹, h'⟩
      hom_inv_id := Subtype.ext (inv_mul_cancel a)
      inv_hom_id := Subtype.ext (mul_inv_cancel a) }⟩⟩⟩

variable (𝒱) in
/-- **Equivariant families over an orbit are representations of the stabilizer.** -/
def stabilizerEquivalence (x : X) [MulAction.IsPretransitive K X] :
    (families 𝒱).EquivariantObject K X ≌ Action 𝒱 (MulAction.stabilizerSubmonoid K x) :=
  haveI := isEquivalence_stabilizerFunctor (K := K) x
  (equivalence.trans (stabilizerFunctor x).asEquivalence.symm.congrLeft).trans
    (Action.functorCategoryEquivalence 𝒱 _).symm

section Sign

/-- The group with two elements, as a group object of the category of sets. -/
abbrev signs : Grp Type := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of ℤˣ)

attribute [local instance] ModObj.trivialAction

/-- A rational vector space of dimension one with the signs acting by a character. -/
def character (χ : ℤˣ →* ℚ) : (families (ModuleCat.{0} ℚ)).EquivariantObject signs.X PUnit.{1} :=
  ofFunctor
    { obj _ := ModuleCat.of ℚ ℚ
      map a := ModuleCat.ofHom (χ a.1 • LinearMap.id)
      map_id _ := ModuleCat.hom_ext (LinearMap.ext fun v =>
        (congr_arg (· * v) (map_one χ)).trans (one_mul v))
      map_comp a b := ModuleCat.hom_ext (LinearMap.ext fun v =>
        (congr_arg (· * v) (map_mul χ (show ℤˣ from b.1) (show ℤˣ from a.1))).trans
          (mul_assoc _ _ v)) }

/-- The family does not determine the equivariant family: the trivial character and the sign have
the same family, and they are not isomorphic. -/
theorem isEmpty_character_iso :
    IsEmpty (character 1 ≅ character ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))) := by
  refine ⟨fun e => ?_⟩
  let φ : PUnit.{1} → (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :=
    Pseudofunctor.EquivariantObject.Hom.hom e.hom
  let ψ : PUnit.{1} → (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :=
    Pseudofunctor.EquivariantObject.Hom.hom e.inv
  have h := congr_fun (Pseudofunctor.EquivariantObject.Hom.comm e.hom (Y := PUnit.{1})
    (↾fun _ => (-1 : ℤˣ)) (𝟙 _) (𝟙 _) (toUnit_unique _ _)) PUnit.unit
  have h1 : (φ PUnit.unit).hom ((1 : ℚ) * 1) = ((-1 : ℤˣ) : ℤ) * (φ PUnit.unit).hom 1 :=
    congr_arg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom 1) h.symm
  have h2 : (ψ PUnit.unit).hom ((φ PUnit.unit).hom 1) = 1 :=
    congr_arg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom 1)
      (congr_fun (congr_arg Pseudofunctor.EquivariantObject.Hom.hom e.hom_inv_id) PUnit.unit)
  have h3 : (φ PUnit.unit).hom 1 = 0 := by
    rw [mul_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
    exact self_eq_neg.mp h1
  rw [h3, map_zero] at h2
  exact zero_ne_one h2

end Sign

end ComplementaryLemmas.EquivariantFamily
