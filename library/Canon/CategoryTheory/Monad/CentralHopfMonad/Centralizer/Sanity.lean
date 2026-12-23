/-
Tests for centralizers.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer
import Canon.Lemmas.CategoryTheory.CentralMonad.PeriodicMap
import Canon.Lemmas.Hopf.DoubleCenter.FreeCentralizer
import Canon.Lemmas.Hopf.DoubleCenter.FreeStructure
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Mathlib.Algebra.Order.Group.Int
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for centralizers

* The legs of a centralizer are dinatural and universal among dinatural families.
* Their transposes `∂_{V,Y} : V ⊗ Y ⟶ Y ⊗ Z(V)` are natural in `Y`, give the legs back, and make
  morphisms `Z(V) ⟶ W` correspond bijectively to natural families `V ⊗ Y ⟶ Y ⊗ W`; for the
  representations of the group of order two they are `y ⊗ x ↦ ∑ (eⁱ ⊗ x) ⊗ eᵢ y`.
* An ordered group, as a category, is centralizable, and the coend of `v` is `v`; a discrete
  non-abelian group is not centralizable.
* Periodic monotone maps, whose tensor product is not commutative, are centralizable: the coend
  of the translation by one is the translation by two, which is not `Z(𝟙) ⊗ v`.
* The representations of the group algebra of order two over `ℚ` have a centralizer, with `Z(𝟙)`
  of dimension two; the zero cowedge into it is not a coend.
-/

noncomputable section

namespace CategoryTheory.CentralizerSanity

open MonoidalCategory Limits Opposite CentralMonad

universe v u

section Bifunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (Z Z' : Centralizer C)

/-- The universal family is dinatural. -/
theorem ι_dinatural (V : C) {X Y : C} (f : X ⟶ Y) :
    (fᘁ ▷ V) ▷ X ≫ Z.ι V X = ((Yᘁ : C) ⊗ V) ◁ f ≫ Z.ι V Y :=
  Cowedge.condition (Z.cowedge V) f

/-- The coends of two centralizers are isomorphic in exactly one way over the legs. -/
theorem exists_iso_legs (V : C) :
    ∃ e : (Z.cowedge V).pt ≅ (Z'.cowedge V).pt, ∀ X, Z.ι V X ≫ e.hom = Z'.ι V X := by
  obtain ⟨e, he⟩ : ∃ e : (Z.cowedge V).pt ≅ (Z'.cowedge V).pt,
      e = (Z.isColimit V).coconePointUniqueUpToIso (Z'.isColimit V) := ⟨_, rfl⟩
  exact ⟨e, fun X => he ▸
    (Z.isColimit V).comp_coconePointUniqueUpToIso_hom (Z'.isColimit V) (WalkingMultispan.right X)⟩

/-- Every dinatural family factors through the legs, in exactly one way. -/
theorem existsUnique_factor (V W : C) (g : ∀ X : C, ((Xᘁ : C) ⊗ V) ⊗ X ⟶ W)
    (hg : ∀ (X Y : C) (f : X ⟶ Y),
      (fᘁ ▷ V) ▷ X ≫ g X = ((Yᘁ : C) ⊗ V) ◁ f ≫ g Y) :
    ∃! h : (Z.cowedge V).pt ⟶ W, ∀ X, Z.ι V X ≫ h = g X :=
  ⟨Cowedge.IsColimit.desc (Z.isColimit V) g fun X Y f => hg X Y f,
    fun _ => Cowedge.IsColimit.π_desc _ _ _ _,
    fun _ hm => Cowedge.IsColimit.hom_ext (Z.isColimit V) fun X =>
      (hm X).trans (Cowedge.IsColimit.π_desc (Z.isColimit V) g (fun X Y f => hg X Y f) X).symm⟩

end Bifunctor

section Transpose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z : Centralizer C)

/-- The transpose `∂_{V,Y} : V ⊗ Y ⟶ Y ⊗ Z(V)` of a leg. -/
def transpose (V Y : C) : V ⊗ Y ⟶ Y ⊗ (Z.cowedge V).pt :=
  (λ_ (V ⊗ Y)).inv ≫ η_ Y (Yᘁ : C) ▷ (V ⊗ Y) ≫ (α_ Y (Yᘁ : C) (V ⊗ Y)).hom ≫
    Y ◁ ((α_ (Yᘁ : C) V Y).inv ≫ Z.ι V Y)

/-- The transpose is the bent leg. -/
theorem transpose_eq (V Y : C) : transpose Z V Y = bend (Z.leg V) Y := by
  simp [transpose, bend, tensorLeftHomEquiv, Centralizer.leg]

/-- The transposes are natural. -/
theorem transpose_natural (V : C) {X Y : C} (f : X ⟶ Y) :
    V ◁ f ≫ transpose Z V Y = transpose Z V X ≫ f ▷ (Z.cowedge V).pt := by
  rw [transpose_eq, transpose_eq]
  exact bend_natural (Z.isDinatural_leg V) f

/-- An evaluation gives the leg back from its transpose. -/
theorem ι_of_transpose (V Y : C) :
    Z.ι V Y = (α_ (Yᘁ : C) V Y).hom ≫ (Yᘁ : C) ◁ transpose Z V Y ≫
      (α_ (Yᘁ : C) Y _).inv ≫ ε_ Y (Yᘁ : C) ▷ _ ≫ (λ_ _).hom := by
  have h := (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) (Z.cowedge V).pt).symm_apply_apply (Z.leg V Y)
  rw [show tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) _ (Z.leg V Y) = transpose Z V Y from
    (transpose_eq Z V Y).symm] at h
  have h' : (Yᘁ : C) ◁ transpose Z V Y ≫ (α_ (Yᘁ : C) Y _).inv ≫ ε_ Y (Yᘁ : C) ▷ _ ≫
      (λ_ _).hom = Z.leg V Y := h
  rw [h', Centralizer.leg, Iso.hom_inv_id_assoc]

/-- `Hom(Z(V), W)` is in bijection with the natural families `V ⊗ Y ⟶ Y ⊗ W`, by
`r ↦ (Y ⊗ r) ∂_{V,Y}`. -/
theorem existsUnique_of_natural (V : C) {W : C} (d : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ W)
    (hd : ∀ {X Y : C} (f : X ⟶ Y), V ◁ f ≫ d Y = d X ≫ f ▷ W) :
    ∃! r : (Z.cowedge V).pt ⟶ W, ∀ Y, transpose Z V Y ≫ Y ◁ r = d Y :=
  ⟨(Z.conjCoend V).desc₀ d hd,
    fun Y => by rw [transpose_eq]; exact (Z.conjCoend V).u_desc₀ d hd Y,
    fun r hr => (Z.conjCoend V).hom_ext₀ _ _ fun Y => by
      rw [(Z.conjCoend V).u_desc₀ d hd Y, ← hr Y, transpose_eq]⟩

end Transpose

section OrderedGroup

/-- The integers. -/
structure IntObj : Type where
  /-- The integer. -/
  n : ℤ

/-- There is at most one morphism, and one from `a` to `b` if `a ≤ b`. -/
instance intCategory : Category IntObj where
  Hom a b := PLift (a.n ≤ b.n)
  id a := ⟨le_refl a.n⟩
  comp f g := ⟨le_trans f.down g.down⟩

/-- There is at most one morphism. -/
instance (a b : IntObj) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton (PLift _))

/-- The tensor product is the sum. -/
instance intMonoidal : MonoidalCategory IntObj where
  tensorObj a b := ⟨a.n + b.n⟩
  whiskerLeft a _ _ f := ⟨add_le_add (le_refl a.n) f.down⟩
  whiskerRight f b := ⟨add_le_add f.down (le_refl b.n)⟩
  tensorHom f g := ⟨add_le_add f.down g.down⟩
  tensorUnit := ⟨0⟩
  associator a b c :=
    { hom := ⟨(add_assoc a.n b.n c.n).le⟩
      inv := ⟨(add_assoc a.n b.n c.n).ge⟩ }
  leftUnitor a := { hom := ⟨(zero_add a.n).le⟩, inv := ⟨(zero_add a.n).ge⟩ }
  rightUnitor a := { hom := ⟨(add_zero a.n).le⟩, inv := ⟨(add_zero a.n).ge⟩ }

/-- The dual of `a` is `-a`. -/
instance intRigid : RightRigidCategory IntObj where
  rightDual a :=
    { rightDual := ⟨-a.n⟩
      exact :=
        { coevaluation' := ⟨(add_neg_cancel a.n).ge⟩
          evaluation' := ⟨(neg_add_cancel a.n).le⟩ } }

/-- The ordered group is centralizable: the coend of `v` is `v`. -/
def intCentralizer : Centralizer IntObj where
  cowedge v := Cowedge.mk (F := conjBifunctor v) v (fun a => ⟨by
    show -a.n + v.n + a.n ≤ v.n
    omega⟩) fun _ _ _ => Subsingleton.elim _ _
  isColimit v := Multicofork.IsColimit.mk _
    (fun s => ⟨by
      have h : -(0 : ℤ) + v.n + 0 ≤ s.pt.n := (Multicofork.π s (𝟙_ IntObj)).down
      show v.n ≤ s.pt.n
      omega⟩)
    (fun _ _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _

/-- The ordered group is centralizable, though no object is above all the others: a coend over
the conjugates stays bounded. -/
theorem nonempty_centralizer_int : Nonempty (Centralizer IntObj) :=
  ⟨intCentralizer⟩

/-- For every centralizer of the ordered group the coend of `v` is `v`. -/
theorem int_coend (Z : Centralizer IntObj) (v : IntObj) : (Z.cowedge v).pt = v := by
  obtain ⟨e, -⟩ := exists_iso_legs Z intCentralizer v
  exact congrArg IntObj.mk (le_antisymm e.hom.down e.inv.down)

end OrderedGroup

section PeriodicMap

open PeriodicMap

/-- For every centralizer of the periodic maps the coend of `v` is the least translation by an
even integer above `v`. -/
theorem periodic_coend (Z : Centralizer PeriodicMap) (v : PeriodicMap) :
    (Z.cowedge v).pt = v.bound := by
  obtain ⟨e, -⟩ := exists_iso_legs Z PeriodicMap.centralizer v
  exact PeriodicMap.ext (le_antisymm e.hom.down.1 e.inv.down.1)
    (le_antisymm e.hom.down.2 e.inv.down.2)

/-- The coend of the translation by one is the translation by two. -/
theorem periodic_coend_shift (Z : Centralizer PeriodicMap) :
    (Z.cowedge (shift 1)).pt = shift 2 := by
  rw [periodic_coend]
  decide

/-- The coend of the identity is the identity, so the coend of `v` need not be `Z(𝟙) ⊗ v`. -/
theorem periodic_coend_unit (Z : Centralizer PeriodicMap) :
    (Z.cowedge (𝟙_ PeriodicMap)).pt = shift 0 ∧
      (Z.cowedge (shift 1)).pt ≠ (Z.cowedge (𝟙_ PeriodicMap)).pt ⊗ shift 1 := by
  rw [periodic_coend, periodic_coend_shift]
  decide

/-- The tensor product of periodic maps is not commutative. -/
theorem periodic_not_comm :
    (⟨0, 2, by omega, by omega⟩ : PeriodicMap) ⊗ shift 1 ≠
      shift 1 ⊗ (⟨0, 2, by omega, by omega⟩ : PeriodicMap) := by
  decide

end PeriodicMap

section DiscreteGroup

/-- The permutations of three letters, as a discrete monoidal category. -/
abbrev S3 : Type := Discrete (Equiv.Perm (Fin 3))

/-- The dual is the inverse. -/
@[instance_reducible]
def permRigid : RightRigidCategory S3 where
  rightDual a :=
    { rightDual := Discrete.mk a.as⁻¹
      exact :=
        { coevaluation' := Discrete.eqToHom (mul_inv_cancel a.as).symm
          evaluation' := Discrete.eqToHom (inv_mul_cancel a.as) } }

attribute [local instance] permRigid

/-- A non-abelian group is not centralizable: conjugates of `v` would all be its coend. -/
theorem isEmpty_centralizer_perm : IsEmpty (Centralizer S3) := by
  refine ⟨fun Z => ?_⟩
  let v : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let a : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h₁ : (1⁻¹ * v * 1) = (Z.cowedge ⟨v⟩).pt.as := Discrete.eq_of_hom (Z.ι ⟨v⟩ ⟨1⟩)
  have h₂ : (a⁻¹ * v * a) = (Z.cowedge ⟨v⟩).pt.as := Discrete.eq_of_hom (Z.ι ⟨v⟩ ⟨a⟩)
  exact absurd (h₁.trans h₂.symm) (by decide)

end DiscreteGroup

section GroupAlgebra

open Hopf Hopf.DoubleCenter

/-- The group algebra of the group of order two over the rationals. -/
abbrev H : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- Its representations, with the tensor product reversed. -/
abbrev R : Type 1 := (FDRep ℚ H)ᴹᵒᵖ

/-- The chosen duals of the representations. -/
@[instance_reducible]
def rigid : RigidCategory R :=
  letI : LeftRigidCategory (FDRep ℚ H) := FDRep.rigidCategory.toLeftRigidCategory
  letI : RightRigidCategory R := MonoidalOpposite.rightRigidCategory (FDRep ℚ H)
  letI : LeftRigidCategory R := TensorCat.leftRigidCategoryMop (FDRep ℚ H)
  { }

attribute [local instance] rigid

/-- A centralizer of the representations. -/
def sample : Centralizer R :=
  centralizerOfConjCoend fun V => freeCoends ℚ H V

/-- The representations are centralizable. -/
theorem exists_centralizer : Nonempty (Centralizer R) :=
  ⟨sample⟩

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {M N : R} (e : M ≅ N) :
    Module.finrank ℚ M.unmop.V = Module.finrank ℚ N.unmop.V :=
  (LinearEquiv.ofLinearMap (FDRep.underlyingMap e.hom.unmop) (FDRep.underlyingMap e.inv.unmop)
    (congrArg (fun f : N ⟶ N => FDRep.underlyingMap f.unmop) e.inv_hom_id)
    (congrArg (fun f : M ⟶ M => FDRep.underlyingMap f.unmop) e.hom_inv_id)).finrank_eq

/-- The unit representation has dimension one. -/
theorem finrank_unit : Module.finrank ℚ (𝟙_ R).unmop.V = 1 :=
  Module.finrank_self ℚ

open scoped TensorProduct in
/-- The transposed leg of the sample at `V` and `Y` is `y ⊗ x ↦ ∑ (eⁱ ⊗ x) ⊗ eᵢ y`. -/
theorem transpose_sample (V Y : R) (y : Y.unmop.V) (x : V.unmop.V) :
    FDRep.underlyingMap (transpose sample V Y).unmop (y ⊗ₜ[ℚ] x) =
      ∑ i, freeTmul V.unmop (DrinfeldDouble.basisForm ℚ H i) x ⊗ₜ[ℚ]
        Y.unmop.ρ (DrinfeldDouble.basisVec ℚ H i) y := by
  have h : transpose sample V Y = (freeU V.unmop Y.unmop).mop := by
    rw [transpose_eq]
    have e : sample.leg V = unbend (freeCoends ℚ H V) := funext fun Z =>
      Iso.inv_hom_id_assoc (α_ (Zᘁ : R) V Z) _
    rw [e]
    exact bend_unbend _ Y
  rw [h]
  exact freeU_tmul V.unmop Y.unmop y x

/-- For every centralizer the coend of the unit object has dimension two. -/
theorem finrank_coend_unit (Z : Centralizer R) :
    Module.finrank ℚ (Z.cowedge (𝟙_ R)).pt.unmop.V = 2 := by
  obtain ⟨e, -⟩ := exists_iso_legs Z sample (𝟙_ R)
  rw [finrank_eq_of_iso e]
  change Module.finrank ℚ
    (TensorProduct ℚ (Fin (Module.finrank ℚ H) → ℚ) (𝟙_ R).unmop.V) = _
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, finrank_unit,
    (MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq]
  simp

/-- The zero family into `Z(𝟙)` is a cowedge that is not a coend. -/
theorem not_isColimit_zero (Z : Centralizer R) :
    IsEmpty (IsColimit (Cowedge.mk (F := conjBifunctor (𝟙_ R)) ((Z.cowedge (𝟙_ R)).pt)
      (fun _ => (Quiver.Hom.mop (0 : _ ⟶ _)))
      (fun _ _ _ => Quiver.Hom.unmop_inj (Limits.comp_zero.trans Limits.comp_zero.symm)))) := by
  refine ⟨fun h => ?_⟩
  have hid : 𝟙 ((Z.cowedge (𝟙_ R)).pt) = Quiver.Hom.mop 0 :=
    Cowedge.IsColimit.hom_ext h fun X =>
      Quiver.Hom.unmop_inj (Limits.zero_comp.trans Limits.zero_comp.symm)
  have hz : ∀ x : ((Z.cowedge (𝟙_ R)).pt).unmop.V, x = 0 := fun x =>
    congrArg (fun f : (Z.cowedge (𝟙_ R)).pt ⟶ (Z.cowedge (𝟙_ R)).pt =>
      FDRep.underlyingMap f.unmop x) hid
  have : Subsingleton ((Z.cowedge (𝟙_ R)).pt).unmop.V := ⟨fun a b => (hz a).trans (hz b).symm⟩
  have hr := finrank_coend_unit Z
  rw [Module.finrank_zero_of_subsingleton] at hr
  norm_num at hr

end GroupAlgebra

end CategoryTheory.CentralizerSanity

end
