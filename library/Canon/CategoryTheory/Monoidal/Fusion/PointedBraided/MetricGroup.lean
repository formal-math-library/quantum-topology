import Canon.Algebra.QuadraticForm.GaussSum
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Braided.AbelianCohomology
import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Canon.CategoryTheory.Monoidal.Fusion.Centralizer
import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Mathlib.GroupTheory.GroupExtension.Defs


noncomputable section

universe w v u u₁

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k]

structure SlightlyDegeneratePreMetricGroup (k : Type w) [Field k]
    extends PreMetricGroup.{u} kˣ where
  isSlightlyDegenerate : form.IsSlightlyDegenerate

namespace SlightlyDegeneratePreMetricGroup

@[ext] structure Hom (G H : SlightlyDegeneratePreMetricGroup.{w, u} k) where
  toIsometry : QuadraticMap.Isometry G.form H.form
  map_ker : ∀ x ∈ LinearMap.ker G.form.polarBilin,
    toIsometry x ∈ LinearMap.ker H.form.polarBilin

instance : Category (SlightlyDegeneratePreMetricGroup.{w, u} k) where
  Hom := Hom
  id G := ⟨.id G.form, fun _ hx => hx⟩
  comp f g := ⟨g.toIsometry.comp f.toIsometry, fun x hx => g.map_ker _ (f.map_ker x hx)⟩
  id_comp _ := Hom.ext (QuadraticMap.Isometry.comp_id _)
  comp_id _ := Hom.ext (QuadraticMap.Isometry.id_comp _)
  assoc _ _ _ := Hom.ext (QuadraticMap.Isometry.comp_assoc _ _ _).symm

end SlightlyDegeneratePreMetricGroup

structure SymmetricPairingGroup (k : Type w) [Field k] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [finite : Finite carrier]
  pairing : LinearMap.BilinMap ℤ carrier (Additive kˣ)
  pairing_comm (x y : carrier) : pairing x y = pairing y x
  ker_pairing : LinearMap.ker pairing = ⊥

attribute [instance] SymmetricPairingGroup.addCommGroup SymmetricPairingGroup.finite

namespace SymmetricPairingGroup

@[ext] structure Hom (H H' : SymmetricPairingGroup.{w, u} k) where
  toLinearMap : H.carrier →ₗ[ℤ] H'.carrier
  map_pairing (x y : H.carrier) : H'.pairing (toLinearMap x) (toLinearMap y) = H.pairing x y

instance : Category (SymmetricPairingGroup.{w, u} k) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap,
    fun x y => (g.map_pairing _ _).trans (f.map_pairing x y)⟩
  id_comp _ := Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Hom.ext (LinearMap.ext fun _ => rfl)

end SymmetricPairingGroup

namespace SlightlyDegeneratePreMetricGroup

variable (G : SlightlyDegeneratePreMetricGroup.{w, u} k)

def quotientPairing :
    LinearMap.BilinMap ℤ (G.carrier ⧸ LinearMap.ker G.form.polarBilin) (Additive kˣ) :=
  (LinearMap.ker G.form.polarBilin).liftQ
    ((LinearMap.ker G.form.polarBilin).liftQ G.form.polarBilin le_rfl).flip fun _ hz =>
      LinearMap.mem_ker.2 <| Submodule.linearMap_qext _ <| LinearMap.ext fun y =>
        (QuadraticMap.polar_comm _ _ _).trans (LinearMap.congr_fun (LinearMap.mem_ker.1 hz) y)

def quotient : SymmetricPairingGroup.{w, u} k where
  carrier := G.carrier ⧸ LinearMap.ker G.form.polarBilin
  finite := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  pairing := G.quotientPairing
  pairing_comm x y := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker G.form.polarBilin) x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker G.form.polarBilin) y
    exact QuadraticMap.polar_comm _ _ _
  ker_pairing := Submodule.ker_liftQ_eq_bot _ _ _ fun z hz =>
    LinearMap.mem_ker.2 <| LinearMap.ext fun y => (QuadraticMap.polar_comm _ _ _).trans
      (LinearMap.congr_fun (LinearMap.mem_ker.1 hz) (Submodule.mkQ _ y))

variable {G} in
def quotientMap {H : SlightlyDegeneratePreMetricGroup.{w, u} k} (f : G ⟶ H) :
    G.quotient ⟶ H.quotient :=
  ⟨Submodule.mapQ _ _ f.toIsometry.toLinearMap f.map_ker, fun x y => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker G.form.polarBilin) x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker G.form.polarBilin) y
    change QuadraticMap.polar H.form (f.toIsometry y) (f.toIsometry x) =
      QuadraticMap.polar G.form y x
    simp only [QuadraticMap.polar, ← map_add, QuadraticMap.Isometry.map_app]⟩

def toSymmetricPairingGroup :
    SlightlyDegeneratePreMetricGroup.{w, u} k ⥤ SymmetricPairingGroup.{w, u} k where
  obj := quotient
  map := quotientMap
  map_id _ :=
    SymmetricPairingGroup.Hom.ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
  map_comp _ _ :=
    SymmetricPairingGroup.Hom.ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

end SlightlyDegeneratePreMetricGroup



































instance {M : Type v} [CommGroup M] : Category (PreMetricGroup.{u} M) where
  Hom G H := QuadraticMap.Isometry G.form H.form
  id G := .id G.form
  comp f g := g.comp f
  id_comp f := QuadraticMap.Isometry.comp_id f
  comp_id f := QuadraticMap.Isometry.id_comp f
  assoc f g h := (QuadraticMap.Isometry.comp_assoc h g f).symm

















section BicharacterBraiding

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory

open GradedObject.Monoidal in
structure GroupGradedVec.BicharacterBraiding (k : Type w) [Field k] (G : Type) [AddCommGroup G]
    [Finite G] (β : AddChar G (AddChar G kˣ)) where
  [braided : BraidedCategory (GrFGModuleCat k (Multiplicative G))]
  ι_braiding (V W : GrFGModuleCat k (Multiplicative G)) (a b c : Additive (Multiplicative G))
    (h : a + b = c) : ιTensorObj V W a b c h ≫ (β_ V W).hom c =
      ((β (Additive.toMul a).toAdd (Additive.toMul b).toAdd : kˣ) : k) •
        ((β_ (V a) (W b)).hom ≫ ιTensorObj W V b a c ((add_comm b a).trans h))

end BicharacterBraiding












structure AdmissibleCentralExtension (k : Type w) [Field k] (A : Type u) [AddCommGroup A]
    (β : A → A → kˣ) where
  carrier : Type v
  [group : Group carrier]
  toGroupExtension : GroupExtension kˣ carrier (Multiplicative A)
  inl_mul_comm (c : kˣ) (x : carrier) :
    toGroupExtension.inl c * x = x * toGroupExtension.inl c
  commutator (x y : carrier) : y * x = toGroupExtension.inl
    (β (toGroupExtension.rightHom x).toAdd (toGroupExtension.rightHom y).toAdd) * (x * y)

attribute [instance] AdmissibleCentralExtension.group

namespace AdmissibleCentralExtension

variable {A : Type u} [AddCommGroup A] {β : A → A → kˣ}

abbrev Hom (E F : AdmissibleCentralExtension.{w, v, u} k A β) : Type v :=
  E.toGroupExtension.Equiv F.toGroupExtension

instance : Groupoid (AdmissibleCentralExtension.{w, v, u} k A β) where
  Hom := Hom
  id E := GroupExtension.Equiv.refl E.toGroupExtension
  comp f g := f.trans g
  id_comp _ := DFunLike.ext _ _ fun _ => rfl
  comp_id _ := DFunLike.ext _ _ fun _ => rfl
  assoc _ _ _ := DFunLike.ext _ _ fun _ => rfl
  inv f := f.symm
  inv_comp f := DFunLike.ext _ _ f.toMulEquiv.apply_symm_apply
  comp_inv f := DFunLike.ext _ _ f.toMulEquiv.symm_apply_apply

end AdmissibleCentralExtension

structure ExtensionGradedBimodule {Gt : Type u} [AddCommGroup Gt] [DecidableEq Gt]
    (β : AddChar Gt (AddChar Gt kˣ)) (A : AddSubgroup Gt)
    (E : AdmissibleCentralExtension.{w, v, u} k A fun a b => β a b) where
  carrier : Type u₁
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finiteDimensional : FiniteDimensional k carrier]
  grade : Gt → Submodule k carrier
  isInternal : DirectSum.IsInternal grade
  act : Representation k E.carrier carrier
  act_mem (x : E.carrier) (g : Gt) (m : carrier) :
    m ∈ grade g → act x m ∈ grade (((E.toGroupExtension.rightHom x).toAdd : Gt) + g)
  act_incl (c : kˣ) (m : carrier) : act (E.toGroupExtension.inl c) m = (c : k) • m

attribute [instance] ExtensionGradedBimodule.addCommGroup ExtensionGradedBimodule.module
  ExtensionGradedBimodule.finiteDimensional

namespace ExtensionGradedBimodule

variable {Gt : Type u} [AddCommGroup Gt] [DecidableEq Gt] {β : AddChar Gt (AddChar Gt kˣ)}
  {A : AddSubgroup Gt} {E : AdmissibleCentralExtension.{w, v, u} k A fun a b => β a b}

@[ext] structure Hom (M N : ExtensionGradedBimodule.{w, v, u, u₁} β A E) where
  toLinearMap : M.carrier →ₗ[k] N.carrier
  map_mem (g : Gt) (m : M.carrier) : m ∈ M.grade g → toLinearMap m ∈ N.grade g
  map_act (x : E.carrier) (m : M.carrier) : toLinearMap (M.act x m) = N.act x (toLinearMap m)

instance : Category (ExtensionGradedBimodule.{w, v, u, u₁} β A E) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun _ _ h => g.map_mem _ _ (f.map_mem _ _ h),
    fun x m => (congrArg g.toLinearMap (f.map_act x m)).trans (g.map_act x _)⟩
  id_comp _ := Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Hom.ext (LinearMap.ext fun _ => rfl)

end ExtensionGradedBimodule

namespace CategoryTheory

def MonoidalCategory.tensorPowSucc {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    ℕ → C
  | 0 => X
  | n + 1 => X ⊗ tensorPowSucc X n

namespace BraidedCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

def IsAnisotropic : Prop :=
  ∀ E : ObjectProperty C, E.IsTannakianBraidedSubcategory k → ∀ X, E X →
    ∀ (Y : C) (f : Y ⟶ X), Mono f → Simple Y → Nonempty (Y ≅ 𝟙_ C)

def IsWeaklyAnisotropic : Prop :=
  ∀ E : ObjectProperty C, E.IsTannakianBraidedSubcategory k →
    (∀ (e : BraidedEquivalence C C) [e.functor.Additive] [e.functor.Linear k] (X : C), E X →
      ∃ Y, E Y ∧ Nonempty (e.functor.obj X ≅ Y)) →
    ∀ X, E X → ∀ (Y : C) (f : Y ⟶ X), Mono f → Simple Y → Nonempty (Y ≅ 𝟙_ C)

variable {C}

def braidGenerator {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (X : D) : (n : ℕ) → Fin (n + 1) → Aut (tensorPowSucc X (n + 1))
  | 0, _ => β_ X X
  | _ + 1, ⟨0, _⟩ => (α_ X X _).symm ≪≫ whiskerRightIso (β_ X X) _ ≪≫ α_ X X _
  | n + 1, ⟨i + 1, h⟩ => whiskerLeftIso X (braidGenerator X n ⟨i, Nat.lt_of_succ_lt_succ h⟩)

def HasFiniteBraidGroupImages (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] : Prop :=
  ∀ (X : D) (n : ℕ), Finite (Subgroup.closure (Set.range (braidGenerator X n)))

end BraidedCategory

end CategoryTheory
