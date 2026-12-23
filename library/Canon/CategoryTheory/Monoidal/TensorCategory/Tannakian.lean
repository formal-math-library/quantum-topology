import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Types.Coyoneda
import Mathlib.GroupTheory.Subgroup.Centralizer

noncomputable section

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory Opposite DirectSum
open scoped TensorProduct

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- An *algebra in `C`* (§9.10 convention): a nonzero ind-object `A` of `C` with a commutative
unital algebra structure, encoded as a presheaf `X ↦ A(X)` on `C` that is an ind-object
(Mathlib's `Limits.IsIndObject`), with a lax monoidal structure `A(a) × A(b) → A(a ⊗ b)`,
`* → A(𝟙)` (Mathlib's `Functor.LaxMonoidal`: an associative multiplication with a two-sided
unit) whose multiplication satisfies Mathlib's `Functor.LaxBraided` law.
The source states this as a standing convention (p. 298) for algebras in `C`.
The source takes C symmetric fusion; here C is any braided monoidal category. For
non-symmetric C the law uses Mathlib's braiding on Cᵒᵖ, one of the two possible choices.
⸢nonzero⸣ is read as ∃ X, A(X) nontrivial; this is the source's notion for C preadditive with
a zero object, by `IndObjectZero.forall_subsingleton_iff`: for such `C` and `P` an ind-object,
`(∀ X, Subsingleton (P.obj (op X))) ↔ Nonempty (P ≅ yoneda.obj 0)`.
See more: EGNO, Tensor categories, §9.10, unnumbered, standing convention (p. 298).
Catalogue: qt-def-algebra-in-c-ind-object-sense-section-9-10-convention. -/
structure CommIndAlgebra [BraidedCategory C] where
  obj : Cᵒᵖ ⥤ Type v
  isIndObject : Limits.IsIndObject obj
  laxMonoidal : obj.LaxMonoidal
  braided (X Y : Cᵒᵖ) : Functor.LaxMonoidal.μ obj X Y ≫ obj.map (β_ X Y).hom =
    (β_ (obj.obj X) (obj.obj Y)).hom ≫ Functor.LaxMonoidal.μ obj Y X
  nontrivial : ∃ X : C, Nontrivial (obj.obj (op X))

/-- The unit and the multiplication of an algebra in `C`, as a lax monoidal structure on its
presheaf. -/
instance CommIndAlgebra.instLaxMonoidalObj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (A : CommIndAlgebra C) : A.obj.LaxMonoidal :=
  A.laxMonoidal

namespace CommIndAlgebra
variable {C} [BraidedCategory C] (A : CommIndAlgebra C)

/-- A right `A`-module: an ind-object `M` with an associative unital action
`M(a) × A(b) → M(a ⊗ b)`, natural in `a` and `b`; these are the objects of `C_A`.
See more: EGNO, Tensor categories, §9.10, unnumbered, prose after Example 9.10.1.
Catalogue: qt-con-category-c-a-of-a-modules-and-its-tensor-structure. -/
structure Mod where
  obj : Cᵒᵖ ⥤ Type v
  isIndObject : Limits.IsIndObject obj
  act (X Y : Cᵒᵖ) : obj.obj X ⊗ A.obj.obj Y ⟶ obj.obj (X ⊗ Y)
  act_natural_left {X X' : Cᵒᵖ} (f : X ⟶ X') (Y : Cᵒᵖ) :
    obj.map f ▷ A.obj.obj Y ≫ act X' Y = act X Y ≫ obj.map (f ▷ Y)
  act_natural_right (X : Cᵒᵖ) {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') :
    obj.obj X ◁ A.obj.map g ≫ act X Y' = act X Y ≫ obj.map (X ◁ g)
  act_assoc (X Y Z : Cᵒᵖ) : act X Y ▷ A.obj.obj Z ≫ act (X ⊗ Y) Z ≫ obj.map (α_ X Y Z).hom =
    (α_ _ _ _).hom ≫ obj.obj X ◁ Functor.LaxMonoidal.μ A.obj Y Z ≫ act X (Y ⊗ Z)
  act_unit (X : Cᵒᵖ) : (ρ_ (obj.obj X)).hom =
    obj.obj X ◁ Functor.LaxMonoidal.ε A.obj ≫ act X (𝟙_ Cᵒᵖ) ≫ obj.map (ρ_ X).hom

variable {A}

/-- A morphism of right `A`-modules: a morphism of ind-objects commuting with the actions.
See more: EGNO, Tensor categories, §9.10, unnumbered, prose after Example 9.10.1.
Catalogue: qt-con-category-c-a-of-a-modules-and-its-tensor-structure. -/
@[ext]
structure Mod.Hom (M N : A.Mod) where
  hom : M.obj ⟶ N.obj
  comm (X Y : Cᵒᵖ) : M.act X Y ≫ hom.app (X ⊗ Y) = hom.app X ▷ A.obj.obj Y ≫ N.act X Y

/-- `C_A`, the category of right `A`-modules in `Ind C`.
See more: EGNO, Tensor categories, §9.10, unnumbered, prose after Example 9.10.1.
Catalogue: qt-con-category-c-a-of-a-modules-and-its-tensor-structure. -/
instance : Category A.Mod where
  Hom := Mod.Hom
  id M := ⟨𝟙 M.obj, fun X Y => by
    simp only [NatTrans.id_app, Category.comp_id, id_whiskerRight, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun X Y => by
    simp only [NatTrans.comp_app, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (f.comm X Y), g.comm]⟩
end CommIndAlgebra

variable (k : Type w) [Field k] [Preadditive C] [_root_.CategoryTheory.Linear k C]

attribute [instance] FiberFunctor.monoidal FiberFunctor.faithful

/-- A *symmetric fiber functor*: a fiber functor `F : C → Vec` that is braided,
`F(c_{X,Y}) ∘ μ = μ ∘ swap`.
See more: EGNO, Tensor categories, Definition 9.9.16.
Catalogue: qt-def-symmetric-fiber-functor. -/
structure SymmetricFiberFunctor (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [_root_.CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]
    extends FiberFunctor k C where
  map_braiding (X Y : C) : Functor.LaxMonoidal.μ toFunctor X Y ≫ toFunctor.map (β_ X Y).hom =
    (β_ (toFunctor.obj X) (toFunctor.obj Y)).hom ≫ Functor.LaxMonoidal.μ toFunctor Y X

variable {k C}

/-- `G_F`, the Tannakian group of the fiber functor `F`: the subgroup of natural automorphisms
of `F` that are monoidal.
See more: EGNO, Tensor categories, §9.9, unnumbered, prose after Exercise 9.9.20.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.3,
unnumbered (p. 63).
Catalogue: qt-def-tannakian-fundamental-group-of-a-fiber-functor. -/
def FiberFunctor.tannakianGroup (F : FiberFunctor k C) : Subgroup (Aut F.toFunctor) where
  carrier := {g | NatTrans.IsMonoidal g.hom}
  mul_mem' {a b} ha hb := by
    have : NatTrans.IsMonoidal a.hom := ha
    have : NatTrans.IsMonoidal b.hom := hb
    exact (inferInstance : NatTrans.IsMonoidal (b.hom ≫ a.hom))
  one_mem' := (inferInstance : NatTrans.IsMonoidal (𝟙 F.toFunctor))
  inv_mem' {a} ha := by
    let e : F.toFunctor ≅ F.toFunctor := a
    have : NatTrans.IsMonoidal e.hom := ha
    exact (inferInstance : NatTrans.IsMonoidal e.inv)

/-- The lifting `F̃ : C → Rep(G_F)` of a fiber functor: `F(X)` with `g` acting by `g_X`.
See more: EGNO, Tensor categories, §9.9, equation (9.17).
Catalogue: qt-con-canonical-lifting-of-a-fiber-functor-to-rep-g-f. -/
def FiberFunctor.liftToRep (F : FiberFunctor k C) :
    C ⥤ Action (FGModuleCat.{w} k) F.tannakianGroup where
  obj X :=
    { V := F.toFunctor.obj X
      ρ := { toFun := fun g => g.1.hom.app X, map_one' := rfl, map_mul' := fun _ _ => rfl } }
  map f := { hom := F.toFunctor.map f, comm := fun g => (g.1.hom.naturality f).symm }
  map_id X := Action.Hom.ext (F.toFunctor.map_id X)
  map_comp f g := Action.Hom.ext (F.toFunctor.map_comp f g)

/-- The opposite of an oplax monoidal functor is lax monoidal, `μ = δᵒᵖ`, `ε = ηᵒᵖ` (used for
the algebra structure of `A_F = Hom(F -, 𝟙)`).
See more: EGNO, Tensor categories, Definition 9.9.19.
See more: DGNO, On braided fusion categories I, Definition 2.51.
Catalogue: qt-def-regular-algebra. -/
instance Functor.laxMonoidalOp {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (G : C ⥤ D)
    [G.OplaxMonoidal] : G.op.LaxMonoidal where
  ε := (Functor.OplaxMonoidal.η G).op
  μ X Y := (Functor.OplaxMonoidal.δ G X.unop Y.unop).op
  μ_natural_left f X' :=
    Quiver.Hom.unop_inj (Functor.OplaxMonoidal.δ_natural_left G f.unop X'.unop)
  μ_natural_right X' f :=
    Quiver.Hom.unop_inj (Functor.OplaxMonoidal.δ_natural_right G X'.unop f.unop)
  associativity X Y Z := Quiver.Hom.unop_inj <| (Category.assoc _ _ _).trans
    ((Functor.OplaxMonoidal.associativity_inv G X.unop Y.unop Z.unop).symm.trans
      (Category.assoc _ _ _).symm)
  left_unitality X := Quiver.Hom.unop_inj <|
    (Functor.OplaxMonoidal.left_unitality G X.unop).trans (Category.assoc _ _ _).symm
  right_unitality X := Quiver.Hom.unop_inj <|
    (Functor.OplaxMonoidal.right_unitality G X.unop).trans (Category.assoc _ _ _).symm

/-- The *regular algebra* `A_F = I(𝟙)` of a fiber functor, `I` the right adjoint of `F`: the
ind-object `X ↦ Hom(F X, 𝟙) = F(X)*`, with `φ · ψ = (φ ⊗ ψ) ∘ μ⁻¹` and unit `ε⁻¹`.
See more: EGNO, Tensor categories, Definition 9.9.19.
See more: DGNO, On braided fusion categories I, Definition 2.51.
Catalogue: qt-def-regular-algebra. -/
abbrev FiberFunctor.regularAlgebra {k : Type v} [Field k] [_root_.CategoryTheory.Linear k C]
    (F : FiberFunctor k C) : Cᵒᵖ ⥤ Type v :=
  F.toFunctor.op ⋙ coyoneda.obj (op (𝟙_ (FGModuleCat.{v} k)ᵒᵖ))

/-- `A_C`, the regular algebra of a Tannakian fusion category `C` over an algebraically closed
field of characteristic zero: `A_F` for a chosen symmetric fiber functor (well defined up to
isomorphism, all fiber functors on such a `C` being isomorphic, Theorem 9.9.22(ii)).
See more: EGNO, Tensor categories, §9.9, unnumbered, prose after Exercise 9.9.33.
Catalogue: qt-not-regular-algebra-a-c-of-a-tannakian-category. -/
abbrev tannakianRegularAlgebra (C : Type u) [Category.{v} C] [Abelian C] (k : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [_root_.CategoryTheory.Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [SymmetricCategory C]
    [IsFusionCategory k C] [h : Nonempty (SymmetricFiberFunctor k C)] : Cᵒᵖ ⥤ Type v :=
  h.some.regularAlgebra

namespace SuperFiberFunctor
variable [BraidedCategory C] (F : SuperFiberFunctor k C)

/-- The parity automorphism `z_F` of a super fiber functor `F : C → sVec`, the tensor automorphism
acting on each `F(c)` by its parity automorphism (`1` on even, `-1` on odd vectors).
See more: EGNO, Tensor categories, §9.9, unnumbered prose after the definition of super fiber functor.
See more: EGNO, Tensor categories, §9.9, unnumbered, prose after the definition of z_F.
See more: DGNO, On braided fusion categories I, p. 19, prose.
Catalogue: qt-def-tensor-automorphism-group-and-parity-element-of-a-super-fibe. -/
def parityAut : Aut (LaxMonoidalFunctor.of F.toFunctor) :=
  have hp (X : C) (i : ZMod 2) (x : F.toFunctor.obj X) (hx : x ∈ F.grading X i) :
      (F.parity.app X).hom x = (-1 : k) ^ i.val • x := by
    change superParity (F.grading X) x = _
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_smul]
      simp only [superParity_apply, decompose_of_mem_same _ hx,
        decompose_of_mem_ne _ hx (by decide : (0 : ZMod 2) ≠ 1), sub_zero]
    · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]
      simp only [superParity_apply, decompose_of_mem_same _ hx,
        decompose_of_mem_ne _ hx (by decide : (1 : ZMod 2) ≠ 0), zero_sub]
  have hz (X : C) : F.parity.app X ≫ F.parity.app X = 𝟙 _ := by
    ext x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
    refine DirectSum.Decomposition.inductionOn (F.grading X) (by simp only [map_zero])
      (fun {i} y => ?_) (fun a b ha hb => by simp only [map_add, ha, hb]) x
    rw [hp X i y y.2, map_smul, hp X i y y.2, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
  LaxMonoidalFunctor.isoOfComponents (fun X => ⟨F.parity.app X, F.parity.app X, hz X, hz X⟩)
    (fun f => F.parity.naturality f)
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change (F.parity.app (𝟙_ C)).hom ((Functor.LaxMonoidal.ε F.toFunctor).hom 1) =
        (Functor.LaxMonoidal.ε F.toFunctor).hom 1
      rw [hp _ 0 _ F.ε_mem, show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_smul])))
    (fun X Y => ModuleCat.MonoidalCategory.tensor_ext
      fun (x : F.toFunctor.obj X) (y : F.toFunctor.obj Y) => by
      change (F.parity.app (X ⊗ Y)).hom ((Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ y)) =
        (Functor.LaxMonoidal.μ F.toFunctor X Y).hom
          ((F.parity.app X).hom x ⊗ₜ (F.parity.app Y).hom y)
      refine DirectSum.Decomposition.inductionOn (F.grading X)
        (by simp only [map_zero, TensorProduct.zero_tmul]) (fun {i} x' => ?_)
        (fun a b ha hb => by simp only [map_add, TensorProduct.add_tmul, ha, hb]) x
      refine DirectSum.Decomposition.inductionOn (F.grading Y)
        (by simp only [map_zero, TensorProduct.tmul_zero]) (fun {j} y' => ?_)
        (fun a b ha hb => by simp only [map_add, TensorProduct.tmul_add, ha, hb]) y
      rw [hp X i _ x'.2, hp Y j _ y'.2, hp _ (i + j) _ (F.μ_mem X Y i j _ _ x'.2 y'.2),
        TensorProduct.smul_tmul_smul, map_smul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two,
        pow_add])

/-- `G_F` for a super fiber functor: the tensor automorphisms of `F : C → sVec`, i.e. the tensor
automorphisms of `F₁ = Forg ∘ F` whose components map each graded piece `F(X)ᵢ` into itself
(in every characteristic; for `2 ≠ 0` these are the ones commuting with `z_F`).
See more: EGNO, Tensor categories, §9.9, unnumbered prose after the definition of super fiber functor.
See more: EGNO, Tensor categories, §9.9, unnumbered, prose after the definition of z_F.
See more: DGNO, On braided fusion categories I, p. 19, prose.
Catalogue: qt-def-tensor-automorphism-group-and-parity-element-of-a-super-fibe. -/
def tensorAutGroup : Subgroup (Aut (LaxMonoidalFunctor.of F.toFunctor)) where
  carrier := {g | ∀ (X : C) (i : ZMod 2) (x : F.toFunctor.obj X), x ∈ F.grading X i →
    (g.hom.hom.app X).hom x ∈ F.grading X i}
  mul_mem' {a b} ha hb X i x hx := ha X i _ (hb X i x hx)
  one_mem' _ _ _ hx := hx
  inv_mem' {g} hg X i y hy := by
    change (g.inv.hom.app X).hom y ∈ F.grading X i
    let φ : F.toFunctor.obj X →ₗ[k] F.toFunctor.obj X := (g.hom.hom.app X).hom
    let ψ : F.toFunctor.obj X →ₗ[k] F.toFunctor.obj X := (g.inv.hom.app X).hom
    let z : F.toFunctor.obj X := ψ y
    have hφ (j : ZMod 2) (w : F.grading X j) : φ w ∈ F.grading X j := hg X j w w.2
    have hgz : φ z = y :=
      congrArg (fun ψ : LaxMonoidalFunctor.of F.toFunctor ⟶ _ => (ψ.hom.app X).hom y)
        g.inv_hom_id
    have hinj (w : F.toFunctor.obj X) (hw : φ w = 0) : w = 0 := by
      have : ψ (φ w) = w :=
        congrArg (fun ψ : LaxMonoidalFunctor.of F.toFunctor ⟶ _ => (ψ.hom.app X).hom w)
          g.hom_inv_id
      rw [← this, hw, map_zero]
    have hsplit (w : F.toFunctor.obj X) :
        w = (decompose (F.grading X) w 0 : F.toFunctor.obj X) + decompose (F.grading X) w 1 := by
      refine DirectSum.Decomposition.inductionOn (F.grading X)
        (by simp only [decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, add_zero])
        (fun {j} w => ?_) (fun a b ha hb => ?_) w
      · rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) j with rfl | rfl
        · rw [decompose_of_mem_same _ w.2,
            decompose_of_mem_ne _ w.2 (by decide : (0 : ZMod 2) ≠ 1), add_zero]
        · rw [decompose_of_mem_same _ w.2,
            decompose_of_mem_ne _ w.2 (by decide : (1 : ZMod 2) ≠ 0), zero_add]
      · simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add]
        rw [add_add_add_comm, ← ha, ← hb]
    have key (j : ZMod 2) :
        (decompose (F.grading X) y j : F.toFunctor.obj X) = φ (decompose (F.grading X) z j) := by
      rw [← hgz, hsplit z, map_add]
      rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) j with rfl | rfl
      · rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
          decompose_of_mem_same _ (hφ 0 _),
          decompose_of_mem_ne _ (hφ 1 _) (by decide : (1 : ZMod 2) ≠ 0), add_zero,
          ← hsplit z]
      · rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
          decompose_of_mem_ne _ (hφ 0 _) (by decide : (0 : ZMod 2) ≠ 1),
          decompose_of_mem_same _ (hφ 1 _), zero_add, ← hsplit z]
    have hj (j : ZMod 2) (hji : j ≠ i) : (decompose (F.grading X) z j : F.toFunctor.obj X) = 0 :=
      hinj _ ((key j).symm.trans (by rw [decompose_of_mem_ne _ hy hji.symm]))
    change z ∈ F.grading X i
    rw [hsplit z]
    rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) i with rfl | rfl
    · rw [hj 1 (by decide), add_zero]
      exact (decompose (F.grading X) z 0).2
    · rw [hj 0 (by decide), zero_add]
      exact (decompose (F.grading X) z 1).2

/-- The parity element `z_F ∈ G_F`.
See more: EGNO, Tensor categories, §9.9, unnumbered prose after the definition of super fiber functor.
See more: EGNO, Tensor categories, §9.9, unnumbered, prose after the definition of z_F.
See more: DGNO, On braided fusion categories I, p. 19, prose.
Catalogue: qt-def-tensor-automorphism-group-and-parity-element-of-a-super-fibe. -/
def parityElement : F.tensorAutGroup :=
  ⟨F.parityAut, fun X i x hx => by
    change superParity (F.grading X) x ∈ F.grading X i
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp only [superParity_apply, decompose_of_mem_same _ hx,
        decompose_of_mem_ne _ hx (by decide : (0 : ZMod 2) ≠ 1), sub_zero]
      exact hx
    · simp only [superParity_apply, decompose_of_mem_same _ hx,
        decompose_of_mem_ne _ hx (by decide : (1 : ZMod 2) ≠ 0), zero_sub]
      exact neg_mem hx⟩
end SuperFiberFunctor

end CategoryTheory
