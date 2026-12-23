import Canon.CategoryTheory.Monoidal.TensorCategory.Tannakian
import Canon.Lemmas.TensorCat.YonedaMon
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Presheaf
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Opposite DirectSum
open scoped TensorProduct

namespace CategoryTheory

section IndAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : CommIndAlgebra C)

/-- An algebra in `C` is never the zero ind-object. -/
theorem CommIndAlgebra.not_forall_subsingleton :
    ¬ ∀ X : C, Subsingleton (A.obj.obj (op X)) := by
  obtain ⟨X, hX⟩ := A.nontrivial
  exact fun h => @not_subsingleton _ hX (h X)

/-- An algebra in `C` is not isomorphic to a zero object of `C`: the source's "nonzero". -/
theorem CommIndAlgebra.not_nonempty_iso_yoneda_of_isZero {Z : C} (hZ : Limits.IsZero Z) :
    ¬ Nonempty (A.obj ≅ yoneda.obj Z) := by
  rintro ⟨e⟩
  obtain ⟨X, x, y, hxy⟩ := A.nontrivial
  have hx : e.inv.app _ (e.hom.app _ x) = x := types_congr_hom (e.hom_inv_id_app (op X)) x
  have hy : e.inv.app _ (e.hom.app _ y) = y := types_congr_hom (e.hom_inv_id_app (op X)) y
  have h : e.hom.app (op X) x = e.hom.app (op X) y := hZ.eq_of_tgt _ _
  exact hxy (hx.symm.trans ((congrArg (e.inv.app (op X)) h).trans hy))

/-- An algebra in `C` is commutative: `c(a · b) = b · a`. -/
theorem CommIndAlgebra.map_braiding_μ (X Y : Cᵒᵖ) (a : A.obj.obj X) (b : A.obj.obj Y) :
    A.obj.map (β_ X Y).hom (Functor.LaxMonoidal.μ A.obj X Y (a, b)) =
      Functor.LaxMonoidal.μ A.obj Y X (b, a) := by
  have h := congrArg (fun f : A.obj.obj X ⊗ A.obj.obj Y ⟶ A.obj.obj (Y ⊗ X) =>
    f ((a, b) : A.obj.obj X × A.obj.obj Y)) (A.braided X Y)
  exact h

/-- An algebra in `C` has at most one element over an initial object `Z` of `C`: an ind-object,
a filtered colimit of representables `Hom(-, X)`, each with one element over `Z`, has one. -/
theorem CommIndAlgebra.subsingleton_obj_of_isInitial {Z : C} (hZ : Limits.IsInitial Z) :
    Subsingleton (A.obj.obj (op Z)) := by
  have := A.isIndObject.isFiltered
  refine ⟨fun x y => ?_⟩
  let X : CostructuredArrow yoneda A.obj := CostructuredArrow.mk (yonedaEquiv.symm x)
  let Y : CostructuredArrow yoneda A.obj := CostructuredArrow.mk (yonedaEquiv.symm y)
  have hX := CostructuredArrow.w (IsFiltered.leftToMax X Y)
  have hY := CostructuredArrow.w (IsFiltered.rightToMax X Y)
  have h : (IsFiltered.leftToMax X Y).left = (IsFiltered.rightToMax X Y).left := hZ.hom_ext _ _
  rw [h] at hX
  exact yonedaEquiv.symm.injective (hX.symm.trans hY)

/-- `A` is a right `A`-module through its multiplication. -/
theorem CommIndAlgebra.exists_mod_self : ∃ M : A.Mod, M.obj = A.obj :=
  ⟨{ obj := A.obj
     isIndObject := A.isIndObject
     act := Functor.LaxMonoidal.μ A.obj
     act_natural_left := Functor.LaxMonoidal.μ_natural_left A.obj
     act_natural_right := fun X _ _ g => Functor.LaxMonoidal.μ_natural_right A.obj X g
     act_assoc := Functor.LaxMonoidal.associativity A.obj
     act_unit := Functor.LaxMonoidal.right_unitality A.obj }, rfl⟩

/-- The unit acts trivially on an `A`-module: `m · 1 = m`. -/
theorem CommIndAlgebra.Mod.act_one {A : CommIndAlgebra C} (M : A.Mod) (X : Cᵒᵖ)
    (m : M.obj.obj X) :
    M.obj.map (ρ_ X).hom (M.act X (𝟙_ Cᵒᵖ) (m, Functor.LaxMonoidal.ε A.obj PUnit.unit)) = m := by
  have h := congrArg (fun f : M.obj.obj X ⊗ 𝟙_ (Type v) ⟶ M.obj.obj X =>
    f ((m, PUnit.unit) : M.obj.obj X × PUnit.{v + 1})) (M.act_unit X)
  exact h.symm

/-- The action of a right `A`-module is associative: `(m · a) · b = m · (a b)`. -/
theorem CommIndAlgebra.Mod.act_act {A : CommIndAlgebra C} (M : A.Mod) (X Y Z : Cᵒᵖ)
    (m : M.obj.obj X) (a : A.obj.obj Y) (b : A.obj.obj Z) :
    M.obj.map (α_ X Y Z).hom (M.act (X ⊗ Y) Z (M.act X Y (m, a), b)) =
      M.act X (Y ⊗ Z) (m, Functor.LaxMonoidal.μ A.obj Y Z (a, b)) :=
  types_congr_hom (M.act_assoc X Y Z) ((m, a), b)

/-- Acting by the unit is injective: `m · 1 = m' · 1` only if `m = m'`. -/
theorem CommIndAlgebra.Mod.act_one_injective {A : CommIndAlgebra C} (M : A.Mod) (X : Cᵒᵖ) :
    Function.Injective fun m : M.obj.obj X =>
      M.act X (𝟙_ Cᵒᵖ) (m, Functor.LaxMonoidal.ε A.obj PUnit.unit) := by
  intro m m' h
  rw [← M.act_one X m, ← M.act_one X m']
  exact congrArg (M.obj.map (ρ_ X).hom) h

/-- Acting by a product factors through acting by its first factor: if `m · a = m' · a`, then
`m · (a b) = m' · (a b)`. -/
theorem CommIndAlgebra.Mod.act_mul_eq_of_act_eq {A : CommIndAlgebra C} (M : A.Mod)
    (X Y Z : Cᵒᵖ) (m m' : M.obj.obj X) (a : A.obj.obj Y) (b : A.obj.obj Z)
    (h : M.act X Y (m, a) = M.act X Y (m', a)) :
    M.act X (Y ⊗ Z) (m, Functor.LaxMonoidal.μ A.obj Y Z (a, b)) =
      M.act X (Y ⊗ Z) (m', Functor.LaxMonoidal.μ A.obj Y Z (a, b)) := by
  rw [← M.act_act X Y Z m a b, ← M.act_act X Y Z m' a b, h]

/-- A right `A`-module is not the empty presheaf: an ind-object, a filtered (so nonempty) colimit
of representables, has an element over some object. -/
theorem CommIndAlgebra.Mod.exists_nonempty_obj {A : CommIndAlgebra C} (M : A.Mod) :
    ∃ X : C, Nonempty (M.obj.obj (op X)) := by
  obtain ⟨⟨P⟩⟩ := M.isIndObject
  obtain ⟨i⟩ := (IsFiltered.nonempty : Nonempty P.I)
  exact ⟨P.F.obj i, ⟨(P.ι.app i).app (op (P.F.obj i)) (𝟙 (P.F.obj i))⟩⟩

/-- A morphism of right `A`-modules commutes with the actions: `f(m · a) = f(m) · a`. -/
theorem CommIndAlgebra.Mod.Hom.app_act {A : CommIndAlgebra C} {M N : A.Mod}
    (f : CommIndAlgebra.Mod.Hom M N) (X Y : Cᵒᵖ) (m : M.obj.obj X) (a : A.obj.obj Y) :
    f.hom.app (X ⊗ Y) (M.act X Y (m, a)) = N.act X Y (f.hom.app X m, a) :=
  types_congr_hom (f.comm X Y) (m, a)

/-- A morphism of right `A`-modules out of a module generated by one element `m₀` (every element
is `m₀ · a` for some `a`) is determined by its value at `m₀`. -/
theorem CommIndAlgebra.Mod.Hom.ext_of_generator {A : CommIndAlgebra C} {M N : A.Mod}
    (m₀ : M.obj.obj (𝟙_ Cᵒᵖ))
    (hm₀ : ∀ (Y : Cᵒᵖ) (m : M.obj.obj Y), ∃ a : A.obj.obj Y,
      M.obj.map (λ_ Y).hom (M.act (𝟙_ Cᵒᵖ) Y (m₀, a)) = m)
    (f g : CommIndAlgebra.Mod.Hom M N) (h : f.hom.app _ m₀ = g.hom.app _ m₀) : f = g := by
  apply CommIndAlgebra.Mod.Hom.ext
  ext Y m
  obtain ⟨a, rfl⟩ := hm₀ Y m
  have hf := NatTrans.naturality_apply f.hom (λ_ Y).hom (M.act (𝟙_ Cᵒᵖ) Y (m₀, a))
  have hg := NatTrans.naturality_apply g.hom (λ_ Y).hom (M.act (𝟙_ Cᵒᵖ) Y (m₀, a))
  refine hf.trans (Eq.trans ?_ hg.symm)
  rw [f.app_act, g.app_act, h]

/-- The identity of `C_A` is the identity morphism of ind-objects. -/
theorem CommIndAlgebra.Mod.id_hom_eq {A : CommIndAlgebra C} (M : A.Mod) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.obj :=
  rfl

/-- Composition in `C_A` is composition of morphisms of ind-objects. -/
theorem CommIndAlgebra.Mod.comp_hom_eq {A : CommIndAlgebra C} {M N P : A.Mod} (f : M ⟶ N)
    (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- Two morphisms of `C_A` with the same morphism of ind-objects are equal. -/
theorem CommIndAlgebra.Mod.hom_injective {A : CommIndAlgebra C} (M N : A.Mod) :
    Function.Injective fun f : M ⟶ N => f.hom :=
  fun _ _ h => CommIndAlgebra.Mod.Hom.ext h

end IndAlgebra

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [_root_.CategoryTheory.Linear k C] [MonoidalCategory C]

/-- A category with a symmetric fiber functor is symmetric: `c_{Y,X} ∘ c_{X,Y} = id`. -/
theorem SymmetricFiberFunctor.braiding_hom_comp_braiding_hom [BraidedCategory C]
    (F : SymmetricFiberFunctor k C) (X Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  apply F.toFunctor.map_injective
  rw [← cancel_epi (Functor.Monoidal.μIso F.toFunctor X Y).hom, Functor.Monoidal.μIso_hom,
    Functor.map_comp, reassoc_of% (F.map_braiding X Y), F.map_braiding Y X,
    SymmetricCategory.symmetry_assoc, Functor.map_id, Category.comp_id]

/-- A tensor automorphism of a fiber functor is the identity at the unit object. -/
theorem FiberFunctor.tannakianGroup_app_unit (F : FiberFunctor k C) (g : F.tannakianGroup) :
    g.1.hom.app (𝟙_ C) = 𝟙 _ := by
  have : NatTrans.IsMonoidal g.1.hom := g.2
  rw [← cancel_epi (Functor.Monoidal.εIso F.toFunctor).hom, Functor.Monoidal.εIso_hom,
    NatTrans.IsMonoidal.unit, Category.comp_id]

/-- `G_F` acts faithfully through `F̃`: an element acting trivially on every `F̃(X)` is `1`. -/
theorem FiberFunctor.eq_one_of_liftToRep_ρ_eq_one (F : FiberFunctor k C) (g : F.tannakianGroup)
    (h : ∀ X, (F.liftToRep.obj X).ρ g = 1) : g = 1 :=
  Subtype.ext <| Iso.ext <| NatTrans.ext <| funext fun X => h X

/-- The lifting `F̃` lifts `F`: `F̃ ⋙ forget = F`. -/
theorem FiberFunctor.liftToRep_comp_forget (F : FiberFunctor k C) :
    F.liftToRep ⋙ Action.forget _ _ = F.toFunctor :=
  rfl

/-- Mathlib's tensor automorphisms `Aut (LaxMonoidalFunctor.of F)` of a fiber functor are
the elements of `G_F`. -/
def FiberFunctor.autEquivTannakianGroup (F : FiberFunctor k C) :
    Aut (LaxMonoidalFunctor.of F.toFunctor) ≃* F.tannakianGroup where
  toFun e := ⟨⟨e.hom.hom, e.inv.hom, congrArg LaxMonoidalFunctor.Hom.hom e.hom_inv_id,
    congrArg LaxMonoidalFunctor.Hom.hom e.inv_hom_id⟩, e.hom.isMonoidal⟩
  invFun g :=
    have hg : NatTrans.IsMonoidal g.1.hom := g.2
    LaxMonoidalFunctor.isoOfComponents (fun X => g.1.app X) (fun f => g.1.hom.naturality f)
      hg.unit hg.tensor
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- `G_F` agrees with Mathlib's group `Aut (LaxMonoidalFunctor.of F)` of tensor automorphisms, for
every fiber functor `F`. -/
theorem FiberFunctor.nonempty_mulEquiv_aut_tannakianGroup (F : FiberFunctor k C) :
    Nonempty (Aut (LaxMonoidalFunctor.of F.toFunctor) ≃* F.tannakianGroup) :=
  ⟨F.autEquivTannakianGroup⟩

end General

section Rep

variable (k G : Type u) [Field k] [Group G]

/-- The forgetful functor `Rep(G) → Vec` as a fiber functor. -/
def fdRepFiber : FiberFunctor k (FDRep k G) where
  toFunctor := forget₂ (FDRep k G) (FGModuleCat k)
  monoidal := inferInstance
  linear := inferInstanceAs ((Action.forget (FGModuleCat k) G).Linear k)
  faithful := inferInstanceAs (Action.forget (FGModuleCat k) G).Faithful
  preservesFiniteLimits :=
    inferInstanceAs (Limits.PreservesFiniteLimits (Action.forget (FGModuleCat k) G))
  preservesFiniteColimits :=
    inferInstanceAs (Limits.PreservesFiniteColimits (Action.forget (FGModuleCat k) G))

/-- The forgetful functor `Rep(G) → Vec` is a symmetric fiber functor. -/
theorem nonempty_symmetricFiberFunctor_fdRep : Nonempty (SymmetricFiberFunctor k (FDRep k G)) :=
  ⟨{ toFiberFunctor := fdRepFiber k G
     map_braiding := fun X Y =>
       Functor.LaxBraided.braided (F := Action.forget (FGModuleCat k) G) X Y }⟩

/-- For the forgetful functor `F : Rep(G) → Vec` of a finite group, `G_F ≅ G`. -/
theorem nonempty_mulEquiv_tannakianGroup_fdRep [Finite G] :
    Nonempty (G ≃* (fdRepFiber k G).tannakianGroup) :=
  ⟨(TannakaDuality.FiniteGroup.equiv k G).trans (fdRepFiber k G).autEquivTannakianGroup⟩

/-- The forgetful functor `Rep(ℤ/2) → Vec_ℚ`, a symmetric fiber functor (EGNO's example after
Definition 9.9.16). -/
def fdRepZModTwoSymmetricFiber :
    SymmetricFiberFunctor ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  toFiberFunctor := fdRepFiber ℚ (Multiplicative (ZMod 2))
  map_braiding X Y :=
    Functor.LaxBraided.braided (F := Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))) X Y

end Rep

section Regular

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [_root_.CategoryTheory.Linear k C] [MonoidalCategory C]

/-- `Hom(X, A_F) = F(X)*` is nonzero whenever `F(X)` is: `A_F` contains every object of `C`. -/
theorem FiberFunctor.nontrivial_regularAlgebra (F : FiberFunctor k C) (X : C)
    [Nontrivial (F.toFunctor.obj X)] : Nontrivial (F.regularAlgebra.obj (op X)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F.toFunctor.obj X)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (F.toFunctor.obj X), ¬ φ v = 0 :=
    not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k v).1 hv)
  refine ⟨⟨(InducedCategory.homMk (ModuleCat.ofHom φ) :
      F.toFunctor.obj X ⟶ 𝟙_ (FGModuleCat k)).op, (InducedCategory.homMk (ModuleCat.ofHom 0) :
      F.toFunctor.obj X ⟶ 𝟙_ (FGModuleCat k)).op, fun h => hφ ?_⟩⟩
  have h' := congrArg (fun f : F.toFunctor.obj X ⟶ 𝟙_ (FGModuleCat k) => f.hom.hom v)
    (Quiver.Hom.op_inj h)
  simpa using h'

/-- The multiplication of `A_F` is `φ · ψ = λ ∘ (φ ⊗ ψ) ∘ μ⁻¹`. -/
theorem FiberFunctor.regularAlgebra_μ (F : FiberFunctor k C) (X Y : C)
    (φ : F.regularAlgebra.obj (op X)) (ψ : F.regularAlgebra.obj (op Y)) :
    Quiver.Hom.unop (Functor.LaxMonoidal.μ F.regularAlgebra (op X) (op Y) (φ, ψ)) =
      Functor.OplaxMonoidal.δ F.toFunctor X Y ≫ (Quiver.Hom.unop φ ⊗ₘ Quiver.Hom.unop ψ) ≫
        (λ_ (𝟙_ (FGModuleCat k))).hom :=
  rfl

/-- For a symmetric fiber functor `F`, `A_F` is commutative: `c(φ · ψ) = ψ · φ`
(Proposition 8.8.8). -/
theorem SymmetricFiberFunctor.regularAlgebra_map_braiding_μ [BraidedCategory C]
    (F : SymmetricFiberFunctor k C) (X Y : Cᵒᵖ) (a : F.regularAlgebra.obj X)
    (b : F.regularAlgebra.obj Y) :
    F.regularAlgebra.map (β_ X Y).hom (Functor.LaxMonoidal.μ F.regularAlgebra X Y (a, b)) =
      Functor.LaxMonoidal.μ F.regularAlgebra Y X (b, a) := by
  have hδ : ∀ X Y : Cᵒᵖ, Functor.LaxMonoidal.μ F.toFunctor.op X Y =
      (Functor.OplaxMonoidal.δ F.toFunctor X.unop Y.unop).op := fun _ _ => rfl
  have hμ : ∀ (A B : (FGModuleCat k)ᵒᵖ)
      (p : (op (𝟙_ (FGModuleCat k)) ⟶ A) × (op (𝟙_ _) ⟶ B)),
      ConcreteCategory.hom
        (Functor.LaxMonoidal.μ (coyoneda.obj (op (𝟙_ (FGModuleCat k)ᵒᵖ))) A B)
        p = (λ_ _).inv ≫ (p.1 ⊗ₘ p.2) := fun _ _ _ => rfl
  have h1 : ∀ X Y : C, F.toFunctor.map (β_ X Y).hom =
      Functor.OplaxMonoidal.δ F.toFunctor X Y ≫ (β_ _ _).hom ≫
        Functor.LaxMonoidal.μ F.toFunctor Y X := by
    intro X Y
    rw [← F.map_braiding X Y, Functor.Monoidal.δ_μ_assoc]
  apply Quiver.Hom.unop_inj
  simp only [FiberFunctor.regularAlgebra, Functor.LaxMonoidal.comp_μ, hδ]
  simp [h1]
  erw [hμ, hμ]
  simp only [unop_comp, unop_tensorHom]
  change _ ≫ _ ≫ _ ≫ (λ_ (𝟙_ (FGModuleCat k))).hom =
    _ ≫ _ ≫ (λ_ (𝟙_ (FGModuleCat k))).hom
  rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
  simp only [unop_tensorUnit, Category.assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id]

/-- For a symmetric fiber functor `F`, the lax monoidal presheaf `A_F` is lax braided, so
`A_F` is a commutative algebra (Proposition 8.8.8). -/
instance SymmetricFiberFunctor.regularAlgebraLaxBraided [BraidedCategory C]
    (F : SymmetricFiberFunctor k C) : F.regularAlgebra.LaxBraided where
  toLaxMonoidal := inferInstance
  braided X Y := by
    ext ⟨a, b⟩
    exact F.regularAlgebra_map_braiding_μ X Y a b

end Regular

section TannakianRegular

variable {C : Type u} [Category.{v} C] [Abelian C] {k : Type v} [Field k] [IsAlgClosed k]
  [CharZero k] [_root_.CategoryTheory.Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [SymmetricCategory C] [IsFusionCategory k C]
  [h : Nonempty (SymmetricFiberFunctor k C)]

include h in
/-- `A_C(X) ≠ 0` for every nonzero `X` of a Tannakian category. -/
theorem nontrivial_tannakianRegularAlgebra (X : C) (hX : ¬ Limits.IsZero X) :
    Nontrivial ((tannakianRegularAlgebra C k).obj (op X)) := by
  have : Nontrivial (h.some.toFunctor.obj X) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hX ((Limits.IsZero.iff_id_eq_zero X).2 (h.some.toFunctor.map_injective ?_))
    ext x
    exact @Subsingleton.elim _ hn _ _
  exact h.some.toFiberFunctor.nontrivial_regularAlgebra X

include h in
/-- `A_C` is commutative: `c(φ · ψ) = ψ · φ`. -/
theorem tannakianRegularAlgebra_map_braiding_μ (X Y : Cᵒᵖ)
    (a : (tannakianRegularAlgebra C k).obj X) (b : (tannakianRegularAlgebra C k).obj Y) :
    (tannakianRegularAlgebra C k).map (β_ X Y).hom
        (Functor.LaxMonoidal.μ (tannakianRegularAlgebra C k) X Y (a, b)) =
      Functor.LaxMonoidal.μ (tannakianRegularAlgebra C k) Y X (b, a) :=
  h.some.regularAlgebra_map_braiding_μ X Y a b

end TannakianRegular

section Super

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [_root_.CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]
  (F : SuperFiberFunctor k C)

/-- `z_F² = 1`. -/
theorem SuperFiberFunctor.parityElement_mul_self : F.parityElement * F.parityElement = 1 := by
  have h : F.parityAut⁻¹ = F.parityAut := Iso.ext (LaxMonoidalFunctor.hom_ext rfl)
  apply Subtype.ext
  change F.parityAut * F.parityAut = 1
  calc F.parityAut * F.parityAut = F.parityAut * F.parityAut⁻¹ := by rw [h]
    _ = 1 := mul_inv_cancel _

/-- `z_F` acts by `-1` on the odd part of `F(X)`. -/
theorem SuperFiberFunctor.parityElement_app_of_mem_one (X : C) {x : F.toFunctor.obj X}
    (hx : x ∈ F.grading X 1) : (F.parityElement.1.hom.hom.app X).hom x = -x := by
  change superParity (F.grading X) x = -x
  simp [decompose_of_mem_same _ hx, decompose_of_mem_ne _ hx (by decide : (1 : ZMod 2) ≠ 0)]

/-- `z_F` is central in `G_F`: a grading-preserving tensor automorphism commutes with the parity. -/
theorem SuperFiberFunctor.parityElement_mem_center :
    F.parityElement ∈ Subgroup.center F.tensorAutGroup := by
  have hp (X : C) (i : ZMod 2) (x : F.toFunctor.obj X) (hx : x ∈ F.grading X i) :
      (F.parityAut.hom.hom.app X).hom x = (-1 : k) ^ i.val • x := by
    change superParity (F.grading X) x = _
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_smul, superParity_apply,
        decompose_of_mem_same _ hx, decompose_of_mem_ne _ hx (by decide : (0 : ZMod 2) ≠ 1),
        sub_zero]
    · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul, superParity_apply,
        decompose_of_mem_same _ hx, decompose_of_mem_ne _ hx (by decide : (1 : ZMod 2) ≠ 0),
        zero_sub]
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  ext X x
  let φ : F.toFunctor.obj X →ₗ[k] F.toFunctor.obj X := (g.1.hom.hom.app X).hom
  let π : F.toFunctor.obj X →ₗ[k] F.toFunctor.obj X := (F.parityAut.hom.hom.app X).hom
  suffices key : ∀ x : F.toFunctor.obj X, φ (π x) = π (φ x) from key x
  intro x
  refine DirectSum.Decomposition.inductionOn (F.grading X) (by simp only [map_zero])
    (fun {i} y => ?_) (fun a b ha hb => by simp only [map_add, ha, hb]) x
  have hπ (j : ZMod 2) (w : F.toFunctor.obj X) (hw : w ∈ F.grading X j) :
      π w = (-1 : k) ^ j.val • w := hp X j w hw
  have hφ : φ y ∈ F.grading X i := g.2 X i y y.2
  rw [hπ i (φ y) hφ, hπ i y y.2, map_smul]

end Super

section YonedaBraided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A]

/-- The algebra `Hom(-, A)` in `C` of a commutative monoid object `A` of `C` with some
nonzero `Hom(X, A)`; this hypothesis supplies the nontriviality condition. -/
def commIndAlgebraOfCommMonObj (h : ∃ X : C, Nontrivial (X ⟶ A)) : CommIndAlgebra C :=
  { obj := yoneda.obj A
    isIndObject := Limits.isIndObject_yoneda A
    laxMonoidal := yonedaMonLaxMonoidal A
    braided := (yonedaMonLaxBraided A).braided
    nontrivial := h }

/-- The regular module of an algebra `B` in `C`, `B` acting on itself by multiplication. -/
def CommIndAlgebra.regularMod (B : CommIndAlgebra C) : B.Mod where
  obj := B.obj
  isIndObject := B.isIndObject
  act := Functor.LaxMonoidal.μ B.obj
  act_natural_left := Functor.LaxMonoidal.μ_natural_left B.obj
  act_natural_right := fun X _ _ g => Functor.LaxMonoidal.μ_natural_right B.obj X g
  act_assoc := Functor.LaxMonoidal.associativity B.obj
  act_unit := Functor.LaxMonoidal.right_unitality B.obj

/-- An endomorphism `f` of `A` with `f(x) y = f(x y)` is an endomorphism of the regular
module of `Hom(-, A)`, acting by postcomposition. -/
def commMonObjRegularModHom (h : ∃ X : C, Nontrivial (X ⟶ A)) (f : A ⟶ A)
    (hf : f ▷ A ≫ MonObj.mul = MonObj.mul ≫ f) :
    CommIndAlgebra.Mod.Hom (commIndAlgebraOfCommMonObj A h).regularMod
      (commIndAlgebraOfCommMonObj A h).regularMod where
  hom := yoneda.map f
  comm X Y := by
    ext ⟨a, b⟩
    change unop X ⟶ A at a
    change unop Y ⟶ A at b
    change ((a ⊗ₘ b) ≫ MonObj.mul) ≫ f = ((a ≫ f) ⊗ₘ b) ≫ MonObj.mul
    rw [Category.assoc, ← hf, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

end YonedaBraided

section YonedaHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A morphism `f : A → B` of commutative monoid objects of `C` gives a homomorphism of
algebras `Hom(-, A) → Hom(-, B)`, postcomposition with `f`. -/
theorem isMonoidal_yoneda_map_of_isMonHom (A B : C) [MonObj A] [IsCommMonObj A] [MonObj B]
    [IsCommMonObj B] (hA : ∃ X : C, Nontrivial (X ⟶ A)) (hB : ∃ X : C, Nontrivial (X ⟶ B))
    (f : A ⟶ B) [IsMonHom f] :
    NatTrans.IsMonoidal (show (commIndAlgebraOfCommMonObj A hA).obj ⟶
      (commIndAlgebraOfCommMonObj B hB).obj from yoneda.map f) where
  unit := by
    ext ⟨⟩
    change (MonObj.one : 𝟙_ C ⟶ A) ≫ f = MonObj.one
    exact IsMonHom.one_hom f
  tensor X Y := by
    ext ⟨a, b⟩
    change unop X ⟶ A at a
    change unop Y ⟶ A at b
    change ((a ⊗ₘ b) ≫ MonObj.mul) ≫ f = ((a ≫ f) ⊗ₘ (b ≫ f)) ≫ MonObj.mul
    rw [Category.assoc, IsMonHom.mul_hom f, tensorHom_comp_tensorHom_assoc]

end YonedaHom

section RestrictScalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Restriction of scalars of the regular module along a homomorphism of algebras
`τ : A → B` (a monoidal natural transformation): `B` is a right `A`-module by `b · a = b τ(a)`. -/
def CommIndAlgebra.modOfHom (A B : CommIndAlgebra C) (τ : A.obj ⟶ B.obj)
    [NatTrans.IsMonoidal τ] : A.Mod where
  obj := B.obj
  isIndObject := B.isIndObject
  act X Y := B.obj.obj X ◁ τ.app Y ≫ Functor.LaxMonoidal.μ B.obj X Y
  act_natural_left f Y := by
    rw [← whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_left, Category.assoc]
  act_natural_right X Y Y' g := by
    rw [← whiskerLeft_comp_assoc, τ.naturality, whiskerLeft_comp_assoc,
      Functor.LaxMonoidal.μ_natural_right, Category.assoc]
  act_assoc X Y Z := by
    ext ⟨⟨b, a⟩, c⟩
    have h1 := congrArg (fun f : A.obj.obj Y ⊗ A.obj.obj Z ⟶ B.obj.obj (Y ⊗ Z) => f (a, c))
      (NatTrans.IsMonoidal.tensor (τ := τ) Y Z)
    have h2 := congrArg (fun f : (B.obj.obj X ⊗ B.obj.obj Y) ⊗ B.obj.obj Z ⟶
        B.obj.obj (X ⊗ (Y ⊗ Z)) => f ((b, τ.app Y a), τ.app Z c))
      (Functor.LaxMonoidal.associativity B.obj X Y Z)
    exact h2.trans (congrArg (fun x => Functor.LaxMonoidal.μ B.obj X (Y ⊗ Z) (b, x)) h1.symm)
  act_unit X := by
    rw [Category.assoc, ← whiskerLeft_comp_assoc, NatTrans.IsMonoidal.unit (τ := τ)]
    exact Functor.LaxMonoidal.right_unitality B.obj X

end RestrictScalars

section SplitAlgebra

open ModuleCat.MonModuleEquivalenceAlgebra

/-- The split algebra `ℚ × ℚ` as an object of `Vec_ℚ`. -/
abbrev ratSplitObj : ModuleCat.{0} ℚ := ModuleCat.of ℚ (AlgCat.of ℚ (ℚ × ℚ))

/-- `ℚ × ℚ` is a monoid object of `Vec_ℚ`. -/
instance monObjRatSplitObj : MonObj ratSplitObj := inverseObj (AlgCat.of ℚ (ℚ × ℚ))

/-- `ℚ × ℚ` is a commutative monoid object of `Vec_ℚ`. -/
instance isCommMonObjRatSplitObj : IsCommMonObj ratSplitObj where
  mul_comm := ModuleCat.MonoidalCategory.tensor_ext fun (x y : ℚ × ℚ) => by
    change (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom (y ⊗ₜ[ℚ] x) =
      (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom (x ⊗ₜ[ℚ] y)
    simp only [inverseObj_mul, ModuleCat.hom_ofHom]
    rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]

/-- Multiplication by the idempotent `(1, 0)` of `ℚ × ℚ`. -/
def ratSplitIdempotent : ratSplitObj ⟶ ratSplitObj :=
  ModuleCat.ofHom (LinearMap.mulLeft ℚ ((1, 0) : ℚ × ℚ))

/-- `(1, 0) · (x y) = ((1, 0) · x) y`. -/
theorem ratSplitIdempotent_whiskerRight_mul :
    ratSplitIdempotent ▷ ratSplitObj ≫ MonObj.mul = MonObj.mul ≫ ratSplitIdempotent :=
  ModuleCat.MonoidalCategory.tensor_ext fun (x y : ℚ × ℚ) => by
    change (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
        (((1, 0) * x : ℚ × ℚ) ⊗ₜ[ℚ] y) =
      ((1, 0) : ℚ × ℚ) * (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom (x ⊗ₜ[ℚ] y)
    simp only [inverseObj_mul, ModuleCat.hom_ofHom]
    rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_assoc]

/-- Multiplication by `(1, 0)` is not the identity of `ℚ × ℚ`. -/
theorem ratSplitIdempotent_ne_id : ratSplitIdempotent ≠ 𝟙 ratSplitObj := fun h => by
  have := congrArg (fun g : ratSplitObj ⟶ ratSplitObj => g.hom ((0, 1) : ℚ × ℚ)) h
  change ((1, 0) * (0, 1) : ℚ × ℚ) = (0, 1) at this
  simp at this

/-- `End(ℚ × ℚ)` is nonzero. -/
theorem exists_nontrivial_hom_ratSplitObj : ∃ X : ModuleCat.{0} ℚ, Nontrivial (X ⟶ ratSplitObj) :=
  ⟨ratSplitObj, nontrivial_of_ne _ _ ratSplitIdempotent_ne_id⟩

/-- The split commutative algebra `ℚ × ℚ = Fun({0, 1}, ℚ)` of `Vec_ℚ`, an algebra in `Vec_ℚ` in the
§9.10 (ind-object) sense: nonzero, commutative, unital, and not the unit algebra `ℚ`. -/
def ratSplitAlgebra : CommIndAlgebra (ModuleCat.{0} ℚ) :=
  commIndAlgebraOfCommMonObj ratSplitObj exists_nontrivial_hom_ratSplitObj

/-- The regular right module of the split algebra `ℚ × ℚ` of `Vec_ℚ`, an object of `C_A`. -/
def ratSplitRegularMod : ratSplitAlgebra.Mod :=
  ratSplitAlgebra.regularMod

/-- The endomorphism of the regular `ℚ × ℚ`-module given by multiplication by the idempotent
`(1, 0)`, a morphism of `C_A` that is neither zero nor the identity. -/
def ratSplitIdempotentModHom : CommIndAlgebra.Mod.Hom ratSplitRegularMod ratSplitRegularMod :=
  commMonObjRegularModHom ratSplitObj exists_nontrivial_hom_ratSplitObj ratSplitIdempotent
    ratSplitIdempotent_whiskerRight_mul

/-- The idempotent module endomorphism is not the identity of `C_A`. -/
theorem ratSplitIdempotentModHom_ne_id : ratSplitIdempotentModHom ≠ 𝟙 ratSplitRegularMod :=
  fun h => ratSplitIdempotent_ne_id <| by
    have := congrArg (fun g : ratSplitRegularMod ⟶ ratSplitRegularMod =>
      g.hom.app (op ratSplitObj) (𝟙 ratSplitObj)) h
    change 𝟙 ratSplitObj ≫ ratSplitIdempotent = 𝟙 ratSplitObj at this
    rwa [Category.id_comp] at this

/-- The swap `(x, y) ↦ (y, x)` of `ℚ × ℚ`. -/
def ratSplitSwap : ratSplitObj ⟶ ratSplitObj :=
  ModuleCat.ofHom (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

/-- Non-example: the swap of `ℚ × ℚ` gives a morphism of ind-objects
`Hom(-, ℚ × ℚ) → Hom(-, ℚ × ℚ)` that is not a morphism of `C_A` on the regular module:
`swap((1, 0) · (1, 0)) = (0, 1)`, while `swap(1, 0) · (1, 0) = 0`. -/
theorem not_exists_modHom_hom_eq_ratSplitSwap :
    ¬ ∃ h : CommIndAlgebra.Mod.Hom ratSplitRegularMod ratSplitRegularMod,
      h.hom = yoneda.map ratSplitSwap := by
  rintro ⟨h, hh⟩
  have h1 := types_congr_hom (h.comm (op ratSplitObj) (op ratSplitObj))
    (𝟙 ratSplitObj, 𝟙 ratSplitObj)
  rw [hh] at h1
  change ((𝟙 ratSplitObj ⊗ₘ 𝟙 ratSplitObj) ≫ MonObj.mul) ≫ ratSplitSwap =
    ((𝟙 ratSplitObj ≫ ratSplitSwap) ⊗ₘ 𝟙 ratSplitObj) ≫ MonObj.mul at h1
  have h2 := congrArg (fun g : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj =>
    g.hom (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) h1
  change (LinearEquiv.prodComm ℚ ℚ ℚ)
      ((MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
        (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) =
    (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
      ((LinearEquiv.prodComm ℚ ℚ ℚ ((1, 0) : ℚ × ℚ)) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) at h2
  simp only [inverseObj_mul, ModuleCat.hom_ofHom] at h2
  rw [LinearMap.mul'_apply, LinearMap.mul'_apply] at h2
  simp at h2

/-- EGNO Example 9.10.1(1) for `ratSplitAlgebra`: on the elements of `Hom(𝟙, ℚ × ℚ) = ℚ × ℚ`
(the maps `1 ↦ x`), the multiplication is the componentwise product. -/
theorem ratSplitAlgebra_μ_apply (x y : ℚ × ℚ) :
    (Functor.LaxMonoidal.μ ratSplitAlgebra.obj (op (𝟙_ (ModuleCat.{0} ℚ))) (op (𝟙_ _))
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) x),
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) y)) :
        𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj).hom
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = x * y := by
  change (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
    ((LinearMap.toSpanSingleton ℚ (ℚ × ℚ) x 1) ⊗ₜ[ℚ] (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) y 1)) = _
  simp only [inverseObj_mul, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
  rw [LinearMap.mul'_apply]

/-- EGNO Example 9.10.1(1) for `ratSplitAlgebra`: the unit is `(1, 1)`. -/
theorem ratSplitAlgebra_ε_apply :
    ((Functor.LaxMonoidal.ε ratSplitAlgebra.obj PUnit.unit : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj).hom
      (1 : ℚ)) = ((1, 1) : ℚ × ℚ) := by
  change (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj).hom 1 = _
  simp only [inverseObj_one, ModuleCat.hom_ofHom]
  rfl

/-- A vector space with a nonzero vector has a nonzero endomorphism, the identity. -/
theorem exists_nontrivial_hom_of_ne_zero (W : ModuleCat.{0} ℚ) (w : W) (hw : w ≠ 0) :
    ∃ X : ModuleCat.{0} ℚ, Nontrivial (X ⟶ W) :=
  ⟨W, nontrivial_of_ne (𝟙 W) 0 fun h => hw (congrArg (fun f : W ⟶ W => f.hom w) h)⟩

/-- The unit algebra `A = ℚ` of `Vec_ℚ`, `Hom(-, ℚ)`, in the §9.10 (ind-object) sense. -/
def ratUnitAlgebra : CommIndAlgebra (ModuleCat.{0} ℚ) :=
  commIndAlgebraOfCommMonObj (𝟙_ (ModuleCat.{0} ℚ))
    (exists_nontrivial_hom_of_ne_zero _ (1 : ℚ) (one_ne_zero : (1 : ℚ) ≠ 0))

/-- The first projection `ℚ × ℚ → ℚ`. -/
def ratSplitFst : ratSplitObj ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)

/-- The first projection `ℚ × ℚ → ℚ` is a morphism of monoid objects. -/
instance isMonHomRatSplitFst : IsMonHom ratSplitFst where
  one_hom := by
    ext
    change ((MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj).hom (1 : ℚ)).1 = (1 : ℚ)
    simp only [inverseObj_one, ModuleCat.hom_ofHom]
    rfl
  mul_hom := ModuleCat.MonoidalCategory.tensor_ext fun (x y : ℚ × ℚ) => by
    change ((MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom (x ⊗ₜ[ℚ] y)).1 =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom (x.1 ⊗ₜ[ℚ] y.1)
    simp only [inverseObj_mul, ModuleCat.hom_ofHom]
    rw [LinearMap.mul'_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    rfl

/-- `ℚ` as a right module over the split algebra `ℚ × ℚ` through the first projection,
`m · (x, y) = m x`: an object of `C_A` other than `A` itself. -/
def ratSplitFstMod : ratSplitAlgebra.Mod :=
  @CommIndAlgebra.modOfHom _ _ _ _ ratSplitAlgebra ratUnitAlgebra (yoneda.map ratSplitFst)
    (isMonoidal_yoneda_map_of_isMonHom ratSplitObj (𝟙_ (ModuleCat.{0} ℚ)) _ _ ratSplitFst)

/-- A value of the action: in the module `ℚ` over `ℚ × ℚ` through the first projection, on the
elements `1 ↦ m` of `Hom(ℚ, ℚ)` and `1 ↦ x` of `Hom(ℚ, ℚ × ℚ)`, `m · x = m x₁`. -/
theorem ratSplitFstMod_act_apply (m : ℚ) (x : ℚ × ℚ) :
    (ratSplitFstMod.act (op (𝟙_ (ModuleCat.{0} ℚ))) (op (𝟙_ _))
        ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ m) :
            𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)),
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) x) :
            𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj)) :
        𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)).hom
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = m * x.1 := by
  change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom
    ((LinearMap.toSpanSingleton ℚ ℚ m 1) ⊗ₜ[ℚ] (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) x 1).1) = _
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  simp only [LinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, one_mul]


/-- The module `ℚ` through the first projection is not isomorphic to the regular module of
`ℚ × ℚ`: on it all elements have the same product with the idempotent `(0, 1)`, and on the
regular module `1 · (0, 1) = (0, 1)` is not `0 · (0, 1) = 0`. -/
theorem not_nonempty_iso_ratSplitRegularMod_ratSplitFstMod :
    ¬ Nonempty (ratSplitRegularMod ≅ ratSplitFstMod) := by
  rintro ⟨φ⟩
  let a₀ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (0, 1))
  have h0 : a₀ ≫ ratSplitFst = 0 := by
    ext
    change (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (0, 1) (1 : ℚ)).1 = (0 : ℚ)
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
  have hconst (m m' : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) :
      ratSplitFstMod.act (op (𝟙_ (ModuleCat.{0} ℚ))) (op (𝟙_ (ModuleCat.{0} ℚ))) (m, a₀) =
        ratSplitFstMod.act (op (𝟙_ (ModuleCat.{0} ℚ))) (op (𝟙_ (ModuleCat.{0} ℚ))) (m', a₀) := by
    change (m ⊗ₘ (a₀ ≫ ratSplitFst)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (m' ⊗ₘ (a₀ ≫ ratSplitFst)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
    rw [h0, MonoidalPreadditive.tensor_zero, MonoidalPreadditive.tensor_zero]
  let u : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj := MonObj.one
  let z : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj := 0
  have h1 := φ.hom.app_act (op (𝟙_ (ModuleCat.{0} ℚ))) (op (𝟙_ (ModuleCat.{0} ℚ))) u a₀
  have h2 := φ.hom.app_act (op (𝟙_ (ModuleCat.{0} ℚ))) (op (𝟙_ (ModuleCat.{0} ℚ))) z a₀
  have h3 := h1.trans ((hconst _ _).trans h2.symm)
  have hinj : Function.Injective (φ.hom.hom.app
      (op (𝟙_ (ModuleCat.{0} ℚ)) ⊗ op (𝟙_ (ModuleCat.{0} ℚ)))) := by
    intro x y hxy
    have hx := types_congr_hom (congrArg (fun k : ratSplitRegularMod ⟶ ratSplitRegularMod =>
      k.hom.app (op (𝟙_ (ModuleCat.{0} ℚ)) ⊗ op (𝟙_ (ModuleCat.{0} ℚ)))) φ.hom_inv_id) x
    have hy := types_congr_hom (congrArg (fun k : ratSplitRegularMod ⟶ ratSplitRegularMod =>
      k.hom.app (op (𝟙_ (ModuleCat.{0} ℚ)) ⊗ op (𝟙_ (ModuleCat.{0} ℚ)))) φ.hom_inv_id) y
    exact hx.symm.trans ((congrArg (φ.inv.hom.app _) hxy).trans hy)
  have h4 := hinj h3
  change (u ⊗ₘ a₀) ≫ MonObj.mul = (z ⊗ₘ a₀) ≫ MonObj.mul at h4
  have h5 := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj =>
    (g.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))).2) h4
  change ((MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
      ((MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj).hom (1 : ℚ) ⊗ₜ[ℚ]
        LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (0, 1) (1 : ℚ))).2 =
    ((MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
      ((0 : ℚ × ℚ) ⊗ₜ[ℚ] LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (0, 1) (1 : ℚ))).2 at h5
  simp only [inverseObj_mul, inverseObj_one, ModuleCat.hom_ofHom, TensorProduct.zero_tmul,
    map_zero, LinearMap.toSpanSingleton_apply, one_smul] at h5
  rw [LinearMap.mul'_apply] at h5
  change ((algebraMap ℚ (ℚ × ℚ) 1) * ((0, 1) : ℚ × ℚ)).2 = (0 : ℚ) at h5
  simp at h5

/-- The mean `(x, y) ↦ (x + y) / 2`, a linear map `ℚ × ℚ → ℚ` that preserves the unit and
not the multiplication. -/
def ratSplitMean : ratSplitObj ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom ((2 : ℚ)⁻¹ • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ))

/-- Non-example: `m · (x, y) = m (x + y) / 2`, for which the unit `(1, 1)` acts trivially, is the
action of no right module over the split algebra `ℚ × ℚ` on (an ind-object isomorphic to) `ℚ`: it
is not associative, as `(m · (1, -1)) · (1, -1) = 0` and `m · ((1, -1) (1, -1)) = m`. -/
theorem not_exists_mod_act_eq_ratSplitMean :
    ¬ ∃ (M : ratSplitAlgebra.Mod) (e : M.obj ≅ yoneda.obj (𝟙_ (ModuleCat.{0} ℚ))),
      ∀ (X Y : (ModuleCat.{0} ℚ)ᵒᵖ) (m : M.obj.obj X) (a : unop Y ⟶ ratSplitObj),
        e.hom.app (X ⊗ Y) (M.act X Y (m, a)) =
          ((e.hom.app X m : unop X ⟶ 𝟙_ (ModuleCat.{0} ℚ)) ⊗ₘ (a ≫ ratSplitMean)) ≫
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  rintro ⟨M, e, h⟩
  let a : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, -1))
  have ha : a ≫ ratSplitMean = 0 := by
    ext
    change ((2 : ℚ)⁻¹ • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ))
      (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, -1) (1 : ℚ)) = (0 : ℚ)
    simp [LinearMap.toSpanSingleton_apply]
  let I : (ModuleCat.{0} ℚ)ᵒᵖ := op (𝟙_ (ModuleCat.{0} ℚ))
  have hinj (X : (ModuleCat.{0} ℚ)ᵒᵖ) : Function.Injective (e.hom.app X) := fun x y hxy =>
    (types_congr_hom (e.hom_inv_id_app X) x).symm.trans
      ((congrArg (e.inv.app X) hxy).trans (types_congr_hom (e.hom_inv_id_app X) y))
  let m : M.obj.obj I := e.inv.app I (𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
  let m' : M.obj.obj I := e.inv.app I (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ))
  have hm : e.hom.app I m = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
    types_congr_hom (e.inv_hom_id_app I) (𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
  have hm' : e.hom.app I m' = (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) :=
    types_congr_hom (e.inv_hom_id_app I) (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ))
  have h1 : M.act I I (m, a) = M.act I I (m', a) := by
    apply hinj
    rw [h I I m a, h I I m' a, ha, MonoidalPreadditive.tensor_zero,
      MonoidalPreadditive.tensor_zero]
  have h2 := congrArg (e.hom.app (I ⊗ (I ⊗ I))) (M.act_mul_eq_of_act_eq I I I m m' a a h1)
  change e.hom.app (I ⊗ (I ⊗ I)) (M.act I (I ⊗ I) (m, (a ⊗ₘ a) ≫ MonObj.mul)) =
    e.hom.app (I ⊗ (I ⊗ I)) (M.act I (I ⊗ I) (m', (a ⊗ₘ a) ≫ MonObj.mul)) at h2
  rw [h I (I ⊗ I) m ((a ⊗ₘ a) ≫ MonObj.mul), h I (I ⊗ I) m' ((a ⊗ₘ a) ≫ MonObj.mul), hm, hm',
    MonoidalPreadditive.zero_tensor, Limits.zero_comp] at h2
  have h3 := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℚ) ⊗ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⟶
    𝟙_ (ModuleCat.{0} ℚ) => g.hom ((1 : ℚ) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h2
  change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom ((1 : ℚ) ⊗ₜ[ℚ]
      ((2 : ℚ)⁻¹ • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ))
        ((MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom
          (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, -1) (1 : ℚ) ⊗ₜ[ℚ]
            LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, -1) (1 : ℚ)))) = (0 : ℚ) at h3
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at h3
  simp only [inverseObj_mul, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at h3
  rw [LinearMap.mul'_apply] at h3
  norm_num at h3

end SplitAlgebra

section FusionExample

/-- The identity of `ℚ` is not zero in the category of finite-dimensional vector spaces. -/
theorem id_fgRatUnit_ne_zero : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ≠ 0 := fun h =>
  (one_ne_zero : (1 : ℚ) ≠ 0)
    (congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) => f.hom.hom (1 : ℚ)) h)

/-- `End(ℚ)` is nonzero in the category of finite-dimensional vector spaces. -/
theorem exists_nontrivial_hom_fgRatUnit :
    ∃ X : FGModuleCat.{0} ℚ, Nontrivial (X ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) :=
  ⟨𝟙_ (FGModuleCat.{0} ℚ), nontrivial_of_ne _ _ id_fgRatUnit_ne_zero⟩

/-- The unit algebra `ℚ = Hom(-, ℚ)` of the category of finite-dimensional `ℚ`-vector spaces (a
symmetric fusion category), an algebra in the §9.10 (ind-object) sense. -/
def fgRatUnitAlgebra : CommIndAlgebra (FGModuleCat.{0} ℚ) :=
  commIndAlgebraOfCommMonObj (𝟙_ (FGModuleCat.{0} ℚ)) exists_nontrivial_hom_fgRatUnit

/-- Multiplication by `2` on the regular module of the unit algebra of finite-dimensional
`ℚ`-vector spaces, a morphism of `C_A`. -/
def fgRatUnitTwoModHom :
    CommIndAlgebra.Mod.Hom fgRatUnitAlgebra.regularMod fgRatUnitAlgebra.regularMod :=
  commMonObjRegularModHom (𝟙_ (FGModuleCat.{0} ℚ)) exists_nontrivial_hom_fgRatUnit
    ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
    (by
      rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Category.comp_id])

/-- Multiplication by `2` is not the identity of the regular module. -/
theorem fgRatUnitTwoModHom_ne_id : fgRatUnitTwoModHom ≠ 𝟙 fgRatUnitAlgebra.regularMod :=
  fun h => by
    have h1 := congrArg (fun g : fgRatUnitAlgebra.regularMod ⟶ fgRatUnitAlgebra.regularMod =>
      g.hom.app (op (𝟙_ (FGModuleCat.{0} ℚ))) (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))) h
    change 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ≫ ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) at h1
    rw [Category.id_comp] at h1
    have h2 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
      f.hom.hom (1 : ℚ)) h1
    change (2 : ℚ) • (1 : ℚ) = 1 at h2
    norm_num at h2

end FusionExample

section IndAlgebraOfVec

open Limits

/-- The presheaf `V ↦ Hom(V, M)` on finite-dimensional `ℚ`-vector spaces of a
`ℚ`-vector space `M`. -/
abbrev fgRatRestrictedYoneda (M : ModuleCat.{0} ℚ) : (FGModuleCat.{0} ℚ)ᵒᵖ ⥤ Type :=
  (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).op ⋙ yoneda.obj M

/-- Every `ℚ`-vector space `M` is an ind-object of the category of finite-dimensional ones: the
presheaf `V ↦ Hom(V, M)` is left exact, over an essentially small category with finite
colimits. -/
theorem isIndObject_fgRatRestrictedYoneda (M : ModuleCat.{0} ℚ) :
    IsIndObject (fgRatRestrictedYoneda M) := by
  have : PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).op :=
    preservesFiniteLimits_op _
  have : PreservesFiniteLimits (fgRatRestrictedYoneda M) := comp_preservesFiniteLimits _ _
  have := isFiltered_costructuredArrow_yoneda_of_preservesFiniteLimits (fgRatRestrictedYoneda M)
  have : EssentiallySmall.{0} (CostructuredArrow yoneda (fgRatRestrictedYoneda M)) :=
    (essentiallySmall_congr
      (CategoryOfElements.costructuredArrowYonedaEquivalence (fgRatRestrictedYoneda M))).1
      inferInstance
  have := finallySmall_of_essentiallySmall.{0}
    (CostructuredArrow yoneda (fgRatRestrictedYoneda M))
  exact isIndObject_of_isFiltered_of_finallySmall _

variable (M : ModuleCat.{0} ℚ) [MonObj M]

/-- `V ↦ Hom(V, M)` is lax monoidal for a monoid object `M` of `Vec_ℚ`:
`(f, g) ↦ (f ⊗ g) ≫ μ`, unit `η`. -/
@[instance_reducible]
def fgRatRestrictedYonedaLaxMonoidal : (fgRatRestrictedYoneda M).LaxMonoidal :=
  letI := yonedaMonLaxMonoidal M
  inferInstance

/-- The algebra in the category of finite-dimensional `ℚ`-vector spaces, in the §9.10
(ind-object) sense, of a commutative monoid object `M` of `Vec_ℚ` with a nonzero vector `m`. -/
def fgRatCommIndAlgebra [IsCommMonObj M] (m : M) (hm : m ≠ 0) :
    CommIndAlgebra (FGModuleCat.{0} ℚ) where
  obj := fgRatRestrictedYoneda M
  isIndObject := isIndObject_fgRatRestrictedYoneda M
  laxMonoidal := fgRatRestrictedYonedaLaxMonoidal M
  braided X Y := by
    ext ⟨a, b⟩
    change (β_ (unop Y).obj (unop X).obj).hom ≫ 𝟙 _ ≫
      ((a : (unop X).obj ⟶ M) ⊗ₘ (b : (unop Y).obj ⟶ M)) ≫ MonObj.mul =
        𝟙 _ ≫ ((b : (unop Y).obj ⟶ M) ⊗ₘ (a : (unop X).obj ⟶ M)) ≫ MonObj.mul
    rw [Category.id_comp, Category.id_comp, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm]
  nontrivial := ⟨𝟙_ (FGModuleCat.{0} ℚ),
    ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M m) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ M),
      (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ M), fun h => hm (by
        have h1 := congrArg (fun k : 𝟙_ (ModuleCat.{0} ℚ) ⟶ M => k.hom (1 : ℚ)) h
        change LinearMap.toSpanSingleton ℚ M m 1 = 0 at h1
        rwa [LinearMap.toSpanSingleton_apply, one_smul] at h1)⟩⟩

end IndAlgebraOfVec

section PolynomialAlgebra

open ModuleCat.MonModuleEquivalenceAlgebra Polynomial

/-- The polynomial algebra `ℚ[x]` as an object of `Vec_ℚ`. -/
abbrev ratPolynomialObj : ModuleCat.{0} ℚ := ModuleCat.of ℚ (AlgCat.of ℚ ℚ[X])

/-- `ℚ[x]` is a monoid object of `Vec_ℚ`. -/
@[instance_reducible]
def monObjRatPolynomialObj : MonObj ratPolynomialObj := inverseObj (AlgCat.of ℚ ℚ[X])

attribute [local instance] monObjRatPolynomialObj

/-- `ℚ[x]` is a commutative monoid object of `Vec_ℚ`. -/
instance isCommMonObjRatPolynomialObj : IsCommMonObj ratPolynomialObj where
  mul_comm := ModuleCat.MonoidalCategory.tensor_ext fun (x y : ℚ[X]) => by
    change (MonObj.mul : ratPolynomialObj ⊗ ratPolynomialObj ⟶ ratPolynomialObj).hom
        (y ⊗ₜ[ℚ] x) =
      (MonObj.mul : ratPolynomialObj ⊗ ratPolynomialObj ⟶ ratPolynomialObj).hom (x ⊗ₜ[ℚ] y)
    simp only [inverseObj_mul, ModuleCat.hom_ofHom]
    rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]

/-- EGNO Example 9.10.1(1): the polynomial algebra `ℚ[x]`, a commutative algebra with unit of
infinite dimension, is an algebra in the category of finite-dimensional `ℚ`-vector spaces (a
symmetric fusion category) in the §9.10 sense: the ind-object `V ↦ Hom(V, ℚ[x])`. -/
def fgRatPolynomialAlgebra : CommIndAlgebra (FGModuleCat.{0} ℚ) :=
  fgRatCommIndAlgebra ratPolynomialObj (1 : ℚ[X]) one_ne_zero

/-- The algebra `ℚ[x]` is an ind-object and no object of the category of finite-dimensional
`ℚ`-vector spaces: its presheaf is not representable. -/
theorem fgRatPolynomialAlgebra_not_representable :
    ¬ ∃ V : FGModuleCat.{0} ℚ, Nonempty (yoneda.obj V ≅ fgRatPolynomialAlgebra.obj) := by
  rintro ⟨V, ⟨e⟩⟩
  let u : V.obj ⟶ ratPolynomialObj := e.hom.app (op V) (𝟙 V)
  have hu (f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ V) :
      e.hom.app (op (𝟙_ (FGModuleCat.{0} ℚ))) f = f.hom ≫ u := by
    have h := types_congr_hom (e.hom.naturality f.op) (𝟙 V)
    change e.hom.app (op (𝟙_ (FGModuleCat.{0} ℚ))) (f ≫ 𝟙 V) = f.hom ≫ u at h
    rwa [Category.comp_id] at h
  have hsurj : Function.Surjective u.hom := by
    intro p
    let g : fgRatPolynomialAlgebra.obj.obj (op (𝟙_ (FGModuleCat.{0} ℚ))) :=
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[X] p) :
        𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj)
    have h1 : e.hom.app (op (𝟙_ (FGModuleCat.{0} ℚ))) (e.inv.app _ g) = g :=
      types_congr_hom (e.inv_hom_id_app (op (𝟙_ (FGModuleCat.{0} ℚ)))) g
    rw [hu] at h1
    refine ⟨(e.inv.app (op (𝟙_ (FGModuleCat.{0} ℚ))) g).hom.hom (1 : ℚ), ?_⟩
    have h2 := congrArg (fun k : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj => k.hom (1 : ℚ)) h1
    change u.hom ((e.inv.app (op (𝟙_ (FGModuleCat.{0} ℚ))) g).hom.hom (1 : ℚ)) =
      LinearMap.toSpanSingleton ℚ ℚ[X] p 1 at h2
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at h2
  have hV : Module.Finite ℚ V.obj := V.property
  exact Polynomial.not_finite (Module.Finite.of_surjective u.hom hsurj)

/-- EGNO Example 9.10.1(1) for `fgRatPolynomialAlgebra`: on the elements of
`Hom(ℚ, ℚ[x]) = ℚ[x]` (the maps `1 ↦ p`), the multiplication is the product of polynomials. -/
theorem fgRatPolynomialAlgebra_μ_apply (p q : ℚ[X]) :
    (Functor.LaxMonoidal.μ fgRatPolynomialAlgebra.obj (op (𝟙_ (FGModuleCat.{0} ℚ))) (op (𝟙_ _))
        ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[X] p) :
            𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj),
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[X] q) :
            𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj)) :
        𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj).hom
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = p * q := by
  change (MonObj.mul : ratPolynomialObj ⊗ ratPolynomialObj ⟶ ratPolynomialObj).hom
    ((LinearMap.toSpanSingleton ℚ ℚ[X] p 1) ⊗ₜ[ℚ] (LinearMap.toSpanSingleton ℚ ℚ[X] q 1)) = _
  simp only [inverseObj_mul, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
  rw [LinearMap.mul'_apply]

/-- EGNO Example 9.10.1(1) for `fgRatPolynomialAlgebra`: the unit is the polynomial `1`. -/
theorem fgRatPolynomialAlgebra_ε_apply :
    ((Functor.LaxMonoidal.ε fgRatPolynomialAlgebra.obj PUnit.unit :
      𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj).hom (1 : ℚ)) = (1 : ℚ[X]) := by
  change (𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≫
    (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratPolynomialObj)).hom 1 = _
  simp only [Category.id_comp, inverseObj_one, ModuleCat.hom_ofHom]
  exact map_one (algebraMap ℚ ℚ[X])

end PolynomialAlgebra

section SymmetricAlgebra

open ModuleCat.MonModuleEquivalenceAlgebra

variable (V : ModuleCat.{0} ℚ)

/-- The symmetric algebra `S•(V)` of a `ℚ`-vector space as an object of `Vec_ℚ`. -/
abbrev symmetricAlgebraObj : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (AlgCat.of ℚ (SymmetricAlgebra ℚ V))

/-- `S•(V)` is a monoid object of `Vec_ℚ`. -/
instance monObjSymmetricAlgebraObj : MonObj (symmetricAlgebraObj V) :=
  inverseObj (AlgCat.of ℚ (SymmetricAlgebra ℚ V))

/-- `S•(V)` is a commutative monoid object of `Vec_ℚ`. -/
instance isCommMonObjSymmetricAlgebraObj : IsCommMonObj (symmetricAlgebraObj V) where
  mul_comm := ModuleCat.MonoidalCategory.tensor_ext fun (x y : SymmetricAlgebra ℚ V) => by
    change (MonObj.mul : symmetricAlgebraObj V ⊗ symmetricAlgebraObj V ⟶ _).hom
        (y ⊗ₜ[ℚ] x) = (MonObj.mul : symmetricAlgebraObj V ⊗ symmetricAlgebraObj V ⟶ _).hom
        (x ⊗ₜ[ℚ] y)
    simp only [inverseObj_mul, ModuleCat.hom_ofHom]
    rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]

/-- EGNO Example 9.10.1(2) over the category of finite-dimensional `ℚ`-vector spaces: for an
object `X`, the symmetric algebra `S•(X)`, the ind-object `W ↦ Hom(W, S•(X))`, is an algebra in
the §9.10 sense. -/
def fgRatSymmetricAlgebra (X : FGModuleCat.{0} ℚ) : CommIndAlgebra (FGModuleCat.{0} ℚ) :=
  fgRatCommIndAlgebra (symmetricAlgebraObj X.obj) (1 : SymmetricAlgebra ℚ X.obj) one_ne_zero

/-- The inclusion `X = S¹(X) ⊂ S•(X)` is an element of the algebra `S•(X)` over `X`, and it is
not zero when `X` has a nonzero vector. -/
theorem fgRatSymmetricAlgebra_ι_ne_zero (X : FGModuleCat.{0} ℚ) (x : X.obj) (hx : x ≠ 0) :
    ((ModuleCat.ofHom (SymmetricAlgebra.ι ℚ X.obj) : X.obj ⟶ symmetricAlgebraObj X.obj) :
      (fgRatSymmetricAlgebra X).obj.obj (op X)) ≠
        (0 : X.obj ⟶ symmetricAlgebraObj X.obj) := by
  intro h
  have h1 := congrArg (fun k : X.obj ⟶ symmetricAlgebraObj X.obj => k.hom x) h
  change SymmetricAlgebra.ι ℚ X.obj x = 0 at h1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ X.obj, ¬ φ x = 0 :=
    not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ x).1 hx)
  apply hφ
  rw [← SymmetricAlgebra.lift_ι_apply φ x, h1, map_zero]

end SymmetricAlgebra

section NonCommutative

/-- Non-example: the presheaf `Hom(-, M)` on the category of types, `M` the monoid of self-maps of
`Bool`, with the multiplication `(f, g) ↦ (f ⊗ g) ≫ μ`, is no algebra in the §9.10 sense: no
algebra is isomorphic to it compatibly with the multiplications and units, as the constant maps
`true` and `false` do not commute under composition. -/
theorem not_exists_commIndAlgebra_iso_yoneda_endBool :
    ¬ ∃ (A : CommIndAlgebra (Type)) (e : A.obj ≅ yoneda.obj endBoolObj),
      letI := yonedaMonLaxMonoidal endBoolObj
      NatTrans.IsMonoidal e.hom := by
  let _ := yonedaMonLaxMonoidal endBoolObj
  rintro ⟨A, e, he⟩
  let a : (yoneda.obj endBoolObj).obj (op PUnit) := ↾fun _ => (fun _ => true)
  let b : (yoneda.obj endBoolObj).obj (op PUnit) := ↾fun _ => (fun _ => false)
  have hμ (x y : (yoneda.obj endBoolObj).obj (op PUnit)) :
      e.hom.app _ (Functor.LaxMonoidal.μ A.obj (op PUnit) (op PUnit)
        (e.inv.app _ x, e.inv.app _ y)) =
      Functor.LaxMonoidal.μ (yoneda.obj endBoolObj) (op PUnit) (op PUnit) (x, y) := by
    have hx : e.hom.app _ (e.inv.app _ x) = x := types_congr_hom (e.inv_hom_id_app (op PUnit)) x
    have hy : e.hom.app _ (e.inv.app _ y) = y := types_congr_hom (e.inv_hom_id_app (op PUnit)) y
    refine (types_congr_hom (NatTrans.IsMonoidal.tensor (τ := e.hom) (op PUnit) (op PUnit))
      (e.inv.app _ x, e.inv.app _ y)).trans ?_
    exact congrArg (Functor.LaxMonoidal.μ (yoneda.obj endBoolObj) (op PUnit) (op PUnit))
      (Prod.ext hx hy)
  have hc := congrArg (e.hom.app _)
    (A.map_braiding_μ (op PUnit) (op PUnit) (e.inv.app _ a) (e.inv.app _ b))
  have h4 := types_congr_hom (e.hom.naturality (β_ (op PUnit) (op PUnit)).hom)
    (Functor.LaxMonoidal.μ A.obj (op PUnit) (op PUnit) (e.inv.app _ a, e.inv.app _ b))
  have key : (yoneda.obj endBoolObj).map (β_ (op PUnit) (op PUnit)).hom
      (Functor.LaxMonoidal.μ (yoneda.obj endBoolObj) (op PUnit) (op PUnit) (a, b)) =
      Functor.LaxMonoidal.μ (yoneda.obj endBoolObj) (op PUnit) (op PUnit) (b, a) := by
    rw [← hμ a b, ← hμ b a, ← hc]
    exact h4.symm
  have h5 : ((β_ PUnit PUnit).hom ≫ (a ⊗ₘ b) ≫ MonObj.mul :
      (PUnit ⊗ PUnit : Type) ⟶ endBoolObj) = (b ⊗ₘ a) ≫ MonObj.mul := key
  have h6 : true = false := congrFun (types_congr_hom h5 (PUnit.unit, PUnit.unit)) true
  exact Bool.noConfusion h6

end NonCommutative

section SuperTest

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [_root_.CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]
  (F : SuperFiberFunctor k C)

/-- `G_F` is not the trivial subgroup `⊥` once some `F(X)` has a nonzero odd vector and `2 ≠ 0`
in `k`: the parity automorphism `z_F` lies in `G_F` and is not `1`.
Catalogue: qt-def-tensor-automorphism-group-and-parity-element-of-a-super-fibe. -/
theorem SuperFiberFunctor.tensorAutGroup_test_ne_bot (h2 : (2 : k) ≠ 0) (X : C)
    {x : F.toFunctor.obj X} (hx : x ∈ F.grading X 1) (hx0 : x ≠ 0) :
    F.parityAut ∈ F.tensorAutGroup ∧ F.tensorAutGroup ≠ ⊥ := by
  refine ⟨F.parityElement.2, fun hbot => hx0 ?_⟩
  have hmem : F.parityAut ∈ F.tensorAutGroup := F.parityElement.2
  rw [hbot, Subgroup.mem_bot] at hmem
  have h := F.parityElement_app_of_mem_one X hx
  change (F.parityAut.hom.hom.app X).hom x = -x at h
  rw [hmem] at h
  change x = -x at h
  have hxx : x + x = 0 := by
    nth_rw 2 [h]
    exact add_neg_cancel x
  rw [← two_smul k x] at hxx
  exact (smul_eq_zero.1 hxx).resolve_left h2

end SuperTest

end CategoryTheory
