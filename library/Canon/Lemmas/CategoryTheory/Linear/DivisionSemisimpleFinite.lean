import Canon.CategoryTheory.Linear.DivisionSemisimple
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.Algebra.Field.Opposite
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A direct sum of categories of division algebras is finite semisimple

A linear category over a field `k` that is equivalent to a direct sum
`Vec_{D_1} ⊕ ⋯ ⊕ Vec_{D_n}` of categories of finite-dimensional right modules over division
`k`-algebras of finite dimension (`CategoryTheory.Linear.IsSemisimple`) is finite semisimple in
the sense of simple objects (`CategoryTheory.Linear.IsFiniteSemisimple`): it has finite direct
sums, its idempotents split, its spaces of morphisms are finite-dimensional, every object is a
direct sum of finitely many simple objects, nonzero morphisms between simple objects compose to
nonzero morphisms, and every simple object is isomorphic to the object that corresponds to one
of the `n` modules `D_i`.

## Main results

* `CategoryTheory.Linear.IsSemisimple.finite_hom`, `exists_isZero`, `exists_retraction_of_mono`:
  finite-dimensional spaces of morphisms, a zero object, and split monomorphisms.
* `CategoryTheory.Linear.IsSemisimple.isFiniteSemisimple`: the implication above.
-/

namespace CategoryTheory.Linear.IsSemisimple

universe w v u

open Limits MulOpposite

open scoped ModuleCat

variable (k : Type w) [Field k]

/-! ### One block -/

section Block

variable {D : Type w} [Ring D] [Algebra k D]

/-- A morphism of `Vec_D` as a `k`-linear map. -/
def homToLin (X Y : FinDimRightModuleCat k D) : (X ⟶ Y) →ₗ[k] (X.obj →ₗ[k] Y.obj) where
  toFun f := f.hom.hom.restrictScalars k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The morphisms between two objects of `Vec_D` form a finite-dimensional space. -/
theorem finite_hom_block (X Y : FinDimRightModuleCat k D) : Module.Finite k (X ⟶ Y) := by
  have : Module.Finite k X.obj := X.property
  have : Module.Finite k Y.obj := Y.property
  refine Module.Finite.of_injective (homToLin k X Y) fun f g h => ?_
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => LinearMap.congr_fun h x

variable {k}

/-- A morphism of `Vec_D` that is injective on elements is a monomorphism. -/
theorem mono_of_injective {X Y : FinDimRightModuleCat k D} (f : X ⟶ Y)
    (h : Function.Injective f.hom.hom) : Mono f :=
  ⟨fun a b w => by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => h (congrArg (fun t => t.hom.hom z) w)⟩

variable (k)

/-- A right `D`-module `M` as an object of `Vec_D`, when a module that is finite-dimensional
over `k` maps onto it. -/
def ofSurjective {M N : Type w} [AddCommGroup M] [Module Dᵐᵒᵖ M] [AddCommGroup N] [Module k N]
    [Module Dᵐᵒᵖ N] [IsScalarTower k Dᵐᵒᵖ N] [Module.Finite k N] (φ : N →ₗ[Dᵐᵒᵖ] M)
    (hφ : Function.Surjective φ) : FinDimRightModuleCat k D :=
  ⟨ModuleCat.of Dᵐᵒᵖ M, by
    let _ : Module k M := ModuleCat.moduleOfAlgebraModule (ModuleCat.of Dᵐᵒᵖ M)
    have : IsScalarTower k Dᵐᵒᵖ M :=
      ModuleCat.isScalarTower_of_algebra_moduleCat (ModuleCat.of Dᵐᵒᵖ M)
    exact Module.Finite.of_surjective (φ.restrictScalars k) hφ⟩

/-- A submodule of an object of `Vec_D`, as an object of `Vec_D`. -/
def ofSubmodule (X : FinDimRightModuleCat k D) (S : Submodule Dᵐᵒᵖ X.obj) :
    FinDimRightModuleCat k D :=
  ⟨ModuleCat.of Dᵐᵒᵖ S,
    have : Module.Finite k X.obj := X.property
    Module.Finite.of_injective (S.subtype.restrictScalars k) S.injective_subtype⟩

variable {k}

/-- A morphism `f` of `Vec_D` has a kernel in `Vec_D`: a monomorphism `ι` with `ι ≫ f = 0` such
that `f` is injective on elements as soon as `ι` vanishes. -/
theorem exists_kernel {X Y : FinDimRightModuleCat k D} (f : X ⟶ Y) :
    ∃ (K : FinDimRightModuleCat k D) (ι : K ⟶ X), Mono ι ∧ ι ≫ f = 0 ∧
      (ι = 0 → Function.Injective f.hom.hom) := by
  let φ : X.obj →ₗ[Dᵐᵒᵖ] Y.obj := f.hom.hom
  let ι : ofSubmodule k X (LinearMap.ker φ) ⟶ X :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.ker φ).subtype)
  refine ⟨ofSubmodule k X (LinearMap.ker φ), ι,
    mono_of_injective ι (LinearMap.ker φ).injective_subtype, ?_, fun h => ?_⟩
  · apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => x.2
  · refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    exact congrArg (fun t => t.hom.hom ⟨x, hx⟩) h

/-- An idempotent of `Vec_D` splits: its image is an object of `Vec_D`. -/
theorem exists_split_idempotent {X : FinDimRightModuleCat k D} (p : X ⟶ X) (hp : p ≫ p = p) :
    ∃ (R : FinDimRightModuleCat k D) (ι : R ⟶ X) (ρ : X ⟶ R), ι ≫ ρ = 𝟙 R ∧ ρ ≫ ι = p := by
  let φ : X.obj →ₗ[Dᵐᵒᵖ] X.obj := p.hom.hom
  have hφ : ∀ x, φ (φ x) = φ x := fun x => congrArg (fun t => t.hom.hom x) hp
  refine ⟨ofSubmodule k X (LinearMap.range φ),
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range φ).subtype),
    ObjectProperty.homMk (ModuleCat.ofHom φ.rangeRestrict), ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨x, hx⟩ := y.2
    change φ y.1 = y.1
    rw [← hx, hφ]
  · apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => rfl

/-- Two objects of `Vec_D` have a direct sum in `Vec_D`: the product of the two modules. -/
theorem exists_binary_biproduct (X Y : FinDimRightModuleCat k D) :
    ∃ (P : FinDimRightModuleCat k D) (fst : P ⟶ X) (snd : P ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P),
      inl ≫ fst = 𝟙 X ∧ inl ≫ snd = 0 ∧ inr ≫ fst = 0 ∧ inr ≫ snd = 𝟙 Y ∧
        fst ≫ inl + snd ≫ inr = 𝟙 P := by
  have : Module.Finite k X.obj := X.property
  have : Module.Finite k Y.obj := Y.property
  refine ⟨ofSurjective k (LinearMap.id : (X.obj × Y.obj) →ₗ[Dᵐᵒᵖ] (X.obj × Y.obj))
      Function.surjective_id,
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst Dᵐᵒᵖ X.obj Y.obj)),
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd Dᵐᵒᵖ X.obj Y.obj)),
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl Dᵐᵒᵖ X.obj Y.obj)),
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inr Dᵐᵒᵖ X.obj Y.obj)), ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Prod.ext (add_zero _) (zero_add _)

/-- The zero module, as an object of `Vec_D`. -/
def zeroBlock : FinDimRightModuleCat k D :=
  ofSurjective k (LinearMap.id : PUnit.{w + 1} →ₗ[Dᵐᵒᵖ] PUnit.{w + 1}) Function.surjective_id

variable (k D) in
/-- The right module `D` if the proposition `p` holds, and the zero module otherwise, as an
object of `Vec_D`: the functions from the proofs of `p` to `D`. -/
def line [Module.Finite k D] (p : Prop) : FinDimRightModuleCat k D :=
  have : Module.Finite k Dᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv k : D ≃ₗ[k] Dᵐᵒᵖ)
  ofSurjective k (LinearMap.id : (PLift p → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] (PLift p → Dᵐᵒᵖ))
    Function.surjective_id

end Block

section DivisionBlock

variable {k} {D : Type w} [DivisionRing D] [Algebra k D]

/-- A morphism of `Vec_D`, for a division algebra `D`, that is injective on elements has a
retraction. -/
theorem exists_retraction_of_injective {X Y : FinDimRightModuleCat k D} (f : X ⟶ Y)
    (h : Function.Injective f.hom.hom) : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f.hom.hom (LinearMap.ker_eq_bot.2 h)
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom g), ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact hg

/-- For a division algebra `D` of finite dimension and an object `M` of `Vec_D` that is not
zero when `p` holds, there is a monomorphism from the module `D` (if `p` holds; from the zero
module otherwise) to `M`, and it is not zero when `p` holds. -/
theorem exists_mono_line [Module.Finite k D] (p : Prop) (M : FinDimRightModuleCat k D)
    (hM : p → ∃ v : M.obj, v ≠ 0) : ∃ φ : line k D p ⟶ M, Mono φ ∧ (p → φ ≠ 0) := by
  by_cases hp : p
  · obtain ⟨v, hv⟩ := hM hp
    let ℓ : (PLift p → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] M.obj :=
      LinearMap.toSpanSingleton Dᵐᵒᵖ M.obj v ∘ₗ LinearMap.proj ⟨hp⟩
    have hℓ : Function.Injective ℓ := by
      refine (injective_iff_map_eq_zero ℓ).2 fun x hx => ?_
      have h0 : x ⟨hp⟩ = 0 := (smul_eq_zero.1 hx).resolve_right hv
      funext q
      exact h0
    let φ : line k D p ⟶ M := ObjectProperty.homMk (ModuleCat.ofHom ℓ)
    refine ⟨φ, mono_of_injective φ hℓ, fun _ h => hv ?_⟩
    have h1 : ℓ (fun _ => 1) = 0 := congrArg (fun t => t.hom.hom (fun _ => (1 : Dᵐᵒᵖ))) h
    exact (one_smul Dᵐᵒᵖ v).symm.trans h1
  · have : IsEmpty (PLift p) := ⟨fun q => hp q.down⟩
    refine ⟨0, mono_of_injective _ fun x y _ => ?_, fun h => absurd h hp⟩
    exact Subsingleton.elim (α := PLift p → Dᵐᵒᵖ) x y

/-- The identity of the zero module is zero. -/
theorem id_zeroBlock : 𝟙 (zeroBlock : FinDimRightModuleCat k D) = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _

end DivisionBlock

/-! ### Direct summands and semisimple objects -/

section Split

variable {k} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If `Y` is a retract of `X` and no endomorphism of `Y` induces the identity of `X`, the
endomorphisms of `Y` have smaller dimension than those of `X`. -/
theorem finrank_end_lt_of_retract (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X Y : C}
    (f : Y ⟶ X) (r : X ⟶ Y) (hr : f ≫ r = 𝟙 Y) (h : ¬ ∃ g : Y ⟶ Y, r ≫ g ≫ f = 𝟙 X) :
    Module.finrank k (Y ⟶ Y) < Module.finrank k (X ⟶ X) := by
  have := hfin X X
  have := hfin Y Y
  let φ : (Y ⟶ Y) →ₗ[k] (X ⟶ X) := Linear.leftComp k X r ∘ₗ Linear.rightComp k Y f
  have hφ : Function.Injective φ := fun g g' hgg => by
    have h1 : r ≫ g ≫ f = r ≫ g' ≫ f := hgg
    have h2 : f ≫ (r ≫ g ≫ f) ≫ r = f ≫ (r ≫ g' ≫ f) ≫ r := by rw [h1]
    simpa [reassoc_of% hr, hr] using h2
  rw [← LinearMap.finrank_range_of_inj hφ]
  refine Submodule.finrank_lt fun htop => h ?_
  obtain ⟨g, hg⟩ := (LinearMap.range_eq_top.1 htop) (𝟙 X)
  exact ⟨g, hg⟩

/-- In a linear category with finite-dimensional spaces of morphisms in which idempotents and
monomorphisms split, every object is a direct sum of simple objects. -/
theorem isSemisimpleObject_of_split [IsIdempotentComplete C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hsplit : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], ∃ g : Y ⟶ X, f ≫ g = 𝟙 X) (X : C) :
    TensorCat.IsSemisimpleObject X := by
  induction hd : Module.finrank k (X ⟶ X) using Nat.strong_induction_on generalizing X with
  | _ d ih =>
  by_cases hz : IsZero X
  · exact .of_isZero hz
  by_cases hs : Simple X
  · exact .of_simple X
  obtain ⟨Y, f, hfm, hne, hni⟩ : ∃ (Y : C) (f : Y ⟶ X), Mono f ∧ f ≠ 0 ∧ ¬IsIso f := by
    by_contra hcon
    refine hs ⟨fun {Y} f _ => ⟨fun hiso hf0 => hz ?_, fun hf0 => ?_⟩⟩
    · exact (IsZero.iff_id_eq_zero X).2 <| (IsIso.inv_hom_id f).symm.trans <|
        (congrArg (inv f ≫ ·) hf0).trans comp_zero
    · by_contra hni
      exact hcon ⟨Y, f, inferInstance, hf0, hni⟩
  obtain ⟨r, hr⟩ := hsplit f
  have hee : (r ≫ f) ≫ (r ≫ f) = r ≫ f := by rw [Category.assoc, reassoc_of% hr]
  have he : (𝟙 X - r ≫ f) ≫ (𝟙 X - r ≫ f) = 𝟙 X - r ≫ f := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, hee,
      sub_self, sub_zero]
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X _ he
  have hfp : f ≫ p = 0 := by
    have h1 : f ≫ p ≫ i = 0 := by
      rw [hpi, Preadditive.comp_sub, Category.comp_id, reassoc_of% hr, sub_self]
    calc f ≫ p = f ≫ p ≫ i ≫ p := by rw [hip, Category.comp_id]
      _ = 0 := by rw [reassoc_of% h1, zero_comp]
  have hir : i ≫ r = 0 := by
    have h1 : p ≫ i ≫ r = 0 := by
      rw [reassoc_of% hpi, Preadditive.sub_comp, Category.id_comp, Category.assoc, hr,
        Category.comp_id, sub_self]
    calc i ≫ r = i ≫ p ≫ i ≫ r := by rw [reassoc_of% hip]
      _ = 0 := by rw [h1, comp_zero]
  let b : BinaryBicone Y Z :=
    { pt := X, fst := r, snd := p, inl := f, inr := i, inl_fst := hr, inl_snd := hfp,
      inr_fst := hir, inr_snd := hip }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b (by
    change r ≫ f + p ≫ i = 𝟙 X
    rw [hpi, add_sub_cancel])
  have hY : Module.finrank k (Y ⟶ Y) < d := by
    rw [← hd]
    refine finrank_end_lt_of_retract hfin f r hr fun ⟨g, hg⟩ => hni ⟨⟨r ≫ g, ?_, ?_⟩⟩
    · exact (cancel_mono f).1 (by
        rw [Category.assoc, Category.assoc, hg, Category.comp_id, Category.id_comp])
    · rw [Category.assoc, hg]
  have hZ : Module.finrank k (Z ⟶ Z) < d := by
    rw [← hd]
    refine finrank_end_lt_of_retract hfin i p hip fun ⟨g, hg⟩ => hne ?_
    rw [← Category.comp_id f, ← hg, reassoc_of% hfp, zero_comp]
  exact .of_binaryBicone b hb (ih _ hY Y rfl) (ih _ hZ Z rfl)

end Split

/-! ### Transport along the equivalence with the direct sum of the blocks -/

section Transport

variable {k} {C : Type u} [Category.{v} C] {n : ℕ} {D : Fin n → Type w}
  [∀ i, DivisionRing (D i)] [∀ i, Algebra k (D i)]
  (F : ∀ i, C ⥤ FinDimRightModuleCat k (D i)) [(Functor.pi' F).IsEquivalence]

include F

/-- Two morphisms with the same components in every block are equal. -/
theorem hom_ext_of_map {X Y : C} {f g : X ⟶ Y} (h : ∀ i, (F i).map f = (F i).map g) : f = g :=
  (Functor.pi' F).map_injective (funext h)

/-- Every family of morphisms between the components of two objects comes from a morphism. -/
theorem exists_map_eq {X Y : C} (φ : ∀ i, (F i).obj X ⟶ (F i).obj Y) :
    ∃ f : X ⟶ Y, ∀ i, (F i).map f = φ i := by
  let Φ : (Functor.pi' F).obj X ⟶ (Functor.pi' F).obj Y := φ
  exact ⟨(Functor.pi' F).preimage Φ, fun i => congrFun ((Functor.pi' F).map_preimage Φ) i⟩

/-- Every family of objects of the blocks is, up to isomorphisms in the blocks, the family of
the components of an object. -/
theorem exists_obj_iso (R : ∀ i, FinDimRightModuleCat k (D i)) :
    ∃ (Y : C) (a : ∀ i, (F i).obj Y ⟶ R i) (b : ∀ i, R i ⟶ (F i).obj Y),
      (∀ i, a i ≫ b i = 𝟙 _) ∧ ∀ i, b i ≫ a i = 𝟙 _ := by
  let ε : (Functor.pi' F).obj ((Functor.pi' F).objPreimage R) ≅ R :=
    (Functor.pi' F).objObjPreimageIso R
  exact ⟨(Functor.pi' F).objPreimage R, ε.hom, ε.inv, fun i => congrFun ε.hom_inv_id i,
    fun i => congrFun ε.inv_hom_id i⟩

/-- A morphism whose components are monomorphisms is a monomorphism. -/
theorem mono_of_mono_map {X Y : C} (m : X ⟶ Y) (h : ∀ i, Mono ((F i).map m)) : Mono m :=
  ⟨fun u w huw => hom_ext_of_map F fun i =>
    (cancel_mono ((F i).map m)).1 (by rw [← Functor.map_comp, ← Functor.map_comp, huw])⟩

/-- Idempotents split: the components of the image are the images of the components. -/
theorem isIdempotentComplete_of_blocks : IsIdempotentComplete C := by
  refine ⟨fun X p hp => ?_⟩
  choose R ι ρ h₁ h₂ using fun i =>
    exists_split_idempotent ((F i).map p) (by rw [← Functor.map_comp, hp])
  obtain ⟨Y, a, b, hab, hba⟩ := exists_obj_iso F R
  obtain ⟨i', hi'⟩ := exists_map_eq F (X := Y) (Y := X) fun i => a i ≫ ι i
  obtain ⟨r', hr'⟩ := exists_map_eq F (X := X) (Y := Y) fun i => ρ i ≫ b i
  refine ⟨Y, i', r', hom_ext_of_map F fun i => ?_, hom_ext_of_map F fun i => ?_⟩
  · rw [Functor.map_comp, hi', hr', Functor.map_id, Category.assoc, ← Category.assoc (ι i), h₁,
      Category.id_comp, hab]
  · rw [Functor.map_comp, hi', hr', Category.assoc, ← Category.assoc (b i), hba,
      Category.id_comp, h₂]

/-- A morphism whose components are injective on elements has a retraction. -/
theorem exists_retraction_of_injective_map {X Y : C} (f : X ⟶ Y)
    (h : ∀ i, Function.Injective ((F i).map f).hom.hom) : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  choose g hg using fun i => exists_retraction_of_injective _ (h i)
  obtain ⟨g', hg'⟩ := exists_map_eq F g
  exact ⟨g', hom_ext_of_map F fun i => by rw [Functor.map_comp, hg', hg, Functor.map_id]⟩

variable [Preadditive C] [∀ i, (F i).Additive]

/-- There is a zero object: the object whose components are the zero modules. -/
theorem exists_isZero_of_blocks : ∃ Z : C, IsZero Z := by
  obtain ⟨Z, a, b, hab, -⟩ := exists_obj_iso F fun i => zeroBlock
  refine ⟨Z, (IsZero.iff_id_eq_zero Z).2 (hom_ext_of_map F fun i => ?_)⟩
  rw [Functor.map_id, Functor.map_zero, ← hab i, ← Category.id_comp (b i), id_zeroBlock,
    zero_comp, comp_zero]

/-- Two objects have a direct sum: its components are the direct sums of the components. -/
theorem hasBinaryBiproducts_of_blocks : HasBinaryBiproducts C := by
  refine ⟨fun X Y => ?_⟩
  choose P fst snd inl inr h₁ h₂ h₃ h₄ h₅ using fun i =>
    exists_binary_biproduct ((F i).obj X) ((F i).obj Y)
  obtain ⟨Z, a, b, hab, hba⟩ := exists_obj_iso F P
  obtain ⟨fst', hfst⟩ := exists_map_eq F (X := Z) (Y := X) fun i => a i ≫ fst i
  obtain ⟨snd', hsnd⟩ := exists_map_eq F (X := Z) (Y := Y) fun i => a i ≫ snd i
  obtain ⟨inl', hinl⟩ := exists_map_eq F (X := X) (Y := Z) fun i => inl i ≫ b i
  obtain ⟨inr', hinr⟩ := exists_map_eq F (X := Y) (Y := Z) fun i => inr i ≫ b i
  let c : BinaryBicone X Y :=
    { pt := Z, fst := fst', snd := snd', inl := inl', inr := inr'
      inl_fst := hom_ext_of_map F fun i => by
        rw [Functor.map_comp, hinl, hfst, Functor.map_id, Category.assoc, ← Category.assoc (b i),
          hba, Category.id_comp, h₁]
      inl_snd := hom_ext_of_map F fun i => by
        rw [Functor.map_comp, hinl, hsnd, Functor.map_zero, Category.assoc,
          ← Category.assoc (b i), hba, Category.id_comp, h₂]
      inr_fst := hom_ext_of_map F fun i => by
        rw [Functor.map_comp, hinr, hfst, Functor.map_zero, Category.assoc,
          ← Category.assoc (b i), hba, Category.id_comp, h₃]
      inr_snd := hom_ext_of_map F fun i => by
        rw [Functor.map_comp, hinr, hsnd, Functor.map_id, Category.assoc, ← Category.assoc (b i),
          hba, Category.id_comp, h₄] }
  refine HasBinaryBiproduct.mk ⟨c, isBinaryBilimitOfTotal c (hom_ext_of_map F fun i => ?_)⟩
  change (F i).map (fst' ≫ inl' + snd' ≫ inr') = (F i).map (𝟙 Z)
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, hfst, hinl, hsnd, hinr, Functor.map_id,
    Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc (fst i),
    ← Category.assoc (snd i), ← Preadditive.add_comp, h₅, Category.id_comp, hab]

/-- There are finite direct sums. -/
theorem hasFiniteBiproducts_of_blocks : HasFiniteBiproducts C := by
  have := hasBinaryBiproducts_of_blocks F
  obtain ⟨Z, hZ⟩ := exists_isZero_of_blocks F
  have : HasZeroObject C := ⟨⟨Z, hZ⟩⟩
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- Every morphism `f` has a kernel: a monomorphism `j` with `j ≫ f = 0` such that `f` has a
retraction as soon as `j` vanishes. -/
theorem exists_kernel_of_blocks {X Y : C} (f : X ⟶ Y) :
    ∃ (K : C) (j : K ⟶ X), Mono j ∧ j ≫ f = 0 ∧ (j = 0 → ∃ g : Y ⟶ X, f ≫ g = 𝟙 X) := by
  choose K ι hm hι hinj using fun i => exists_kernel ((F i).map f)
  obtain ⟨K', a, b, hab, hba⟩ := exists_obj_iso F K
  obtain ⟨j, hj⟩ := exists_map_eq F (X := K') (Y := X) fun i => a i ≫ ι i
  refine ⟨K', j, mono_of_mono_map F j fun i => ?_, hom_ext_of_map F fun i => ?_, fun h0 => ?_⟩
  · have : Mono (a i) := mono_of_mono_fac (hab i)
    rw [hj]
    exact mono_comp _ _
  · rw [Functor.map_comp, hj, Category.assoc, hι, comp_zero, Functor.map_zero]
  · refine exists_retraction_of_injective_map F f fun i => hinj i ?_
    have h1 : a i ≫ ι i = 0 := by rw [← hj, h0, Functor.map_zero]
    calc ι i = (b i ≫ a i) ≫ ι i := by rw [hba, Category.id_comp]
      _ = 0 := by rw [Category.assoc, h1, comp_zero]

/-- Every monomorphism splits. -/
theorem exists_retraction_of_mono_of_blocks {X Y : C} (f : X ⟶ Y) [Mono f] :
    ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  obtain ⟨K, j, -, hj, hr⟩ := exists_kernel_of_blocks F f
  exact hr ((cancel_mono f).1 (hj.trans zero_comp.symm))

/-- A nonzero morphism from a simple object has a retraction. -/
theorem exists_retraction_of_simple {S T : C} [Simple S] (f : S ⟶ T) (hf : f ≠ 0) :
    ∃ g : T ⟶ S, f ≫ g = 𝟙 S := by
  obtain ⟨K, j, hm, hj, hr⟩ := exists_kernel_of_blocks F f
  refine hr (by_contra fun hj0 => hf ?_)
  have : IsIso j := isIso_of_mono_of_nonzero hj0
  exact (cancel_epi j).1 (hj.trans comp_zero.symm)

/-- Nonzero morphisms between simple objects compose to nonzero morphisms. -/
theorem comp_ne_zero_of_blocks {S T U : C} [Simple S] [Simple T] (f : S ⟶ T) (g : T ⟶ U)
    (hf : f ≠ 0) (hg : g ≠ 0) : f ≫ g ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_retraction_of_simple F f hf
  have : Mono f := mono_of_mono_fac hr
  have : IsIso f := isIso_of_mono_of_nonzero hf
  exact fun h => hg ((cancel_epi f).1 (h.trans comp_zero.symm))

/-- Every simple object is isomorphic to one of the `n` objects whose components are the module
`D_j` in the block `j` and zero in the other blocks. -/
theorem exists_iso_of_simple [∀ i, Module.Finite k (D i)] :
    ∃ S : Fin n → C, ∀ T : C, Simple T → ∃ j, Nonempty (T ≅ S j) := by
  choose S a b hab hba using fun j => exists_obj_iso F fun i => line k (D i) (i = j)
  refine ⟨S, fun T hT => ?_⟩
  obtain ⟨j, v, hv⟩ : ∃ j, ∃ v : ((F j).obj T).obj, v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine Simple.not_isZero T ((IsZero.iff_id_eq_zero T).2 (hom_ext_of_map F fun i => ?_))
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (hcon i _).trans (hcon i _).symm
  choose φ hφm hφ0 using fun i =>
    exists_mono_line (i = j) ((F i).obj T) fun h => h ▸ ⟨v, hv⟩
  obtain ⟨m, hm⟩ := exists_map_eq F (X := S j) (Y := T) fun i => a j i ≫ φ i
  have hmono : Mono m := mono_of_mono_map F m fun i => by
    have : Mono (a j i) := mono_of_mono_fac (hab j i)
    have := hφm i
    rw [hm]
    exact mono_comp _ _
  have hne : m ≠ 0 := fun h0 => hφ0 j rfl <| by
    have h1 : a j j ≫ φ j = 0 := by rw [← hm, h0, Functor.map_zero]
    calc φ j = (b j j ≫ a j j) ≫ φ j := by rw [hba, Category.id_comp]
      _ = 0 := by rw [Category.assoc, h1, comp_zero]
  have : IsIso m := isIso_of_mono_of_nonzero hne
  exact ⟨j, ⟨(asIso m).symm⟩⟩

variable [Linear k C] [∀ i, (F i).Linear k]

/-- The spaces of morphisms are finite-dimensional. -/
theorem finite_hom_of_blocks (X Y : C) : Module.Finite k (X ⟶ Y) := by
  have : ∀ i, Module.Finite k ((F i).obj X ⟶ (F i).obj Y) := fun i => finite_hom_block k _ _
  let φ : (X ⟶ Y) →ₗ[k] ∀ i, ((F i).obj X ⟶ (F i).obj Y) :=
    LinearMap.pi fun i => (F i).mapLinearMap k
  exact Module.Finite.of_injective φ fun f g h => hom_ext_of_map F fun i => congrFun h i

end Transport

/-! ### The notions -/

variable {k} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- In a semisimple category the spaces of morphisms are finite-dimensional. -/
theorem finite_hom (h : Linear.IsSemisimple k C) (X Y : C) : Module.Finite k (X ⟶ Y) := by
  obtain ⟨n, D, _, _, -, F, hadd, hlin, heq⟩ := h
  have := hadd
  have := hlin
  exact finite_hom_of_blocks F X Y

/-- A semisimple category has a zero object. -/
theorem exists_isZero (h : Linear.IsSemisimple k C) : ∃ Z : C, IsZero Z := by
  obtain ⟨n, D, _, _, -, F, hadd, hlin, heq⟩ := h
  have := hadd
  have := hlin
  exact exists_isZero_of_blocks F

/-- In a semisimple category every monomorphism splits. -/
theorem exists_retraction_of_mono (h : Linear.IsSemisimple k C) {X Y : C} (f : X ⟶ Y) [Mono f] :
    ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  obtain ⟨n, D, _, _, -, F, hadd, hlin, heq⟩ := h
  have := hadd
  have := hlin
  exact exists_retraction_of_mono_of_blocks F f

/-- A category that is equivalent, by a linear equivalence, to a direct sum of finitely many
categories of finite-dimensional right modules over division algebras of finite dimension is
finite semisimple: it is a semisimple category in the sense of simple objects, its spaces of
morphisms are finite-dimensional, and its simple objects fall into finitely many isomorphism
classes, at most one for each block. -/
theorem isFiniteSemisimple (h : Linear.IsSemisimple k C) : Linear.IsFiniteSemisimple k C := by
  obtain ⟨n, D, _, _, hfin, F, hadd, hlin, heq⟩ := h
  have := hadd
  have := hlin
  have := hfin
  have hhom : ∀ X Y : C, Module.Finite k (X ⟶ Y) := finite_hom_of_blocks F
  have hic : IsIdempotentComplete C := isIdempotentComplete_of_blocks F
  have hbi : HasFiniteBiproducts C := hasFiniteBiproducts_of_blocks F
  obtain ⟨S, hS⟩ := exists_iso_of_simple F
  have hpre : IsPresemisimple C :=
    { isSemisimpleObject := fun X => by
        have := hhom X X
        obtain ⟨m, T, b, hT, hb, ⟨e⟩⟩ := (isSemisimpleObject_of_split hhom
          (fun f _ => exists_retraction_of_mono_of_blocks F f) X).exists_bicone
        exact ⟨m, T, b, hT, hb, ⟨e.symm⟩⟩
      comp_ne_zero := fun hf hg => comp_ne_zero_of_blocks F _ _ hf hg }
  classical
  exact ⟨{ }, hhom, Finset.univ.image S, fun T hT => by
    obtain ⟨j, hj⟩ := hS T hT
    exact ⟨S j, Finset.mem_image_of_mem S (Finset.mem_univ j), hj⟩⟩

end CategoryTheory.Linear.IsSemisimple
