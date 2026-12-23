import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Super vector spaces with an odd endomorphism

The finite-dimensional rational super vector spaces with an odd endomorphism `d` are a symmetric
tensor category: the representations of the additive supergroup of dimension `0|1`, the relation
`d² = 0` left out. The parity of a vector is read off from an involution `z`.

* `AdditionalLemmas.OddEndo`: the category, with its tensor product and the Koszul braiding.
* `AdditionalLemmas.OddEndo.forget`: the functor to vector spaces, faithful, monoidal and exact.
* `AdditionalLemmas.OddEndo.part`: the even and the odd vectors of an object.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct DirectSum

noncomputable section

namespace AdditionalLemmas

/-- A finite-dimensional rational super vector space with an odd endomorphism `d`. The vectors that
the involution `z` fixes are even, those that it negates are odd. -/
structure OddEndo where
  /-- The underlying vector space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℚ carrier]
  [finite : Module.Finite ℚ carrier]
  /-- The parity involution. -/
  z : Module.End ℚ carrier
  /-- The odd endomorphism. -/
  d : Module.End ℚ carrier
  z_z (x : carrier) : z (z x) = x
  z_d (x : carrier) : z (d x) = -d (z x)

namespace OddEndo

instance : CoeSort OddEndo Type := ⟨carrier⟩

instance (X : OddEndo) : AddCommGroup X := X.addCommGroup

instance (X : OddEndo) : Module ℚ X := X.module

instance (X : OddEndo) : Module.Finite ℚ X := X.finite

attribute [simp] z_z z_d

/-- A morphism: a linear map that respects the parities and commutes with `d`. -/
@[ext]
structure Hom (X Y : OddEndo) where
  /-- The underlying linear map. -/
  hom : X →ₗ[ℚ] Y
  map_z (x : X) : hom (X.z x) = Y.z (hom x)
  map_d (x : X) : hom (X.d x) = Y.d (hom x)

attribute [simp] Hom.map_z Hom.map_d

instance : Category OddEndo where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x => by simp, fun x => by simp⟩

/-- The morphisms from `X` to `Y` as a subspace of the linear maps. -/
def homs (X Y : OddEndo) : Submodule ℚ (X →ₗ[ℚ] Y) where
  carrier := {f | (∀ x, f (X.z x) = Y.z (f x)) ∧ ∀ x, f (X.d x) = Y.d (f x)}
  add_mem' hf hg := ⟨fun x => by simp [hf.1, hg.1], fun x => by simp [hf.2, hg.2]⟩
  zero_mem' := ⟨fun x => by simp, fun x => by simp⟩
  smul_mem' c f hf := ⟨fun x => by simp [hf.1], fun x => by simp [hf.2]⟩

/-- The morphisms from `X` to `Y` are the elements of `homs X Y`. -/
def homEquiv (X Y : OddEndo) : (X ⟶ Y) ≃ homs X Y where
  toFun f := ⟨f.hom, f.map_z, f.map_d⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩

instance : Preadditive OddEndo where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

instance : Linear ℚ OddEndo where
  homModule X Y := (homEquiv X Y).module ℚ
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

/-- A linear equivalence that respects `z` and `d` is an isomorphism. -/
def isoMk {X Y : OddEndo} (e : X ≃ₗ[ℚ] Y) (hz : ∀ x, e (X.z x) = Y.z (e x))
    (hd : ∀ x, e (X.d x) = Y.d (e x)) : X ≅ Y where
  hom := ⟨e, hz, hd⟩
  inv := ⟨e.symm, fun y => e.injective (by simp [hz]), fun y => e.injective (by simp [hd])⟩
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

/-- The functor to vector spaces that forgets `z` and `d`. -/
def forget : OddEndo ⥤ ModuleCat.{0} ℚ where
  obj X := ModuleCat.of ℚ X
  map f := ModuleCat.ofHom f.hom

instance : forget.Faithful := ⟨fun h => Hom.ext (congrArg ModuleCat.Hom.hom h)⟩

instance : forget.Additive where
  map_add := rfl

instance : forget.Linear ℚ where
  map_smul _ _ := rfl

section Monoidal

/-- The tensor product, with `d (x ⊗ y) = d x ⊗ y + z x ⊗ d y`. -/
def tensor (X Y : OddEndo) : OddEndo where
  carrier := X ⊗[ℚ] Y
  z := TensorProduct.map X.z Y.z
  d := TensorProduct.map X.d LinearMap.id + TensorProduct.map X.z Y.d
  z_z t := by
    induction t using TensorProduct.induction_on <;> simp_all
  z_d t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg, add_comm]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add, neg_add]

/-- The tensor product of two morphisms. -/
def tensorHom {X X' Y Y' : OddEndo} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  have hz : TensorProduct.map f.hom g.hom ∘ₗ TensorProduct.map X.z Y.z =
      TensorProduct.map X'.z Y'.z ∘ₗ TensorProduct.map f.hom g.hom :=
    TensorProduct.ext' fun x y => by simp
  have hd : TensorProduct.map f.hom g.hom ∘ₗ
      (TensorProduct.map X.d LinearMap.id + TensorProduct.map X.z Y.d) =
      (TensorProduct.map X'.d LinearMap.id + TensorProduct.map X'.z Y'.d) ∘ₗ
        TensorProduct.map f.hom g.hom :=
    TensorProduct.ext' fun x y => by simp
  Hom.mk (X := tensor X Y) (Y := tensor X' Y') (TensorProduct.map f.hom g.hom)
    (LinearMap.congr_fun hz) (LinearMap.congr_fun hd)

/-- The unit object: the even line, with `d = 0`. -/
def unit : OddEndo := ⟨ℚ, LinearMap.id, 0, fun _ => rfl, fun _ => neg_zero.symm⟩

/-- The associator of vector spaces respects `z` and `d`. -/
def associator (X Y Z : OddEndo) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  have hz : (TensorProduct.assoc ℚ X Y Z).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map X.z Y.z) Z.z =
      TensorProduct.map X.z (TensorProduct.map Y.z Z.z) ∘ₗ
        (TensorProduct.assoc ℚ X Y Z).toLinearMap :=
    TensorProduct.ext_threefold fun x y w => by simp
  have hd : (TensorProduct.assoc ℚ X Y Z).toLinearMap ∘ₗ
      (TensorProduct.map (TensorProduct.map X.d LinearMap.id + TensorProduct.map X.z Y.d)
        LinearMap.id + TensorProduct.map (TensorProduct.map X.z Y.z) Z.d) =
      (TensorProduct.map X.d LinearMap.id + TensorProduct.map X.z
        (TensorProduct.map Y.d LinearMap.id + TensorProduct.map Y.z Z.d)) ∘ₗ
        (TensorProduct.assoc ℚ X Y Z).toLinearMap :=
    TensorProduct.ext_threefold fun x y w => by
      simp [TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
  isoMk (X := tensor (tensor X Y) Z) (Y := tensor X (tensor Y Z)) (TensorProduct.assoc ℚ X Y Z)
    (LinearMap.congr_fun hz) (LinearMap.congr_fun hd)

/-- The left unitor of vector spaces respects `z` and `d`. -/
def leftUnitor (X : OddEndo) : tensor unit X ≅ X :=
  have hz : (TensorProduct.lid ℚ X).toLinearMap ∘ₗ TensorProduct.map LinearMap.id X.z =
      X.z ∘ₗ (TensorProduct.lid ℚ X).toLinearMap :=
    TensorProduct.ext' fun c x => by simp
  have hd : (TensorProduct.lid ℚ X).toLinearMap ∘ₗ
      (TensorProduct.map 0 LinearMap.id + TensorProduct.map LinearMap.id X.d) =
      X.d ∘ₗ (TensorProduct.lid ℚ X).toLinearMap :=
    TensorProduct.ext' fun c x => by simp
  isoMk (X := tensor unit X) (TensorProduct.lid ℚ X)
    (LinearMap.congr_fun hz) (LinearMap.congr_fun hd)

/-- The right unitor of vector spaces respects `z` and `d`. -/
def rightUnitor (X : OddEndo) : tensor X unit ≅ X :=
  have hz : (TensorProduct.rid ℚ X).toLinearMap ∘ₗ TensorProduct.map X.z LinearMap.id =
      X.z ∘ₗ (TensorProduct.rid ℚ X).toLinearMap :=
    TensorProduct.ext' fun x c => by simp
  have hd : (TensorProduct.rid ℚ X).toLinearMap ∘ₗ
      (TensorProduct.map X.d LinearMap.id + TensorProduct.map X.z 0) =
      X.d ∘ₗ (TensorProduct.rid ℚ X).toLinearMap :=
    TensorProduct.ext' fun x c => by simp
  isoMk (X := tensor X unit) (TensorProduct.rid ℚ X)
    (LinearMap.congr_fun hz) (LinearMap.congr_fun hd)

instance : MonoidalCategoryStruct OddEndo where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The functor to vector spaces keeps the tensor product. -/
def inducingData : Monoidal.InducingFunctorData forget where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  whiskerRight_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  tensorHom_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : MonoidalCategory OddEndo := Monoidal.induced forget inducingData

instance : forget.Monoidal := Monoidal.fromInducedMonoidal forget inducingData

/-- The Koszul flip of two super vector spaces, `x ⊗ y ↦ -y ⊗ x` for odd `x`, `y` and
`x ⊗ y ↦ y ⊗ x` if one of them is even. -/
def flip (X Y : OddEndo) : X ⊗[ℚ] Y →ₗ[ℚ] Y ⊗[ℚ] X :=
  (TensorProduct.comm ℚ X Y).toLinearMap ∘ₗ ((2⁻¹ : ℚ) • (LinearMap.id +
    TensorProduct.map X.z LinearMap.id + TensorProduct.map LinearMap.id Y.z -
      TensorProduct.map X.z Y.z))

/-- The Koszul flip in terms of the parity involutions. -/
theorem flip_tmul (X Y : OddEndo) (x : X) (y : Y) : flip X Y (x ⊗ₜ[ℚ] y) =
    (2⁻¹ : ℚ) • (y ⊗ₜ[ℚ] x + y ⊗ₜ[ℚ] X.z x + Y.z y ⊗ₜ[ℚ] x - Y.z y ⊗ₜ[ℚ] X.z x) := by
  simp [flip]

/-- Flipping twice changes nothing. -/
theorem flip_flip (X Y : OddEndo) : flip Y X ∘ₗ flip X Y = LinearMap.id :=
  TensorProduct.ext' fun x y => by
    simp only [LinearMap.comp_apply, flip_tmul, map_smul, map_add, map_sub, z_z, LinearMap.id_apply]
    module

/-- The braiding of two super vector spaces respects `z` and `d`. -/
def braiding (X Y : OddEndo) : X ⊗ Y ≅ Y ⊗ X :=
  have hz : flip X Y ∘ₗ TensorProduct.map X.z Y.z = TensorProduct.map Y.z X.z ∘ₗ flip X Y :=
    TensorProduct.ext' fun x y => by simp [flip_tmul]
  have hd : flip X Y ∘ₗ (TensorProduct.map X.d LinearMap.id + TensorProduct.map X.z Y.d) =
      (TensorProduct.map Y.d LinearMap.id + TensorProduct.map Y.z X.d) ∘ₗ flip X Y :=
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, flip_tmul,
        map_smul, map_add, map_sub, z_z, z_d, LinearMap.id_apply, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg]
      module
  isoMk (X := tensor X Y) (Y := tensor Y X)
    (LinearEquiv.ofLinearMap (flip X Y) (flip Y X) (flip_flip Y X) (flip_flip X Y))
    (LinearMap.congr_fun hz) (LinearMap.congr_fun hd)

/-- The flip past a product of two vectors. -/
theorem flip_tmul_tmul (X Y Z : OddEndo) (x : X) (y : Y) (w : Z) :
    flip X (tensor Y Z) (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] w)) =
      (2⁻¹ : ℚ) • ((y ⊗ₜ[ℚ] w) ⊗ₜ[ℚ] x + (y ⊗ₜ[ℚ] w) ⊗ₜ[ℚ] X.z x +
        (Y.z y ⊗ₜ[ℚ] Z.z w) ⊗ₜ[ℚ] x - (Y.z y ⊗ₜ[ℚ] Z.z w) ⊗ₜ[ℚ] X.z x) :=
  flip_tmul X (tensor Y Z) x (y ⊗ₜ w)

/-- The flip of a product of two vectors past a third. -/
theorem flip_tmul_tmul' (X Y Z : OddEndo) (x : X) (y : Y) (w : Z) :
    flip (tensor X Y) Z ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] w) =
      (2⁻¹ : ℚ) • (w ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) + w ⊗ₜ[ℚ] (X.z x ⊗ₜ[ℚ] Y.z y) +
        Z.z w ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) - Z.z w ⊗ₜ[ℚ] (X.z x ⊗ₜ[ℚ] Y.z y)) :=
  flip_tmul (tensor X Y) Z (x ⊗ₜ y) w

instance : BraidedCategory OddEndo where
  braiding := braiding
  braiding_naturality_right X _ _ f := Hom.ext <| TensorProduct.ext' fun x y => by
    change flip _ _ (x ⊗ₜ f.hom y) = TensorProduct.map f.hom LinearMap.id (flip _ _ (x ⊗ₜ y))
    simp [flip_tmul]
  braiding_naturality_left f Z := Hom.ext <| TensorProduct.ext' fun x y => by
    change flip _ _ (f.hom x ⊗ₜ y) = TensorProduct.map LinearMap.id f.hom (flip _ _ (x ⊗ₜ y))
    simp [flip_tmul]
  hexagon_forward X Y Z := Hom.ext <| TensorProduct.ext_threefold fun x y w => by
    change TensorProduct.assoc ℚ Y Z X (flip X (tensor Y Z) (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] w))) =
      TensorProduct.map LinearMap.id (flip X Z) (TensorProduct.assoc ℚ Y X Z
        (TensorProduct.map (flip X Y) LinearMap.id ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] w)))
    rw [flip_tmul_tmul]
    simp only [TensorProduct.map_tmul, flip_tmul, LinearMap.id_apply, map_smul, map_add, map_sub,
      TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', z_z]
    module
  hexagon_reverse X Y Z := Hom.ext <| TensorProduct.ext_threefold' fun x y w => by
    change (TensorProduct.assoc ℚ Z X Y).symm (flip (tensor X Y) Z ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] w)) =
      TensorProduct.map (flip X Z) LinearMap.id ((TensorProduct.assoc ℚ X Z Y).symm
        (TensorProduct.map LinearMap.id (flip Y Z) (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] w))))
    rw [flip_tmul_tmul']
    simp only [TensorProduct.map_tmul, flip_tmul, LinearMap.id_apply, map_smul, map_add, map_sub,
      TensorProduct.assoc_symm_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', z_z]
    module

end Monoidal

section Exact

instance : HasZeroObject OddEndo where
  zero := ⟨⟨PUnit, LinearMap.id, 0, fun _ => rfl, fun _ => rfl⟩,
    (IsZero.iff_id_eq_zero _).2 (Hom.ext (LinearMap.ext fun _ => rfl))⟩

/-- The direct sum of two objects. -/
def prod (X Y : OddEndo) : OddEndo where
  carrier := X × Y
  z := X.z.prodMap Y.z
  d := X.d.prodMap Y.d
  z_z x := by simp
  z_d x := by simp

instance : HasBinaryBiproducts OddEndo where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total
    { pt := prod X Y
      fst := Hom.mk (X := prod X Y) (LinearMap.fst ℚ X Y) (fun _ => rfl) fun _ => rfl
      snd := Hom.mk (X := prod X Y) (LinearMap.snd ℚ X Y) (fun _ => rfl) fun _ => rfl
      inl := Hom.mk (Y := prod X Y) (LinearMap.inl ℚ X Y)
        (fun _ => Prod.ext rfl (map_zero Y.z).symm) fun _ => Prod.ext rfl (map_zero Y.d).symm
      inr := Hom.mk (Y := prod X Y) (LinearMap.inr ℚ X Y)
        (fun _ => Prod.ext (map_zero X.z).symm rfl) fun _ => Prod.ext (map_zero X.d).symm rfl
      inl_fst := rfl
      inl_snd := rfl
      inr_fst := rfl
      inr_snd := rfl }
    (Hom.ext (LinearMap.ext fun _ => Prod.ext (add_zero _) (zero_add _)))

/-- The kernel of a morphism. -/
def ker {X Y : OddEndo} (f : X ⟶ Y) : OddEndo where
  carrier := LinearMap.ker f.hom
  z := X.z.restrict fun x hx => by simp_all
  d := X.d.restrict fun x hx => by simp_all
  z_z x := Subtype.ext (X.z_z x)
  z_d x := Subtype.ext (X.z_d x)

/-- The inclusion of the kernel. -/
def kerι {X Y : OddEndo} (f : X ⟶ Y) : ker f ⟶ X :=
  Hom.mk (X := ker f) (LinearMap.ker f.hom).subtype (fun _ => rfl) fun _ => rfl

/-- A morphism vanishes on its kernel. -/
theorem kerι_comp {X Y : OddEndo} (f : X ⟶ Y) : kerι f ≫ f = 0 :=
  Hom.ext (LinearMap.ext fun x => x.2)

/-- The kernel is a kernel in the categorical sense. -/
def isLimitKer {X Y : OddEndo} (f : X ⟶ Y) : IsLimit (KernelFork.ofι (kerι f) (kerι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => Hom.mk (Y := ker f)
      (g.hom.codRestrict _ fun w => LinearMap.congr_fun (congrArg Hom.hom hg) w)
      (fun w => Subtype.ext (g.map_z w)) fun w => Subtype.ext (g.map_d w))
    (fun _ _ => rfl)
    fun _ _ _ hm => Hom.ext (LinearMap.ext fun w =>
      Subtype.ext (LinearMap.congr_fun (congrArg Hom.hom hm) w))

instance : HasKernels OddEndo := ⟨fun f => ⟨⟨_, isLimitKer f⟩⟩⟩

/-- The cokernel of a morphism. -/
def coker {X Y : OddEndo} (f : X ⟶ Y) : OddEndo where
  carrier := Y ⧸ LinearMap.range f.hom
  z := (LinearMap.range f.hom).mapQ _ Y.z (by rintro _ ⟨x, rfl⟩; exact ⟨X.z x, f.map_z x⟩)
  d := (LinearMap.range f.hom).mapQ _ Y.d (by rintro _ ⟨x, rfl⟩; exact ⟨X.d x, f.map_d x⟩)
  z_z y := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp
  z_d y := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp

/-- The projection to the cokernel. -/
def cokerπ {X Y : OddEndo} (f : X ⟶ Y) : Y ⟶ coker f :=
  Hom.mk (Y := coker f) (LinearMap.range f.hom).mkQ (fun _ => rfl) fun _ => rfl

/-- The projection to the cokernel vanishes on the image. -/
theorem comp_cokerπ {X Y : OddEndo} (f : X ⟶ Y) : f ≫ cokerπ f = 0 :=
  Hom.ext (LinearMap.range_mkQ_comp f.hom)

/-- The cokernel is a cokernel in the categorical sense. -/
def isColimitCoker {X Y : OddEndo} (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (cokerπ f) (comp_cokerπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Hom.mk (X := coker f)
      ((LinearMap.range f.hom).liftQ g.hom (LinearMap.range_le_ker_iff.2 (congrArg Hom.hom hg)))
      (fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact g.map_z y)
      fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact g.map_d y)
    (fun _ _ => rfl)
    fun _ _ _ hm => Hom.ext (LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact LinearMap.congr_fun (congrArg Hom.hom hm) y)

instance : HasCokernels OddEndo := ⟨fun f => ⟨⟨_, isColimitCoker f⟩⟩⟩

instance : PreservesFiniteLimits forget :=
  have : ∀ {X Y : OddEndo} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) forget := fun f =>
    preservesLimit_of_preserves_limit_cone (isLimitKer f)
      ((isLimitMapConeForkEquiv' forget (kerι_comp f)).symm
        (ModuleCat.isLimitKernelFork _ _ (LinearMap.exact_subtype_ker_map f.hom)
          Subtype.val_injective))
  have := Preadditive.hasEqualizers_of_hasKernels (C := OddEndo)
  have := hasFiniteProducts_of_has_binary_and_terminal (C := OddEndo)
  forget.preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits forget :=
  have : ∀ {X Y : OddEndo} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) forget := fun f =>
    preservesColimit_of_preserves_colimit_cocone (isColimitCoker f)
      ((isColimitMapCoconeCoforkEquiv' forget (comp_cokerπ f)).symm
        (ModuleCat.isColimitCokernelCofork _ _ (LinearMap.exact_map_mkQ_range f.hom)
          (Submodule.mkQ_surjective _)))
  have := Preadditive.hasCoequalizers_of_hasCokernels (C := OddEndo)
  have := hasFiniteCoproducts_of_has_binary_and_initial (C := OddEndo)
  forget.preservesFiniteColimits_of_preservesCokernels

end Exact

section Parity

/-- The vectors of degree `i`: the even ones are fixed by `z`, the odd ones negated. -/
def part (X : OddEndo) (i : ZMod 2) : Submodule ℚ X where
  carrier := {x | X.z x = (-1 : ℚ) ^ i.val • x}
  add_mem' hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all [smul_comm c]

/-- The vectors of degree `i` are those on which `z` is `(-1) ^ i`. -/
theorem mem_part {X : OddEndo} {i : ZMod 2} {x : X} :
    x ∈ part X i ↔ X.z x = (-1 : ℚ) ^ i.val • x := Iff.rfl

/-- The component of degree `i` of a vector. -/
def toPart (X : OddEndo) (i : ZMod 2) : X →ₗ[ℚ] part X i :=
  ((2⁻¹ : ℚ) • (LinearMap.id + (-1 : ℚ) ^ i.val • X.z)).codRestrict (part X i) fun x => by
    have h : (-1 : ℚ) ^ i.val * (-1 : ℚ) ^ i.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp [mem_part, smul_smul, mul_left_comm _ (2⁻¹ : ℚ), h, add_comm, mul_comm]

/-- The component of degree `i` of a vector `x` is `(x ± z x) / 2`. -/
theorem toPart_apply (X : OddEndo) (i : ZMod 2) (x : X) :
    (toPart X i x : X) = (2⁻¹ : ℚ) • (x + (-1 : ℚ) ^ i.val • X.z x) := rfl

/-- The components of a homogeneous vector. -/
theorem toPart_coe {X : OddEndo} {i j : ZMod 2} (x : part X i) :
    (toPart X j (x : X) : X) = if j = i then (x : X) else 0 := by
  rw [toPart_apply, mem_part.1 x.2]
  have h : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases h i with rfl | rfl <;> rcases h j with rfl | rfl <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, if_true, one_ne_zero,
      zero_ne_one, if_false] <;> module

instance decomposition (X : OddEndo) : Decomposition (part X) :=
  .ofLinearMap (part X) (lof ℚ (ZMod 2) (fun i => part X i) 0 ∘ₗ toPart X 0 +
    lof ℚ (ZMod 2) (fun i => part X i) 1 ∘ₗ toPart X 1)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, coeLinearMap_lof, toPart_apply]
      simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, LinearMap.id_apply]
      module)
    (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, coeLinearMap_lof, LinearMap.id_apply]
      have h : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      rcases h i with rfl | rfl
      · rw [show toPart X 0 (x : X) = x from Subtype.ext (toPart_coe x),
          show toPart X 1 (x : X) = 0 from Subtype.ext (toPart_coe x), map_zero, add_zero]
      · rw [show toPart X 0 (x : X) = 0 from Subtype.ext (toPart_coe x),
          show toPart X 1 (x : X) = x from Subtype.ext (toPart_coe x), map_zero, zero_add])

/-- The component of degree `i` is `(x ± z x) / 2`. -/
theorem decompose_part (X : OddEndo) (x : X) (i : ZMod 2) :
    (decompose (part X) x i : X) = (2⁻¹ : ℚ) • (x + (-1 : ℚ) ^ i.val • X.z x) := by
  rw [← toPart_apply]
  have e : decompose (part X) x = DirectSum.of (fun i => part X i) 0 (toPart X 0 x) +
      DirectSum.of (fun i => part X i) 1 (toPart X 1 x) := rfl
  have h : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rw [e, DirectSum.add_apply]
  rcases h i with rfl | rfl
  · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero]
  · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), zero_add]

/-- The involution `z` is the difference of the two components. -/
theorem decompose_zero_sub_one (X : OddEndo) (x : X) :
    (decompose (part X) x 0 : X) - decompose (part X) x 1 = X.z x := by
  rw [decompose_part, decompose_part, ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl]
  module

/-- A morphism respects the components. -/
theorem map_decompose {X Y : OddEndo} (f : X ⟶ Y) (x : X) (i : ZMod 2) :
    (decompose (part Y) (f.hom x) i : Y) = f.hom (decompose (part X) x i) := by
  rw [decompose_part, decompose_part, map_smul, map_add, map_smul, f.map_z]

/-- Degrees add up in a tensor product. -/
theorem tmul_mem_part {X Y : OddEndo} {i j : ZMod 2} {x : X} (hx : x ∈ part X i) {y : Y}
    (hy : y ∈ part Y j) : x ⊗ₜ[ℚ] y ∈ part (X ⊗ Y) (i + j) := by
  change X.z x ⊗ₜ[ℚ] Y.z y = (-1 : ℚ) ^ (i + j).val • (x ⊗ₜ[ℚ] y)
  rw [mem_part.1 hx, mem_part.1 hy, TensorProduct.smul_tmul_smul, ← pow_add]
  congr 1
  exact neg_one_pow_congr
    ((by decide : ∀ i j : ZMod 2, Even (i.val + j.val) ↔ Even (i + j).val) i j)

/-- The braiding on homogeneous vectors. -/
theorem braiding_tmul {X Y : OddEndo} {i j : ZMod 2} {x : X} (hx : x ∈ part X i) {y : Y}
    (hy : y ∈ part Y j) : (β_ X Y).hom.hom (x ⊗ₜ[ℚ] y) =
      (-1 : ℚ) ^ (i.val * j.val) • (y ⊗ₜ[ℚ] x : Y ⊗[ℚ] X) := by
  refine (flip_tmul X Y x y).trans ?_
  rw [mem_part.1 hx, mem_part.1 hy]
  have h : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases h i with rfl | rfl <;> rcases h j with rfl | rfl <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul'] <;> module

end Parity

section Plane

/-- The super vector space of dimension `1|1`, with `d` from the even line onto the odd one. -/
def plane : OddEndo where
  carrier := ℚ × ℚ
  z := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  d := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
  z_z x := by simp
  z_d x := by simp

end Plane

end OddEndo

end AdditionalLemmas
