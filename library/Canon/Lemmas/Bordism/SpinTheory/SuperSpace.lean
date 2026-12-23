/-
The symmetric monoidal category of complex super vector spaces.
-/
import Canon.Manifold.SpinCovering
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Data.Complex.Basic

/-!
# Complex super vector spaces

The complex vector spaces with a grading modulo two and the even linear maps are a symmetric
monoidal category, in which the exchange of two odd vectors has the sign `-1`, by the rule of
Koszul.  A grading is given by the involution that fixes the even vectors and negates the odd ones.

## Main definitions

* `BordismB.SuperSpace`: the complex super vector spaces, with their tensor product and symmetry.

## Main results

* `BordismB.SuperSpace.braiding_hom_tmul`: the sign rule of Koszul.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace BordismB

/-- A **complex super vector space**: a complex vector space with the involution that fixes the even
vectors and negates the odd ones. -/
structure SuperSpace where
  /-- The vector space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  /-- The involution. -/
  parity : carrier →ₗ[ℂ] carrier
  parity_parity : ∀ x, parity (parity x) = x

namespace SuperSpace

instance : CoeSort SuperSpace Type := ⟨carrier⟩

instance (X : SuperSpace) : AddCommGroup X := X.addCommGroup

instance (X : SuperSpace) : Module ℂ X := X.module

attribute [simp] parity_parity

/-- A morphism of super vector spaces: an even linear map. -/
@[ext]
structure Hom (X Y : SuperSpace) where
  /-- The linear map. -/
  hom : X →ₗ[ℂ] Y
  map_parity : ∀ x, hom (X.parity x) = Y.parity (hom x)

attribute [simp] Hom.map_parity

instance : Category SuperSpace where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x => by simp⟩

/-- An even linear equivalence is an isomorphism. -/
def isoMk {X Y : SuperSpace} (e : X ≃ₗ[ℂ] Y) (h : ∀ x, e (X.parity x) = Y.parity (e x)) :
    X ≅ Y where
  hom := ⟨e, h⟩
  inv := ⟨e.symm, fun y => e.injective (by simp [h])⟩
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

/-- The linear equivalence of an isomorphism. -/
def toLinearEquiv {X Y : SuperSpace} (e : X ≅ Y) : X ≃ₗ[ℂ] Y :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom (congrArg Hom.hom e.inv_hom_id)
    (congrArg Hom.hom e.hom_inv_id)

/-- The functor that forgets the grading. -/
def forget : SuperSpace ⥤ ModuleCat.{0} ℂ where
  obj X := ModuleCat.of ℂ X
  map f := ModuleCat.ofHom f.hom

instance : forget.Faithful := ⟨fun h => Hom.ext (congrArg ModuleCat.Hom.hom h)⟩

/-- The tensor product of two super vector spaces. -/
def tensor (X Y : SuperSpace) : SuperSpace where
  carrier := X ⊗[ℂ] Y
  parity := TensorProduct.map X.parity Y.parity
  parity_parity := LinearMap.congr_fun (f := TensorProduct.map X.parity Y.parity ∘ₗ
    TensorProduct.map X.parity Y.parity) (g := LinearMap.id) (TensorProduct.ext' fun x y => by simp)

/-- The tensor product of two even linear maps. -/
def tensorHom {X X' Y Y' : SuperSpace} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  have h : TensorProduct.map f.hom g.hom ∘ₗ TensorProduct.map X.parity Y.parity =
      TensorProduct.map X'.parity Y'.parity ∘ₗ TensorProduct.map f.hom g.hom :=
    TensorProduct.ext' fun x y => by simp
  Hom.mk (X := tensor X Y) (Y := tensor X' Y') (TensorProduct.map f.hom g.hom)
    (LinearMap.congr_fun h)

/-- The even line, the unit of the tensor product. -/
def unit : SuperSpace := ⟨ℂ, LinearMap.id, fun _ => rfl⟩

/-- The change of brackets is even. -/
theorem assoc_parity (X Y Z : SuperSpace) :
    (TensorProduct.assoc ℂ X Y Z).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map X.parity Y.parity) Z.parity =
      TensorProduct.map X.parity (TensorProduct.map Y.parity Z.parity) ∘ₗ
        (TensorProduct.assoc ℂ X Y Z).toLinearMap :=
  TensorProduct.ext_threefold fun x y w => by simp

/-- The left unit map is even. -/
theorem lid_parity (X : SuperSpace) :
    (TensorProduct.lid ℂ X).toLinearMap ∘ₗ TensorProduct.map LinearMap.id X.parity =
      X.parity ∘ₗ (TensorProduct.lid ℂ X).toLinearMap :=
  TensorProduct.ext' fun c x => by simp

/-- The right unit map is even. -/
theorem rid_parity (X : SuperSpace) :
    (TensorProduct.rid ℂ X).toLinearMap ∘ₗ TensorProduct.map X.parity LinearMap.id =
      X.parity ∘ₗ (TensorProduct.rid ℂ X).toLinearMap :=
  TensorProduct.ext' fun c x => by simp

instance : MonoidalCategoryStruct SuperSpace where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit
  associator X Y Z := isoMk (X := tensor (tensor X Y) Z) (Y := tensor X (tensor Y Z))
    (TensorProduct.assoc ℂ X Y Z) (LinearMap.congr_fun (assoc_parity X Y Z))
  leftUnitor X := isoMk (X := tensor unit X) (TensorProduct.lid ℂ X)
    (LinearMap.congr_fun (lid_parity X))
  rightUnitor X := isoMk (X := tensor X unit) (TensorProduct.rid ℂ X)
    (LinearMap.congr_fun (rid_parity X))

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

instance : MonoidalCategory SuperSpace := Monoidal.induced forget inducingData

/-- The exchange of two super vector spaces, `x ⊗ y ↦ -y ⊗ x` for odd `x` and `y`, and
`x ⊗ y ↦ y ⊗ x` if one of them is even. -/
def flip (X Y : SuperSpace) : X ⊗[ℂ] Y →ₗ[ℂ] Y ⊗[ℂ] X :=
  (TensorProduct.comm ℂ X Y).toLinearMap ∘ₗ ((2⁻¹ : ℂ) • (LinearMap.id +
    TensorProduct.map X.parity LinearMap.id + TensorProduct.map LinearMap.id Y.parity -
      TensorProduct.map X.parity Y.parity))

theorem flip_tmul (X Y : SuperSpace) (x : X) (y : Y) : flip X Y (x ⊗ₜ[ℂ] y) =
    (2⁻¹ : ℂ) • (y ⊗ₜ[ℂ] x + y ⊗ₜ[ℂ] X.parity x + Y.parity y ⊗ₜ[ℂ] x -
      Y.parity y ⊗ₜ[ℂ] X.parity x) := by
  simp [flip]

/-- Two exchanges change nothing. -/
theorem flip_flip (X Y : SuperSpace) : flip Y X ∘ₗ flip X Y = LinearMap.id :=
  TensorProduct.ext' fun x y => by
    simp only [LinearMap.comp_apply, flip_tmul, map_smul, map_add, map_sub, parity_parity,
      LinearMap.id_apply]
    module

/-- The exchange past a product of two vectors. -/
theorem flip_tmul_tmul (X Y Z : SuperSpace) (x : X) (y : Y) (w : Z) :
    flip X (tensor Y Z) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] w)) =
      (2⁻¹ : ℂ) • ((y ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] x + (y ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] X.parity x +
        (Y.parity y ⊗ₜ[ℂ] Z.parity w) ⊗ₜ[ℂ] x - (Y.parity y ⊗ₜ[ℂ] Z.parity w) ⊗ₜ[ℂ] X.parity x) :=
  flip_tmul X (tensor Y Z) x (y ⊗ₜ w)

/-- The exchange of a product of two vectors past a third. -/
theorem flip_tmul_tmul' (X Y Z : SuperSpace) (x : X) (y : Y) (w : Z) :
    flip (tensor X Y) Z ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] w) =
      (2⁻¹ : ℂ) • (w ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y) + w ⊗ₜ[ℂ] (X.parity x ⊗ₜ[ℂ] Y.parity y) +
        Z.parity w ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y) - Z.parity w ⊗ₜ[ℂ] (X.parity x ⊗ₜ[ℂ] Y.parity y)) :=
  flip_tmul (tensor X Y) Z (x ⊗ₜ y) w

instance : SymmetricCategory SuperSpace where
  braiding X Y := isoMk (X := tensor X Y) (Y := tensor Y X)
    (LinearEquiv.ofLinearMap (flip X Y) (flip Y X) (flip_flip Y X) (flip_flip X Y))
    (LinearMap.congr_fun (f := flip X Y ∘ₗ TensorProduct.map X.parity Y.parity)
      (g := TensorProduct.map Y.parity X.parity ∘ₗ flip X Y)
      (TensorProduct.ext' fun x y => by simp [flip_tmul]))
  braiding_naturality_right X _ _ f := Hom.ext <| TensorProduct.ext' fun x y => by
    change flip _ _ (x ⊗ₜ f.hom y) = TensorProduct.map f.hom LinearMap.id (flip _ _ (x ⊗ₜ y))
    simp [flip_tmul]
  braiding_naturality_left f Z := Hom.ext <| TensorProduct.ext' fun x y => by
    change flip _ _ (f.hom x ⊗ₜ y) = TensorProduct.map LinearMap.id f.hom (flip _ _ (x ⊗ₜ y))
    simp [flip_tmul]
  hexagon_forward X Y Z := Hom.ext <| TensorProduct.ext_threefold fun x y w => by
    change TensorProduct.assoc ℂ Y Z X (flip X (tensor Y Z) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] w))) =
      TensorProduct.map LinearMap.id (flip X Z) (TensorProduct.assoc ℂ Y X Z
        (TensorProduct.map (flip X Y) LinearMap.id ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] w)))
    rw [flip_tmul_tmul]
    simp only [TensorProduct.map_tmul, flip_tmul, LinearMap.id_apply, map_smul, map_add, map_sub,
      TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', parity_parity]
    module
  hexagon_reverse X Y Z := Hom.ext <| TensorProduct.ext_threefold' fun x y w => by
    change (TensorProduct.assoc ℂ Z X Y).symm (flip (tensor X Y) Z ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] w)) =
      TensorProduct.map (flip X Z) LinearMap.id ((TensorProduct.assoc ℂ X Z Y).symm
        (TensorProduct.map LinearMap.id (flip Y Z) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] w))))
    rw [flip_tmul_tmul']
    simp only [TensorProduct.map_tmul, flip_tmul, LinearMap.id_apply, map_smul, map_add, map_sub,
      TensorProduct.assoc_symm_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', parity_parity]
    module
  symmetry X Y := Hom.ext (flip_flip X Y)

/-- **The sign rule of Koszul**: the symmetry puts the sign `(-1) ^ (a * b)` on vectors of the
degrees `a` and `b`. -/
theorem braiding_hom_tmul {X Y : SuperSpace} {a b : ZMod 2} {x : X} {y : Y}
    (hx : x ∈ Module.End.involutionGrading X.parity a)
    (hy : y ∈ Module.End.involutionGrading Y.parity b) :
    (β_ X Y).hom.hom (x ⊗ₜ[ℂ] y) = (-1 : ℂ) ^ (a.val * b.val) • y ⊗ₜ[ℂ] x := by
  refine (flip_tmul X Y x y).trans ?_
  rw [Module.End.mem_eigenspace_iff.1 hx, Module.End.mem_eigenspace_iff.1 hy]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  obtain rfl | rfl := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a <;>
    obtain rfl | rfl := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b <;>
    simp only [ZMod.val_zero, ZMod.val_one] <;> module

/-- Every vector is the sum of an even and an odd one. -/
theorem exists_add_eq (X : SuperSpace) (x : X) :
    ∃ x₀ ∈ Module.End.involutionGrading X.parity 0, ∃ x₁ ∈ Module.End.involutionGrading X.parity 1,
      x₀ + x₁ = x := by
  refine ⟨(2⁻¹ : ℂ) • (x + X.parity x), Module.End.mem_eigenspace_iff.2 ?_,
    (2⁻¹ : ℂ) • (x - X.parity x), Module.End.mem_eigenspace_iff.2 ?_, by module⟩
  · simp only [map_smul, map_add, parity_parity, ZMod.val_zero]
    module
  · simp only [map_smul, map_sub, parity_parity, ZMod.val_one]
    module

/-- Linear maps on a tensor product that agree on products of vectors with degrees are equal. -/
theorem tensor_ext {X Y : SuperSpace} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : X ⊗[ℂ] Y →ₗ[ℂ] V} (h : ∀ (a b : ZMod 2) (x : X) (y : Y),
      x ∈ Module.End.involutionGrading X.parity a → y ∈ Module.End.involutionGrading Y.parity b →
        f (x ⊗ₜ[ℂ] y) = g (x ⊗ₜ[ℂ] y)) : f = g :=
  TensorProduct.ext' fun x y => by
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := X.exists_add_eq x
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Y.exists_add_eq y
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h _ _ _ _ hx₀ hy₀,
      h _ _ _ _ hx₀ hy₁, h _ _ _ _ hx₁ hy₀, h _ _ _ _ hx₁ hy₁]

end SuperSpace

end BordismB
