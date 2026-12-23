import Canon.ClassicalLanglands.StackLineBundle.Tensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.FurtherNotions.StackCharacter

/-!
# Tests for tensor products and inverse images of modules on stacks

The tensor product is associative and commutative with the structure sheaf as unit, and its
comparison maps multiply sections. Products of constant modules are constant, and on the trivial
torsors of a group the line bundles of characters multiply like the characters.

Inverse images along maps of stacks over the base compose, respect tensor products and keep constant
modules, and their value at a point is the value at the image of the point. Along a homomorphism of
groups the inverse image of the line bundle of a character is that of the composite.
-/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory Limits FurtherNotions.StackCharacter

namespace AlgebraicGeometry.StackTensorSanity

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-! ### Tensor products -/

/-- A comparison map of a tensor product multiplies the images of pulled back sections. -/
theorem tensor_map_product (L M : StackModule π) {a b : Y} (f : a ⟶ b)
    {U : (π.obj b).left.Opens} (l : Γ(L.obj b, U)) (m : Γ(M.obj b, U)) :
    ((L.tensor M).map f).app ((π.map f).left ⁻¹ᵁ U)
        (pullbackSec (π.map f).left _ U (tmul l m)) =
      tmul ((L.map f).app _ (pullbackSec (π.map f).left _ U l))
        ((M.map f).app _ (pullbackSec (π.map f).left _ U m)) :=
  StackModule.tensor_map_pullbackSec L M f l m

/-- The tensor product is associative. -/
theorem nonempty_tensor_assoc_iso (L M N : StackModule π) :
    Nonempty ((L.tensor M).tensor N ≅ L.tensor (M.tensor N)) :=
  ⟨FurtherNotions.StackTensor.tensorAssoc L M N⟩

/-- The tensor product is commutative. -/
theorem nonempty_tensor_comm_iso (L M : StackModule π) : Nonempty (L.tensor M ≅ M.tensor L) :=
  ⟨StackModule.tensorComm L M⟩

/-- The structure sheaf is a unit. -/
theorem nonempty_unit_tensor_iso (L : StackModule π) :
    Nonempty ((StackModule.unit π).tensor L ≅ L) :=
  ⟨StackModule.unitTensor L⟩

/-- A zero module absorbs. -/
theorem isZero_tensor_obj (L M : StackModule π) (y : Y) (h : IsZero (M.obj y)) :
    IsZero ((L.tensor M).obj y) := by
  have h0 : (𝟙 (M.obj y) : M.obj y ⟶ M.obj y) = 0 := h.eq_of_src _ _
  refine (IsZero.iff_id_eq_zero _).mpr (tensorObj_hom_ext fun U m n => ?_)
  have hn : n = 0 := congrArg (fun φ : M.obj y ⟶ M.obj y => φ.app U n) h0
  rw [hn]
  show tmulLinear (L.obj y) (M.obj y) U (m ⊗ₜ 0) = 0
  rw [TensorProduct.tmul_zero, map_zero]

/-- The product of constant modules is constant. -/
theorem nonempty_const_tensor_iso (M N : B.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Nonempty ((StackModule.const π M).tensor (StackModule.const π N) ≅
      StackModule.const π (tensorObj M N)) :=
  ⟨(StackModule.constTensorIso π M N).symm⟩

/-- The product of the line bundles of two characters of a group is trivial exactly if the product
of the characters is. -/
theorem nonempty_character_tensor_iso_iff {G : Type v} [Group G] (χ ψ : G →* Γ(B, ⊤)ˣ) :
    Nonempty ((character χ).tensor (character ψ) ≅ StackModule.unit (torsors B G)) ↔ χ * ψ = 1 :=
  ⟨fun ⟨e⟩ => eq_of_iso ((characterTensor χ ψ).symm ≪≫ e ≪≫ (characterOne B G).symm),
    fun h => ⟨characterTensor χ ψ ≪≫ eqToIso (congrArg character h) ≪≫ characterOne B G⟩⟩

/-! ### Inverse images -/

variable {Z : Type w'} [Category.{v'} Z] {π' : Z ⥤ Over B} {W : Type w''} [Category.{v''} W]
  {π'' : W ⥤ Over B}

/-- The inverse image along the identity is the module itself. -/
theorem pullbackAlong_id (L : StackModule π) :
    L.pullbackAlong (𝟭 Y) (π' := π) rfl = L :=
  rfl

/-- Inverse images compose. -/
theorem pullbackAlong_pullbackAlong (L : StackModule π) (F : Z ⥤ Y) (h : F ⋙ π = π') (G : W ⥤ Z)
    (h' : G ⋙ π' = π'') : (L.pullbackAlong F h).pullbackAlong G h' =
      L.pullbackAlong (G ⋙ F) (by rw [Functor.assoc, h, h']) := by
  subst h h'
  rfl

/-- The value of an inverse image at a point is the value at its image. -/
theorem nonempty_pullbackAlong_obj_iso (L : StackModule π) (F : Z ⥤ Y) (h : F ⋙ π = π') (z : Z) :
    Nonempty ((L.pullbackAlong F h).obj z ≅ (Scheme.Modules.pullback
      (eqToHom (congrArg (fun q : Z ⥤ Over B => (q.obj z).left) h.symm))).obj
        (L.obj (F.obj z))) := by
  subst h
  exact ⟨((pullbackId _).app _).symm⟩

/-- The inverse image of a constant module is constant. -/
theorem nonempty_pullbackAlong_const_iso (M : B.Modules) [M.IsQuasicoherent] (F : Z ⥤ Y)
    (h : F ⋙ π = π') :
    Nonempty ((StackModule.const π M).pullbackAlong F h ≅ StackModule.const π' M) := by
  subst h
  exact ⟨StackModule.pullbackConstIso M F⟩

/-- Inverse images respect tensor products. -/
theorem pullbackAlong_tensor (L M : StackModule π) (F : Z ⥤ Y) (h : F ⋙ π = π') :
    (L.tensor M).pullbackAlong F h = (L.pullbackAlong F h).tensor (M.pullbackAlong F h) := by
  subst h
  rfl

/-- Let `φ` be a homomorphism of groups. The inverse image of the line bundle of a character `χ`
along the map of trivial torsors given by `φ` is the line bundle of the character `ψ` exactly if
`ψ = χ ∘ φ`. -/
theorem nonempty_pullbackAlong_character_iso_iff {G : Type v} {H : Type v'} [Group G] [Group H]
    (χ : G →* Γ(B, ⊤)ˣ) (φ : H →* G) (ψ : H →* Γ(B, ⊤)ˣ) :
    Nonempty ((character χ).pullbackAlong (torsorMap B φ) (π' := torsors B H) rfl ≅
      character ψ) ↔ ψ = χ.comp φ :=
  (nonempty_iso_iff (χ.comp φ) ψ).trans eq_comm

/-- Line bundles stay line bundles. -/
theorem isLineBundle_pullbackAlong {L : StackModule π} (hL : L.IsLineBundle) (F : Z ⥤ Y)
    (h : F ⋙ π = π') : (L.pullbackAlong F h).IsLineBundle :=
  hL.pullbackAlong F h

end AlgebraicGeometry.StackTensorSanity

end
