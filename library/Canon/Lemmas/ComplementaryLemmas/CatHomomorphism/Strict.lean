/-
Symmetric monoidal homomorphisms to the bicategory of categories with identity cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.ComplementaryLemmas.CatHomomorphism.Axioms

/-!
# Strict symmetric monoidal homomorphisms to categories

A symmetric monoidal homomorphism to the cartesian bicategory of categories is strict if all its
structure cells have identity components.  Such homomorphisms are made from their cells alone, as
the axioms hold for free, and a composite `H.comp K` is strict if `K` is.

* `ComplementaryLemmas.CatHomomorphism.ofCells`: a homomorphism from strict cells.
* `ComplementaryLemmas.CatHomomorphism.IsStrictHom`: strict symmetric monoidal homomorphisms.
-/

universe w₂ v₂ u₂ w₁ v₁ u₁ v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.CatHomomorphism

open CatCartesian TensorComparison

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

section Construction

variable (F : M.carrier ⥤ᵖ Cat.{v, u}) [IsStrict F]
  (χ : Bicategory.Equivalence ((F.prod F).comp tensorAssociator.{v, u}.tensor)
    (M.monoidal.tensor.comp F))
  [∀ {X Y : M.carrier × M.carrier} (f : X ⟶ Y), Cat.Hom₂.IsEqToHom (χ.hom.naturality f).hom]
  (ι : Bicategory.Equivalence tensorUnit.{v, u}.unit (F.obj M.monoidal.tensorUnit.unit))
  (ω : ∀ A B C, AssocCell (S := M.monoidal.toTensorAssociator) (S' := tensorAssociator.{v, u})
    χ.hom A B C) [∀ A B C, Cat.Hom₂.IsEqToHom (ω A B C).hom]
  (γ : ∀ A, LeftUnitCell (U := M.monoidal.tensorUnit) (U' := tensorUnit.{v, u}) χ.hom ι.hom A)
  [∀ A, Cat.Hom₂.IsEqToHom (γ A).hom]
  (δ : ∀ A, RightUnitCell (U := M.monoidal.tensorUnit) (U' := tensorUnit.{v, u}) χ.hom ι.hom A)
  [∀ A, Cat.Hom₂.IsEqToHom (δ A).hom]
  (u : ∀ A B, BraidingCell χ.hom M.sylleptic.toBraidedMonoidalBicategory
    symMonBicat.{v, u}.sylleptic.toBraidedMonoidalBicategory A B)
  [∀ A B, Cat.Hom₂.IsEqToHom (u A B).hom]

/-- The symmetric monoidal homomorphism to `Cat` with given cells, all of them with identity
components. -/
def ofCells : SymmetricMonoidalHomomorphism M symMonBicat.{v, u} where
  toPseudofunctor := F
  χ := χ
  ι := ι
  ω := ω
  ω_naturality := assocCellNatural χ.hom ω
  γ := γ
  γ_naturality := leftUnitCellNatural χ.hom ι.hom γ
  δ := δ
  δ_naturality := rightUnitCellNatural χ.hom ι.hom δ
  u := u
  u_naturality := braidingCellNatural χ.hom u
  hta1 := hta1 χ.hom ω _
  hta2 := hta2 χ.hom ι.hom ω γ δ _
  bha1 := bha1 χ.hom ω u
  bha2 := bha2 χ.hom ω u
  sha1 := syllepsisCompatible χ.hom u

end Construction

/-- A symmetric monoidal homomorphism to `Cat` is *strict* if its homomorphism is strict and its
structure cells have identity components, up to equalities of objects. -/
class IsStrictHom (H : SymmetricMonoidalHomomorphism M symMonBicat.{v, u}) : Prop
    extends IsStrict H.toPseudofunctor where
  χ {X Y : M.carrier × M.carrier} (f : X ⟶ Y) :
    Cat.Hom₂.IsEqToHom (H.χ.hom.naturality f).hom
  ω (A B C : M.carrier) : Cat.Hom₂.IsEqToHom (H.ω A B C).hom
  γ (A : M.carrier) : Cat.Hom₂.IsEqToHom (H.γ A).hom
  δ (A : M.carrier) : Cat.Hom₂.IsEqToHom (H.δ A).hom
  u (A B : M.carrier) : Cat.Hom₂.IsEqToHom (H.u A B).hom

section Cells

variable (H : SymmetricMonoidalHomomorphism M symMonBicat.{v, u}) [h : IsStrictHom H]

/-- The tensor comparison of a strict symmetric monoidal homomorphism is natural on the nose. -/
instance {X Y : M.carrier × M.carrier} (f : X ⟶ Y) :
    Cat.Hom₂.IsEqToHom (H.χ.hom.naturality f).hom :=
  h.χ f

/-- The associativity cell of a strict symmetric monoidal homomorphism has identity components. -/
instance (A B C : M.carrier) : Cat.Hom₂.IsEqToHom (H.ω A B C).hom :=
  h.ω A B C

/-- The left unit cell of a strict symmetric monoidal homomorphism has identity components. -/
instance (A : M.carrier) : Cat.Hom₂.IsEqToHom (H.γ A).hom :=
  h.γ A

/-- The right unit cell of a strict symmetric monoidal homomorphism has identity components. -/
instance (A : M.carrier) : Cat.Hom₂.IsEqToHom (H.δ A).hom :=
  h.δ A

/-- The braiding cell of a strict symmetric monoidal homomorphism has identity components. -/
instance (A B : M.carrier) : Cat.Hom₂.IsEqToHom (H.u A B).hom :=
  h.u A B

end Cells

section Comp

variable (H : SymmetricMonoidalHomomorphism N M)
  (K : SymmetricMonoidalHomomorphism M symMonBicat.{v, u}) [IsStrictHom K]

/-- The homomorphism under a composite `H.comp K` is strict if `K` is strict. -/
instance : IsStrict (H.comp K).toPseudofunctor where
  map₂ η := inferInstanceAs (K.map₂ (H.map₂ η)).IsEqToHom
  mapId a := inferInstanceAs (K.map₂Iso (H.mapId a) ≪≫ K.mapId (H.obj a)).hom.IsEqToHom
  mapComp f g := inferInstanceAs
    (K.map₂Iso (H.mapComp f g) ≪≫ K.mapComp (H.map f) (H.map g)).hom.IsEqToHom

set_option synthInstance.maxHeartbeats 400000 in
/-- A composite `H.comp K` is strict if `K` is strict. -/
instance : IsStrictHom (H.comp K) where
  χ f := inferInstanceAs (pasteNat (K.χ.hom.naturality (H.map f.1 ×ₘ H.map f.2))
      (K.mapSquare (H.χ.hom.naturality f))).hom.IsEqToHom
  ω A B C := by
    change Cat.Hom₂.IsEqToHom (SymBicatComp.compOmega H.χ K.χ H.ω K.ω A B C).hom
    unfold SymBicatComp.compOmega
    infer_instance
  γ A := by
    change Cat.Hom₂.IsEqToHom (SymBicatComp.compGamma H.χ K.χ H.γ K.γ A).hom
    unfold SymBicatComp.compGamma
    infer_instance
  δ A := by
    change Cat.Hom₂.IsEqToHom (SymBicatComp.compDelta H.χ K.χ H.δ K.δ A).hom
    unfold SymBicatComp.compDelta
    infer_instance
  u A B := by
    change Cat.Hom₂.IsEqToHom (SymBicatComp.compBraidCell H.χ K.χ H.u K.u A B).hom
    unfold SymBicatComp.compBraidCell
    infer_instance

end Comp

end ComplementaryLemmas.CatHomomorphism
