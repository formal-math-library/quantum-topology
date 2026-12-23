/-
Sheaves on the trivial points as presheaves of modules.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Trivial
import Canon.CharacterStack.QCoh
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.Basic

/-!
# The two ways of writing a sheaf on the prestack of homomorphisms and conjugations

A quasi-coherent sheaf given by semilinear maps that are extensions of scalars is the same as a
presheaf of modules on the opposite category whose transition maps have invertible transposes.

## Main definitions

* `Stack.pointsStackEquivalence`: the equivalence of the two categories.
-/

open AffineGroup CategoryTheory Opposite

universe u

noncomputable section

namespace FactorizationHomology.Bridge.Stack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Γ : Type u} [Group Γ]

open Canon.CharacterStackPoint (structurePresheaf ringFunctor)

/-- The presheaf of modules of a sheaf on the trivial points. -/
def toPresheaf (N : (pointsStack k H Γ).QCoh) :
    PresheafOfModules.{u} (structurePresheaf (points k H) Γ) where
  obj X := ModuleCat.of X.unop.unop.ring (N.module X.unop.unop)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv f.unop.unop.ringHom.hom.toRingHom
    (ModuleCat.of X.unop.unop.ring (N.module X.unop.unop))
    (ModuleCat.of Y.unop.unop.ring (N.module Y.unop.unop)) (N.map f.unop.unop)
  map_id X := by
    ext m
    exact N.map_id X.unop.unop m
  map_comp f g := by
    ext m
    exact N.map_comp f.unop.unop g.unop.unop m

/-- A semilinear map with the universal property has an invertible transpose. -/
theorem isIso_transpose {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    {A : ModuleCat.{u} R} {B : ModuleCat.{u} S} (m : A ⟶ (ModuleCat.restrictScalars φ).obj B)
    (h : ∀ (P : ModuleCat.{u} S) (g : A →ₛₗ[φ] P),
      ∃! L : B →ₗ[S] P, ∀ x : A, L (m x) = g x) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv A B).symm m) := by
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let T := (adj.homEquiv A B).symm m
  obtain ⟨L, hL, -⟩ := h ((ModuleCat.extendScalars φ).obj A) ((ModuleCat.semilinearMapAddEquiv φ A
    ((ModuleCat.extendScalars φ).obj A)).symm (adj.unit.app A))
  have hm : ∀ {P : ModuleCat.{u} S} (f : B ⟶ P),
      adj.homEquiv _ _ (T ≫ f) = m ≫ (ModuleCat.restrictScalars φ).map f := fun f =>
    (adj.homEquiv_naturality_right T f).trans (by rw [Equiv.apply_symm_apply])
  let L' : B ⟶ (ModuleCat.extendScalars φ).obj A :=
    (ModuleCat.homEquiv (M := B) (N := (ModuleCat.extendScalars φ).obj A)).symm L
  have h₁ : T ≫ L' = 𝟙 _ := by
    refine (adj.homEquiv _ _).injective ?_
    rw [hm, Adjunction.homEquiv_id]
    exact ModuleCat.hom_ext (LinearMap.ext hL)
  refine ⟨L', h₁, ModuleCat.hom_ext ((h B
    ((ModuleCat.semilinearMapAddEquiv φ A B).symm m)).unique (fun x => ?_) fun _ => rfl)⟩
  have := (hm (L' ≫ T)).symm.trans
    (by rw [← Category.assoc, h₁, Category.id_comp, Equiv.apply_symm_apply] :
      adj.homEquiv _ _ (T ≫ L' ≫ T) = m)
  exact ConcreteCategory.congr_hom this x

/-- The sheaves on the trivial points as a category of presheaves of modules. -/
def toCharacterStackQCoh :
    (pointsStack k H Γ).QCoh ⥤ Canon.CharacterStackQCoh (points k H) Γ where
  obj N := ⟨toPresheaf N, fun p q f => isIso_transpose (φ := f.ringHom.hom.toRingHom)
    (A := ModuleCat.of p.ring (N.module p))
    (B := ModuleCat.of q.ring (N.module q)) _ (N.cartesian f)⟩
  map α := ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom (α.1 X.unop.unop)
      naturality := fun f => ModuleCat.hom_ext (LinearMap.ext fun m => α.2 f.unop.unop m) }

/-- The sheaf of semilinear maps of a quasi-coherent presheaf of modules. -/
def ofPresheaf (M : Canon.CharacterStackQCoh (points k H) Γ) : (pointsStack k H Γ).QCoh where
  module q := M.obj.obj (op (op q))
  map j := M.obj.restrictₛₗ j.op.op
  map_id q m := M.obj.congr_map_apply rfl m |>.trans (by
    show (M.obj.map (𝟙 (op (op q)))) m = m
    rw [M.obj.map_id]
    rfl)
  map_comp j j' m := M.obj.map_comp_apply j.op.op j'.op.op m
  cartesian j P g :=
    Canon.CharacterStackPoint.existsUnique_extension (φ := j.ringHom.hom.toRingHom) (M.obj.map j.op.op) (M.property j) g

/-- The presheaves of modules as sheaves given by semilinear maps. -/
def ofCharacterStackQCoh :
    Canon.CharacterStackQCoh (points k H) Γ ⥤ (pointsStack k H Γ).QCoh where
  obj := ofPresheaf
  map α := ⟨fun q => (α.hom.app (op (op q))).hom,
    fun j m => PresheafOfModules.naturality_apply α.hom j.op.op m⟩

/-- Sheaves on the prestack of homomorphisms and conjugations, in the two forms. -/
def pointsStackEquivalence :
    (pointsStack k H Γ).QCoh ≌ Canon.CharacterStackQCoh (points k H) Γ :=
  CategoryTheory.Equivalence.mk toCharacterStackQCoh ofCharacterStackQCoh
    (NatIso.ofComponents (fun _ =>
      { hom := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
        inv := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩ }) fun _ => rfl)
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      (PresheafOfModules.isoMk (M₂ := M.obj) fun _ => Iso.refl _)) fun _ => rfl)

end FactorizationHomology.Bridge.Stack
