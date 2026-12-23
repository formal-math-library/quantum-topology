import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits

universe u

open CategoryTheory Limits

namespace SubfunctorWidening

/-- The point `none` of `Option X`, as a map from the one-point type.

See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
def noneHom (X : Type u) : (PUnit.{u + 1} : Type u) ⟶ (ofTypeFunctor.{u, u} Option).obj X :=
  TypeCat.ofHom fun _ => (none : Option X)

/-- The map `noneHom X` is a monomorphism: its source has one point.

See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
instance mono_noneHom (X : Type u) : Mono (noneHom X) :=
  (mono_iff_injective _).2 fun a b _ => Subsingleton.elim a b

/-- The base-point subfunctor of `Option : Type ⥤ Type`: `Φ(X) = {none} ⊂ Option X`; a map
`φ : X → Y` sends `none` to `none`, so `Option.map φ` carries `Φ(X)` into `Φ(Y)`. Its functor
`Option` runs between categories that are not abelian (`not_abelian_type`).
See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
noncomputable def basePoint : (ofTypeFunctor.{u, u} Option).Subfunctor where
  obj X := Subobject.mk (noneHom X)
  map_factors {X Y} φ := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]
    refine Subobject.factors_of_factors_right _ ?_
    have h : noneHom X ≫ (ofTypeFunctor.{u, u} Option).map φ = noneHom Y := by
      ext x
      rfl
    rw [h]
    exact Subobject.mk_factors_self _

/-- The assumption that the print bears and the declaration drops fails here: `Type u` is not an
abelian category (an abelian category has a zero map `PUnit ⟶ PEmpty`, and `PEmpty` has no point).
See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
theorem not_abelian_type : IsEmpty (Abelian (Type u)) :=
  ⟨fun h => by
    let _ := h
    exact PEmpty.elim ((0 : (PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) PUnit.unit)⟩

/-- `basePoint` is not the whole functor: `some true` is not `none`, so `Φ(Bool) ≠ Option Bool`.
See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
theorem basePoint_ne_top : basePoint.obj (ULift.{u} Bool) ≠ ⊤ := by
  intro h
  change Subobject.mk (noneHom (ULift.{u} Bool)) = ⊤ at h
  have hi : IsIso (noneHom (ULift.{u} Bool)) := (Subobject.isIso_iff_mk_eq_top _).2 h
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1 hi).2 (some (ULift.up true))
  change (none : Option (ULift.{u} Bool)) = some (ULift.up true) at hx
  cases hx

/-- `basePoint` is not the empty subfunctor: `none` lies in `Φ(Bool)`, so `Φ(Bool) ≠ ∅`.
See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
theorem basePoint_ne_bot : basePoint.obj (ULift.{u} Bool) ≠ ⊥ := by
  intro h
  have hf := Subobject.mk_factors_self (noneHom (ULift.{u} Bool))
  change (basePoint.obj (ULift.{u} Bool)).Factors _ at hf
  rw [h] at hf
  let g := Subobject.factorThru _ _ hf ≫
    Subobject.botCoeIsoInitial.hom ≫ initial.to (PEmpty.{u + 1} : Type u)
  exact PEmpty.elim (g PUnit.unit)

/-- The value of the inclusion `Φ ⟶ Option` at `Bool` is the point `none`: every point of `Φ(Bool)`
goes to `none`, and none goes to `some b`.
See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I, 1.10,
pdf p. 6.
Catalogue: nt-def-subfunctor. -/
theorem basePoint_ι_app (x : (basePoint.obj (ULift.{u} Bool) : Type u)) :
    basePoint.ι.app (ULift.{u} Bool) x = (none : Option (ULift.{u} Bool)) := by
  have e := Subobject.underlyingIso_hom_comp_eq_mk (noneHom (ULift.{u} Bool))
  change (Subobject.mk (noneHom (ULift.{u} Bool))).arrow x = _
  rw [← e]
  rfl

/-- An instance of the source's setting: for an additive functor
`F` between abelian categories and a natural transformation `t : F ⟶ G`, the kernels
`ker t(ρ) ⊂ F(ρ)` form a subfunctor of `F`.
See more: Bernstein, Zelevinsky, Induced representations of reductive p-adic groups I.
Catalogue: nt-def-subfunctor. -/
theorem exists_kernel_abelian {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] (t : F ⟶ G) :
    ∃ Φ : F.Subfunctor, ∀ X, Φ.obj X = kernelSubobject (t.app X) :=
  ⟨⟨fun X => kernelSubobject (t.app X), fun φ => kernelSubobject_factors _ _ (by
      rw [Category.assoc, t.naturality, ← Category.assoc, kernelSubobject_arrow_comp,
        Limits.zero_comp])⟩, fun _ => rfl⟩

end SubfunctorWidening
