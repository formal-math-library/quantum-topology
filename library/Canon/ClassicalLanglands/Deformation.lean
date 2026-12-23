import Canon.ClassicalLanglands.AlgebraicStack
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Endomorphism

/-!
# First-order deformations of a point of a stack

For a stack over a field `k`, given by a category over schemes over `k`, and an object `P` over
`Spec k`, this file defines the deformations of `P` over the square-zero extensions `k ⊕ M` and
the infinitesimal automorphisms of `P`. For `M = k` the extension is the algebra of dual numbers:
the classes of deformations are then the tangent space at `P`, and the infinitesimal
automorphisms of the trivial deformation are the Lie algebra of the automorphism group of `P`.

## Main definitions

* `ClassicalLanglands.squareZeroBase k M`: the scheme `Spec (k ⊕ M)` over `k`.
* `ClassicalLanglands.Deformation p P M`, `ClassicalLanglands.DeformationClass p P M`.
* `ClassicalLanglands.Deformation.IsPullback`: functoriality in `M`.
* `ClassicalLanglands.TrivialDeformation p P M`.
* `ClassicalLanglands.Deformation.infinitesimalAut`.
-/

noncomputable section

universe w v u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands

variable (k : Type u) [Field k]

/-- The point `Spec k`, as a scheme over `k`. -/
abbrev pointBase : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

variable (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]

/-- The scheme `Spec (k ⊕ M)` over `k` of the square-zero extension of `k` by `M`; for `M = k` it
is the spectrum of the dual numbers `k[ε]/(ε²)`. -/
abbrev squareZeroBase : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k M))))

/-- The closed point `Spec k ⟶ Spec (k ⊕ M)`. -/
def squareZeroPoint : pointBase k ⟶ squareZeroBase k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k M).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (TrivSqZeroExt.fstHom k k M).toRingHom.comp (algebraMap k (TrivSqZeroExt k M)) =
        RingHom.id k from RingHom.ext (TrivSqZeroExt.fstHom k k M).commutes]
    exact Spec.map_id _)

/-- The projection `Spec (k ⊕ M) ⟶ Spec k`. -/
def squareZeroToPoint : squareZeroBase k M ⟶ pointBase k :=
  Over.homMk (squareZeroBase k M).hom (Category.comp_id _)

variable {M} {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- The map `Spec (k ⊕ N) ⟶ Spec (k ⊕ M)` of a linear map `M → N`. -/
def squareZeroMap (f : M →ₗ[k] N) : squareZeroBase k N ⟶ squareZeroBase k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (TrivSqZeroExt.map f).toRingHom.comp (algebraMap k (TrivSqZeroExt k M)) =
        algebraMap k (TrivSqZeroExt k N) from RingHom.ext (TrivSqZeroExt.map f).commutes])

variable {k} {𝒳 : Type w} [Category.{v} 𝒳] (p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))) (P : 𝒳)

variable (M) in
/-- A **deformation** of the point `P` over `k ⊕ M`: an object over `Spec (k ⊕ M)` with a cartesian
map from `P` over the closed point, that is, an identification of `P` with its restriction there.

See more: standard notion (Schlessinger, Functors of Artin rings, §1)
Convention: only deformations over square-zero extensions `k ⊕ M` by a module, the first-order ones; `M = k` gives the dual numbers. -/
structure Deformation where
  /-- The deformed object. -/
  obj : 𝒳
  /-- The map from `P`. -/
  incl : P ⟶ obj
  /-- The map is cartesian over the closed point: the object restricts to `P` there. -/
  isStronglyCartesian : p.IsStronglyCartesian (squareZeroPoint k M) incl

variable {p P}

namespace Deformation

theorem isHomLift (d : Deformation M p P) : p.IsHomLift (squareZeroPoint k M) d.incl :=
  d.isStronglyCartesian.toIsHomLift

/-- Two deformations are isomorphic if an isomorphism over `Spec (k ⊕ M)` of the deformed objects
commutes with the maps from `P`.

See more: standard notion (Schlessinger, Functors of Artin rings, §1) -/
def IsIsomorphic (d d' : Deformation M p P) : Prop :=
  ∃ e : d.obj ≅ d'.obj, p.IsHomLift (𝟙 (squareZeroBase k M)) e.hom ∧ d.incl ≫ e.hom = d'.incl

theorem isIsomorphic_equivalence : Equivalence (IsIsomorphic (M := M) (p := p) (P := P)) where
  refl d := ⟨Iso.refl _, IsHomLift.id (have := d.isHomLift; IsHomLift.codomain_eq p (squareZeroPoint k M) d.incl), Category.comp_id _⟩
  symm := by
    rintro d d' ⟨e, he, h⟩
    exact ⟨e.symm, IsHomLift.lift_id_inv p _ e, (Iso.comp_inv_eq e).2 h.symm⟩
  trans := by
    rintro d d' d'' ⟨e, he, h⟩ ⟨e', he', h'⟩
    exact ⟨e ≪≫ e', inferInstanceAs (p.IsHomLift _ (e.hom ≫ e'.hom)),
      by rw [Iso.trans_hom, ← Category.assoc, h, h']⟩

variable (M p P) in
instance setoid : Setoid (Deformation M p P) :=
  ⟨IsIsomorphic, isIsomorphic_equivalence⟩

/-- The deformation `d'` over `k ⊕ N` is the pullback of `d` over `k ⊕ M` along a linear map
`f : M → N`: a cartesian map `d' ⟶ d` over `Spec (k ⊕ N) ⟶ Spec (k ⊕ M)` commutes with the maps
from `P`.

See more: standard notion (Schlessinger, Functors of Artin rings, §1) -/
def IsPullback (d' : Deformation N p P) (f : M →ₗ[k] N) (d : Deformation M p P) : Prop :=
  ∃ φ : d'.obj ⟶ d.obj, p.IsStronglyCartesian (squareZeroMap k f) φ ∧ d'.incl ≫ φ = d.incl

/-- The **infinitesimal automorphisms** of a deformation: its automorphisms over `Spec (k ⊕ M)`
that restrict to the identity of `P`. For the trivial deformation over the dual numbers this is
the kernel of `Aut P (k[ε]) → Aut P (k)`, the Lie algebra of the automorphism group of `P`.

Original citation: Demazure, Gabriel, Groupes algébriques.
See more: standard notion (Stacks Project, Tag 07Y6) -/
def infinitesimalAut (d : Deformation M p P) : Subgroup (Aut d.obj) where
  carrier := {σ | p.IsHomLift (𝟙 (squareZeroBase k M)) σ.hom ∧ d.incl ≫ σ.hom = d.incl}
  one_mem' := ⟨IsHomLift.id (have := d.isHomLift; IsHomLift.codomain_eq p (squareZeroPoint k M) d.incl),
    Category.comp_id _⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, h⟩ ⟨hτ, h'⟩
    refine ⟨inferInstanceAs (p.IsHomLift _ (τ.hom ≫ σ.hom)), ?_⟩
    show d.incl ≫ τ.hom ≫ σ.hom = d.incl
    rw [← Category.assoc, h', h]
  inv_mem' := by
    rintro σ ⟨hσ, h⟩
    exact ⟨IsHomLift.lift_id_inv p _ σ, (Iso.comp_inv_eq σ).2 h.symm⟩

end Deformation

variable (M p P)

/-- The isomorphism classes of deformations of `P` over `k ⊕ M`.

See more: standard notion (Schlessinger, Functors of Artin rings, §1) -/
def DeformationClass : Type (max w v) :=
  _root_.Quotient (Deformation.setoid M p P)

/-- A **trivial deformation**: a deformation with a cartesian map back to `P` over
`Spec (k ⊕ M) ⟶ Spec k` that restricts to the identity, so that it is the pullback of `P`.

See more: standard notion (Schlessinger, Functors of Artin rings, §1) -/
structure TrivialDeformation extends Deformation M p P where
  /-- The map back to `P`. -/
  retraction : obj ⟶ P
  /-- The map back is cartesian: the object is the pullback of `P`. -/
  retraction_isStronglyCartesian : p.IsStronglyCartesian (squareZeroToPoint k M) retraction
  incl_retraction : incl ≫ retraction = 𝟙 P

variable {M p P}

theorem TrivialDeformation.retraction_isHomLift (t : TrivialDeformation M p P) :
    p.IsHomLift (squareZeroToPoint k M) t.retraction :=
  t.retraction_isStronglyCartesian.toIsHomLift

/-- The isomorphism class of a deformation.

See more: standard notion (Schlessinger, Functors of Artin rings, §1) -/
def Deformation.class (d : Deformation M p P) : DeformationClass M p P :=
  _root_.Quotient.mk _ d

end ClassicalLanglands
