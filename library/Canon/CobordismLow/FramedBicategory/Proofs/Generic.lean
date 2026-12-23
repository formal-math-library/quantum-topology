/-
Homomorphisms and fully dualizable objects of symmetric monoidal bicategories.
-/
import Canon.Bridge.Proofs.Bord2.CalabiYau.Objects
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Homomorphism
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Modification
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Biequivalence

/-!
# Homomorphisms at a fully dualizable object

Let `x` be a fully dualizable object of a symmetric monoidal bicategory `B`. Three conditions say
that evaluation at `x` is an equivalence onto the fully dualizable objects, the equivalences and
the invertible 2-cells of the target. They pass from a presented bicategory to any bicategory in which evaluation in a
model is a biequivalence, and from unbundled to bundled structures.

## Main results

* `CobordismLow.ClassifiesFullyDualizable.of_model`: the conditions pass along a model whose
  evaluation is a biequivalence.
* `CobordismLow.ClassifiesFullyDualizable.exists_value_bundled`,
  `CobordismLow.ClassifiesFullyDualizable.exists_component_bundled`,
  `CobordismLow.ClassifiesFullyDualizable.existsUnique_modification_bundled`: the conditions for
  bundled homomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CobordismLow

section Unbundled

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Canon.SymmetricMonoidalBicategory B]

/-- The three conditions under which evaluation at `x` identifies the homomorphisms `B → C` with
the core of the fully dualizable objects of `C`: every such object is equivalent to a value, every
equivalence of values is isomorphic to a component, and every invertible 2-cell between
components is the component of exactly one modification. -/
structure ClassifiesFullyDualizable (x : B) (C : Type u₂) [Bicategory.{w₂, v₂} C]
    [Canon.SymmetricMonoidalBicategory C] : Prop where
  /-- Every fully dualizable object is equivalent to a value at `x`. -/
  exists_value : ∀ y : C, Canon.IsFullyDualizableObject y →
    ∃ Z : Canon.SymmetricMonoidalHomomorphism B C, Canon.AreEquivalentObjects (Z.obj x) y
  /-- Every equivalence of values is isomorphic to a component. -/
  exists_component : ∀ (H K : Canon.SymmetricMonoidalHomomorphism B C) (f : H.obj x ⟶ K.obj x),
    Canon.IsInternalEquivalence f →
      ∃ θ : Canon.SymmetricMonoidalTransformation H K, Nonempty (θ.app x ≅ f)
  /-- Every invertible 2-cell between components is that of exactly one modification. -/
  existsUnique_modification : ∀ {H K : Canon.SymmetricMonoidalHomomorphism B C}
    {θ θ' : Canon.SymmetricMonoidalTransformation H K} (α : θ.app x ≅ θ'.app x),
    ∃! m : Canon.SymmetricMonoidalModification θ θ', m.app x = α.hom

namespace ClassifiesFullyDualizable

open Canon Canon.SymmetricMonoidalPresentation.Free

/-- The component at one object of an isomorphism of transformations. -/
def componentIso {C : Type u₂} [Bicategory.{w₂, v₂} C] [Canon.SymmetricMonoidalBicategory C]
    {H K : Canon.SymmetricMonoidalHomomorphism B C}
    {θ θ' : Canon.SymmetricMonoidalTransformation H K} (e : θ ≅ θ') (a : B) :
    θ.app a ≅ θ'.app a where
  hom := e.hom.app a
  inv := e.inv.app a
  hom_inv_id := congrArg (fun m => m.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.app a) e.inv_hom_id

/-- Values of equivalent homomorphisms are equivalent. -/
theorem areEquivalentObjects_obj {C : Type u₂} [Bicategory.{w₂, v₂} C]
    [Canon.SymmetricMonoidalBicategory C] {H K : Canon.SymmetricMonoidalHomomorphism B C}
    (h : AreEquivalentObjects H K) (a : B) : AreEquivalentObjects (H.obj a) (K.obj a) := by
  obtain ⟨θ, ψ, ⟨u⟩, ⟨c⟩⟩ := h
  exact ⟨θ.app a, ψ.app a, ⟨componentIso u a⟩, ⟨componentIso c a⟩⟩

/-- The conditions pass from the free bicategory on a presentation to the target of a model whose
evaluation is a biequivalence. -/
theorem of_model {P : Canon.SymmetricMonoidalPresentation.{u}} {I : P.Model B}
    (hI : IsBiequivalence (evalPseudofunctor I)) {a : P.Free} {C : Type u₂}
    [Bicategory.{w₂, v₂} C] [Canon.SymmetricMonoidalBicategory C]
    (h : ClassifiesFullyDualizable a C) : ClassifiesFullyDualizable (I.evalObj a.word) C where
  exists_value y hy := by
    obtain ⟨W, f, hf⟩ := h.exists_value y hy
    obtain ⟨Z, hZ⟩ := exists_restrict_areEquivalentObjects hI W
    obtain ⟨g, g', ⟨u⟩, ⟨c⟩⟩ := areEquivalentObjects_obj hZ a
    obtain ⟨f', ⟨u'⟩, ⟨c'⟩⟩ := hf
    exact ⟨Z, g ≫ f, f' ≫ g', ⟨((WeakInverse.mk u c).comp (WeakInverse.mk u' c')).unit⟩,
      ⟨((WeakInverse.mk u c).comp (WeakInverse.mk u' c')).counit⟩⟩
  exists_component H K f hf := by
    obtain ⟨θ, ⟨i⟩⟩ := h.exists_component (restrict I H) (restrict I K) f hf
    obtain ⟨θ', ⟨j⟩⟩ := exists_restrictTransformation_iso hI θ
    exact ⟨θ', ⟨componentIso j a ≪≫ i⟩⟩
  existsUnique_modification {H K θ θ'} α := by
    obtain ⟨n, hn, hn'⟩ := h.existsUnique_modification
      (θ := restrictTransformation I θ) (θ' := restrictTransformation I θ') α
    obtain ⟨m, hm⟩ := exists_restrictModification_eq hI n
    refine ⟨m, (congrArg (fun k => k.app a) hm).trans hn, fun m' hm' => ?_⟩
    exact restrictModification_injective hI ((hn' (restrictModification I m') hm').trans hm.symm)

end ClassifiesFullyDualizable

end Unbundled

section Bundled

open Canon.Bridge

attribute [local instance] symMon

variable {B : SymMonBicat.{w₁, v₁, u₁}} {C : SymMonBicat.{w₂, v₂, u₂}} {x : B.carrier}

namespace ClassifiesFullyDualizable

/-- Every fully dualizable object of a bundled target is equivalent to a value. -/
theorem exists_value_bundled (h : ClassifiesFullyDualizable x C.carrier) {y : C.carrier}
    (hy : C.monoidal.IsFullyDualizableObject y) :
    ∃ (Z : SymmetricMonoidalHomomorphism B C) (f : Z.obj x ⟶ y), Bicategory.IsEquivalence f := by
  obtain ⟨T, f, hf⟩ := h.exists_value y ((isFullyDualizableObject_iff C y).1 hy)
  exact ⟨Hom.ofHom T, f, hf⟩

/-- Every equivalence between values of bundled homomorphisms is isomorphic to a component. -/
theorem exists_component_bundled (h : ClassifiesFullyDualizable x C.carrier)
    (Z Z' : SymmetricMonoidalHomomorphism B C) (f : Z.obj x ⟶ Z'.obj x)
    (hf : Bicategory.IsEquivalence f) :
    ∃ θ : SymmetricMonoidalTransformation Z Z', Nonempty (θ.app x ≅ f) :=
  (h.exists_component (Hom.hom Z) (Hom.hom Z') f hf).imp' Hom.ofTrans fun _ hθ => hθ

/-- An invertible 2-cell between components of bundled transformations comes from exactly one
modification. -/
theorem existsUnique_modification_bundled (h : ClassifiesFullyDualizable x C.carrier)
    {Z Z' : SymmetricMonoidalHomomorphism B C} {θ θ' : SymmetricMonoidalTransformation Z Z'}
    (α : θ.app x ≅ θ'.app x) : ∃! m : θ.Modification θ', m.app x = α.hom := by
  obtain ⟨n, hn, hn'⟩ :=
    h.existsUnique_modification (θ := Hom.trans θ) (θ' := Hom.trans θ') α
  exact ⟨Hom.modEquiv.symm n, hn, fun m hm =>
    Hom.modEquiv.eq_symm_apply.2 (hn' (Hom.modEquiv m) hm)⟩

end ClassifiesFullyDualizable

end Bundled

end CobordismLow
