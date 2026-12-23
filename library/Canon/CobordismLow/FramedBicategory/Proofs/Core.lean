/-
Homomorphisms into the core of the fully dualizable objects.
-/
import Canon.CategoryTheory.Bicategory.Morita.MonoidalCore
import Canon.CobordismLow.FramedBicategory.Proofs.Generic
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Evaluation into the core of the fully dualizable objects

When evaluation at `x` satisfies the three conditions `CobordismLow.ClassifiesFullyDualizable`,
every homomorphism of bicategories from the homomorphisms out of `B` to the core of the fully
dualizable objects of `C` that takes homomorphisms, transformations and modifications to their
values at `x` is an equivalence of bicategories.

## Main results

* `CobordismLow.ClassifiesFullyDualizable.isEquivalence_of_agree`: that equivalence.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CobordismLow

attribute [local instance] Canon.Bridge.symMon

variable {C : SymMonBicat.{w₂, v₂, u₂}}

/-- The fully dualizable object under an object of the core. -/
abbrev coreVal (X : C.monoidal.CoreOfFullyDualizable) : C.carrier :=
  (X.as.as : {y : C.carrier // C.monoidal.IsFullyDualizableObject y}).1

/-- The 1-cell under a 1-cell of the core. -/
abbrev coreHom {X Y : C.monoidal.CoreOfFullyDualizable} (f : X ⟶ Y) : coreVal X ⟶ coreVal Y :=
  f.of.1.hom

/-- The 2-cell under a 2-cell of the core. -/
abbrev coreHom₂ {X Y : C.monoidal.CoreOfFullyDualizable} {f g : X ⟶ Y} (η : f ⟶ g) :
    coreHom f ⟶ coreHom g :=
  η.iso.hom.hom

/-- The 1-cell under a 1-cell of the core is an equivalence. -/
theorem isEquivalence_coreHom {X Y : C.monoidal.CoreOfFullyDualizable} (f : X ⟶ Y) :
    Bicategory.IsEquivalence (coreHom f) := by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := f.of.2
  exact ⟨g.hom, ⟨(InducedBicategory.forget.toPseudofunctor.mapFunctor _ _).mapIso u⟩,
    ⟨(InducedBicategory.forget.toPseudofunctor.mapFunctor _ _).mapIso c⟩⟩

/-- An equivalence between the objects under two objects of the core is a 1-cell of the core. -/
def coreMk {X Y : C.monoidal.CoreOfFullyDualizable} (f : coreVal X ⟶ coreVal Y)
    (hf : Bicategory.IsEquivalence f) : X ⟶ Y :=
  ⟨⟨InducedBicategory.mkHom f,
    hf.imp' InducedBicategory.mkHom fun _ h =>
      ⟨h.1.map fun u => InducedBicategory.isoMk u, h.2.map fun c => InducedBicategory.isoMk c⟩⟩⟩

/-- An invertible 2-cell between the 1-cells under two 1-cells of the core is an isomorphism of
these. -/
def coreIsoMk {X Y : C.monoidal.CoreOfFullyDualizable} {f g : X ⟶ Y}
    (η : coreHom f ≅ coreHom g) : f ≅ g :=
  Core.isoMk (PredicateSubbicategory.isoMk (InducedBicategory.isoMk η))

/-- Two 2-cells of the core with the same underlying 2-cell are equal. -/
theorem coreHom₂_injective {X Y : C.monoidal.CoreOfFullyDualizable} {f g : X ⟶ Y} {η θ : f ⟶ g}
    (h : coreHom₂ η = coreHom₂ θ) : η = θ :=
  Pith.hom₂_ext _ (InducedBicategory.hom₂_ext h)

/-- Underlying 2-cells of the core are invertible. -/
def coreIso {X Y : C.monoidal.CoreOfFullyDualizable} {f g : X ⟶ Y} (η : f ⟶ g) :
    coreHom f ≅ coreHom g where
  hom := η.iso.hom.hom
  inv := η.iso.inv.hom
  hom_inv_id := congrArg (fun k => k.hom) η.iso.hom_inv_id
  inv_hom_id := congrArg (fun k => k.hom) η.iso.inv_hom_id

/-- An invertible 2-cell between given 1-cells that are equal to those under two 1-cells of the
core is the one under a 2-cell of the core. -/
theorem exists_heq_coreHom₂ {X Y : C.monoidal.CoreOfFullyDualizable} {a b : C.carrier}
    (hX : coreVal X = a) (hY : coreVal Y = b) {f g : X ⟶ Y} {p q : a ⟶ b}
    (hf : HEq (coreHom f) p) (hg : HEq (coreHom g) q) (η : f ⟶ g) :
    ∃ α : p ≅ q, HEq α.hom (coreHom₂ η) := by
  subst hX hY
  cases hf
  cases hg
  exact ⟨coreIso η, HEq.rfl⟩

/-- An invertible 2-cell between given 1-cells lifts to an isomorphism of 1-cells of the core over
them. -/
theorem nonempty_iso_of_heq {X Y : C.monoidal.CoreOfFullyDualizable} {a b : C.carrier}
    (hX : coreVal X = a) (hY : coreVal Y = b) {f g : X ⟶ Y} {p q : a ⟶ b}
    (hf : HEq (coreHom f) p) (hg : HEq (coreHom g) q) (α : p ≅ q) : Nonempty (f ≅ g) := by
  subst hX hY
  cases hf
  cases hg
  exact ⟨coreIsoMk α⟩

/-- Equivalent underlying objects give equivalent objects of the core. -/
theorem equivalent_of_coreVal {X Y : C.monoidal.CoreOfFullyDualizable} {a : C.carrier}
    (hX : coreVal X = a) (f : a ⟶ coreVal Y) (hf : Bicategory.IsEquivalence f) :
    Bicategory.Equivalent C.monoidal.CoreOfFullyDualizable X Y := by
  subst hX
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := hf
  exact ⟨coreMk f ⟨g, ⟨u⟩, ⟨c⟩⟩, coreMk g ⟨f, ⟨c.symm⟩, ⟨u.symm⟩⟩,
    ⟨coreIsoMk u⟩, ⟨coreIsoMk c⟩⟩

variable {B : SymMonBicat.{w₁, v₁, u₁}} {x : B.carrier}

/-- A homomorphism to the core that evaluates at `x` is an equivalence of bicategories when
evaluation at `x` satisfies the three conditions. -/
theorem ClassifiesFullyDualizable.isEquivalence_of_agree
    (h : ClassifiesFullyDualizable x C.carrier)
    (Φ : SymmetricMonoidalHomomorphism B C ⥤ᵖ C.monoidal.CoreOfFullyDualizable)
    (hobj : ∀ Z, coreVal (Φ.obj Z) = Z.obj x)
    (hmap : ∀ {Z Z' : SymmetricMonoidalHomomorphism B C}
      (θ : SymmetricMonoidalTransformation Z Z'), HEq (coreHom (Φ.map θ)) (θ.app x))
    (hmap₂ : ∀ {Z Z' : SymmetricMonoidalHomomorphism B C}
      {θ θ' : SymmetricMonoidalTransformation Z Z'} (m : θ.Modification θ'),
      HEq (coreHom₂ (Φ.map₂ m)) (m.app x)) : Φ.IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor Φ (fun Y => ?_) fun Z Z' => ?_
  · obtain ⟨Z, f, hf⟩ := h.exists_value_bundled (Y.as.as).2
    exact ⟨Z, equivalent_of_coreVal (hobj Z) f hf⟩
  · refine { faithful := ⟨fun {θ θ' m n} e => ?_⟩, full := ⟨fun {θ θ'} η => ?_⟩,
             essSurj := ⟨fun g => ?_⟩ }
    · have e' : m.app x = n.app x := eq_of_heq
        ((hmap₂ m).symm.trans ((heq_of_eq (congrArg coreHom₂ e)).trans (hmap₂ n)))
      obtain ⟨α, hα⟩ := exists_heq_coreHom₂ (hobj Z) (hobj Z') (hmap θ) (hmap θ') (Φ.map₂ m)
      have hαm : α.hom = m.app x := eq_of_heq (hα.trans (hmap₂ m))
      exact (h.existsUnique_modification_bundled α).unique hαm.symm (e'.symm.trans hαm.symm)
    · obtain ⟨α, hα⟩ := exists_heq_coreHom₂ (hobj Z) (hobj Z') (hmap θ) (hmap θ') η
      obtain ⟨m, hm, -⟩ := h.existsUnique_modification_bundled α
      exact ⟨m, coreHom₂_injective
        (eq_of_heq ((hmap₂ m).trans ((heq_of_eq hm).trans hα)))⟩
    · obtain ⟨f, hf, hfg⟩ : ∃ f : Z.obj x ⟶ Z'.obj x,
          Bicategory.IsEquivalence f ∧ HEq (coreHom g) f := by
        rw [← hobj Z, ← hobj Z']
        exact ⟨coreHom g, isEquivalence_coreHom g, HEq.rfl⟩
      obtain ⟨θ, ⟨α⟩⟩ := h.exists_component_bundled Z Z' f hf
      exact ⟨θ, nonempty_iso_of_heq (hobj Z) (hobj Z') (hmap θ) hfg α⟩

end CobordismLow
