/-
Calabi–Yau objects classify homomorphisms out of the oriented bordisms of dimension zero.
-/
import Canon.Bridge.Proofs.Bord2.Assembly.Oriented
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedHomomorphism

/-!
# The cobordism hypothesis for the bicategory of oriented companions

The slab functor is an equivalence from the Moore model of signed points to the symmetric monoidal
bicategory of oriented bordisms in dimension zero, so the positive point there underlies a
Calabi–Yau object, determined by its duality data, and the homomorphisms out of this bicategory
are classified by their values at it.

## Main results

* `Canon.Bridge.Oriented.calabiYau_classification_cobBicat`: the classification.
-/

universe w v u

open CategoryTheory Bicategory Oriented.CobBicat

noncomputable section

namespace Canon.Bridge.Oriented

/-- An object with a Calabi–Yau object on it, on which Calabi–Yau objects are determined by
their duality data, has one trivialisation of the Serre automorphism for all duality data. -/
theorem nonempty_unique_serre {B : SymMonBicat.{w, v, u}} {x : B.carrier}
    (hu : ∀ P P' : B.CalabiYauObject, P.dual.pair.left = x → P'.dual = P.dual → P' = P)
    (P : B.CalabiYauObject) (hP : P.dual.pair.left = x) {D : B.AdjointDualPair}
    (hD : D.pair.left = x) : Nonempty (Unique (D.serre ≅ 𝟙 D.pair.left)) := by
  have hfd : B.monoidal.IsFullyDualizableObject D.pair.left := hD ▸ hP ▸ P.fullyDualizable
  obtain ⟨f, hf⟩ : ∃ f : P.dual.pair.left ⟶ D.pair.left, Bicategory.IsEquivalence f := by
    rw [hP, hD]
    exact ⟨𝟙 x, Bicategory.IsEquivalence.id _⟩
  obtain ⟨t, -⟩ := (P.existsUnique_triv_isCompatible D hfd hf).exists
  refine ⟨{ default := t, uniq := fun s => ?_ }⟩
  have e := hu ⟨D, hfd, t⟩ ⟨D, hfd, s⟩ hD rfl
  cases e
  rfl

/-- The classification of homomorphisms out of the oriented bordisms of dimension zero by
Calabi–Yau objects on the positive point. -/
theorem calabiYau_classification_cobBicat :
    (symMonCompanions 0).toSymMonBicat.monoidal.IsFullyDualizableObject
        (_root_.Oriented.CobBicat.of BordismB.point) ∧
      (∀ D : (symMonCompanions 0).toSymMonBicat.AdjointDualPair,
        D.pair.left = _root_.Oriented.CobBicat.of BordismB.point →
          Nonempty (Unique (D.serre ≅ 𝟙 D.pair.left))) ∧
      ∀ P : (symMonCompanions 0).toSymMonBicat.CalabiYauObject,
        P.dual.pair.left = _root_.Oriented.CobBicat.of BordismB.point →
          ∀ C : SymMonBicat.{w, v, u},
            ∃ Φ : Bicategory.SymmetricMonoidalHomomorphism (symMonCompanions 0).toSymMonBicat C ⥤ᵖ
                C.CalabiYauObject,
              Φ.IsEquivalence ∧
                (∀ Z : Bicategory.SymmetricMonoidalHomomorphism
                    (symMonCompanions 0).toSymMonBicat C, Φ.obj Z = Z.calabiYauValue P) ∧
                (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism
                    (symMonCompanions 0).toSymMonBicat C}
                  (θ : Bicategory.SymmetricMonoidalTransformation Z Z'),
                  HEq (Φ.map θ).1 (θ.app P.dual.pair.left)) ∧
                (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism
                    (symMonCompanions 0).toSymMonBicat C}
                  {θ θ' : Bicategory.SymmetricMonoidalTransformation Z Z'}
                  (m : θ.Modification θ'),
                  HEq (Φ.map₂ m).hom (m.app P.dual.pair.left)) ∧
                (∀ Z : Bicategory.SymmetricMonoidalHomomorphism
                    (symMonCompanions 0).toSymMonBicat C,
                  HEq (Φ.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj P.dual.pair.left)))) ∧
                ∀ {Z Z' Z'' : Bicategory.SymmetricMonoidalHomomorphism
                    (symMonCompanions 0).toSymMonBicat C}
                  (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
                  HEq (Φ.mapComp θ θ').hom.hom
                    (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) :=
  let ⟨⟨P, hP⟩, hu, hc⟩ :=
    calabiYau_classification _root_.Bridge.Bord2.isEquivalence_orientedSlabHomomorphism
      _root_.Bridge.Bord2.nonempty_equivalence_orientedSlabHomomorphism_point
  ⟨hP ▸ P.fullyDualizable, fun _ hD => nonempty_unique_serre hu P hP hD, hc⟩

end Canon.Bridge.Oriented
