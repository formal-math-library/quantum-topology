/-
Oriented extended field theories of dimension two are classified by Calabi–Yau objects: the proof.
-/
import Canon.Bordism.PositivePoint.Statements
import Canon.Bridge.Proofs.Bord2.Assembly.OrientedPoints

/-!
# Oriented field theories of dimension two and Calabi–Yau objects: proof

The statement of `Canon.Bordism.PositivePoint.Statements` is read off the classification for the
bicategory of companions of diffeomorphisms of oriented bordisms, which is the oriented bordism
bicategory with its constraints unfolded.

* `BordismB.exists_equivalence_symBicat_calabiYauBicategory_proved`: the classification.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

namespace BordismB

-- the category of 1-endomorphisms as a monoidal category, imported by the proofs, is not to be used
-- in the type of the theorem, which is that of the statement
attribute [local instance high] CategoryTheory.Bicategory.homCategory

set_option maxHeartbeats 4000000 in
-- comparing the bordism bicategory with its companions unfolds every constraint
/-- Oriented extended field theories of dimension two are classified by Calabi–Yau objects,
proved.

Route: Lurie's cobordism hypothesis for oriented surfaces is deduced here from Theorem 3.50 of
Schommer-Pries: the bicategory of signed points and Moore bordisms is presented by generators and
relations (`Canon.Bord2.Oriented.isEquivalence_evalHomomorphism`, with the coherence of the cusps
`Canon.Bord2.Oriented.cuspCoherence`), so homomorphisms out of it are the Calabi–Yau objects of the
target, by the value on the positive point (`Canon.Bridge.Oriented.calabiYau_classification`).
Departures: Hesse and Valentino start from the framed cobordism hypothesis of Pstrągowski and an
action of the circle on the framed bordism bicategory; neither is used, and the fixed points of the
action are read as trivialisations of the Serre automorphism. The presentation is carried to
collared bordisms along the equivalence by slabs
(`Bridge.Bord2.isEquivalence_orientedSlabHomomorphism`), which sends the point of sign `1` to the
positive point (`Bridge.Bord2.nonempty_equivalence_orientedSlabHomomorphism_point`). -/
theorem exists_equivalence_symBicat_calabiYauBicategory_proved :
    (BordismBicat 0).HasUniqueSerreTrivialisation point ∧
      (∃ P : (BordismBicat 0).CalabiYauObject, P.dual.pair.left = point) ∧
      ∀ P : (BordismBicat 0).CalabiYauObject, P.dual.pair.left = point →
        ∀ C : SymMonBicat.{w, v, u},
          ∃ Φ : Pseudofunctor (SymmetricMonoidalHomomorphism (BordismBicat 0) C)
              C.CalabiYauObject,
            Φ.IsEquivalence ∧
              (∀ Z : SymmetricMonoidalHomomorphism (BordismBicat 0) C,
                Φ.obj Z = Z.calabiYauValue P) ∧
              (∀ {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 0) C}
                (θ : SymmetricMonoidalTransformation Z Z'),
                HEq (Φ.map θ).1 (θ.app P.dual.pair.left)) ∧
              (∀ {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 0) C}
                {θ θ' : SymmetricMonoidalTransformation Z Z'} (m : θ.Modification θ'),
                HEq (Φ.map₂ m).hom (m.app P.dual.pair.left)) ∧
              (∀ Z : SymmetricMonoidalHomomorphism (BordismBicat 0) C,
                HEq (Φ.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj P.dual.pair.left)))) ∧
              ∀ {Z Z' Z'' : SymmetricMonoidalHomomorphism (BordismBicat 0) C}
                (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
                HEq (Φ.mapComp θ θ').hom.hom
                  (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) := by
  have h : (BordismBicat 0).HasUniqueSerreTrivialisation point := by
    refine ⟨?_, fun D hD => ?_⟩
    · with_unfolding_all exact Canon.Bridge.Oriented.calabiYau_classification_cobBicat.{w, v, u}.1
    · with_unfolding_all exact
        Canon.Bridge.Oriented.calabiYau_classification_cobBicat.{w, v, u}.2.1 D hD
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨P, hP, ⟨Q, hQ, hev⟩, -⟩ := h.1
    obtain ⟨-, r, -, ⟨adj⟩⟩ := hQ P.ev hev
    obtain ⟨t⟩ := h.2 ⟨P, r, adj⟩ hP
    exact ⟨⟨⟨P, r, adj⟩, hP.symm ▸ h.1, t.default⟩, hP⟩
  · with_unfolding_all exact Canon.Bridge.Oriented.calabiYau_classification_cobBicat.{w, v, u}.2.2

end BordismB
