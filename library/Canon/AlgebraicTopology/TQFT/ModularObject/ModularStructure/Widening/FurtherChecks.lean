import Canon.AlgebraicTopology.TQFT.ModularObject.ModularStructure

universe w u

namespace Bordism.ModularData

open CategoryTheory MonoidalCategory Idempotents

variable {k : Type w} [Field k]

/-- The component at `X` of `phi (mulLeft A)` is the printed composite (25), `φ1`: the unit `η`
of `Z(pants) ⊣ Z(copants)` (the adjunction `mulCopants`), then `Z(copants)` of the cell
`mulLeft A` (the associator `α`), then `Z(copants)` of `A ◁ ε_X`.
See more: BDSV, Definition 3.7 (Rigidity), (25), p. 17.
Catalogue: qt-def-modular-structure-in-2vect-k. -/
theorem phi_mulLeft_app_eq_printed (M : ModularData.{w, u} k) (A X : M.S.carrier) :
    (M.phi (M.mulLeft A)).app X =
      M.mulCopants.unit.app
          ((cauchyTensor.map k (tensorLeft A) (𝟭 M.S.carrier)).obj (M.copants.obj X)) ≫
        M.copants.map ((M.mulLeft A).hom.app (M.copants.obj X)) ≫
          M.copants.map (A ◁ M.mulCopants.counit.app X) :=
  rfl

/-- The component at `X` of `phi (mulRight B)` is the printed composite (26), `φ2`: the unit `η`
of `Z(pants) ⊣ Z(copants)` (the adjunction `mulCopants`), then `Z(copants)` of the cell
`mulRight B` (the inverse associator `α⁻¹`), then `Z(copants)` of `ε_X ▷ B`.
See more: BDSV, Definition 3.7 (Rigidity), (26), p. 18.
Catalogue: qt-def-modular-structure-in-2vect-k. -/
theorem phi_mulRight_app_eq_printed (M : ModularData.{w, u} k) (B X : M.S.carrier) :
    (M.phi (M.mulRight B)).app X =
      M.mulCopants.unit.app
          ((cauchyTensor.map k (𝟭 M.S.carrier) (tensorRight B)).obj (M.copants.obj X)) ≫
        M.copants.map ((M.mulRight B).hom.app (M.copants.obj X)) ≫
          M.copants.map (M.mulCopants.counit.app X ▷ B) :=
  rfl

/-- The cell `mulLeft A` used in (25) is the extension to `S ⊗̂ S` of an isomorphism on pure
objects whose component at `x ⊠ y` is the associator `α_{A,x,y} : (A ⊗ x) ⊗ y ⟶ A ⊗ (x ⊗ y)`.
See more: BDSV, Definition 3.7 (Rigidity), (25), p. 17.
Catalogue: qt-def-modular-structure-in-2vect-k. -/
theorem mulLeft_eq_liftActIso_associator (M : ModularData.{w, u} k) (A : M.S.carrier) :
    ∃ e : LinearTensor.prodMap k (tensorLeft A) (𝟭 M.S.carrier) ⋙ tensorPure k M.S.carrier ≅
        tensorPure k M.S.carrier ⋙ tensorLeft A,
      (∀ X : LinearTensor k M.S.carrier M.S.carrier, e.hom.app X = (α_ A X.fst X.snd).hom) ∧
        M.mulLeft A = liftActIso k M.S.carrier (tensorLeft A) (𝟭 _) (tensorLeft A) e :=
  ⟨_, fun _ => rfl, rfl⟩

/-- The cell `mulRight B` used in (26) is the extension to `S ⊗̂ S` of an isomorphism on pure
objects whose component at `x ⊠ y` is the inverse associator
`α⁻¹_{x,y,B} : x ⊗ (y ⊗ B) ⟶ (x ⊗ y) ⊗ B`.
See more: BDSV, Definition 3.7 (Rigidity), (26), p. 18.
Catalogue: qt-def-modular-structure-in-2vect-k. -/
theorem mulRight_eq_liftActIso_associator_inv (M : ModularData.{w, u} k) (B : M.S.carrier) :
    ∃ e : LinearTensor.prodMap k (𝟭 M.S.carrier) (tensorRight B) ⋙ tensorPure k M.S.carrier ≅
        tensorPure k M.S.carrier ⋙ tensorRight B,
      (∀ X : LinearTensor k M.S.carrier M.S.carrier, e.hom.app X = (α_ X.fst X.snd B).inv) ∧
        M.mulRight B = liftActIso k M.S.carrier (𝟭 _) (tensorRight B) (tensorRight B) e :=
  ⟨_, fun _ => rfl, rfl⟩

end Bordism.ModularData
