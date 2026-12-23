/-
The composites II and A of the modular presentation, which stand for two Dehn twists.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.ModularModelData

/-!
# The 2-morphisms II and A

Bartlett, Douglas, Schommer-Pries and Vicary find representatives of two Dehn twists among the
2-morphisms of the free symmetric monoidal bicategory on the modular presentation.

* The twist II lives on the four-punctured sphere `m ≫ Δ`.  The inverse left Frobeniusator opens
  it to `(1 ⊗ Δ) ≫ a⁻¹ ≫ (m ⊗ 1)`, the twist `θ` acts on the circle between the copants and the
  pants, and the Frobeniusator closes it again.
* The 2-cell A lives on the twice-punctured torus `Δ ≫ m`: `ε†` adds a second torus below, the
  inverse of II acts on the four-punctured sphere in the middle of the two, and `ε` removes the
  upper torus.

Both are first written for values of the generators in any symmetric monoidal bicategory and
then taken at models of the modular presentation, where II is invertible.  At the model which
exhibits the free symmetric monoidal bicategory they are II and A of `F(M)`.

## Main definitions

* `ModularObjectData.dehnTwistII`, `ModularObjectData.dehnTwistA`: the composites in any data of
  a modular object.
* `SymmetricMonoidalPresentation.Model.dehnTwistII`,
  `SymmetricMonoidalPresentation.Model.dehnTwistA`: the 2-morphisms II and A at a model of the
  modular presentation.

## Main statements

* `ModularObjectData.dehnTwistII_hom_inv_id`, `ModularObjectData.dehnTwistII_inv_hom_id`: II is
  invertible wherever the left Frobeniusator is.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace ModularObjectData

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The 2-cell on the identity of `X ⊗ Y` which acts by `x` on the first factor and by `y` on
the second: the tensor product `x ⊗ y`, conjugated by `1_X ⊗ 1_Y ≅ 1_{X ⊗ Y}`. -/
def factorLoop {X Y : N.carrier} (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) :
    𝟙 (N.monoidal.tensorObj X Y) ⟶ 𝟙 (N.monoidal.tensorObj X Y) :=
  (N.monoidal.tensorIdIso X Y).inv ≫ tensorMap₂ N.monoidal.tensor x y ≫
    (N.monoidal.tensorIdIso X Y).hom

/-- The 2-cell of `(1 ⊗ Δ) ≫ a⁻¹ ≫ (m ⊗ 1)` which acts by `x` on the middle one of the three
circles of `(A ⊗ A) ⊗ A`, the first output of the copants and second input of the pants. -/
def middleCircle (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ⟶
      N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) :=
  𝟙 _ ⊗≫ (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj) ◁
    factorLoop (factorLoop (𝟙 (𝟙 D.obj)) x) (𝟙 (𝟙 D.obj)) ▷ N.monoidal.tensorHom D.mul (𝟙 D.obj)
      ⊗≫ 𝟙 _

/-- The composite II (33) on the four-punctured sphere `m ≫ Δ`: first `φ_l⁻¹`, the composite
which the Rigidity relation makes inverse to the left Frobeniusator, then the twist on the
middle circle, then `φ_l`.

See more: bdsv-extended-3d-bordism-modular-objects p.15
Convention: defined for values of the generators in any symmetric monoidal bicategory, with the left Frobeniusator's inverse written as the composite of `ε†`, `α⁻¹` and `η†` that Rigidity names; composition is diagrammatic. -/
def dehnTwistII : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul :=
  D.frobeniusatorLeftInv ≫ D.middleCircle D.twist.hom ≫ D.frobeniusatorLeft

/-- The composite II⁻¹ which enters A: first `φ_l⁻¹`, then `θ⁻¹` on the middle circle, then `φ_l`.
It is inverse to II when the left Frobeniusator is inverse to `φ_l⁻¹`.

See more: bdsv-extended-3d-bordism-modular-objects p.15
Convention: defined for values of the generators in any symmetric monoidal bicategory; it is the two-sided inverse of II where Rigidity holds, and composition is diagrammatic. -/
def dehnTwistIIInv : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul :=
  D.frobeniusatorLeftInv ≫ D.middleCircle D.twist.inv ≫ D.frobeniusatorLeft

/-- The composite A (34) on the twice-punctured torus `Δ ≫ m`: first `ε†` below the torus, giving
`Δ ≫ m ≫ Δ ≫ m`, then II⁻¹ on the middle `m ≫ Δ`, then `ε` on the upper `Δ ≫ m`.

See more: bdsv-extended-3d-bordism-modular-objects p.15
Convention: defined for values of the generators in any symmetric monoidal bicategory, II⁻¹ being the composite of `φ_l⁻¹`, `θ⁻¹` and `φ_l`, which is inverse to II when Rigidity holds; composition is diagrammatic, so the lower torus comes first. -/
def dehnTwistA : D.comul ≫ D.mul ⟶ D.comul ≫ D.mul :=
  𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫ D.comul ◁ D.dehnTwistIIInv ▷ D.mul ⊗≫
    (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _

/-- Acting on both factors by composites is composing the actions. -/
theorem factorLoop_comp {X Y : N.carrier} (x x' : 𝟙 X ⟶ 𝟙 X) (y y' : 𝟙 Y ⟶ 𝟙 Y) :
    factorLoop (x ≫ x') (y ≫ y') = factorLoop x y ≫ factorLoop x' y' := by
  simp [factorLoop, tensorMap₂_comp]

/-- Acting by identities on both factors is the identity. -/
theorem factorLoop_id (X Y : N.carrier) : factorLoop (𝟙 (𝟙 X)) (𝟙 (𝟙 Y)) = 𝟙 _ := by
  simp [factorLoop, tensorMap₂_id]

/-- Acting on the middle circle by a composite is composing the actions. -/
theorem middleCircle_comp (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.middleCircle x ≫ D.middleCircle y = D.middleCircle (x ≫ y) := by
  have h : factorLoop (factorLoop (𝟙 (𝟙 D.obj)) x) (𝟙 (𝟙 D.obj)) ≫
      factorLoop (factorLoop (𝟙 (𝟙 D.obj)) y) (𝟙 (𝟙 D.obj)) =
        factorLoop (factorLoop (𝟙 (𝟙 D.obj)) (x ≫ y)) (𝟙 (𝟙 D.obj)) := by
    rw [← factorLoop_comp, ← factorLoop_comp, Category.comp_id]
  unfold middleCircle
  rw [← h]
  bicategory

/-- Acting by the identity on the middle circle is the identity. -/
theorem middleCircle_id : D.middleCircle (𝟙 (𝟙 D.obj)) = 𝟙 _ := by
  unfold middleCircle
  rw [factorLoop_id, factorLoop_id]
  bicategory

variable {D}

/-- II followed by II⁻¹ is the identity when the left Frobeniusator is inverse to its named
inverse. -/
theorem dehnTwistII_hom_inv_id (h : D.frobeniusatorLeft ≫ D.frobeniusatorLeftInv = 𝟙 _)
    (h' : D.frobeniusatorLeftInv ≫ D.frobeniusatorLeft = 𝟙 _) :
    D.dehnTwistII ≫ D.dehnTwistIIInv = 𝟙 _ := by
  simp only [dehnTwistII, dehnTwistIIInv, Category.assoc]
  rw [reassoc_of% h, reassoc_of% D.middleCircle_comp, Iso.hom_inv_id, middleCircle_id,
    Category.id_comp, h']

/-- II⁻¹ followed by II is the identity when the left Frobeniusator is inverse to its named
inverse. -/
theorem dehnTwistII_inv_hom_id (h : D.frobeniusatorLeft ≫ D.frobeniusatorLeftInv = 𝟙 _)
    (h' : D.frobeniusatorLeftInv ≫ D.frobeniusatorLeft = 𝟙 _) :
    D.dehnTwistIIInv ≫ D.dehnTwistII = 𝟙 _ := by
  simp only [dehnTwistII, dehnTwistIIInv, Category.assoc]
  rw [reassoc_of% h, reassoc_of% D.middleCircle_comp, Iso.inv_hom_id, middleCircle_id,
    Category.id_comp, h']

end ModularObjectData

namespace SymmetricMonoidalPresentation.Model

variable {N : SymMonBicat.{w, v, u₁}} (κ : modularPresentation.{u}.Model N)

/-- The auxiliary 2-morphism II of the modular presentation `M`, for values `κ` of the generators
which satisfy the relations of `M`: an invertible 2-morphism on `m ≫ Δ`, made of `φ_l⁻¹`, the
twist `θ` on the middle circle and `φ_l`; its inverse is made of `φ_l⁻¹`, `θ⁻¹` and `φ_l`.

See more: bdsv-extended-3d-bordism-modular-objects p.15
See more: bdsv-extended-3d-bordism-modular-objects p.15
See more: bdsv-extended-3d-bordism-modular-objects p.16
Convention: the part defined here is II, equation (33), the 2-morphism A of (34) being a separate one built on it; stated for a model `κ` of `M` in any symmetric monoidal bicategory; at the model which exhibits `F(M)` as the symmetric monoidal bicategory presented by `M` (`SymmetricMonoidalPresentation.IsFree`) it is the 2-morphism II of `F(M)`. Composition is diagrammatic; the Rigidity relation makes `φ_l` and hence II invertible. -/
def dehnTwistII :
    κ.modularObjectData.mul ≫ κ.modularObjectData.comul ≅
      κ.modularObjectData.mul ≫ κ.modularObjectData.comul where
  hom := κ.modularObjectData.dehnTwistII
  inv := κ.modularObjectData.dehnTwistIIInv
  hom_inv_id := ModularObjectData.dehnTwistII_hom_inv_id κ.isInverse_frobeniusatorLeft.1
    κ.isInverse_frobeniusatorLeft.2
  inv_hom_id := ModularObjectData.dehnTwistII_inv_hom_id κ.isInverse_frobeniusatorLeft.1
    κ.isInverse_frobeniusatorLeft.2

/-- The 2-morphism A of the modular presentation `M`, for values `κ` of the generators which
satisfy the relations of `M`: on the twice-punctured torus `Δ ≫ m`, first `ε†` below the torus,
then the inverse of the invertible II (`SymmetricMonoidalPresentation.Model.dehnTwistII`) on the
middle `m ≫ Δ`, then `ε` on the upper `Δ ≫ m`.  Nothing is claimed about its invertibility.

See more: bdsv-extended-3d-bordism-modular-objects p.15
See more: bdsv-extended-3d-bordism-modular-objects p.16
See more: bdsv-extended-3d-bordism-modular-objects p.15
Convention: stated for a model `κ` of `M` in any symmetric monoidal bicategory; at the model exhibiting `F(M)` as presented by `M` (`SymmetricMonoidalPresentation.IsFree`) it is the A of `F(M)`. Composition is diagrammatic: `ε†` is whiskered by the torus after it and `ε` by the torus before it. -/
def dehnTwistA :
    κ.modularObjectData.comul ≫ κ.modularObjectData.mul ⟶
      κ.modularObjectData.comul ≫ κ.modularObjectData.mul :=
  κ.modularObjectData.dehnTwistA

end SymmetricMonoidalPresentation.Model

end CategoryTheory.Bicategory
