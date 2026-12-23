/-
Vector spaces with direct sum and diagonal, as data of a modular object in the cartesian
bicategory of categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.CatShuffle
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Direct sums of vector spaces as data for the modular presentation

In the cartesian symmetric monoidal bicategory of categories the direct sum of vector spaces over
`ℚ` and the diagonal functor give values for all generators of the modular presentation.  The
2-cells between them are linear maps, so composites of the generators are matrices, and the
circle on which a generator acts can be read off from them.  These data do not satisfy the
Rigidity relations.

* `CatCartesian.BiproductModel.data`: the data.
* `CatCartesian.BiproductModel.onPair`, `CatCartesian.BiproductModel.onTorus`: components at
  lines, as functions on vectors of `ℚ ⊕ ℚ`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian.BiproductModel

/-- The category of vector spaces over `ℚ`. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ
/-- The category of vector spaces over `ℚ`, as an object of `Cat`. -/
abbrev VC : Cat.{0, 1} := Cat.of V

/-- The direct sum of two vector spaces. -/
def sumF : V × V ⥤ V where
  obj p := ModuleCat.of ℚ (p.1 × p.2)
  map f := ModuleCat.ofHom (f.1.hom.prodMap f.2.hom)

/-- The diagonal functor. -/
def diagF : V ⥤ V × V := (𝟭 V).prod' (𝟭 V)
/-- The zero vector space. -/
abbrev zeroV : V := ModuleCat.of ℚ PUnit.{1}
/-- The unit object of `Cat`: the terminal category. -/
abbrev One : Cat.{0, 1} := symMonBicat.{0, 1}.monoidal.tensorUnit.unit

/-- The functor of the terminal category with value the zero space. -/
def cupF : (One : Type 1) ⥤ V := (CategoryTheory.Functor.const _).obj zeroV
/-- The object of the terminal category. -/
def starPt : (One : Type 1) := ⟨⟨⟨⟩⟩⟩
/-- The functor to the terminal category. -/
def capF : V ⥤ (One : Type 1) := (CategoryTheory.Functor.const _).obj starPt

/-- The associativity of direct sums. -/
def assocIso : sumF.prod (𝟭 V) ⋙ sumF ≅ prod.associator V V V ⋙ (𝟭 V).prod sumF ⋙ sumF :=
  NatIso.ofComponents (fun p => (LinearEquiv.prodAssoc ℚ p.1.1 p.1.2 p.2).toModuleIso)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The zero space is a left unit for direct sums. -/
def leftIso : cupF.prod (𝟭 V) ⋙ sumF ≅ CategoryTheory.Prod.snd _ _ :=
  NatIso.ofComponents
    (fun p => (LinearEquiv.uniqueProd (R := ℚ) (M := p.2) (M₂ := zeroV)).toModuleIso)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The zero space is a right unit for direct sums. -/
def rightIso : (𝟭 V).prod cupF ⋙ sumF ≅ CategoryTheory.Prod.fst _ _ :=
  NatIso.ofComponents
    (fun p => (LinearEquiv.prodUnique (R := ℚ) (M := p.1) (M₂ := zeroV)).toModuleIso)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The exchange of the two summands. -/
def braidIso : sumF ≅ CategoryTheory.Prod.swap V V ⋙ sumF :=
  NatIso.ofComponents (fun p => (LinearEquiv.prodComm ℚ p.1 p.2).toModuleIso)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- Multiplication by `2` on every vector space. -/
def twistIso : 𝟭 V ≅ 𝟭 V :=
  NatIso.ofComponents
    (fun X =>
      (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) (by norm_num)) : X ≃ₗ[ℚ] X).toModuleIso)
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => (f.hom.map_smul (2 : ℚ) x).symm))

/-- The inclusions of the two summands. -/
def etaT : 𝟭 (V × V) ⟶ sumF ⋙ diagF where
  app p := (ModuleCat.ofHom (LinearMap.inl ℚ p.1 p.2), ModuleCat.ofHom (LinearMap.inr ℚ p.1 p.2))
  naturality _ _ f :=
    Prod.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl (f.2.hom.map_zero).symm))
      (ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext (f.1.hom.map_zero).symm rfl))

/-- The projections to the two summands. -/
def etaDT : sumF ⋙ diagF ⟶ 𝟭 (V × V) where
  app p := (ModuleCat.ofHom (LinearMap.fst ℚ p.1 p.2), ModuleCat.ofHom (LinearMap.snd ℚ p.1 p.2))

/-- The addition `X ⊕ X → X`. -/
def epsT : diagF ⋙ sumF ⟶ 𝟭 V where
  app X := ModuleCat.ofHom (LinearMap.fst ℚ X X + LinearMap.snd ℚ X X)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => (f.hom.map_add x.1 x.2).symm)

/-- The diagonal `X → X ⊕ X`. -/
def epsDT : 𝟭 V ⟶ diagF ⋙ sumF where
  app X := ModuleCat.ofHom (LinearMap.id.prod LinearMap.id)

/-- The zero maps from the zero space. -/
def muT : capF ⋙ cupF ⟶ 𝟭 V where
  app _ := ModuleCat.ofHom 0
/-- The zero maps to the zero space. -/
def muDT : 𝟭 V ⟶ capF ⋙ cupF where
  app _ := ModuleCat.ofHom 0
/-- The identity of the object of the terminal category. -/
def nuT : 𝟭 (One : Type 1) ⟶ cupF ⋙ capF where
  app X := eqToHom (by rcases X with ⟨⟨⟨⟩⟩⟩; rfl)
/-- The identity of the object of the terminal category, in the other direction. -/
def nuDT : cupF ⋙ capF ⟶ 𝟭 (One : Type 1) where
  app X := eqToHom (by rcases X with ⟨⟨⟨⟩⟩⟩; rfl)

/-- The data: `A` is the category of vector spaces, the pants are the direct sum, the copants the diagonal, the cup the zero space and the twist multiplication by `2`; `η`, `η†` are the inclusions and the projections, `ε`, `ε†` the addition and the diagonal, `μ`, `μ†` zero. -/
def data : ModularObjectData symMonBicat.{0, 1} where
  obj := VC
  mul := sumF.toCatHom
  comul := diagF.toCatHom
  unit := cupF.toCatHom
  counit := capF.toCatHom
  assoc := Cat.Hom.isoMk assocIso
  leftUnit := Cat.Hom.isoMk leftIso
  rightUnit := Cat.Hom.isoMk rightIso
  braid := Cat.Hom.isoMk braidIso
  twist := Cat.Hom.isoMk twistIso
  eta := NatTrans.toCatHom₂ etaT
  epsilon := NatTrans.toCatHom₂ epsT
  etaDagger := NatTrans.toCatHom₂ etaDT
  epsilonDagger := NatTrans.toCatHom₂ epsDT
  nu := NatTrans.toCatHom₂ nuT
  mu := NatTrans.toCatHom₂ muT
  nuDagger := NatTrans.toCatHom₂ nuDT
  muDagger := NatTrans.toCatHom₂ muDT

/-- The line `ℚ`. -/
abbrev Q : V := ModuleCat.of ℚ ℚ

/-- The component at the pair of lines `(ℚ, ℚ)` of a 2-cell on the pants followed by the copants, applied to a vector of `ℚ ⊕ ℚ`: two vectors of `ℚ ⊕ ℚ`. -/
def onPair (x : data.mul ≫ data.comul ⟶ data.mul ≫ data.comul) (p : ℚ × ℚ) :
    (ℚ × ℚ) × (ℚ × ℚ) :=
  ((x.toNatTrans.app (Q, Q)).1.hom p, (x.toNatTrans.app (Q, Q)).2.hom p)

/-- The component at the line `ℚ` of a 2-cell on the copants followed by the pants, applied to a vector of `ℚ ⊕ ℚ`. -/
def onTorus (x : data.comul ≫ data.mul ⟶ data.comul ≫ data.mul) (p : ℚ × ℚ) : ℚ × ℚ :=
  (x.toNatTrans.app Q).hom p

end CategoryTheory.CatCartesian.BiproductModel
