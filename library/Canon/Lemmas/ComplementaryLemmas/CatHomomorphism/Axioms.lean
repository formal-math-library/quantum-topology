/-
Coherence axioms for comparison cells with identity components.
-/
import Canon.Lemmas.ComplementaryLemmas.CatHomomorphism.Cells

/-!
# Strict homomorphisms to the bicategory of categories

A homomorphism `F : M ⥤ᵖ Cat` is called strict here if it sends all 2-cells to natural
transformations with identity components and preserves identities and composites on the nose.
If the comparison cells `χ`, `ω`, `γ`, `δ`, `u` of a monoidal structure on `F` also have identity
components, then all axioms of a symmetric monoidal homomorphism to the cartesian bicategory of
categories hold, because they compare parallel natural transformations with identity components.

* `ComplementaryLemmas.CatHomomorphism.IsStrict`: strict homomorphisms to `Cat`.
* `ComplementaryLemmas.CatHomomorphism.hta1`, `hta2`, `bha1`, `bha2`, `syllepsisCompatible`: the axioms.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.CatHomomorphism

open CatCartesian TensorComparison

/-- A homomorphism `F : M ⥤ᵖ Cat` is *strict* if the natural transformations `F η`, the
comparisons of `F (𝟙 a)` with `𝟙 (F a)` and those of `F (f ≫ g)` with `F f ≫ F g` have identity
components, up to equalities of objects. -/
class IsStrict {M : Type u₁} [Bicategory.{w₁, v₁} M] (F : M ⥤ᵖ Cat.{v, u}) : Prop where
  map₂ {a b : M} {f g : a ⟶ b} (η : f ⟶ g) : (F.map₂ η).IsEqToHom
  mapId (a : M) : (F.mapId a).hom.IsEqToHom
  mapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : (F.mapComp f g).hom.IsEqToHom

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {F : M ⥤ᵖ Cat.{v, u}} [IsStrict F]

/-- The image of a 2-cell under a strict homomorphism has identity components. -/
instance {a b : M} {f g : a ⟶ b} (η : f ⟶ g) : (F.map₂ η).IsEqToHom :=
  IsStrict.map₂ η

/-- The comparison of a strict homomorphism for an identity has identity components. -/
instance (a : M) : (F.mapId a).hom.IsEqToHom :=
  IsStrict.mapId a

/-- The comparison of a strict homomorphism for a composite has identity components. -/
instance {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : (F.mapComp f g).hom.IsEqToHom :=
  IsStrict.mapComp f g

/-- The image of an invertible 2-cell under a strict homomorphism has identity components. -/
instance {a b : M} {f g : a ⟶ b} (e : f ≅ g) : (F.map₂Iso e).hom.IsEqToHom :=
  IsStrict.map₂ e.hom

/-- The image of a square under a strict homomorphism has identity components. -/
instance {a b c d : M} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    (n : p ≫ x' ≅ x ≫ q) : (F.mapSquare n).hom.IsEqToHom := by
  unfold Pseudofunctor.mapSquare
  infer_instance

/-- The comparison of a strict homomorphism for three composable 1-cells has identity
components. -/
instance {a b c d : M} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    (F.mapComp₃ p q r).hom.IsEqToHom := by
  unfold Pseudofunctor.mapComp₃
  infer_instance

variable {S : TensorAssociator M} {U : TensorUnit S}
  (χ : (F.prod F).comp tensorAssociator.{v, u}.tensor ⟶ S.tensor.comp F)
  [∀ {X Y : M × M} (f : X ⟶ Y), (χ.naturality f).hom.IsEqToHom]
  (ι : tensorUnit.{v, u}.unit ⟶ F.obj U.unit)
  (ω : ∀ A B C, AssocCell (S' := tensorAssociator.{v, u}) χ A B C)
  [∀ A B C, (ω A B C).hom.IsEqToHom]
  (γ : ∀ A, LeftUnitCell (U' := tensorUnit.{v, u}) χ ι A) [∀ A, (γ A).hom.IsEqToHom]
  (δ : ∀ A, RightUnitCell (U' := tensorUnit.{v, u}) χ ι A) [∀ A, (δ A).hom.IsEqToHom]

/-- The naturality cells of `χ` at a pair of 1-cells have identity components. -/
instance {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (tensorComparisonNat (S' := tensorAssociator.{v, u}) χ f g).hom.IsEqToHom :=
  inferInstanceAs (χ.naturality (f ×ₘ g)).hom.IsEqToHom

/-- The naturality cells of `χ`, typed through its components, have identity components. -/
instance {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (χNat (S' := tensorAssociator.{v, u}) χ f g).hom.IsEqToHom :=
  inferInstanceAs (χ.naturality (f ×ₘ g)).hom.IsEqToHom

/-- The inverse associativity cell has identity components. -/
instance (A B C : M) : (ωFig (S' := tensorAssociator.{v, u}) χ ω A B C).hom.IsEqToHom :=
  inferInstanceAs (ω A B C).symm.hom.IsEqToHom

/-- The mate of the associativity cell has identity components. -/
instance (A B C : M) : (ωStar (S' := tensorAssociator.{v, u}) χ ω A B C).hom.IsEqToHom := by
  unfold ωStar
  infer_instance

/-- The inverse left unit cell has identity components. -/
instance (A : M) : (γFig (S' := tensorAssociator.{v, u}) χ ι γ A).hom.IsEqToHom :=
  inferInstanceAs (γ A).symm.hom.IsEqToHom

/-- The mate of the right unit cell has identity components. -/
instance (A : M) : (δFig (S' := tensorAssociator.{v, u}) χ ι δ A).hom.IsEqToHom := by
  unfold δFig
  infer_instance

/-! ### The modification laws -/

/-- Associativity cells with identity components are natural. -/
theorem assocCellNatural : AssocCellNatural (S' := tensorAssociator.{v, u}) χ ω :=
  fun _ _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

/-- Left unit cells with identity components are natural. -/
theorem leftUnitCellNatural : LeftUnitCellNatural (U' := tensorUnit.{v, u}) χ ι γ :=
  fun _ => Cat.Hom₂.eq_of_isEqToHom _ _

/-- Right unit cells with identity components are natural. -/
theorem rightUnitCellNatural : RightUnitCellNatural (U' := tensorUnit.{v, u}) χ ι δ :=
  fun _ => Cat.Hom₂.eq_of_isEqToHom _ _

/-! ### The monoidal axioms -/

section

set_option synthInstance.maxHeartbeats 400000

set_option maxHeartbeats 1000000 in
-- instance resolution follows two pastings of some twenty cells
/-- The axiom (HTA1) holds for cells with identity components. -/
theorem hta1 (π : Pentagonator S) : HTA1 χ ω π CatCartesian.pentagonator := by
  intro A B C D
  unfold hta1Left hta1Right
  exact Cat.Hom₂.eq_of_isEqToHom _ _

/-- The axiom (HTA2) holds for cells with identity components. -/
theorem hta2 (ν : TwoUnitors U) : HTA2 χ ι ω γ δ ν CatCartesian.twoUnitors := by
  intro A B
  unfold hta2Left hta2Right
  exact Cat.Hom₂.eq_of_isEqToHom _ _

end

/-! ### The braided axioms -/

section

variable {π : Pentagonator S} {hπ : π.Associahedron} {ν : TwoUnitors U}
  {Br : BraidedMonoidalBicategory S π hπ U ν}
  (u : ∀ A B, BraidingCell χ Br symMonBicat.{v, u}.sylleptic.toBraidedMonoidalBicategory A B)
  [∀ A B, (u A B).hom.IsEqToHom]

/-- Braiding cells with identity components are natural. -/
theorem braidingCellNatural : BraidingCellNatural χ u :=
  fun _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

set_option synthInstance.maxHeartbeats 400000

/-- The axiom (BHA1) holds for cells with identity components. -/
theorem bha1 (A B C : M) : (bha1a χ ω u A B C).hom = (bha1b χ ω u A B C).hom := by
  unfold bha1a bha1b
  exact Cat.Hom₂.eq_of_isEqToHom _ _

/-- The axiom (BHA2) holds for cells with identity components. -/
theorem bha2 (A B C : M) : (bha2a χ ω u A B C).hom = (bha2b χ ω u A B C).hom := by
  unfold bha2a bha2b
  exact Cat.Hom₂.eq_of_isEqToHom _ _

end

omit [∀ {X Y : M × M} (f : X ⟶ Y), (χ.naturality f).hom.IsEqToHom] in
/-- The axiom (SHA1) holds for braiding cells with identity components. -/
theorem syllepsisCompatible {π : Pentagonator S} {hπ : π.Associahedron} {ν : TwoUnitors U}
    {Sy : SyllepticMonoidalBicategory S π hπ U ν}
    (u : ∀ A B, BraidingCell χ Sy.toBraidedMonoidalBicategory
      symMonBicat.{v, u}.sylleptic.toBraidedMonoidalBicategory A B)
    [∀ A B, (u A B).hom.IsEqToHom] :
    SyllepsisCompatible (Sy' := symMonBicat.{v, u}.sylleptic) χ u :=
  fun _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

end ComplementaryLemmas.CatHomomorphism
