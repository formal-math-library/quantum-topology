/-
The symmetric monoidal homomorphism of loops at the unit.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Twist

/-!
# The symmetric monoidal cells of loops at the unit

The loops at the unit of a symmetric monoidal bicategory, with the values of its structure cells at
the unit, form a symmetric monoidal bicategory with one object and one 1-cell that maps to it.
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory DiscDeloop StatementNotions Supplements
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

/-- A cell over another one along two pasted squares, with the comparisons on the other side. -/
theorem core_twist {D : Type u} [Bicategory.{w, v} D] {a b p q : D} {c₁ : a ⟶ b} {c₂ : b ⟶ a}
    {x : a ⟶ p} {y : b ⟶ q} {d₁ : p ⟶ q} {d₂ : q ⟶ p} {d i : p ⟶ p} {ε : c₁ ≫ c₂ ⟶ 𝟙 a}
    {u₁ : c₁ ≫ y ≅ x ≫ d₁} {u₂ : c₂ ≫ x ≅ y ≫ d₂} (m : d ≅ d₁ ≫ d₂) (n : i ≅ 𝟙 p) {E : d ⟶ i}
    (h : LegsComm (sqVPaste u₁ u₂ ≪≫ whiskerLeftIso x m.symm)
      (λ_ x ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x n.symm) ε E) :
    ε ▷ x ≫ (λ_ x).hom = (α_ _ _ _).hom ≫ c₁ ◁ u₂.hom ≫ (α_ _ _ _).inv ≫ u₁.hom ▷ d₂ ≫
      (α_ _ _ _).hom ≫ x ◁ (m.inv ≫ E ≫ n.hom) ≫ (ρ_ x).hom := by
  have h' := congrArg (· ≫ x ◁ n.hom ≫ (ρ_ x).hom) h
  simpa [sqVPaste] using h'

/-- The axiom (SHA1) says that the full twist lies over the full twist. -/
theorem TwistOver.sha1 {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
    {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    {Sy' : SyllepticMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
      MB'.tensorUnit MB'.twoUnitors}
    {H : BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory} (h : TwistOver H Sy.syllepsis Sy'.syllepsis) :
    TensorComparison.SyllepsisCompatible (Sy := Sy) (Sy' := Sy') H.χ.hom H.u := fun A B =>
  core_twist (H.mapComp _ _) (H.mapId _) (h A B)

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
  (Sy' : SyllepticMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors)

/-- **The loops at the unit of a sylleptic monoidal bicategory** have a pentagonator and
hexagonators for which the inclusion satisfies the axioms of a sylleptic monoidal homomorphism. -/
theorem exists_loop : ∃ p s : Loops M.tensorUnit.unit, (loopData M).HTA1 (pointMonoidal p) M ∧
    (loopBraidedData Sy'.toBraidedMonoidalBicategory p s).BHA1 ∧
    (loopBraidedData Sy'.toBraidedMonoidalBicategory p s).BHA2 ∧
    TensorComparison.SyllepsisCompatible (Sy := pointSylleptic p s) (Sy' := Sy')
      (loopData M).χ.hom (loopBraidedData Sy'.toBraidedMonoidalBicategory p s).u := by
  obtain ⟨p, hp⟩ := exists_hta1 M
  obtain ⟨r, hr⟩ := exists_bha1 Sy'.toBraidedMonoidalBicategory p
  obtain ⟨s, hs⟩ := exists_bha2 Sy'.toBraidedMonoidalBicategory p
  obtain rfl := value_eq hp hr hs
  obtain ⟨x, hx⟩ := exists_twistOver Sy'.syllepsis p r
  obtain rfl := twist_eq Sy'.compatR hr hs hx
  exact ⟨p, r, hp, hr, hs, TwistOver.sha1 (Sy := pointSylleptic p r) (Sy' := Sy') hx⟩

end ComplementaryLemmas.UnitHomomorphism
