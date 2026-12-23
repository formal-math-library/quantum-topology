import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Perverse
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

universe w u v u₂ v₂

open CategoryTheory Limits Triangulated

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
  {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

/-- For `D = Set α`: if every pushforward `R(z k)_*B` lies in `s`, an object `A ⊄ s` is not
bounded (bounded objects are pushed forward from some member of the family).
Catalogue: nt-def-bounded-object-of-d-t-grg-s-divd. -/
theorem SheafTheory.not_boundedObjects_of_not_le {α : Type} {T : P.SheafTheory sm fun _ => Set α}
    {X : Cᵒᵖ ⥤ Cat.{v, v}} {κ : Type*} {Z : κ → Cᵒᵖ ⥤ Cat.{v, v}} (z : ∀ k, Z k ⟶ X)
    (s A : Set α) (hs : ∀ k (B : Set α), (T.pushforward (z k)).obj B ≤ s) (hA : ¬ A ≤ s) :
    ¬ T.boundedObjects z A := by
  rintro ⟨k, B, ⟨e⟩⟩
  exact hA ((leOfHom e.inv).trans (hs k B))

/-- Boundedness is closed under isomorphisms.
Catalogue: nt-def-bounded-object-of-d-t-grg-s-divd. -/
theorem SheafTheory.boundedObjects_isClosedUnderIsomorphisms (T : P.SheafTheory sm D)
    {X : Cᵒᵖ ⥤ Cat.{v, v}} {κ : Type*} {Z : κ → Cᵒᵖ ⥤ Cat.{v, v}} (z : ∀ k, Z k ⟶ X) :
    (T.boundedObjects z).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro A A' e ⟨k, B, ⟨e'⟩⟩
    exact ⟨k, B, ⟨e' ≪≫ e⟩⟩

/-- For the empty family of substacks nothing is bounded.
Catalogue: nt-def-bounded-object-of-d-t-grg-s-divd. -/
theorem SheafTheory.not_boundedObjects_of_isEmpty (T : P.SheafTheory sm D)
    {X : Cᵒᵖ ⥤ Cat.{v, v}} {κ : Type*} [IsEmpty κ] {Z : κ → Cᵒᵖ ⥤ Cat.{v, v}}
    (z : ∀ k, Z k ⟶ X) (A : D X) : ¬ T.boundedObjects z A := by
  rintro ⟨k, -⟩
  exact isEmptyElim k

/-- For the family `{1_X}` every object is bounded (`(1_X)_* ≅ 1`, the right adjoint of
`(1_X)^* ≅ 1`).
Catalogue: nt-def-bounded-object-of-d-t-grg-s-divd. -/
theorem SheafTheory.boundedObjects_id (T : P.SheafTheory sm D) {X : Cᵒᵖ ⥤ Cat.{v, v}}
    (A : D X) : T.boundedObjects (Z := fun _ : PUnit.{1} => X) (fun _ => 𝟙 X) A :=
  ⟨PUnit.unit, A,
    ⟨(((T.adj (𝟙 X)).ofNatIsoLeft (T.pullbackId X)).rightAdjointUniq Adjunction.id).app A⟩⟩

namespace RelativeLocalHeckeStack

variable (T : P.SheafTheory sm D)
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (std : ∀ X, TStructure (D X)) {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
  {R : RootPairing ι ℤ M N} (b : R.Base)

omit [Finite ι] in
/-- `⟨2ρ, 0⟩ = 0`. -/
private theorem twoRhoPairing_zero : b.twoRhoPairing (0 : N) = 0 := by
  simp only [RootPairing.Base.twoRhoPairing, map_zero, finsum_zero]

omit [Finite ι] in
/-- `⟨2ρ, µ⟩ ≥ 0` for dominant `µ`. -/
private theorem twoRhoPairing_nonneg {μ : N} (hμ : μ ∈ b.dominantChamber) :
    0 ≤ b.twoRhoPairing μ :=
  finsum_nonneg fun i => finsum_nonneg fun hi => hμ i hi

end RelativeLocalHeckeStack

end AlgebraicGeometry.Perfectoid.PerfdData
