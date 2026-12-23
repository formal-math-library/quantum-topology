/-
The crossings of a dual in the category of a special orbifold datum.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Retract
import Canon.Lemmas.FurtherTheory.Orbifold.Uniqueness

/-!
# The crossings of a dual

In the category `C_A` of a special orbifold datum the dual of `X` is the dual of the underlying
object with crossings.  In a structure of bubble diagrams these crossings are determined by the
evaluation: two objects of `C_A` over the underlying dual for which the cap is a morphism of `C_A`
are equal as objects with crossings.

## Main results

* `Checks.OrbifoldDuals.exists_iso`: such an object is isomorphic to any other, over the dual.
* `Checks.OrbifoldDuals.crossings_unique`: their crossings are the same.
* `Checks.OrbifoldDuals.exists_iso_dual`: such an object is the dual.
-/

universe w v u

noncomputable section

namespace Checks.OrbifoldDuals

open CategoryTheory MonoidalCategory DefectTQFT SpecialOrbifoldDatum
  SpecialOrbifoldDatum.CrossingObject FurtherTheory.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y Y' : D.CrossingObject}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (forget D).LaxMonoidal}

/-- **An object over the underlying dual for which the cap is a morphism is the dual**: it is
isomorphic to the dual of `C_A`, by an isomorphism that is the identity on the underlying dual. -/
theorem exists_iso_dual (hL : D.IsCanonicalStructure θ' L) {d : Y.X ≅ (X.Xᘁ : C)}
    {p : Y ⊗ X ⟶ 𝟙_ D.CrossingObject}
    (hp : L.μ Y X ≫ p.1 = d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L)
    {d₀ : (Xᘁ : D.CrossingObject).X ≅ (X.Xᘁ : C)}
    (h₀ : L.μ (Xᘁ : D.CrossingObject) X ≫ (ε_ X (Xᘁ : D.CrossingObject)).1 =
      d₀.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L) :
    ∃ e : Y ≅ (Xᘁ : D.CrossingObject), e.hom.1 ≫ d₀.hom = d.hom := by
  let m (Y Z : D.CrossingObject) : Y.X ⊗ Z.X ⟶ (Y ⊗ Z).X := L.μ Y Z
  have ml : ∀ {Y Y' : D.CrossingObject} (f : Y ⟶ Y') (Z : D.CrossingObject),
      f.1 ▷ Z.X ≫ m Y' Z = m Y Z ≫ (f ▷ Z).1 := fun f Z => L.μ_natural_left f Z
  replace h₀ : m (Xᘁ : D.CrossingObject) X ≫ (ε_ X (Xᘁ : D.CrossingObject)).1 =
    d₀.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L := h₀
  replace hp : m Y X ≫ p.1 = d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L := hp
  let v : Y ⟶ (Xᘁ : D.CrossingObject) :=
    tensorRightHomEquiv Y X (Xᘁ : D.CrossingObject) (𝟙_ D.CrossingObject) p ≫ (λ_ _).hom
  have hv : v ▷ X ≫ ε_ X (Xᘁ : D.CrossingObject) = p :=
    (tensorRightHomEquiv Y X (Xᘁ : D.CrossingObject) (𝟙_ D.CrossingObject)).injective
      ((tensorRightHomEquiv_whiskerRight_comp_evaluation v).trans (by simp [v]))
  have e : v.1 ≫ d₀.hom = d.hom := by
    refine capLeft_hom_ext X (cancel_unitComparison hL ?_)
    rw [Category.assoc, Category.assoc, ← hp, ← hv, comp_whiskerRight, Category.assoc, ← h₀,
      reassoc_of% ml v X]
    rfl
  refine ⟨isoMk v (d₀.hom ≫ d.inv) ?_ ?_, e⟩
  · rw [reassoc_of% e, Iso.hom_inv_id]
  · rw [← cancel_mono d₀.hom, Category.assoc, Category.assoc, e]
    simp

/-- Two objects over the underlying dual for which the cap is a morphism are isomorphic, by an
isomorphism that is the identity on the underlying dual. -/
theorem exists_iso (hL : D.IsCanonicalStructure θ' L) {d : Y.X ≅ (X.Xᘁ : C)}
    {d' : Y'.X ≅ (X.Xᘁ : C)} {p : Y ⊗ X ⟶ 𝟙_ D.CrossingObject}
    {p' : Y' ⊗ X ⟶ 𝟙_ D.CrossingObject}
    (hp : L.μ Y X ≫ p.1 = d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L)
    (hp' : L.μ Y' X ≫ p'.1 = d'.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L) :
    ∃ e : Y ≅ Y', e.hom.1 ≫ d'.hom = d.hom := by
  obtain ⟨d₀, -, -, h₀, -⟩ := hL.duality X
  obtain ⟨e, he⟩ := exists_iso_dual hL hp h₀
  obtain ⟨e', he'⟩ := exists_iso_dual hL hp' h₀
  refine ⟨e ≪≫ e'.symm, ?_⟩
  have h : e'.inv.1 ≫ e'.hom.1 = 𝟙 _ := congrArg Subtype.val e'.inv_hom_id
  rw [← he, ← he']
  change (e.hom.1 ≫ e'.inv.1) ≫ e'.hom.1 ≫ d₀.hom = _
  rw [Category.assoc, reassoc_of% h]

/-- **The crossings of a dual are unique**: two structures of an object of `C_A` on the underlying
dual of `X` for which the cap is a morphism of `C_A` have the same crossings, onto each sheet and
back. -/
theorem crossings_unique (hL : D.IsCanonicalStructure θ' L) {d : Y.X ≅ (X.Xᘁ : C)}
    {d' : Y'.X ≅ (X.Xᘁ : C)} {p : Y ⊗ X ⟶ 𝟙_ D.CrossingObject}
    {p' : Y' ⊗ X ⟶ 𝟙_ D.CrossingObject}
    (hp : L.μ Y X ≫ p.1 = d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L)
    (hp' : L.μ Y' X ≫ p'.1 = d'.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L) (i : Fin 2) :
    d.inv ▷ D.T ≫ Y.tau i ≫ D.T ◁ d.hom = d'.inv ▷ D.T ≫ Y'.tau i ≫ D.T ◁ d'.hom ∧
      D.T ◁ d.inv ≫ Y.tauBar i ≫ d.hom ▷ D.T = D.T ◁ d'.inv ≫ Y'.tauBar i ≫ d'.hom ▷ D.T := by
  obtain ⟨e, he⟩ := exists_iso hL hp hp'
  have hi : d.inv ≫ e.hom.1 = d'.inv := by
    rw [← cancel_mono d'.hom, Category.assoc, he, Iso.inv_hom_id, Iso.inv_hom_id]
  refine ⟨?_, ?_⟩
  · rw [← he, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% e.hom.2.2.2 i, ← hi,
      comp_whiskerRight, Category.assoc]
  · rw [← he, comp_whiskerRight, ← reassoc_of% tauBar_naturality e.hom i, ← hi,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Checks.OrbifoldDuals

end
