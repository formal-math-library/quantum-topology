/-
Special orbifold data in ribbon categories.
-/
import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.TensorCat.FRS.InductionBimodule
import Canon.TensorCat.FRS.SpecialFrobenius
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Special orbifold data in a ribbon category

A special orbifold datum labels the strata of the Poincaré dual of a triangulation of a
3-manifold: an algebra `A` for the surfaces, an `A`–`A ⊗ A`-bimodule `T` for the lines, two
morphisms `α`, `ᾱ` for the two signs of the points, and Euler weights `ψ`, `φ`.  Its axioms are
the Pachner moves, written as identities of string diagrams.

Diagrams read upwards and tensor products from left to right; `β_ X Y` carries `X` over `Y`.

## Main definitions

* `DefectTQFT.SpecialOrbifoldDatum k θ`: special orbifold data in a ribbon category.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the second duality that a twist gives, the partner of
`TensorCat.coevaluationTwisted`. -/
def evaluationTwisted [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)

section Actions

variable {A M N : C}

/-- The action on `M` of the element `f ∘ η` of an algebra `A` that acts from the left. -/
def actLeftBy [MonObj A] (l : A ⊗ M ⟶ M) (f : A ⟶ A) : M ⟶ M :=
  (λ_ M).inv ≫ (η[A] ≫ f) ▷ M ≫ l

/-- The action on `M` of the element `f ∘ η` of an algebra `A` that acts from the right. -/
def actRightBy [MonObj A] (r : M ⊗ A ⟶ M) (f : A ⟶ A) : M ⟶ M :=
  (ρ_ M).inv ≫ M ◁ (η[A] ≫ f) ≫ r

/-- The endomorphism of `M ⊗ N` that joins a right action on `M` and a left action on `N` by
`Δ ∘ η`: for a Δ-separable Frobenius algebra the idempotent with image `M ⊗_A N`. -/
def contraction [FrobeniusObj A] (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N) : M ⊗ N ⟶ M ⊗ N :=
  M ◁ ((λ_ N).inv ≫ (η[A] ≫ Δ[A]) ▷ N ≫ (α_ A A N).hom) ≫ (α_ M A (A ⊗ N)).inv ≫ (r ⊗ₘ l)

/-- A left action on the first factor of `M ⊗ N`. -/
def actFirstLeft (l : A ⊗ M ⟶ M) (N : C) : A ⊗ (M ⊗ N) ⟶ M ⊗ N :=
  (α_ A M N).inv ≫ l ▷ N

/-- A right action on the second factor of `M ⊗ N`. -/
def actSecondRight (r : N ⊗ A ⟶ N) (M : C) : (M ⊗ N) ⊗ A ⟶ M ⊗ N :=
  (α_ M N A).hom ≫ M ◁ r

/-- A right action on the first factor of `M ⊗ N`, for which `A` passes the second factor, over
it if `ov` and under it otherwise. -/
def actFirstRight [BraidedCategory C] (ov : Bool) (r : M ⊗ A ⟶ M) (N : C) :
    (M ⊗ N) ⊗ A ⟶ M ⊗ N :=
  (α_ M N A).hom ≫ M ◁ (crossLeftwards ov A N).hom ≫ (α_ M A N).inv ≫ r ▷ N

/-- The right action of `A` on `Xᘁ` dual to a left action on `X`. -/
def dualActLeft [RightRigidCategory C] {X : C} (l : A ⊗ X ⟶ X) :
    (Xᘁ : C) ⊗ A ⟶ (Xᘁ : C) :=
  (ρ_ _).inv ≫ ((Xᘁ : C) ⊗ A) ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ l ▷ (Xᘁ : C) ⊗≫
    ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ≫ (λ_ _).hom

/-- The left action of `A` on `Xᘁ` dual to a right action on `X`, through the twisted duality. -/
def dualActRight [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (r : X ⊗ A ⟶ X) : A ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) :=
  (λ_ _).inv ≫ TensorCat.coevaluationTwisted θ X ▷ (A ⊗ (Xᘁ : C)) ⊗≫
    (Xᘁ : C) ◁ r ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ evaluationTwisted θ X ≫ (ρ_ _).hom

end Actions

section Transposes

variable [BraidedCategory C] [RightRigidCategory C]

/-- An endomorphism of `T ⊗ T` with its second input bent up and its second output bent down,
the latter passing under the former. -/
def crossedCap (θ : 𝟭 C ≅ 𝟭 C) {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C) :=
  T ◁ ((λ_ _).inv ≫ η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
    T ◁ (β_ (Tᘁ : C) T).inv ▷ (Tᘁ : C) ⊗≫ (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ≫ (ρ_ _).hom

/-- An endomorphism of `T ⊗ T` with its second input bent up and its second output bent down,
the former passing under the latter. -/
def crossedCup (θ : 𝟭 C ≅ 𝟭 C) {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C) :=
  T ◁ ((λ_ _).inv ≫ η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ⊗≫
    (T ⊗ T) ◁ (β_ (Tᘁ : C) (Tᘁ : C)).inv ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
      T ◁ evaluationTwisted θ T ▷ (Tᘁ : C) ⊗≫ 𝟙 (T ⊗ (Tᘁ : C))

/-- An endomorphism of `T ⊗ T` with its first output and its second input bent. -/
def bentLeftTop {T : C} (f : T ⊗ T ⟶ T ⊗ T) : (Tᘁ : C) ⊗ T ⟶ T ⊗ (Tᘁ : C) :=
  (ρ_ _).inv ≫ ((Tᘁ : C) ⊗ T) ◁ η_ T (Tᘁ : C) ⊗≫ (Tᘁ : C) ◁ f ▷ (Tᘁ : C) ⊗≫
    ε_ T (Tᘁ : C) ▷ (T ⊗ (Tᘁ : C)) ≫ (λ_ _).hom

/-- An endomorphism of `T ⊗ T` with its first input and its second output bent. -/
def bentLeftBottom (θ : 𝟭 C ≅ 𝟭 C) {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    T ⊗ (Tᘁ : C) ⟶ (Tᘁ : C) ⊗ T :=
  (λ_ _).inv ≫ TensorCat.coevaluationTwisted θ T ▷ (T ⊗ (Tᘁ : C)) ⊗≫
    (Tᘁ : C) ◁ f ▷ (Tᘁ : C) ⊗≫ ((Tᘁ : C) ⊗ T) ◁ evaluationTwisted θ T ≫ (ρ_ _).hom

end Transposes

section Datum

variable [BraidedCategory C]

/-- The first of the two right actions of `A` on a module over `A ⊗ A`. -/
def actFactorFst {A M : C} [MonObj A] (r : M ⊗ (A ⊗ A) ⟶ M) : M ⊗ A ⟶ M :=
  M ◁ ((ρ_ A).inv ≫ A ◁ η[A]) ≫ r

/-- The second of the two right actions of `A` on a module over `A ⊗ A`. -/
def actFactorSnd {A M : C} [MonObj A] (r : M ⊗ (A ⊗ A) ⟶ M) : M ⊗ A ⟶ M :=
  M ◁ ((λ_ A).inv ≫ η[A] ▷ A) ≫ r

variable [RightRigidCategory C]

/-- A special orbifold datum `(A, T, α, ᾱ, ψ, φ)` in a ribbon category whose scalars `k` are the
endomorphisms of the unit object: a Δ-separable symmetric Frobenius algebra `A`, an
`A`–`A ⊗ A`-bimodule `T` with its two right actions, maps of multimodules `α : T ⊗₂ T ⟶ T ⊗₁ T` and
`ᾱ` in the other direction, an invertible bimodule endomorphism `ψ` of `A` and an invertible scalar
`φ`, subject to the eight identities of the oriented 2-3 and 1-4 Pachner moves, the first seven for
the former and the last for the bubble.  Maps out of or into `M ⊗_i N` are maps on `M ⊗ N`
unchanged by the idempotent of the contracted action.

See more: cmrss-reshetikhin-turaev-tqfts p.9; crs-orbifolds-reshetikhin-turaev p.45; crs-orbifolds-reshetikhin-turaev p.40
Convention: the last bent law joins action 2 of `T` to 1 of its dual, as on p.44 of CRS; `k = End(𝟙)`, as for a modular fusion category, so `φ ∈ kˣ` is CRS's automorphism `φ` of `𝟙`; here any ribbon category; diagrams read upwards, left to right as in CRS, `β_ X Y` drawing `X` over `Y`; the first action of `A ⊗ A` is the inner one; a bubble, three ways a map `A ⟶ 𝟙`, is `φ⁻² (ε ∘ ψ²)`.
-/
structure SpecialOrbifoldDatum (k : Type w) [Monoid k] [SMul k (End (𝟙_ C))] (θ : 𝟭 C ≅ 𝟭 C)
    where
  /-- The scalars are the endomorphisms of the unit object. -/
  exists_mulEquiv_end : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1
  /-- The twist is a ribbon structure. -/
  isRibbon : TensorCat.IsRibbon θ
  /-- The label `A` of surfaces. -/
  A : C
  [frobenius : FrobeniusObj A]
  /-- `A` is Δ-separable. -/
  comul_mul : Δ[A] ≫ μ[A] = 𝟙 A
  /-- `A` is symmetric. -/
  symmetric : TensorCat.IsSymmetricAlgebra A θ ε[A]
  /-- The label `T` of lines. -/
  T : C
  /-- The bimodule structure of `T`. -/
  bimodule : BimoduleStructure A (A ⊗ A) T
  /-- The morphism `α : T ⊗₂ T ⟶ T ⊗₁ T`. -/
  alpha : T ⊗ T ⟶ T ⊗ T
  /-- The morphism `ᾱ : T ⊗₁ T ⟶ T ⊗₂ T`. -/
  alphaBar : T ⊗ T ⟶ T ⊗ T
  /-- The surface weight `ψ`. -/
  psi : A ≅ A
  /-- The volume weight `φ`. -/
  phi : kˣ
  psi_mul_left : μ[A] ≫ psi.hom = A ◁ psi.hom ≫ μ[A]
  psi_mul_right : μ[A] ≫ psi.hom = psi.hom ▷ A ≫ μ[A]
  contraction_alpha :
    contraction (actFactorSnd bimodule.actRight) bimodule.actLeft ≫ alpha = alpha
  alpha_contraction :
    alpha ≫ contraction (actFactorFst bimodule.actRight) bimodule.actLeft = alpha
  contraction_alphaBar :
    contraction (actFactorFst bimodule.actRight) bimodule.actLeft ≫ alphaBar = alphaBar
  alphaBar_contraction :
    alphaBar ≫ contraction (actFactorSnd bimodule.actRight) bimodule.actLeft = alphaBar
  alpha_left : actFirstLeft bimodule.actLeft T ≫ alpha =
    A ◁ alpha ≫ actFirstLeft bimodule.actLeft T
  alpha_right_first : actFirstRight false (actFactorFst bimodule.actRight) T ≫ alpha =
    alpha ▷ A ≫ actSecondRight (actFactorFst bimodule.actRight) T
  alpha_right_second : actSecondRight (actFactorFst bimodule.actRight) T ≫ alpha =
    alpha ▷ A ≫ actSecondRight (actFactorSnd bimodule.actRight) T
  alpha_right_third : actSecondRight (actFactorSnd bimodule.actRight) T ≫ alpha =
    alpha ▷ A ≫ actFirstRight true (actFactorSnd bimodule.actRight) T
  alphaBar_left : actFirstLeft bimodule.actLeft T ≫ alphaBar =
    A ◁ alphaBar ≫ actFirstLeft bimodule.actLeft T
  alphaBar_right_first : actSecondRight (actFactorFst bimodule.actRight) T ≫ alphaBar =
    alphaBar ▷ A ≫ actFirstRight false (actFactorFst bimodule.actRight) T
  alphaBar_right_second : actSecondRight (actFactorSnd bimodule.actRight) T ≫ alphaBar =
    alphaBar ▷ A ≫ actSecondRight (actFactorFst bimodule.actRight) T
  alphaBar_right_third : actFirstRight true (actFactorSnd bimodule.actRight) T ≫ alphaBar =
    alphaBar ▷ A ≫ actSecondRight (actFactorSnd bimodule.actRight) T
  pentagon :
    let p₀ := actLeftBy bimodule.actLeft psi.hom
    alpha ▷ T ≫ (α_ T T T).hom ≫ T ◁ (β_ T T).inv ≫ (α_ T T T).inv ≫ alpha ▷ T =
      (α_ T T T).hom ≫ T ◁ alpha ≫ (α_ T T T).inv ≫ (alpha ⊗ₘ (p₀ ≫ p₀)) ≫
        (α_ T T T).hom ≫ T ◁ alpha ≫ (α_ T T T).inv
  alphaBar_alpha :
    let p₀ := actLeftBy bimodule.actLeft psi.hom
    let q₀ := actLeftBy bimodule.actLeft psi.inv
    alphaBar ≫ T ◁ (p₀ ≫ p₀) ≫ alpha =
      contraction (actFactorFst bimodule.actRight) bimodule.actLeft ≫ T ◁ (q₀ ≫ q₀)
  alpha_alphaBar :
    let p₀ := actLeftBy bimodule.actLeft psi.hom
    let q₀ := actLeftBy bimodule.actLeft psi.inv
    alpha ≫ T ◁ (p₀ ≫ p₀) ≫ alphaBar =
      contraction (actFactorSnd bimodule.actRight) bimodule.actLeft ≫ T ◁ (q₀ ≫ q₀)
  crossed_alpha_alphaBar :
    let r₁ := actFactorFst bimodule.actRight
    let p₂ := actRightBy (actFactorSnd bimodule.actRight) psi.hom
    let q₁ := actRightBy r₁ psi.inv
    crossedCap θ alpha ≫ (p₂ ≫ p₂) ▷ (Tᘁ : C) ≫ crossedCup θ alphaBar =
      (q₁ ≫ q₁) ▷ (Tᘁ : C) ≫ contraction r₁ (dualActRight θ r₁)
  crossed_alphaBar_alpha :
    let r₂ := actFactorSnd bimodule.actRight
    let p₁ := actRightBy (actFactorFst bimodule.actRight) psi.hom
    let q₂ := actRightBy r₂ psi.inv
    crossedCup θ alphaBar ≫ (p₁ ≫ p₁) ▷ (Tᘁ : C) ≫ crossedCap θ alpha =
      (q₂ ≫ q₂) ▷ (Tᘁ : C) ≫ contraction r₂ (dualActRight θ r₂)
  bent_alpha_alphaBar :
    let p₂ := actRightBy (actFactorSnd bimodule.actRight) psi.hom
    let q₀ := actLeftBy bimodule.actLeft psi.inv
    bentLeftTop alpha ≫ (p₂ ≫ p₂) ▷ (Tᘁ : C) ≫ bentLeftBottom θ alphaBar =
      (Tᘁ : C) ◁ (q₀ ≫ q₀) ≫ contraction (dualActLeft bimodule.actLeft) bimodule.actLeft
  bent_alphaBar_alpha :
    let r₁ := actFactorFst bimodule.actRight
    let r₂ := actFactorSnd bimodule.actRight
    let p₀ := actLeftBy bimodule.actLeft psi.hom
    let q₂ := actRightBy r₂ psi.inv
    bentLeftBottom θ alphaBar ≫ (Tᘁ : C) ◁ (p₀ ≫ p₀) ≫ bentLeftTop alpha =
      (q₂ ≫ q₂) ▷ (Tᘁ : C) ≫ contraction r₂ (dualActRight θ r₁)
  loop_fst_snd :
    let p₁ := actRightBy (actFactorFst bimodule.actRight) psi.hom
    let p₂ := actRightBy (actFactorSnd bimodule.actRight) psi.hom
    (ρ_ A).inv ≫ A ◁ (η_ T (Tᘁ : C) ≫ (p₂ ≫ p₂ ≫ p₁ ≫ p₁) ▷ (Tᘁ : C)) ≫
        (α_ A T (Tᘁ : C)).inv ≫ bimodule.actLeft ▷ (Tᘁ : C) ≫ evaluationTwisted θ T =
      psi.hom ≫ psi.hom ≫ ε[A] ≫ (((phi ^ (-2 : ℤ) : kˣ) : k) • (1 : End (𝟙_ C)))
  loop_zero_fst :
    let p₀ := actLeftBy bimodule.actLeft psi.hom
    let p₁ := actRightBy (actFactorFst bimodule.actRight) psi.hom
    (λ_ A).inv ≫ TensorCat.coevaluationTwisted θ T ▷ A ≫ (α_ (Tᘁ : C) T A).hom ≫
        (Tᘁ : C) ◁ ((p₁ ≫ p₁ ≫ p₀ ≫ p₀) ▷ A ≫ actFactorSnd bimodule.actRight) ≫
        ε_ T (Tᘁ : C) =
      psi.hom ≫ psi.hom ≫ ε[A] ≫ (((phi ^ (-2 : ℤ) : kˣ) : k) • (1 : End (𝟙_ C)))
  loop_zero_snd :
    let p₀ := actLeftBy bimodule.actLeft psi.hom
    let p₂ := actRightBy (actFactorSnd bimodule.actRight) psi.hom
    (λ_ A).inv ≫ TensorCat.coevaluationTwisted θ T ▷ A ≫ (α_ (Tᘁ : C) T A).hom ≫
        (Tᘁ : C) ◁ ((p₂ ≫ p₂ ≫ p₀ ≫ p₀) ▷ A ≫ actFactorFst bimodule.actRight) ≫
        ε_ T (Tᘁ : C) =
      psi.hom ≫ psi.hom ≫ ε[A] ≫ (((phi ^ (-2 : ℤ) : kˣ) : k) • (1 : End (𝟙_ C)))

end Datum

/-- In a linear category a scalar of the unit object is a factor. -/
theorem comp_comp_smul_one {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ 𝟙_ C) (c : k) :
    f ≫ g ≫ h ≫ (c • (1 : End (𝟙_ C))) = c • (f ≫ g ≫ h) := by
  rw [← Linear.comp_smul, ← Linear.comp_smul]
  congr 2
  exact (Linear.comp_smul _ _ _ h c (𝟙 (𝟙_ C))).trans (by rw [Category.comp_id])

namespace SpecialOrbifoldDatum

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} {θ : 𝟭 C ≅ 𝟭 C}

section Scalars

variable [Monoid k] [SMul k (End (𝟙_ C))] (D : SpecialOrbifoldDatum k θ)

instance instFrobeniusObjA : FrobeniusObj D.A := D.frobenius

/-- The first right action of `A` on `T`. -/
def actFst : D.T ⊗ D.A ⟶ D.T :=
  actFactorFst D.bimodule.actRight

/-- The second right action of `A` on `T`. -/
def actSnd : D.T ⊗ D.A ⟶ D.T :=
  actFactorSnd D.bimodule.actRight

end Scalars

section Linear

variable [CommRing k] [Preadditive C] [Linear k C] (D : SpecialOrbifoldDatum k θ)

/-- The first bubble identity in a linear category. -/
theorem bubble_fst_snd :
    let p₁ := actRightBy (actFactorFst D.bimodule.actRight) D.psi.hom
    let p₂ := actRightBy (actFactorSnd D.bimodule.actRight) D.psi.hom
    (ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ (p₂ ≫ p₂ ≫ p₁ ≫ p₁) ▷ (D.Tᘁ : C)) ≫
        (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
          evaluationTwisted θ D.T =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) :=
  D.loop_fst_snd.trans (comp_comp_smul_one _ _ _ _)

/-- The second bubble identity in a linear category. -/
theorem bubble_zero_fst :
    let p₀ := actLeftBy D.bimodule.actLeft D.psi.hom
    let p₁ := actRightBy (actFactorFst D.bimodule.actRight) D.psi.hom
    (λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫ (α_ (D.Tᘁ : C) D.T D.A).hom ≫
        (D.Tᘁ : C) ◁ ((p₁ ≫ p₁ ≫ p₀ ≫ p₀) ▷ D.A ≫ actFactorSnd D.bimodule.actRight) ≫
        ε_ D.T (D.Tᘁ : C) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) :=
  D.loop_zero_fst.trans (comp_comp_smul_one _ _ _ _)

/-- The third bubble identity in a linear category. -/
theorem bubble_zero_snd :
    let p₀ := actLeftBy D.bimodule.actLeft D.psi.hom
    let p₂ := actRightBy (actFactorSnd D.bimodule.actRight) D.psi.hom
    (λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫ (α_ (D.Tᘁ : C) D.T D.A).hom ≫
        (D.Tᘁ : C) ◁ ((p₂ ≫ p₂ ≫ p₀ ≫ p₀) ▷ D.A ≫ actFactorFst D.bimodule.actRight) ≫
        ε_ D.T (D.Tᘁ : C) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) :=
  D.loop_zero_snd.trans (comp_comp_smul_one _ _ _ _)

end Linear

end SpecialOrbifoldDatum

end DefectTQFT
