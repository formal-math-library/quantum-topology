import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.SectionValue
import Canon.RepresentationTheory.Springer.Exotic.Grading.SheafEquivariance

/-!
# The action of the points of a group on the sections of an equivariant sheaf

Let a group scheme `G` act on a scheme `X`. An equivariant structure on a module lets the points of
`G` act on its sections over an open subset that `G` preserves.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {G : Over S} (X : Over S)

/-! ### Points of the group -/

/-- The morphism `x ↦ (t, x)` from `X` to `G × X` for a point `t` of `G`. -/
def pointSection (t : 𝟙_ (Over S) ⟶ G) : X ⟶ G ⊗ X :=
  lift (toUnit X ≫ t) (𝟙 X)

@[reassoc (attr := simp)]
theorem pointSection_snd (t : 𝟙_ (Over S) ⟶ G) : pointSection X t ≫ snd G X = 𝟙 X :=
  lift_snd _ _

@[reassoc (attr := simp)]
theorem pointSection_fst (t : 𝟙_ (Over S) ⟶ G) : pointSection X t ≫ fst G X = toUnit X ≫ t :=
  lift_fst _ _

theorem pointSection_left_snd (t : 𝟙_ (Over S) ⟶ G) :
    (pointSection X t).left ≫ (snd G X).left = 𝟙 X.left :=
  congrArg Over.Hom.left (pointSection_snd X t)

theorem isPullback_fst_snd : IsPullback (fst G X).left (snd G X).left G.hom X.hom :=
  IsPullback.of_hasPullback G.hom X.hom

variable {X} [GrpObj G] [ModObj G X]

omit [ModObj G X] in
variable (X) in
theorem pointSection_comp_mul (s t : 𝟙_ (Over S) ⟶ G) :
    pointSection X t ≫ pointSection (G ⊗ X) s ≫ (α_ G G X).inv ≫ μ[G] ▷ X =
      pointSection X (s * t) := by
  have h : pointSection X t ≫ pointSection (G ⊗ X) s ≫ (α_ G G X).inv ≫ fst (G ⊗ G) X =
      toUnit X ≫ lift s t := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [pointSection]
  apply CartesianMonoidalCategory.hom_ext
  · simp [Hom.mul_def, reassoc_of% h]
  · simp

variable (X) in
theorem pointSection_comp_smul (s t : 𝟙_ (Over S) ⟶ G) :
    pointSection X t ≫ pointSection (G ⊗ X) s ≫ G ◁ γ[G, X] =
      (pointSection X t ≫ γ[G, X]) ≫ pointSection X s := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pointSection]

omit [ModObj G X] in
theorem pointSection_one : pointSection X (1 : 𝟙_ (Over S) ⟶ G) = (λ_ X).inv ≫ η[G] ▷ X := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pointSection, Hom.one_def]

/-! ### Translation of sections -/

variable (G X) in
/-- The open subsets that the action of `G` preserves. -/
def IsStableOpen (U : X.left.Opens) : Prop :=
  (γ[G, X] : G ⊗ X ⟶ X).left ⁻¹ᵁ U = (snd G X).left ⁻¹ᵁ U

variable {E : X.left.Modules}
  (φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E)
  {U : X.left.Opens} (hU : IsStableOpen G X U)

/-- The section `(g, x) ↦ g⁻¹ m(g x)` over `G × U` for a section `m` over `U`. -/
def coaction : Γ(E, U) →+ Γ((pullback (snd G X).left).obj E, (snd G X).left ⁻¹ᵁ U) :=
  (φ.app ((snd G X).left ⁻¹ᵁ U)).hom.comp (pullbackSectionHom _ E hU.ge)

theorem coaction_smul (r : Γ(X.left, U)) (m : Γ(E, U)) :
    coaction φ hU (r • m) =
      (γ[G, X] : G ⊗ X ⟶ X).left.appLE U ((snd G X).left ⁻¹ᵁ U) hU.ge r • coaction φ hU m :=
  (congrArg (φ.app _) (pullbackSection_smul E hU.ge r m)).trans (Hom.app_smul φ _ _)

omit [GrpObj G] [ModObj G X] in
theorem le_preimage_pointSection (t : 𝟙_ (Over S) ⟶ G) (U : X.left.Opens) :
    U ≤ (pointSection X t).left ⁻¹ᵁ ((snd G X).left ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, pointSection_left_snd]
  exact le_rfl

/-- The action of a point `t` of `G` on sections: `x ↦ t⁻¹ m(t x)`. -/
def actionAtPoint (t : 𝟙_ (Over S) ⟶ G) : Γ(E, U) →+ Γ(E, U) :=
  (valueAtSection E (pointSection_left_snd X t) (le_preimage_pointSection t U)).comp
    (coaction φ hU)

end ComplementaryLemmas
