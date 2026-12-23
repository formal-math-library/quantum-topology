/-
The tensor product of two modifications, and the unit comparison of a tensor product.
-/
import Canon.Lemmas.Bicategory.SplitTensorMod
import Canon.Lemmas.Checks.MonoidalBicategory.Pentagonator

/-!
# The tensor product on transformations and modifications

A tensor product is a homomorphism `⊗ : M × M ⥤ᵖ M` (Schommer-Pries, Definition C.1).  So it acts on
transformations and on modifications between homomorphisms into `M`, and the 2-cells `tensorNat` and
`tensorIso3` of the library are the values of this action.  Two faces of the associahedron (SM1) are
of this kind: the tensor products of a pentagonator with an identity, on either side.

* `Checks.MonoidalBicategory.tensorTransformation_naturality`: the naturality cells of the tensor
  product of two transformations are the cells `tensorNat`.
* `Checks.MonoidalBicategory.tensorModification`: for modifications `Γ` and `Δ` that relate
  composites of three transformations to composites of two, the cells `tensorIso3` of their
  components are the components of an invertible modification.
* `Checks.MonoidalBicategory.associahedron_face_left`,
  `Checks.MonoidalBicategory.associahedron_face_right`: the two faces of the associahedron.
* `Checks.MonoidalBicategory.eq_tensorIdIso_iff`: the comparison of `𝟙 X ⊗ 𝟙 Y` with the identity
  is determined by the tensorator.
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory Pseudofunctor.StrongTrans
open StatementNotions.CentralTransformation (appIso)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M) {B : Type u₁}
  [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- The tensor product of two transformations: their product, followed by `⊗`. -/
def tensorTransformation {F G : B ⥤ᵖ M} {F' G' : B' ⥤ᵖ M} (σ : F ⟶ G) (σ' : F' ⟶ G') :
    (F.prod F').comp S.tensor ⟶ (G.prod G').comp S.tensor :=
  postWhisker (prodTransformation σ σ') S.tensor

/-- The naturality cells of the tensor product of two transformations are the cells `tensorNat` of
their naturality cells. -/
theorem tensorTransformation_naturality {F G : B ⥤ᵖ M} {F' G' : B' ⥤ᵖ M} (σ : F ⟶ G)
    (σ' : F' ⟶ G') {a b : B} (f : a ⟶ b) {a' b' : B'} (f' : a' ⟶ b') :
    (tensorTransformation S σ σ').naturality (f ×ₘ f') =
      S.tensorNat (σ.naturality f) (σ'.naturality f') :=
  rfl

/-- **The tensor product of two pentagon-shaped modifications**, with the components
`tensorIso3`. -/
def tensorModification {F₀ F₁ F₂ F₃ F₄ : B ⥤ᵖ M} {G₀ G₁ G₂ G₃ G₄ : B' ⥤ᵖ M} {σ₁ : F₀ ⟶ F₁}
    {σ₂ : F₁ ⟶ F₂} {σ₃ : F₂ ⟶ F₃} {τ₁ : F₀ ⟶ F₄} {τ₂ : F₄ ⟶ F₃} {σ₁' : G₀ ⟶ G₁} {σ₂' : G₁ ⟶ G₂}
    {σ₃' : G₂ ⟶ G₃} {τ₁' : G₀ ⟶ G₄} {τ₂' : G₄ ⟶ G₃} (Γ : σ₁ ≫ σ₂ ≫ σ₃ ≅ τ₁ ≫ τ₂)
    (Δ : σ₁' ≫ σ₂' ≫ σ₃' ≅ τ₁' ≫ τ₂') :
    tensorTransformation S σ₁ σ₁' ≫ tensorTransformation S σ₂ σ₂' ≫ tensorTransformation S σ₃ σ₃' ≅
      tensorTransformation S τ₁ τ₁' ≫ tensorTransformation S τ₂ τ₂' :=
  isoMk (fun X => S.tensorIso3 (appIso Γ X.1) (appIso Δ X.2)) fun f =>
    (SquareComm.whiskerLeft _ (S.tensorator_squareComm _ _ _ _)).comp <|
      (S.tensorator_squareComm _ _ _ _).comp <|
        (S.tensorNat_squareComm (Γ.hom.as.naturality f.1) (Δ.hom.as.naturality f.2)).comp <|
          SquareComm.inv _ _ (S.tensorator_squareComm _ _ _ _)

section Associahedron

variable (M) in
/-- The comparison of the composites of three and of two identity transformations. -/
def identityComparison : 𝟙 (Pseudofunctor.id M) ≫ 𝟙 (Pseudofunctor.id M) ≫ 𝟙 (Pseudofunctor.id M) ≅
    𝟙 (Pseudofunctor.id M) ≫ 𝟙 (Pseudofunctor.id M) :=
  whiskerLeftIso _ (λ_ _)

/-- The face `π_{A,B,C,D} ⊗ E` of the associahedron is a component of the tensor product of the
modification `π` with an identity. -/
theorem associahedron_face_left (π : Pentagonator S) (A B C D E : M) :
    appIso (tensorModification S (pentagonatorEquiv S π) (identityComparison M))
        ((((A, B), C), D), E) =
      S.tensorIso3 (π.app A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E))) :=
  rfl

/-- The face `A ⊗ π_{B,C,D,E}` of the associahedron is a component of the tensor product of an
identity with the modification `π`. -/
theorem associahedron_face_right (π : Pentagonator S) (A B C D E : M) :
    appIso (tensorModification S (identityComparison M) (pentagonatorEquiv S π))
        (A, (((B, C), D), E)) =
      S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C D E) :=
  rfl

end Associahedron

/-- **The unit comparison is determined by the tensorator**: an invertible 2-cell
`𝟙 X ⊗ 𝟙 Y ≅ 𝟙 (X ⊗ Y)` is the unit comparison if and only if it satisfies the left unit law of a
homomorphism at the identities. -/
theorem eq_tensorIdIso_iff {X Y : M} (e : S.tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (S.tensorObj X Y)) :
    e = S.tensorIdIso X Y ↔
      e.hom ▷ S.tensorHom (𝟙 X) (𝟙 Y) ≫ (λ_ (S.tensorHom (𝟙 X) (𝟙 Y))).hom =
        (tensorator S.tensor (𝟙 X) (𝟙 X) (𝟙 Y) (𝟙 Y)).hom ≫
          (S.tensorHomIso (λ_ (𝟙 X)) (λ_ (𝟙 Y))).hom := by
  have h : (S.tensorIdIso X Y).hom ▷ S.tensorHom (𝟙 X) (𝟙 Y) ≫
        (λ_ (S.tensorHom (𝟙 X) (𝟙 Y))).hom =
      (tensorator S.tensor (𝟙 X) (𝟙 X) (𝟙 Y) (𝟙 Y)).hom ≫
        (S.tensorHomIso (λ_ (𝟙 X)) (λ_ (𝟙 Y))).hom := by
    have h₁ : (S.tensorHomIso (λ_ (𝟙 X)) (λ_ (𝟙 Y))).hom = _ :=
      S.tensor.map₂_left_unitor (𝟙 X ×ₘ 𝟙 Y : (X, Y) ⟶ (X, Y))
    rw [h₁]
    simp [tensorator, TensorAssociator.tensorIdIso]
  refine ⟨fun he => he ▸ h, fun h' => ?_⟩
  have h₁ := h'.trans h.symm
  rw [cancel_mono] at h₁
  have h₂ : e.hom ▷ 𝟙 _ = (S.tensorIdIso X Y).hom ▷ 𝟙 _ := by
    rw [← cancel_epi (S.tensorHom (𝟙 X) (𝟙 Y) ◁ (S.tensorIdIso X Y).hom), whisker_exchange,
      whisker_exchange, h₁]
  ext
  simpa using h₂

end Checks.MonoidalBicategory
