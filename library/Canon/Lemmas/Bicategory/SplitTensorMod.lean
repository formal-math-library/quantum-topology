/-
The split form of the tensor modification of monoidal transformation data.
-/
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.Bicategory.SymBicatGeneral

/-!
# The tensor modification `Π` with the type of Fig. 2.7

For monoidal transformation data `θ : H₁ ⇒ H₂`, the cell `splitTensorMod A B` is the component
`Π_{A,B}` (`tensorMod A B`) behind the identification of `(θ_A ⊗ 1) ≫ (1 ⊗ θ_B)` with
`θ_A ⊗ θ_B` by the tensorator and the unitors.

* `TensorAssociator.tensorNat_squareComm`, `TensorAssociator.tensorator_squareComm`: tensors of
  squares and the modification law (`SquareComm`): the tensor of two pairs of 2-cells that
  satisfy it, and the tensorators between pasted tensored squares.
* `MonoidalTransformationData.splitTensorMod_naturality`: the split `Π` is a modification; its
  components are natural in `(A, B)`.
* `core_split_natural`: the identification is natural in the two 1-cells.
* `MonoidalTransformationData.tensor_comm_iff_split`: a family of 2-cells `θ_A ⟶ θ̃_A` is
  compatible with `Π`, `Π̃` (Fig. 2.14) if and only if it is compatible with their split forms.
* `core_split_unit_right`: with an identity second factor, the identification is the unit
  comparison of the tensor.
* `MonoidalTransformationData.splitTensorMod_idMTD`: for the identity transformation data the
  split `Π` consists of unit comparisons only.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- The modification law in a product bicategory holds componentwise. -/
theorem SquareComm.prod {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {v : c ⟶ c'}
    {v' : d ⟶ d'} {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : c ⟶ d} {y' y₂' : c' ⟶ d'}
    {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x₂ ≫ u'} {τ : v ≫ y' ≅ y ≫ v'}
    {τ₂ : v ≫ y₂' ≅ y₂ ≫ v'} {p : x ⟶ x₂} {p' : x' ⟶ x₂'} {q : y ⟶ y₂} {q' : y' ⟶ y₂'}
    (hσ : SquareComm σ σ₂ p p') (hτ : SquareComm τ τ₂ q q') :
    SquareComm (u := (u ×ₘ v : (a, c) ⟶ (a', c'))) (v := (u' ×ₘ v' : (b, d) ⟶ (b', d')))
      (x := (x ×ₘ y : (a, c) ⟶ (b, d))) (y := (x₂ ×ₘ y₂ : (a, c) ⟶ (b, d)))
      (x' := (x' ×ₘ y' : (a', c') ⟶ (b', d'))) (y' := (x₂' ×ₘ y₂' : (a', c') ⟶ (b', d')))
      (Iso.prod σ τ) (Iso.prod σ₂ τ₂) (p ×ₘ q) (p' ×ₘ q') :=
  Prod.ext hσ hτ

variable (S : TensorAssociator M)

/-- The tensor of two pairs of 2-cells that satisfy the modification law satisfies it for the
tensors of the squares. -/
theorem TensorAssociator.tensorNat_squareComm {a b a' b' c d c' d' : M} {u : a ⟶ a'}
    {u' : b ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : c ⟶ d}
    {y' y₂' : c' ⟶ d'} {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x₂ ≫ u'} {τ : v ≫ y' ≅ y ≫ v'}
    {τ₂ : v ≫ y₂' ≅ y₂ ≫ v'} {p : x ⟶ x₂} {p' : x' ⟶ x₂'} {q : y ⟶ y₂} {q' : y' ⟶ y₂'}
    (hσ : SquareComm σ σ₂ p p') (hτ : SquareComm τ τ₂ q q') :
    SquareComm (S.tensorNat σ τ) (S.tensorNat σ₂ τ₂) (S.tensor.map₂ (p ×ₘ q))
      (S.tensor.map₂ (p' ×ₘ q')) :=
  SquareComm.map S.tensor (SquareComm.prod hσ hτ)

/-- The tensorators satisfy the modification law, from the pasting of two tensored squares to
the tensor of the pasted squares. -/
theorem TensorAssociator.tensorator_squareComm {a b e a' b' e' c d k c' d' k' : M} {u : a ⟶ a'}
    {u₁ : b ⟶ b'} {u₂ : e ⟶ e'} {v : c ⟶ c'} {v₁ : d ⟶ d'} {v₂ : k ⟶ k'} {x₁ : a ⟶ b}
    {x₂ : b ⟶ e} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ e'} {y₁ : c ⟶ d} {y₂ : d ⟶ k} {y₁' : c' ⟶ d'}
    {y₂' : d' ⟶ k'} (σ₁ : u ≫ x₁' ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ x₂' ≅ x₂ ≫ u₂)
    (τ₁ : v ≫ y₁' ≅ y₁ ≫ v₁) (τ₂ : v₁ ≫ y₂' ≅ y₂ ≫ v₂) :
    SquareComm (pasteNat (S.tensorNat σ₁ τ₁) (S.tensorNat σ₂ τ₂))
      (S.tensorNat (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂)) (tensorator S.tensor x₁ x₂ y₁ y₂).hom
      (tensorator S.tensor x₁' x₂' y₁' y₂').hom :=
  SquareComm.inv _ _ (SquareComm.mapComp_hom S.tensor (a := (a, c)) (b := (b, d))
    (a' := (a', c')) (b' := (b', d')) (b₁ := (e, k)) (b₁' := (e', k')) (u := u ×ₘ v)
    (v := u₁ ×ₘ v₁) (w := u₂ ×ₘ v₂) (x := x₁ ×ₘ y₁) (x' := x₁' ×ₘ y₁') (y := x₂ ×ₘ y₂)
    (y' := x₂' ×ₘ y₂') (Iso.prod σ₁ τ₁) (Iso.prod σ₂ τ₂))

variable {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {S : TensorAssociator M}
  {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ : MonoidalHomomorphismData U U'}

/-- The modification law of the split `Π`: the components `splitTensorMod A B` are natural in
`(A, B)`, for the pasted naturality squares of `(θ_A ⊗ 1) ≫ (1 ⊗ θ_B) ≫ χ̄_{A,B}`. -/
theorem MonoidalTransformationData.splitTensorMod_naturality
    (θ : MonoidalTransformationData H₁ H₂) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (H₁.map f) (H₁.map g) ◁ (θ.splitTensorMod A' B').hom ≫
        (pasteNat (tensorComparisonNat H₁.χ.hom f g) (θ.naturality (S.tensorHom f g))).hom =
      (pasteNat (S'.tensorNat (θ.naturality f) (idNat (H₁.map g)))
          (pasteNat (S'.tensorNat (idNat (H₂.map f)) (θ.naturality g))
            (tensorComparisonNat H₂.χ.hom f g))).hom ≫
        (θ.splitTensorMod A B).hom ▷ H₂.map (S.tensorHom f g) :=
  (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
      (S'.tensorNat_squareComm (SquareComm.rightUnitor_hom _) (SquareComm.leftUnitor_hom _)))
      _).comp (θ.tensorMod_naturality f g)

/-- The identification of `(x ⊗ 1) ≫ (1 ⊗ y)` with `x ⊗ y` by the tensorator and the unitors is
natural in `x` and `y`. -/
theorem core_split_natural (T : M × M ⥤ᵖ M) {a a' b b' : M} {x x' : a ⟶ a'} {y y' : b ⟶ b'}
    (p : x ⟶ x') (q : y ⟶ y') :
    T.map₂ (p ×ₘ 𝟙 (𝟙 b)) ▷ T.map (𝟙 a' ×ₘ y) ≫ T.map (x' ×ₘ 𝟙 b) ◁ T.map₂ (𝟙 (𝟙 a') ×ₘ q) ≫
        (tensorator T x' (𝟙 a') (𝟙 b) y').hom ≫ T.map₂ ((ρ_ x').hom ×ₘ (λ_ y').hom) =
      (tensorator T x (𝟙 a') (𝟙 b) y).hom ≫ T.map₂ ((ρ_ x).hom ×ₘ (λ_ y).hom) ≫
        T.map₂ (p ×ₘ q) := by
  have h₁ := T.map₂_whisker_right (show (x ×ₘ 𝟙 b : (a, b) ⟶ (a', b)) ⟶ x' ×ₘ 𝟙 b from
    p ×ₘ 𝟙 (𝟙 b)) (𝟙 a' ×ₘ y : (a', b) ⟶ (a', b'))
  have h₂ := T.map₂_whisker_left (x' ×ₘ 𝟙 b : (a, b) ⟶ (a', b))
    (show (𝟙 a' ×ₘ y : (a', b) ⟶ (a', b')) ⟶ 𝟙 a' ×ₘ y' from 𝟙 (𝟙 a') ×ₘ q)
  have h₃ : (show (x ×ₘ 𝟙 b : (a, b) ⟶ (a', b)) ⟶ x' ×ₘ 𝟙 b from p ×ₘ 𝟙 (𝟙 b)) ▷
        (𝟙 a' ×ₘ y : (a', b) ⟶ (a', b')) ≫
      (x' ×ₘ 𝟙 b : (a, b) ⟶ (a', b)) ◁
        (show (𝟙 a' ×ₘ y : (a', b) ⟶ (a', b')) ⟶ 𝟙 a' ×ₘ y' from 𝟙 (𝟙 a') ×ₘ q) ≫
      ((ρ_ x').hom ×ₘ (λ_ y').hom) = ((ρ_ x).hom ×ₘ (λ_ y).hom) ≫ (p ×ₘ q) :=
    Prod.ext (by simp) (by simp)
  rw [← T.map₂_comp, ← h₃, T.map₂_comp, T.map₂_comp, h₁, h₂]
  simp [tensorator]

/-- Over plain cells of a bicategory: 2-cells `P`, `Q` of the two factors of a split 1-cell
and a 2-cell `μ` of the unsplit one that commute with the identifications `j`, `j'` carry the
split cell `ψ` to `μ ▷ χ ≫ ψ` behind the identification. -/
theorem core_split_comm {C : Type*} [Bicategory C] {a b c d : C} {x₁ x₁' : a ⟶ b}
    {x₂ x₂' : b ⟶ c} {t t' : a ⟶ c} {χ : c ⟶ d} {w : a ⟶ d} (P : x₁ ⟶ x₁') (Q : x₂ ⟶ x₂')
    (j : x₁ ≫ x₂ ≅ t) (j' : x₁' ≫ x₂' ≅ t') (μ : t ⟶ t') (ψ : t' ≫ χ ≅ w)
    (hj : P ▷ x₂ ≫ x₁' ◁ Q ≫ j'.hom = j.hom ≫ μ) :
    P ▷ (x₂ ≫ χ) ≫ x₁' ◁ Q ▷ χ ≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso j' χ ≪≫ ψ).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso j χ).hom ≫ μ ▷ χ ≫ ψ.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ _ _ _).inv ≫ (P ▷ x₂ ≫ x₁' ◁ Q ≫ j'.hom) ▷ χ ≫ ψ.hom := by bicategory
    _ = _ := by rw [hj]; bicategory

/-- The condition of Fig. 2.14 in the drawing of Fig. 2.7: a family of 2-cells
`m_A : θ_A ⟶ θ̃_A` is compatible with the tensor modifications `Π`, `Π̃` of `θ`, `θ̃` if and
only if it is compatible with their split forms, `m_A ⊗ 1` and `1 ⊗ m_B` taking the place of
`m_A ⊗ m_B`. -/
theorem MonoidalTransformationData.tensor_comm_iff_split
    (θ θ' : MonoidalTransformationData H₁ H₂) (m : ∀ A : M, θ.app A ⟶ θ'.app A) (A B : M) :
    (S'.tensor.map₂ (m A ×ₘ m B) ▷ H₂.χ.hom.app (A, B) ≫ (θ'.tensorMod A B).hom =
        (θ.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ m (S.tensorObj A B)) ↔
      S'.tensor.map₂ (m A ×ₘ 𝟙 (𝟙 (H₁.obj B))) ▷
            (S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B) ≫ H₂.χ.hom.app (A, B)) ≫
          S'.tensorHom (θ'.app A) (𝟙 (H₁.obj B)) ◁
            S'.tensor.map₂ (𝟙 (𝟙 (H₂.obj A)) ×ₘ m B) ▷ H₂.χ.hom.app (A, B) ≫
          (θ'.splitTensorMod A B).hom =
        (θ.splitTensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ m (S.tensorObj A B) := by
  have key : S'.tensor.map₂ (m A ×ₘ 𝟙 (𝟙 (H₁.obj B))) ▷
            (S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B) ≫ H₂.χ.hom.app (A, B)) ≫
          S'.tensorHom (θ'.app A) (𝟙 (H₁.obj B)) ◁
            S'.tensor.map₂ (𝟙 (𝟙 (H₂.obj A)) ×ₘ m B) ▷ H₂.χ.hom.app (A, B) ≫
          (θ'.splitTensorMod A B).hom =
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator S'.tensor (θ.app A) (𝟙 (H₂.obj A))
          (𝟙 (H₁.obj B)) (θ.app B) ≪≫ S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app B)))
          (H₂.χ.hom.app (A, B))).hom ≫ S'.tensor.map₂ (m A ×ₘ m B) ▷ H₂.χ.hom.app (A, B) ≫
          (θ'.tensorMod A B).hom :=
    core_split_comm _ _ _ _ _ _
      ((core_split_natural S'.tensor (m A) (m B)).trans (Category.assoc _ _ _).symm)
  have hs : (θ.splitTensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ m (S.tensorObj A B) =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator S'.tensor (θ.app A) (𝟙 (H₂.obj A))
        (𝟙 (H₁.obj B)) (θ.app B) ≪≫ S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app B)))
        (H₂.χ.hom.app (A, B))).hom ≫ (θ.tensorMod A B).hom ≫
        H₁.χ.hom.app (A, B) ◁ m (S.tensorObj A B) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (Category.assoc _ _ _).symm)
  constructor
  · intro h
    exact key.trans ((congrArg (_ ≫ ·) h).trans hs.symm)
  · intro h
    exact (Iso.cancel_iso_hom_left _ _ _).mp ((key.symm.trans h).trans hs)

/-- With an identity second factor, the identification of `(x ⊗ 1) ≫ (1 ⊗ 1)` with `x ⊗ 1` by
the tensorator and the unitors is the unit comparison of the tensor. -/
theorem core_split_unit_right (T : M × M ⥤ᵖ M) {a a' : M} (x : a ⟶ a') (b : M) :
    (tensorator T x (𝟙 a') (𝟙 b) (𝟙 b)).hom ≫ T.map₂ ((ρ_ x).hom ×ₘ (λ_ (𝟙 b)).hom) =
      T.map (x ×ₘ 𝟙 b) ◁ (T.mapId (a', b)).hom ≫ (ρ_ (T.map (x ×ₘ 𝟙 b))).hom := by
  have h := T.map₂_right_unitor (x ×ₘ 𝟙 b : (a, b) ⟶ (a', b))
  rw [unitors_equal]
  show (T.mapComp _ _).inv ≫ T.map₂ (ρ_ (x ×ₘ 𝟙 b : (a, b) ⟶ (a', b))).hom = _
  rw [h, Iso.inv_hom_id_assoc]

/-- For the identity transformation data the split `Π` consists of unit comparisons only: each
of the two factors `1 ⊗ 1` is replaced by an identity, one after the other. -/
theorem MonoidalTransformationData.splitTensorMod_idMTD (H : MonoidalHomomorphismData U U')
    (A B : M) :
    ((SymBicatGeneral.idMTD H).splitTensorMod A B).hom =
      S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B)) ◁
          ((S'.tensorIdIso (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (A, B) ≫ (λ_ _).hom) ≫
        (S'.tensorIdIso (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (A, B) ≫ (λ_ _).hom ≫
        (ρ_ _).inv := by
  have h := core_split_unit_right S'.tensor (𝟙 (H.obj A)) (H.obj B)
  show (α_ _ _ _).inv ≫ ((tensorator S'.tensor (𝟙 (H.obj A)) (𝟙 (H.obj A)) (𝟙 (H.obj B))
      (𝟙 (H.obj B))).hom ≫ S'.tensor.map₂ ((ρ_ (𝟙 (H.obj A))).hom ×ₘ (λ_ (𝟙 (H.obj B))).hom)) ▷
      H.χ.hom.app (A, B) ≫ (S'.tensorIdIso (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (A, B) ≫
      (λ_ _).hom ≫ (ρ_ _).inv = _
  rw [h]
  simp only [TensorAssociator.tensorIdIso]
  bicategory

end CategoryTheory.Bicategory
