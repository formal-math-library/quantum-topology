import Canon.CategoryTheory.Monoidal.Fusion.ExactPair

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

section Envelope

variable (k : Type w) [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]

variable {k} in
/-- The second tensor product `⊡` on `P = T ⊠ T^mop` of (7.54): a bifunctor right exact
`k`-linear in each variable with `Hom((X₁ ⊠ Y₁) ⊡ (X₂ ⊠ Y₂), W) ≅ Hom(Y₁, X₂*) ⊗ Hom(X₁ ⊠ Y₂, W)`
naturally in `X₁`, `Y₁`, `X₂`, `Y₂` and `W`, i.e.
`(X₁ ⊠ Y₁) ⊡ (X₂ ⊠ Y₂) = Hom_T(Y₁, X₂*)* · (X₁ ⊠ Y₂)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, unnumbered, formula (7.54);
alternative description in Remark 7.18.2.
Catalogue: qt-con-tensor-product-on-c-c-op-underlying-hopf-bimodules. -/
structure EnvelopingCategory.BoxDot [RightRigidCategory T] (E : EnvelopingCategory k T P) where
  /-- The bifunctor `⊡`. -/
  tensor : P ⥤ P ⥤ P
  tensor_left (X : P) : (tensor.obj X).IsRightExactLinear k
  tensor_right (Y : P) : (tensor.flip.obj Y).IsRightExactLinear k
  /-- The value of `⊡` on pure tensors, through its corepresented functor. -/
  homEquiv (X₁ Y₁ X₂ Y₂ : T) (W : P) :
    ((tensor.obj ((E.tensor.obj X₁).obj Y₁)).obj ((E.tensor.obj X₂).obj Y₂) ⟶ W) ≃ₗ[k]
      TensorProduct k (Y₁ ⟶ X₂ᘁ) ((E.tensor.obj X₁).obj Y₂ ⟶ W)
  homEquiv_naturality (X₁ Y₁ X₂ Y₂ : T) {W W' : P}
      (f : (tensor.obj ((E.tensor.obj X₁).obj Y₁)).obj ((E.tensor.obj X₂).obj Y₂) ⟶ W)
      (g : W ⟶ W') : homEquiv X₁ Y₁ X₂ Y₂ W' (f ≫ g) =
        LinearMap.lTensor _ (Linear.rightComp k _ g) (homEquiv X₁ Y₁ X₂ Y₂ W f)
  /-- Naturality in `X₁`. -/
  homEquiv_naturality_X₁ {X₁ X₁' : T} (a : X₁ ⟶ X₁') (Y₁ X₂ Y₂ : T) (W : P)
      (f : (tensor.obj ((E.tensor.obj X₁').obj Y₁)).obj ((E.tensor.obj X₂).obj Y₂) ⟶ W) :
      homEquiv X₁ Y₁ X₂ Y₂ W
          ((tensor.map ((E.tensor.map a).app Y₁)).app ((E.tensor.obj X₂).obj Y₂) ≫ f) =
        LinearMap.lTensor _ (Linear.leftComp k W ((E.tensor.map a).app Y₂))
          (homEquiv X₁' Y₁ X₂ Y₂ W f)
  /-- Naturality in `Y₁`. -/
  homEquiv_naturality_Y₁ (X₁ : T) {Y₁ Y₁' : T} (b : Y₁ ⟶ Y₁') (X₂ Y₂ : T) (W : P)
      (f : (tensor.obj ((E.tensor.obj X₁).obj Y₁')).obj ((E.tensor.obj X₂).obj Y₂) ⟶ W) :
      homEquiv X₁ Y₁ X₂ Y₂ W
          ((tensor.map ((E.tensor.obj X₁).map b)).app ((E.tensor.obj X₂).obj Y₂) ≫ f) =
        LinearMap.rTensor _ (Linear.leftComp k X₂ᘁ b) (homEquiv X₁ Y₁' X₂ Y₂ W f)
  /-- Naturality in `X₂` (through the dual `aᘁ : X₂'ᘁ ⟶ X₂ᘁ`). -/
  homEquiv_naturality_X₂ (X₁ Y₁ : T) {X₂ X₂' : T} (a : X₂ ⟶ X₂') (Y₂ : T) (W : P)
      (f : (tensor.obj ((E.tensor.obj X₁).obj Y₁)).obj ((E.tensor.obj X₂').obj Y₂) ⟶ W) :
      homEquiv X₁ Y₁ X₂ Y₂ W
          ((tensor.obj ((E.tensor.obj X₁).obj Y₁)).map ((E.tensor.map a).app Y₂) ≫ f) =
        LinearMap.rTensor _ (Linear.rightComp k Y₁ (rightAdjointMate a)) (homEquiv X₁ Y₁ X₂' Y₂ W f)
  /-- Naturality in `Y₂`. -/
  homEquiv_naturality_Y₂ (X₁ Y₁ X₂ : T) {Y₂ Y₂' : T} (b : Y₂ ⟶ Y₂') (W : P)
      (f : (tensor.obj ((E.tensor.obj X₁).obj Y₁)).obj ((E.tensor.obj X₂).obj Y₂') ⟶ W) :
      homEquiv X₁ Y₁ X₂ Y₂ W
          ((tensor.obj ((E.tensor.obj X₁).obj Y₁)).map ((E.tensor.obj X₂).map b) ≫ f) =
        LinearMap.lTensor _ (Linear.leftComp k W ((E.tensor.obj X₁).map b))
          (homEquiv X₁ Y₁ X₂ Y₂' W f)

end Envelope

end CategoryTheory
