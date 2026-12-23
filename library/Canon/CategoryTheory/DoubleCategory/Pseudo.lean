import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

structure PseudoDoubleCategory (C : Type u) [Category.{v} C] where
  Hor : C → C → Type w
  Sq : ∀ {a b c d : C}, Hor a b → Hor c d → Type w
  left : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d}, Sq M N → (a ⟶ c)
  right : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d}, Sq M N → (b ⟶ d)
  vid : ∀ {a b : C} (M : Hor a b), Sq M M
  vcomp : ∀ {a b c d e f : C} {M : Hor a b} {N : Hor c d} {P : Hor e f}, Sq M N → Sq N P → Sq M P
  left_vid : ∀ {a b : C} (M : Hor a b), left (vid M) = 𝟙 a
  right_vid : ∀ {a b : C} (M : Hor a b), right (vid M) = 𝟙 b
  left_vcomp : ∀ {a b c d e f : C} {M : Hor a b} {N : Hor c d} {P : Hor e f} (φ : Sq M N)
    (ψ : Sq N P), left (vcomp φ ψ) = left φ ≫ left ψ
  right_vcomp : ∀ {a b c d e f : C} {M : Hor a b} {N : Hor c d} {P : Hor e f} (φ : Sq M N)
    (ψ : Sq N P), right (vcomp φ ψ) = right φ ≫ right ψ
  vid_vcomp : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d} (φ : Sq M N), vcomp (vid M) φ = φ
  vcomp_vid : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d} (φ : Sq M N), vcomp φ (vid N) = φ
  vcomp_assoc : ∀ {a b c d e f g h : C} {M : Hor a b} {N : Hor c d} {P : Hor e f} {Q : Hor g h}
    (φ : Sq M N) (ψ : Sq N P) (χ : Sq P Q), vcomp (vcomp φ ψ) χ = vcomp φ (vcomp ψ χ)
  hId : ∀ a : C, Hor a a
  hIdSq : ∀ {a b : C}, (a ⟶ b) → Sq (hId a) (hId b)
  left_hIdSq : ∀ {a b : C} (f : a ⟶ b), left (hIdSq f) = f
  right_hIdSq : ∀ {a b : C} (f : a ⟶ b), right (hIdSq f) = f
  hIdSq_id : ∀ a : C, hIdSq (𝟙 a) = vid (hId a)
  hIdSq_comp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), hIdSq (f ≫ g) = vcomp (hIdSq f) (hIdSq g)
  hComp : ∀ {a b c : C}, Hor b c → Hor a b → Hor a c
  hCompSq : ∀ {a b c a' b' c' : C} {M : Hor b c} {M' : Hor b' c'} {N : Hor a b} {N' : Hor a' b'}
    (φ : Sq M M') (ψ : Sq N N'), left φ = right ψ → Sq (hComp M N) (hComp M' N')
  left_hCompSq : ∀ {a b c a' b' c' : C} {M : Hor b c} {M' : Hor b' c'} {N : Hor a b}
    {N' : Hor a' b'} (φ : Sq M M') (ψ : Sq N N') (h : left φ = right ψ),
    left (hCompSq φ ψ h) = left ψ
  right_hCompSq : ∀ {a b c a' b' c' : C} {M : Hor b c} {M' : Hor b' c'} {N : Hor a b}
    {N' : Hor a' b'} (φ : Sq M M') (ψ : Sq N N') (h : left φ = right ψ),
    right (hCompSq φ ψ h) = right φ
  hCompSq_vid : ∀ {a b c : C} (M : Hor b c) (N : Hor a b),
    hCompSq (vid M) (vid N) (by rw [left_vid, right_vid]) = vid (hComp M N)
  hCompSq_vcomp : ∀ {a b c a' b' c' a'' b'' c'' : C} {M : Hor b c} {M' : Hor b' c'}
    {M'' : Hor b'' c''} {N : Hor a b} {N' : Hor a' b'} {N'' : Hor a'' b''} (φ : Sq M M')
    (φ' : Sq M' M'') (ψ : Sq N N') (ψ' : Sq N' N'') (h : left φ = right ψ)
    (h' : left φ' = right ψ'), vcomp (hCompSq φ ψ h) (hCompSq φ' ψ' h') =
      hCompSq (vcomp φ φ') (vcomp ψ ψ') (by rw [left_vcomp, right_vcomp, h, h'])
  hAssoc : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    Sq (hComp (hComp M N) P) (hComp M (hComp N P))
  hAssocInv : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    Sq (hComp M (hComp N P)) (hComp (hComp M N) P)
  left_hAssoc : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    left (hAssoc M N P) = 𝟙 a
  right_hAssoc : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    right (hAssoc M N P) = 𝟙 d
  left_hAssocInv : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    left (hAssocInv M N P) = 𝟙 a
  right_hAssocInv : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    right (hAssocInv M N P) = 𝟙 d
  hAssoc_hAssocInv : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    vcomp (hAssoc M N P) (hAssocInv M N P) = vid _
  hAssocInv_hAssoc : ∀ {a b c d : C} (M : Hor c d) (N : Hor b c) (P : Hor a b),
    vcomp (hAssocInv M N P) (hAssoc M N P) = vid _
  hAssoc_naturality : ∀ {a b c d a' b' c' d' : C} {M : Hor c d} {M' : Hor c' d'} {N : Hor b c}
    {N' : Hor b' c'} {P : Hor a b} {P' : Hor a' b'} (φ : Sq M M') (ψ : Sq N N') (χ : Sq P P')
    (h₁ : left φ = right ψ) (h₂ : left ψ = right χ),
    vcomp (hCompSq (hCompSq φ ψ h₁) χ (by rw [left_hCompSq, h₂])) (hAssoc M' N' P') =
      vcomp (hAssoc M N P) (hCompSq φ (hCompSq ψ χ h₂) (by rw [right_hCompSq, h₁]))
  hLeftUnitor : ∀ {a b : C} (M : Hor a b), Sq (hComp (hId b) M) M
  hLeftUnitorInv : ∀ {a b : C} (M : Hor a b), Sq M (hComp (hId b) M)
  left_hLeftUnitor : ∀ {a b : C} (M : Hor a b), left (hLeftUnitor M) = 𝟙 a
  right_hLeftUnitor : ∀ {a b : C} (M : Hor a b), right (hLeftUnitor M) = 𝟙 b
  left_hLeftUnitorInv : ∀ {a b : C} (M : Hor a b), left (hLeftUnitorInv M) = 𝟙 a
  right_hLeftUnitorInv : ∀ {a b : C} (M : Hor a b), right (hLeftUnitorInv M) = 𝟙 b
  hLeftUnitor_hLeftUnitorInv : ∀ {a b : C} (M : Hor a b),
    vcomp (hLeftUnitor M) (hLeftUnitorInv M) = vid _
  hLeftUnitorInv_hLeftUnitor : ∀ {a b : C} (M : Hor a b),
    vcomp (hLeftUnitorInv M) (hLeftUnitor M) = vid M
  hLeftUnitor_naturality : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d} (φ : Sq M N),
    vcomp (hCompSq (hIdSq (right φ)) φ (left_hIdSq _)) (hLeftUnitor N) = vcomp (hLeftUnitor M) φ
  hRightUnitor : ∀ {a b : C} (M : Hor a b), Sq (hComp M (hId a)) M
  hRightUnitorInv : ∀ {a b : C} (M : Hor a b), Sq M (hComp M (hId a))
  left_hRightUnitor : ∀ {a b : C} (M : Hor a b), left (hRightUnitor M) = 𝟙 a
  right_hRightUnitor : ∀ {a b : C} (M : Hor a b), right (hRightUnitor M) = 𝟙 b
  left_hRightUnitorInv : ∀ {a b : C} (M : Hor a b), left (hRightUnitorInv M) = 𝟙 a
  right_hRightUnitorInv : ∀ {a b : C} (M : Hor a b), right (hRightUnitorInv M) = 𝟙 b
  hRightUnitor_hRightUnitorInv : ∀ {a b : C} (M : Hor a b),
    vcomp (hRightUnitor M) (hRightUnitorInv M) = vid _
  hRightUnitorInv_hRightUnitor : ∀ {a b : C} (M : Hor a b),
    vcomp (hRightUnitorInv M) (hRightUnitor M) = vid M
  hRightUnitor_naturality : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d} (φ : Sq M N),
    vcomp (hCompSq φ (hIdSq (left φ)) (right_hIdSq _).symm) (hRightUnitor N) =
      vcomp (hRightUnitor M) φ
  pentagon : ∀ {a b c d e : C} (M : Hor d e) (N : Hor c d) (P : Hor b c) (Q : Hor a b),
    vcomp (hCompSq (vid M) (hAssocInv N P Q) (by rw [left_vid, right_hAssocInv]))
      (vcomp (hAssocInv M (hComp N P) Q)
        (hCompSq (hAssocInv M N P) (vid Q) (by rw [left_hAssocInv, right_vid]))) =
      vcomp (hAssocInv M N (hComp P Q)) (hAssocInv (hComp M N) P Q)
  triangle : ∀ {a b c : C} (M : Hor b c) (N : Hor a b),
    vcomp (hAssocInv M (hId b) N)
        (hCompSq (hRightUnitor M) (vid N) (by rw [left_hRightUnitor, right_vid])) =
      hCompSq (vid M) (hLeftUnitor N) (by rw [left_vid, right_hLeftUnitor])

structure SymmetricMonoidalPseudoDoubleCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] extends PseudoDoubleCategory.{w} C where
  tensorHor : ∀ {a b c d : C}, Hor a b → Hor c d → Hor (a ⊗ c) (b ⊗ d)
  tensorSq : ∀ {a b c d a' b' c' d' : C} {M : Hor a b} {N : Hor c d} {M' : Hor a' b'}
    {N' : Hor c' d'}, Sq M N → Sq M' N' → Sq (tensorHor M M') (tensorHor N N')
  left_tensorSq : ∀ {a b c d a' b' c' d' : C} {M : Hor a b} {N : Hor c d} {M' : Hor a' b'}
    {N' : Hor c' d'} (φ : Sq M N) (ψ : Sq M' N'), left (tensorSq φ ψ) = left φ ⊗ₘ left ψ
  right_tensorSq : ∀ {a b c d a' b' c' d' : C} {M : Hor a b} {N : Hor c d} {M' : Hor a' b'}
    {N' : Hor c' d'} (φ : Sq M N) (ψ : Sq M' N'), right (tensorSq φ ψ) = right φ ⊗ₘ right ψ
  tensorSq_vid : ∀ {a b c d : C} (M : Hor a b) (N : Hor c d),
    tensorSq (vid M) (vid N) = vid (tensorHor M N)
  tensorSq_vcomp : ∀ {a b c d e f a' b' c' d' e' f' : C} {M : Hor a b} {N : Hor c d}
    {P : Hor e f} {M' : Hor a' b'} {N' : Hor c' d'} {P' : Hor e' f'} (φ : Sq M N) (φ' : Sq N P)
    (ψ : Sq M' N') (ψ' : Sq N' P'),
    tensorSq (vcomp φ φ') (vcomp ψ ψ') = vcomp (tensorSq φ ψ) (tensorSq φ' ψ')
  tensorAssoc : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    Sq (tensorHor (tensorHor M N) P) (tensorHor M (tensorHor N P))
  tensorAssocInv : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    Sq (tensorHor M (tensorHor N P)) (tensorHor (tensorHor M N) P)
  left_tensorAssoc : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    left (tensorAssoc M N P) = (α_ a c e).hom
  right_tensorAssoc : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    right (tensorAssoc M N P) = (α_ b d f).hom
  tensorAssoc_tensorAssocInv : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    vcomp (tensorAssoc M N P) (tensorAssocInv M N P) = vid _
  tensorAssocInv_tensorAssoc : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    vcomp (tensorAssocInv M N P) (tensorAssoc M N P) = vid _
  tensorAssoc_naturality : ∀ {a b c d e f a' b' c' d' e' f' : C} {M : Hor a b} {M' : Hor a' b'}
    {N : Hor c d} {N' : Hor c' d'} {P : Hor e f} {P' : Hor e' f'} (φ : Sq M M') (ψ : Sq N N')
    (χ : Sq P P'), vcomp (tensorSq (tensorSq φ ψ) χ) (tensorAssoc M' N' P') =
      vcomp (tensorAssoc M N P) (tensorSq φ (tensorSq ψ χ))
  tensor_pentagon : ∀ {a b c d e f g h : C} (M : Hor a b) (N : Hor c d) (P : Hor e f)
    (Q : Hor g h), vcomp (tensorSq (tensorAssoc M N P) (vid Q))
      (vcomp (tensorAssoc M (tensorHor N P) Q) (tensorSq (vid M) (tensorAssoc N P Q))) =
      vcomp (tensorAssoc (tensorHor M N) P Q) (tensorAssoc M N (tensorHor P Q))
  tensorLeftUnitor : ∀ {a b : C} (M : Hor a b), Sq (tensorHor (hId (𝟙_ C)) M) M
  tensorLeftUnitorInv : ∀ {a b : C} (M : Hor a b), Sq M (tensorHor (hId (𝟙_ C)) M)
  left_tensorLeftUnitor : ∀ {a b : C} (M : Hor a b), left (tensorLeftUnitor M) = (λ_ a).hom
  right_tensorLeftUnitor : ∀ {a b : C} (M : Hor a b), right (tensorLeftUnitor M) = (λ_ b).hom
  tensorLeftUnitor_inv : ∀ {a b : C} (M : Hor a b),
    vcomp (tensorLeftUnitor M) (tensorLeftUnitorInv M) = vid _
  tensorLeftUnitorInv_hom : ∀ {a b : C} (M : Hor a b),
    vcomp (tensorLeftUnitorInv M) (tensorLeftUnitor M) = vid M
  tensorLeftUnitor_naturality : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d} (φ : Sq M N),
    vcomp (tensorSq (vid (hId (𝟙_ C))) φ) (tensorLeftUnitor N) = vcomp (tensorLeftUnitor M) φ
  tensorRightUnitor : ∀ {a b : C} (M : Hor a b), Sq (tensorHor M (hId (𝟙_ C))) M
  tensorRightUnitorInv : ∀ {a b : C} (M : Hor a b), Sq M (tensorHor M (hId (𝟙_ C)))
  left_tensorRightUnitor : ∀ {a b : C} (M : Hor a b), left (tensorRightUnitor M) = (ρ_ a).hom
  right_tensorRightUnitor : ∀ {a b : C} (M : Hor a b), right (tensorRightUnitor M) = (ρ_ b).hom
  tensorRightUnitor_inv : ∀ {a b : C} (M : Hor a b),
    vcomp (tensorRightUnitor M) (tensorRightUnitorInv M) = vid _
  tensorRightUnitorInv_hom : ∀ {a b : C} (M : Hor a b),
    vcomp (tensorRightUnitorInv M) (tensorRightUnitor M) = vid M
  tensorRightUnitor_naturality : ∀ {a b c d : C} {M : Hor a b} {N : Hor c d} (φ : Sq M N),
    vcomp (tensorSq φ (vid (hId (𝟙_ C)))) (tensorRightUnitor N) = vcomp (tensorRightUnitor M) φ
  tensor_triangle : ∀ {a b c d : C} (M : Hor a b) (N : Hor c d),
    vcomp (tensorAssoc M (hId (𝟙_ C)) N) (tensorSq (vid M) (tensorLeftUnitor N)) =
      tensorSq (tensorRightUnitor M) (vid N)
  braid : ∀ {a b c d : C} (M : Hor a b) (N : Hor c d), Sq (tensorHor M N) (tensorHor N M)
  left_braid : ∀ {a b c d : C} (M : Hor a b) (N : Hor c d), left (braid M N) = (β_ a c).hom
  right_braid : ∀ {a b c d : C} (M : Hor a b) (N : Hor c d), right (braid M N) = (β_ b d).hom
  braid_naturality : ∀ {a b c d a' b' c' d' : C} {M : Hor a b} {M' : Hor a' b'} {N : Hor c d}
    {N' : Hor c' d'} (φ : Sq M M') (ψ : Sq N N'),
    vcomp (tensorSq φ ψ) (braid M' N') = vcomp (braid M N) (tensorSq ψ φ)
  braid_hexagon : ∀ {a b c d e f : C} (M : Hor a b) (N : Hor c d) (P : Hor e f),
    vcomp (tensorAssoc M N P) (vcomp (braid M (tensorHor N P)) (tensorAssoc N P M)) =
      vcomp (tensorSq (braid M N) (vid P))
        (vcomp (tensorAssoc N M P) (tensorSq (vid N) (braid M P)))
  braid_braid : ∀ {a b c d : C} (M : Hor a b) (N : Hor c d),
    vcomp (braid M N) (braid N M) = vid (tensorHor M N)
  hIdTensor : ∀ a b : C, Sq (tensorHor (hId a) (hId b)) (hId (a ⊗ b))
  hIdTensorInv : ∀ a b : C, Sq (hId (a ⊗ b)) (tensorHor (hId a) (hId b))
  left_hIdTensor : ∀ a b : C, left (hIdTensor a b) = 𝟙 (a ⊗ b)
  right_hIdTensor : ∀ a b : C, right (hIdTensor a b) = 𝟙 (a ⊗ b)
  hIdTensor_inv : ∀ a b : C, vcomp (hIdTensor a b) (hIdTensorInv a b) = vid _
  hIdTensorInv_hom : ∀ a b : C, vcomp (hIdTensorInv a b) (hIdTensor a b) = vid _
  hIdTensor_naturality : ∀ {a b a' b' : C} (f : a ⟶ a') (g : b ⟶ b'),
    vcomp (tensorSq (hIdSq f) (hIdSq g)) (hIdTensor a' b') =
      vcomp (hIdTensor a b) (hIdSq (f ⊗ₘ g))
  hIdTensor_assoc : ∀ a b c : C,
    vcomp (tensorSq (hIdTensor a b) (vid (hId c)))
        (vcomp (hIdTensor (a ⊗ b) c) (hIdSq (α_ a b c).hom)) =
      vcomp (tensorAssoc (hId a) (hId b) (hId c))
        (vcomp (tensorSq (vid (hId a)) (hIdTensor b c)) (hIdTensor a (b ⊗ c)))
  hIdTensor_leftUnitor : ∀ a : C,
    vcomp (hIdTensor (𝟙_ C) a) (hIdSq (λ_ a).hom) = tensorLeftUnitor (hId a)
  hIdTensor_rightUnitor : ∀ a : C,
    vcomp (hIdTensor a (𝟙_ C)) (hIdSq (ρ_ a).hom) = tensorRightUnitor (hId a)
  hIdTensor_braid : ∀ a b : C,
    vcomp (braid (hId a) (hId b)) (hIdTensor b a) = vcomp (hIdTensor a b) (hIdSq (β_ a b).hom)
  hCompTensor : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'),
    Sq (tensorHor (hComp M N) (hComp M' N')) (hComp (tensorHor M M') (tensorHor N N'))
  hCompTensorInv : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'),
    Sq (hComp (tensorHor M M') (tensorHor N N')) (tensorHor (hComp M N) (hComp M' N'))
  left_hCompTensor : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'), left (hCompTensor M N M' N') = 𝟙 (a ⊗ a')
  right_hCompTensor : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'), right (hCompTensor M N M' N') = 𝟙 (c ⊗ c')
  hCompTensor_inv : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'), vcomp (hCompTensor M N M' N') (hCompTensorInv M N M' N') = vid _
  hCompTensorInv_hom : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'), vcomp (hCompTensorInv M N M' N') (hCompTensor M N M' N') = vid _
  hCompTensor_naturality : ∀ {a b c a₁ b₁ c₁ a' b' c' a₁' b₁' c₁' : C} {M : Hor b c}
    {M₁ : Hor b₁ c₁} {N : Hor a b} {N₁ : Hor a₁ b₁} {M' : Hor b' c'} {M₁' : Hor b₁' c₁'}
    {N' : Hor a' b'} {N₁' : Hor a₁' b₁'} (φ : Sq M M₁) (ψ : Sq N N₁) (φ' : Sq M' M₁')
    (ψ' : Sq N' N₁') (h : left φ = right ψ) (h' : left φ' = right ψ'),
    vcomp (tensorSq (hCompSq φ ψ h) (hCompSq φ' ψ' h')) (hCompTensor M₁ N₁ M₁' N₁') =
      vcomp (hCompTensor M N M' N')
        (hCompSq (tensorSq φ φ') (tensorSq ψ ψ') (by rw [left_tensorSq, right_tensorSq, h, h']))
  hCompTensor_assoc : ∀ {a b c a' b' c' a'' b'' c'' : C} (M : Hor b c) (N : Hor a b)
    (M' : Hor b' c') (N' : Hor a' b') (M'' : Hor b'' c'') (N'' : Hor a'' b''),
    vcomp (tensorSq (hCompTensor M N M' N') (vid (hComp M'' N'')))
      (vcomp (hCompTensor (tensorHor M M') (tensorHor N N') M'' N'')
        (hCompSq (tensorAssoc M M' M'') (tensorAssoc N N' N'')
          (by rw [left_tensorAssoc, right_tensorAssoc]))) =
    vcomp (tensorAssoc (hComp M N) (hComp M' N') (hComp M'' N''))
      (vcomp (tensorSq (vid (hComp M N)) (hCompTensor M' N' M'' N''))
        (hCompTensor M N (tensorHor M' M'') (tensorHor N' N'')))
  hCompUnit : Sq (hId (𝟙_ C)) (hComp (hId (𝟙_ C)) (hId (𝟙_ C)))
  hCompUnitInv : Sq (hComp (hId (𝟙_ C)) (hId (𝟙_ C))) (hId (𝟙_ C))
  left_hCompUnit : left hCompUnit = 𝟙 (𝟙_ C)
  right_hCompUnit : right hCompUnit = 𝟙 (𝟙_ C)
  hCompUnit_inv : vcomp hCompUnit hCompUnitInv = vid _
  hCompUnitInv_hom : vcomp hCompUnitInv hCompUnit = vid _
  hCompTensor_leftUnitor : ∀ {a b c : C} (M : Hor b c) (N : Hor a b),
    vcomp (tensorSq hCompUnit (vid (hComp M N)))
      (vcomp (hCompTensor (hId (𝟙_ C)) (hId (𝟙_ C)) M N)
        (hCompSq (tensorLeftUnitor M) (tensorLeftUnitor N)
          (by rw [left_tensorLeftUnitor, right_tensorLeftUnitor]))) =
      tensorLeftUnitor (hComp M N)
  hCompTensor_rightUnitor : ∀ {a b c : C} (M : Hor b c) (N : Hor a b),
    vcomp (tensorSq (vid (hComp M N)) hCompUnit)
      (vcomp (hCompTensor M N (hId (𝟙_ C)) (hId (𝟙_ C)))
        (hCompSq (tensorRightUnitor M) (tensorRightUnitor N)
          (by rw [left_tensorRightUnitor, right_tensorRightUnitor]))) =
      tensorRightUnitor (hComp M N)
  hCompTensor_braid : ∀ {a b c a' b' c' : C} (M : Hor b c) (N : Hor a b) (M' : Hor b' c')
    (N' : Hor a' b'), vcomp (hCompTensor M N M' N')
      (hCompSq (braid M M') (braid N N') (by rw [left_braid, right_braid])) =
      vcomp (braid (hComp M N) (hComp M' N')) (hCompTensor M' N' M N)
  hAssoc_tensor : ∀ {a b c d a' b' c' d' : C} (M : Hor c d) (N : Hor b c) (P : Hor a b)
    (M' : Hor c' d') (N' : Hor b' c') (P' : Hor a' b'),
    vcomp (hCompTensor (hComp M N) P (hComp M' N') P')
      (vcomp (hCompSq (hCompTensor M N M' N') (vid (tensorHor P P'))
          (by rw [left_hCompTensor, right_vid]))
        (hAssoc (tensorHor M M') (tensorHor N N') (tensorHor P P'))) =
    vcomp (tensorSq (hAssoc M N P) (hAssoc M' N' P'))
      (vcomp (hCompTensor M (hComp N P) M' (hComp N' P'))
        (hCompSq (vid (tensorHor M M')) (hCompTensor N P N' P')
          (by rw [left_vid, right_hCompTensor])))
  hAssoc_unit : vcomp hCompUnit (vcomp (hCompSq hCompUnit (vid (hId (𝟙_ C)))
      (by rw [left_hCompUnit, right_vid])) (hAssoc (hId (𝟙_ C)) (hId (𝟙_ C)) (hId (𝟙_ C)))) =
    vcomp hCompUnit (hCompSq (vid (hId (𝟙_ C))) hCompUnit (by rw [left_vid, right_hCompUnit]))
  hLeftUnitor_tensor : ∀ {a b a' b' : C} (M : Hor a b) (M' : Hor a' b'),
    vcomp (hCompTensor (hId b) M (hId b') M')
      (vcomp (hCompSq (hIdTensor b b') (vid (tensorHor M M'))
          (by rw [left_hIdTensor, right_vid]))
        (hLeftUnitor (tensorHor M M'))) = tensorSq (hLeftUnitor M) (hLeftUnitor M')
  hLeftUnitor_unit : vcomp hCompUnit (hLeftUnitor (hId (𝟙_ C))) = vid (hId (𝟙_ C))
  hRightUnitor_tensor : ∀ {a b a' b' : C} (M : Hor a b) (M' : Hor a' b'),
    vcomp (hCompTensor M (hId a) M' (hId a'))
      (vcomp (hCompSq (vid (tensorHor M M')) (hIdTensor a a')
          (by rw [left_vid, right_hIdTensor]))
        (hRightUnitor (tensorHor M M'))) = tensorSq (hRightUnitor M) (hRightUnitor M')
  hRightUnitor_unit : vcomp hCompUnit (hRightUnitor (hId (𝟙_ C))) = vid (hId (𝟙_ C))

namespace PseudoDoubleCategory

variable {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{w} C)

structure IsGlobular {a b : C} {M N : D.Hor a b} (φ : D.Sq M N) : Prop where
  left_eq : D.left φ = 𝟙 a
  right_eq : D.right φ = 𝟙 b

structure HorizontalBicategory (_D : PseudoDoubleCategory.{w} C) where
  as : C

instance : CategoryStruct.{w} D.HorizontalBicategory where
  Hom a b := D.Hor a.as b.as
  id a := D.hId a.as
  comp f g := D.hComp g f

instance homCategory (a b : D.HorizontalBicategory) : Category.{w} (a ⟶ b) where
  Hom M N := {φ : D.Sq M N // D.IsGlobular φ}
  id M := ⟨D.vid M, D.left_vid M, D.right_vid M⟩
  comp φ ψ := ⟨D.vcomp φ.1 ψ.1, by rw [D.left_vcomp, φ.2.1, ψ.2.1, Category.comp_id],
    by rw [D.right_vcomp, φ.2.2, ψ.2.2, Category.comp_id]⟩
  id_comp φ := Subtype.ext (D.vid_vcomp φ.1)
  comp_id φ := Subtype.ext (D.vcomp_vid φ.1)
  assoc φ ψ χ := Subtype.ext (D.vcomp_assoc φ.1 ψ.1 χ.1)

instance : Bicategory.{w, w} D.HorizontalBicategory where
  homCategory a b := PseudoDoubleCategory.homCategory D a b
  whiskerLeft f _ _ η := Subtype.mk (D.hCompSq η.1 (D.vid f) (by rw [η.2.1, D.right_vid]))
    ⟨by rw [D.left_hCompSq, D.left_vid], by rw [D.right_hCompSq, η.2.2]⟩
  whiskerRight η h := Subtype.mk (D.hCompSq (D.vid h) η.1 (by rw [D.left_vid, η.2.2]))
    ⟨by rw [D.left_hCompSq, η.2.1], by rw [D.right_hCompSq, D.right_vid]⟩
  associator f g h :=
    { hom := Subtype.mk (D.hAssocInv h g f) ⟨D.left_hAssocInv h g f, D.right_hAssocInv h g f⟩
      inv := Subtype.mk (D.hAssoc h g f) ⟨D.left_hAssoc h g f, D.right_hAssoc h g f⟩
      hom_inv_id := Subtype.ext (D.hAssocInv_hAssoc h g f)
      inv_hom_id := Subtype.ext (D.hAssoc_hAssocInv h g f) }
  leftUnitor f :=
    { hom := Subtype.mk (D.hRightUnitor f) ⟨D.left_hRightUnitor f, D.right_hRightUnitor f⟩
      inv := Subtype.mk (D.hRightUnitorInv f) ⟨D.left_hRightUnitorInv f, D.right_hRightUnitorInv f⟩
      hom_inv_id := Subtype.ext (D.hRightUnitor_hRightUnitorInv f)
      inv_hom_id := Subtype.ext (D.hRightUnitorInv_hRightUnitor f) }
  rightUnitor f :=
    { hom := Subtype.mk (D.hLeftUnitor f) ⟨D.left_hLeftUnitor f, D.right_hLeftUnitor f⟩
      inv := Subtype.mk (D.hLeftUnitorInv f) ⟨D.left_hLeftUnitorInv f, D.right_hLeftUnitorInv f⟩
      hom_inv_id := Subtype.ext (D.hLeftUnitor_hLeftUnitorInv f)
      inv_hom_id := Subtype.ext (D.hLeftUnitorInv_hLeftUnitor f) }
  whiskerLeft_id f g := Subtype.ext (D.hCompSq_vid g f)
  whiskerLeft_comp f _ _ _ η θ := Subtype.ext (by
    change D.hCompSq (D.vcomp η.1 θ.1) (D.vid f) _ =
      D.vcomp (D.hCompSq η.1 (D.vid f) _) (D.hCompSq θ.1 (D.vid f) _)
    rw [D.hCompSq_vcomp]; simp only [D.vid_vcomp])
  id_whiskerLeft η := Subtype.ext (by
    change D.hCompSq η.1 (D.vid (D.hId _)) _ =
      D.vcomp (D.hRightUnitor _) (D.vcomp η.1 (D.hRightUnitorInv _))
    have e := D.hRightUnitor_naturality η.1
    simp only [η.2.1, D.hIdSq_id] at e
    rw [← D.vcomp_assoc, ← e, D.vcomp_assoc, D.hRightUnitor_hRightUnitorInv, D.vcomp_vid])
  comp_whiskerLeft f g _ _ η := Subtype.ext (by
    change D.hCompSq η.1 (D.vid (D.hComp g f)) _ = D.vcomp (D.hAssocInv _ g f)
      (D.vcomp (D.hCompSq (D.hCompSq η.1 (D.vid g) _) (D.vid f) _) (D.hAssoc _ g f))
    rw [D.hAssoc_naturality η.1 (D.vid g) (D.vid f) (by rw [η.2.1, D.right_vid])
      (by rw [D.left_vid, D.right_vid])]
    simp only [D.hCompSq_vid]
    rw [← D.vcomp_assoc, D.hAssocInv_hAssoc, D.vid_vcomp])
  id_whiskerRight f g := Subtype.ext (D.hCompSq_vid g f)
  comp_whiskerRight η θ i := Subtype.ext (by
    change D.hCompSq (D.vid i) (D.vcomp η.1 θ.1) _ =
      D.vcomp (D.hCompSq (D.vid i) η.1 _) (D.hCompSq (D.vid i) θ.1 _)
    rw [D.hCompSq_vcomp]; simp only [D.vid_vcomp])
  whiskerRight_id η := Subtype.ext (by
    change D.hCompSq (D.vid (D.hId _)) η.1 _ =
      D.vcomp (D.hLeftUnitor _) (D.vcomp η.1 (D.hLeftUnitorInv _))
    have e := D.hLeftUnitor_naturality η.1
    simp only [η.2.2, D.hIdSq_id] at e
    rw [← D.vcomp_assoc, ← e, D.vcomp_assoc, D.hLeftUnitor_hLeftUnitorInv, D.vcomp_vid])
  whiskerRight_comp η g h := Subtype.ext (by
    change D.hCompSq (D.vid (D.hComp h g)) η.1 _ = D.vcomp (D.hAssoc h g _)
      (D.vcomp (D.hCompSq (D.vid h) (D.hCompSq (D.vid g) η.1 _) _) (D.hAssocInv h g _))
    rw [← D.vcomp_assoc, ← D.hAssoc_naturality (D.vid h) (D.vid g) η.1
      (by rw [D.left_vid, D.right_vid]) (by rw [D.left_vid, η.2.2])]
    simp only [D.hCompSq_vid]
    rw [D.vcomp_assoc, D.hAssoc_hAssocInv, D.vcomp_vid])
  whisker_assoc f _ _ η h := Subtype.ext (by
    change D.hCompSq (D.vid h) (D.hCompSq η.1 (D.vid f) _) _ = D.vcomp (D.hAssocInv h _ f)
      (D.vcomp (D.hCompSq (D.hCompSq (D.vid h) η.1 _) (D.vid f) _) (D.hAssoc h _ f))
    rw [D.hAssoc_naturality (D.vid h) η.1 (D.vid f) (by rw [D.left_vid, η.2.2])
      (by rw [η.2.1, D.right_vid]), ← D.vcomp_assoc, D.hAssocInv_hAssoc, D.vid_vcomp])
  whisker_exchange η θ := Subtype.ext (by
    change D.vcomp (D.hCompSq θ.1 (D.vid _) _) (D.hCompSq (D.vid _) η.1 _) =
      D.vcomp (D.hCompSq (D.vid _) η.1 _) (D.hCompSq θ.1 (D.vid _) _)
    rw [D.hCompSq_vcomp, D.hCompSq_vcomp]; simp only [D.vid_vcomp, D.vcomp_vid])
  pentagon f g h i := Subtype.ext (D.pentagon i h g f)
  triangle f g := Subtype.ext (D.triangle g f)

def hOp : PseudoDoubleCategory.{w} C where
  Hor a b := D.Hor b a
  Sq M N := D.Sq M N
  left φ := D.right φ
  right φ := D.left φ
  vid M := D.vid M
  vcomp φ ψ := D.vcomp φ ψ
  left_vid M := D.right_vid M
  right_vid M := D.left_vid M
  left_vcomp φ ψ := D.right_vcomp φ ψ
  right_vcomp φ ψ := D.left_vcomp φ ψ
  vid_vcomp φ := D.vid_vcomp φ
  vcomp_vid φ := D.vcomp_vid φ
  vcomp_assoc φ ψ χ := D.vcomp_assoc φ ψ χ
  hId a := D.hId a
  hIdSq f := D.hIdSq f
  left_hIdSq f := D.right_hIdSq f
  right_hIdSq f := D.left_hIdSq f
  hIdSq_id a := D.hIdSq_id a
  hIdSq_comp f g := D.hIdSq_comp f g
  hComp M N := D.hComp N M
  hCompSq φ ψ h := D.hCompSq ψ φ h.symm
  left_hCompSq φ ψ h := D.right_hCompSq ψ φ h.symm
  right_hCompSq φ ψ h := D.left_hCompSq ψ φ h.symm
  hCompSq_vid M N := D.hCompSq_vid N M
  hCompSq_vcomp φ φ' ψ ψ' h h' := D.hCompSq_vcomp ψ ψ' φ φ' h.symm h'.symm
  hAssoc M N P := D.hAssocInv P N M
  hAssocInv M N P := D.hAssoc P N M
  left_hAssoc M N P := D.right_hAssocInv P N M
  right_hAssoc M N P := D.left_hAssocInv P N M
  left_hAssocInv M N P := D.right_hAssoc P N M
  right_hAssocInv M N P := D.left_hAssoc P N M
  hAssoc_hAssocInv M N P := D.hAssocInv_hAssoc P N M
  hAssocInv_hAssoc M N P := D.hAssoc_hAssocInv P N M
  hAssoc_naturality φ ψ χ h₁ h₂ := by
    have key : ∀ {p q r s : C} {M₁ M₂ : D.Hor p q} {N₁ N₂ : D.Hor r s} (A : D.Sq M₁ M₂)
        (Ai : D.Sq M₂ M₁) (B : D.Sq N₁ N₂) (Bi : D.Sq N₂ N₁) (X : D.Sq M₂ N₂) (Y : D.Sq M₁ N₁),
        D.vcomp Ai A = D.vid M₂ → D.vcomp B Bi = D.vid N₁ → D.vcomp Y B = D.vcomp A X →
          D.vcomp X Bi = D.vcomp Ai Y := by
      intro p q r s M₁ M₂ N₁ N₂ A Ai B Bi X Y hA hB e
      rw [← D.vid_vcomp (D.vcomp X Bi), ← hA, D.vcomp_assoc, ← D.vcomp_assoc A, ← e,
        D.vcomp_assoc, hB, D.vcomp_vid]
    exact key _ _ _ _ _ _ (D.hAssocInv_hAssoc _ _ _) (D.hAssoc_hAssocInv _ _ _)
      (D.hAssoc_naturality χ ψ φ h₂.symm h₁.symm)
  hLeftUnitor M := D.hRightUnitor M
  hLeftUnitorInv M := D.hRightUnitorInv M
  left_hLeftUnitor M := D.right_hRightUnitor M
  right_hLeftUnitor M := D.left_hRightUnitor M
  left_hLeftUnitorInv M := D.right_hRightUnitorInv M
  right_hLeftUnitorInv M := D.left_hRightUnitorInv M
  hLeftUnitor_hLeftUnitorInv M := D.hRightUnitor_hRightUnitorInv M
  hLeftUnitorInv_hLeftUnitor M := D.hRightUnitorInv_hRightUnitor M
  hLeftUnitor_naturality φ := D.hRightUnitor_naturality φ
  hRightUnitor M := D.hLeftUnitor M
  hRightUnitorInv M := D.hLeftUnitorInv M
  left_hRightUnitor M := D.right_hLeftUnitor M
  right_hRightUnitor M := D.left_hLeftUnitor M
  left_hRightUnitorInv M := D.right_hLeftUnitorInv M
  right_hRightUnitorInv M := D.left_hLeftUnitorInv M
  hRightUnitor_hRightUnitorInv M := D.hLeftUnitor_hLeftUnitorInv M
  hRightUnitorInv_hRightUnitor M := D.hLeftUnitorInv_hLeftUnitor M
  hRightUnitor_naturality φ := D.hLeftUnitor_naturality φ
  pentagon := by
    intro a b c d e M N P Q
    exact congrArg Subtype.val (Bicategory.pentagon_inv (B := D.HorizontalBicategory)
      (a := ⟨e⟩) (b := ⟨d⟩) (c := ⟨c⟩) (d := ⟨b⟩) (e := ⟨a⟩) M N P Q)
  triangle M N := by
    rw [← D.triangle N M, ← D.vcomp_assoc, D.hAssoc_hAssocInv, D.vid_vcomp]

structure Companion {a b : C} (f : a ⟶ b) where
  hom : D.Hor a b
  unit : D.Sq (D.hId a) hom
  counit : D.Sq hom (D.hId b)
  left_unit : D.left unit = 𝟙 a
  right_unit : D.right unit = f
  left_counit : D.left counit = f
  right_counit : D.right counit = 𝟙 b
  unit_counit : D.vcomp unit counit = D.hIdSq f
  counit_unit : D.vcomp (D.hRightUnitorInv hom) (D.vcomp
    (D.hCompSq counit unit (left_counit.trans right_unit.symm)) (D.hLeftUnitor hom)) = D.vid hom

abbrev Conjoint {a b : C} (f : a ⟶ b) : Type w := D.hOp.Companion f

def IsFibrant : Prop :=
  ∀ {a b : C} (f : a ⟶ b), Nonempty (D.Companion f) ∧ Nonempty (D.Conjoint f)

end PseudoDoubleCategory

end CategoryTheory
