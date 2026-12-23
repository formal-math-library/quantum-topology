/-
The mate `ω*` of the cell `ω` of monoidal homomorphism data is a modification.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism

/-!
# The mate `ω*` of `ω` is natural

For monoidal homomorphism data `H : M → M′`, the cell `ω*_{A,B,C}` of McCrudden's Lemma A.2
(`MonoidalHomomorphismData.ωStar`) is the mate of `ω_{A,B,C}` under the adjoint equivalences
`a′ ⊣ a′•` and `H(a) ⊣ H(a•)`, inverted.

* `SquareComm`: the modification law at one square, for 2-cells between the horizontal sides of
  two naturality squares with the same vertical sides; it is closed under composition, inverses,
  whiskering along a pasted square, and holds for the associators and unitors of pasted squares.
* `core_mate_squareComm`: over plain cells of a bicategory, the inverted mate of a family of
  cells that satisfies the modification law, under two families of adjoint equivalences whose
  counit and unit satisfy it, satisfies the modification law.
* `MonoidalHomomorphismData.ωStar_naturality`: the modification law of `ω*` in `(A, B, C)`, in
  the form of the field `ω_naturality`, with the naturality cells of `a•` in the place of those
  of `a`.
* `MonoidalHomomorphismData.ωStar_inv_eq_mateEquiv`: the inverse of `ω*_{A,B,C}` is Mathlib's
  mate of `ω_{A,B,C}` under `a′ ⊣ a′•` and `H(a) ⊣ H(a•)`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Squares

variable {C : Type*} [Bicategory C]

/-- The modification law at one square: the 2-cells `σ : x ⟶ y` and `σ' : x' ⟶ y'` commute with
the naturality squares `n₁` of `x, x'` and `n₂` of `y, y'`. -/
def SquareComm {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    (n₁ : u ≫ x' ≅ x ≫ v) (n₂ : u ≫ y' ≅ y ≫ v) (σ : x ⟶ y) (σ' : x' ⟶ y') : Prop :=
  u ◁ σ' ≫ n₂.hom = n₁.hom ≫ σ ▷ v

namespace SquareComm

variable {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'}

/-- The modification law is closed under vertical composition. -/
theorem comp {x y z : a ⟶ b} {x' y' z' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v}
    {n₃ : u ≫ z' ≅ z ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'} {τ : y ⟶ z} {τ' : y' ⟶ z'}
    (h₁ : SquareComm n₁ n₂ σ σ') (h₂ : SquareComm n₂ n₃ τ τ') :
    SquareComm n₁ n₃ (σ ≫ τ) (σ' ≫ τ') := by
  unfold SquareComm at *
  rw [whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc,
    comp_whiskerRight]

/-- The modification law is closed under inverses. -/
theorem inv {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v}
    (σ : x ≅ y) (σ' : x' ≅ y') (h : SquareComm n₁ n₂ σ.hom σ'.hom) :
    SquareComm n₂ n₁ σ.inv σ'.inv := by
  unfold SquareComm at *
  rw [← cancel_epi (u ◁ σ'.hom), ← Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, Category.id_comp, ← Category.assoc, h, Category.assoc, ← comp_whiskerRight,
    Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- The modification law is closed under whiskering on the left along a pasted square. -/
theorem whiskerLeft {a₀ a₀' : C} {u₀ : a₀ ⟶ a₀'} {z : a₀ ⟶ a} {z' : a₀' ⟶ a'}
    (p : u₀ ≫ z' ≅ z ≫ u) {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'} (h : SquareComm n₁ n₂ σ σ') :
    SquareComm (pasteNat p n₁) (pasteNat p n₂) (z ◁ σ) (z' ◁ σ') := by
  unfold SquareComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc _ = (α_ u₀ z' x').inv ≫ p.hom ▷ x' ≫ (α_ z u x').hom ≫ z ◁ (u ◁ σ' ≫ n₂.hom) ≫
        (α_ z y v).inv := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]; bicategory
    _ = _ := by rw [h]; bicategory

/-- The modification law is closed under whiskering on the right along a pasted square. -/
theorem whiskerRight {b₁ b₁' : C} {w : b₁ ⟶ b₁'} {z : b ⟶ b₁} {z' : b' ⟶ b₁'}
    {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'} (h : SquareComm n₁ n₂ σ σ')
    (q : v ≫ z' ≅ z ≫ w) :
    SquareComm (pasteNat n₁ q) (pasteNat n₂ q) (σ ▷ z) (σ' ▷ z') := by
  unfold SquareComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc _ = (α_ u x' z').inv ≫ (u ◁ σ' ≫ n₂.hom) ▷ z' ≫ (α_ y v z').hom ≫ y ◁ q.hom ≫
        (α_ y z w).inv := by bicategory
    _ = (α_ u x' z').inv ≫ n₁.hom ▷ z' ≫ (α_ x v z').hom ≫ σ ▷ (v ≫ z') ≫ y ◁ q.hom ≫
        (α_ y z w).inv := by rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange_assoc]; bicategory

/-- The associators satisfy the modification law for the two bracketings of three pasted
squares. -/
theorem associator_hom {b₁ b₂ b₁' b₂' : C} {v₁ : b₁ ⟶ b₁'} {v₂ : b₂ ⟶ b₂'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ b₁} {y' : b' ⟶ b₁'} {z : b₁ ⟶ b₂} {z' : b₁' ⟶ b₂'}
    (n₁ : u ≫ x' ≅ x ≫ v) (n₂ : v ≫ y' ≅ y ≫ v₁) (n₃ : v₁ ≫ z' ≅ z ≫ v₂) :
    SquareComm (pasteNat (pasteNat n₁ n₂) n₃) (pasteNat n₁ (pasteNat n₂ n₃)) (α_ x y z).hom
      (α_ x' y' z').hom := by
  unfold SquareComm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  bicategory

/-- The inverse associators satisfy the modification law for the two bracketings of three
pasted squares. -/
theorem associator_inv {b₁ b₂ b₁' b₂' : C} {v₁ : b₁ ⟶ b₁'} {v₂ : b₂ ⟶ b₂'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ b₁} {y' : b' ⟶ b₁'} {z : b₁ ⟶ b₂} {z' : b₁' ⟶ b₂'}
    (n₁ : u ≫ x' ≅ x ≫ v) (n₂ : v ≫ y' ≅ y ≫ v₁) (n₃ : v₁ ≫ z' ≅ z ≫ v₂) :
    SquareComm (pasteNat n₁ (pasteNat n₂ n₃)) (pasteNat (pasteNat n₁ n₂) n₃) (α_ x y z).inv
      (α_ x' y' z').inv :=
  inv (α_ x y z) (α_ x' y' z') (associator_hom n₁ n₂ n₃)

/-- The left unitors satisfy the modification law: pasting an identity square on the left. -/
theorem leftUnitor_hom {x : a ⟶ b} {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat (idNat u) n) n (λ_ x).hom (λ_ x').hom := by
  unfold SquareComm
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  bicategory

/-- The inverse left unitors satisfy the modification law. -/
theorem leftUnitor_inv {x : a ⟶ b} {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    SquareComm n (pasteNat (idNat u) n) (λ_ x).inv (λ_ x').inv :=
  inv (λ_ x) (λ_ x') (leftUnitor_hom n)

/-- The right unitors satisfy the modification law: pasting an identity square on the right. -/
theorem rightUnitor_hom {x : a ⟶ b} {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat n (idNat v)) n (ρ_ x).hom (ρ_ x').hom := by
  unfold SquareComm
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  bicategory

variable {D : Type*} [Bicategory D] (T : C ⥤ᵖ D)

/-- A homomorphism carries 2-cells that satisfy the modification law for two squares to 2-cells
that satisfy it for the images of the squares. -/
theorem map {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v}
    {σ : x ⟶ y} {σ' : x' ⟶ y'} (h : SquareComm n₁ n₂ σ σ') :
    SquareComm (T.mapSquare n₁) (T.mapSquare n₂) (T.map₂ σ) (T.map₂ σ') := by
  unfold SquareComm at *
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  calc _ = (T.mapComp u x').inv ≫ T.map₂ (u ◁ σ' ≫ n₂.hom) ≫ (T.mapComp y v).hom := by
        rw [T.map₂_comp, T.map₂_whisker_left]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [h, T.map₂_comp, T.map₂_whisker_right]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The composition comparisons of a homomorphism satisfy the modification law, from the image
of a pasted square to the pasting of the images. -/
theorem mapComp_hom {b₁ b₁' : C} {w : b₁ ⟶ b₁'} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ b₁}
    {y' : b' ⟶ b₁'} (n₁ : u ≫ x' ≅ x ≫ v) (n₂ : v ≫ y' ≅ y ≫ w) :
    SquareComm (T.mapSquare (pasteNat n₁ n₂)) (pasteNat (T.mapSquare n₁) (T.mapSquare n₂))
      (T.mapComp x y).hom (T.mapComp x' y').hom := by
  have hα : ∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
      T.map₂ (α_ f g h).inv = (T.mapComp f (g ≫ h)).hom ≫ T.map f ◁ (T.mapComp g h).hom ≫
        (α_ _ _ _).inv ≫ (T.mapComp f g).inv ▷ T.map h ≫ (T.mapComp (f ≫ g) h).inv := by
    intro a b c d f g h
    rw [← cancel_mono (T.map₂ (α_ f g h).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
      T.map₂_associator]
    simp
  unfold SquareComm
  simp only [Pseudofunctor.mapSquare, pasteNat, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, whiskerRightIso_hom, whiskerLeftIso_hom, T.map₂_comp,
    T.map₂_whisker_left, T.map₂_whisker_right, T.map₂_associator, hα,
    Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    inv_hom_whiskerRight, Category.comp_id]

/-- The unit comparisons of a homomorphism satisfy the modification law, from the image of an
identity square to the identity square of the image. -/
theorem mapId_hom (u : a ⟶ a') :
    SquareComm (T.mapSquare (idNat u)) (idNat (T.map u)) (T.mapId a).hom (T.mapId a').hom := by
  have hl : T.map₂ (λ_ u).inv ≫ (T.mapComp (𝟙 a) u).hom ≫ (T.mapId a).hom ▷ T.map u =
      (λ_ (T.map u)).inv := by
    rw [← cancel_mono (λ_ (T.map u)).hom, Category.assoc, Category.assoc, ← T.map₂_left_unitor,
      ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id, Iso.inv_hom_id]
  unfold SquareComm
  simp only [Pseudofunctor.mapSquare, idNat, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, T.map₂_comp, T.map₂_right_unitor, Category.assoc,
    Iso.inv_hom_id_assoc, hl]

end SquareComm

/-- The inverted mate of a family of cells `ω : g₁ ≫ g₂ ≫ l₂ ≅ l₁ ≫ h₁ ≫ h₂` satisfies the
modification law if `ω`, the counit `k : r₁ ≫ l₁ ≅ 𝟙` and the inverse `m : l₂ ≫ r₂ ≅ 𝟙` of the
unit do, over plain cells of a bicategory: every cell of the pasting is whiskered along pasted
squares. -/
theorem core_mate_squareComm {c d e f c₂ d₂ c' d' e' f' c₂' d₂' : C} {xc : c ⟶ c'}
    {xd : d ⟶ d'} {xe : e ⟶ e'} {xf : f ⟶ f'} {xc₂ : c₂ ⟶ c₂'} {xd₂ : d₂ ⟶ d₂'} {l₁ : c ⟶ d}
    {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e} {g₁ : c ⟶ c₂} {g₂ : c₂ ⟶ e} {h₁ : d ⟶ d₂}
    {h₂ : d₂ ⟶ f} {l₁' : c' ⟶ d'} {r₁' : d' ⟶ c'} {l₂' : e' ⟶ f'} {r₂' : f' ⟶ e'}
    {g₁' : c' ⟶ c₂'} {g₂' : c₂' ⟶ e'} {h₁' : d' ⟶ d₂'} {h₂' : d₂' ⟶ f'}
    {nl₁ : xc ≫ l₁' ≅ l₁ ≫ xd} {nr₁ : xd ≫ r₁' ≅ r₁ ≫ xc} {nl₂ : xe ≫ l₂' ≅ l₂ ≫ xf}
    {nr₂ : xf ≫ r₂' ≅ r₂ ≫ xe} {ng₁ : xc ≫ g₁' ≅ g₁ ≫ xc₂} {ng₂ : xc₂ ≫ g₂' ≅ g₂ ≫ xe}
    {nh₁ : xd ≫ h₁' ≅ h₁ ≫ xd₂} {nh₂ : xd₂ ≫ h₂' ≅ h₂ ≫ xf}
    (k : r₁ ≫ l₁ ≅ 𝟙 d) (k' : r₁' ≫ l₁' ≅ 𝟙 d') (ω : g₁ ≫ g₂ ≫ l₂ ≅ l₁ ≫ h₁ ≫ h₂)
    (ω' : g₁' ≫ g₂' ≫ l₂' ≅ l₁' ≫ h₁' ≫ h₂') (m : l₂ ≫ r₂ ≅ 𝟙 e) (m' : l₂' ≫ r₂' ≅ 𝟙 e')
    (hk : SquareComm (pasteNat nr₁ nl₁) (idNat xd) k.hom k'.hom)
    (hω : SquareComm (pasteNat ng₁ (pasteNat ng₂ nl₂)) (pasteNat nl₁ (pasteNat nh₁ nh₂)) ω.hom
      ω'.hom)
    (hm : SquareComm (pasteNat nl₂ nr₂) (idNat xe) m.hom m'.hom) :
    SquareComm (pasteNat nh₁ (pasteNat nh₂ nr₂)) (pasteNat nr₁ (pasteNat ng₁ ng₂))
      ((λ_ _).symm ≪≫ whiskerRightIso k.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso (ω.symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ m)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) : h₁ ≫ h₂ ≫ r₂ ≅ r₁ ≫ g₁ ≫ g₂).hom
      ((λ_ _).symm ≪≫ whiskerRightIso k'.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso (ω'.symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ m')) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) : h₁' ≫ h₂' ≫ r₂' ≅ r₁' ≫ g₁' ≫ g₂').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (SquareComm.leftUnitor_inv _).comp <|
    ((SquareComm.inv k k' hk).whiskerRight _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.whiskerLeft _ (SquareComm.associator_inv _ _ _))).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.associator_inv _ _ _)).comp <|
    (SquareComm.whiskerLeft _ ((SquareComm.inv ω ω' hω).whiskerRight _)).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.associator_hom _ _ _)).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.whiskerLeft _ (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.whiskerLeft _ (SquareComm.whiskerLeft _ hm))).comp <|
    SquareComm.whiskerLeft _ (SquareComm.whiskerLeft _ (SquareComm.rightUnitor_hom _))

/-- Over plain cells of a bicategory, the inverse of the pasting that defines the inverted mate
is Mathlib's mate of `ω` under adjunctions `l₁ ⊣ r₁` with counit `k` and `l₂ ⊣ r₂` with unit
`m⁻¹`, up to the associators that bracket `g₁ ≫ g₂`. -/
theorem core_mate_inv_eq_mateEquiv {c d e f c₂ d₂ : C} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
    {r₂ : f ⟶ e} {g₁ : c ⟶ c₂} {g₂ : c₂ ⟶ e} {h₁ : d ⟶ d₂} {h₂ : d₂ ⟶ f} (k : r₁ ≫ l₁ ≅ 𝟙 d)
    (ω : g₁ ≫ g₂ ≫ l₂ ≅ l₁ ≫ h₁ ≫ h₂) (m : l₂ ≫ r₂ ≅ 𝟙 e) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (hk : adj₁.counit = k.hom) (hm : adj₂.unit ≫ m.hom = 𝟙 _) :
    ((λ_ _).symm ≪≫ whiskerRightIso k.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso (ω.symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ m)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) : h₁ ≫ h₂ ≫ r₂ ≅ r₁ ≫ g₁ ≫ g₂).inv =
      mateEquiv adj₁ adj₂ ((α_ _ _ _).hom ≫ ω.hom) ≫ (α_ _ _ _).hom := by
  have hm' : adj₂.unit = m.inv := by
    rw [← Category.comp_id adj₂.unit, ← m.hom_inv_id, ← Category.assoc, hm, Category.id_comp]
  rw [mateEquiv_apply', hk, hm']
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]
  bicategory

end Squares

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'}

/-- The counit `a• ≫ a ≅ 𝟙` of the associator satisfies the modification law. -/
theorem TensorAssociator.assocCounitIso_squareComm (S : TensorAssociator M) {X Y Z X' Y' Z' : M}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    SquareComm (pasteNat (S.assocInvNat f g h) (S.assocNat f g h))
      (idNat (S.tensorHom f (S.tensorHom g h))) (S.assocCounitIso X Y Z).hom
      (S.assocCounitIso X' Y' Z').hom :=
  S.associator.counit.hom.as.naturality ((f ×ₘ g) ×ₘ h)

/-- The unit `𝟙 ≅ a ≫ a•` of the associator satisfies the modification law. -/
theorem TensorAssociator.assocUnitIso_squareComm (S : TensorAssociator M) {X Y Z X' Y' Z' : M}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    SquareComm (idNat (S.tensorHom (S.tensorHom f g) h))
      (pasteNat (S.assocNat f g h) (S.assocInvNat f g h)) (S.assocUnitIso X Y Z).hom
      (S.assocUnitIso X' Y' Z').hom :=
  S.associator.unit.hom.as.naturality ((f ×ₘ g) ×ₘ h)

namespace MonoidalHomomorphismData

variable {U : TensorUnit S} {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U')

/-- The modification law of `ω*`: its components are natural in `(A, B, C)`. The law has the
form of the field `ω_naturality`, with the naturality cells of `a•` in the place of those of
`a`. -/
theorem ωStar_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S'.tensorHom (H.map f) (S'.tensorHom (H.map g) (H.map h)) ◁ (H.ωStar A' B' C').hom ≫
        (pasteNat (S'.assocInvNat (H.map f) (H.map g) (H.map h))
          (pasteNat (S'.tensorNat (tensorComparisonNat H.χ.hom f g) (idNat (H.map h)))
            (tensorComparisonNat H.χ.hom (S.tensorHom f g) h))).hom =
      (pasteNat (S'.tensorNat (idNat (H.map f)) (tensorComparisonNat H.χ.hom g h))
          (pasteNat (tensorComparisonNat H.χ.hom f (S.tensorHom g h))
            (H.mapSquare (S.assocInvNat f g h)))).hom ≫
        (H.ωStar A B C).hom ▷ H.map (S.tensorHom (S.tensorHom f g) h) :=
  core_mate_squareComm (S'.assocCounitIso (H.obj A) (H.obj B) (H.obj C))
    (S'.assocCounitIso (H.obj A') (H.obj B') (H.obj C')) (H.ω A B C) (H.ω A' B' C')
    ((H.mapComp _ _).symm ≪≫ H.map₂Iso (S.assocUnitIso A B C).symm ≪≫ H.mapId _)
    ((H.mapComp _ _).symm ≪≫ H.map₂Iso (S.assocUnitIso A' B' C').symm ≪≫ H.mapId _)
    (S'.assocCounitIso_squareComm (H.map f) (H.map g) (H.map h)) (H.ω_naturality f g h)
    ((SquareComm.inv _ _ (SquareComm.mapComp_hom H.toPseudofunctor _ _)).comp <|
      (SquareComm.map H.toPseudofunctor
        (SquareComm.inv _ _ (S.assocUnitIso_squareComm f g h))).comp <|
      SquareComm.mapId_hom H.toPseudofunctor _)

/-- The inverse of `ω*_{A,B,C}` is Mathlib's mate of `ω_{A,B,C}` under the adjunctions
`a′ ⊣ a′•` and `H(a) ⊣ H(a•)`, up to the associators that bracket `(χ ⊗ 1) ≫ χ`. -/
theorem ωStar_inv_eq_mateEquiv (A B C : M) :
    (H.ωStar A B C).inv =
      mateEquiv (S'.assocAdjunction (H.obj A) (H.obj B) (H.obj C))
        (H.mapAdjunction (S.assocAdjunction A B C))
        ((α_ _ _ _).hom ≫ (H.ω A B C).hom) ≫ (α_ _ _ _).hom := by
  refine core_mate_inv_eq_mateEquiv (S'.assocCounitIso (H.obj A) (H.obj B) (H.obj C))
    (H.ω A B C) ((H.mapComp _ _).symm ≪≫ H.map₂Iso (S.assocUnitIso A B C).symm ≪≫ H.mapId _)
    _ _ rfl ?_
  have h : (S.assocAdjunction A B C).unit = (S.assocUnitIso A B C).hom := rfl
  rw [Pseudofunctor.mapAdjunction_unit, h]
  show ((H.mapId _).inv ≫ H.map₂ (S.assocUnitIso A B C).hom ≫ (H.mapComp _ _).hom) ≫
      (H.mapComp _ _).inv ≫ H.map₂ (S.assocUnitIso A B C).inv ≫ (H.mapId _).hom = 𝟙 _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← H.map₂_comp_assoc,
    Iso.hom_inv_id, H.map₂_id, Category.id_comp, Iso.inv_hom_id]

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
