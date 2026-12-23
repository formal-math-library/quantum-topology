/-
Tensored ends of associativity squares and their comparisons for a composite homomorphism.
-/
import Canon.Lemmas.Bicategory.CompositeSquares

/-!
# Associativity squares at arbitrary 1-cells

For 1-cells `X : P ⟶ H A` and `Y : Q ⟶ H B` the end `tensorEnd X Y` is `(X ⊗ Y) ≫ χ`; the ends
`χ ⊗ 1, χ` and `1 ⊗ χ, χ` are instances.  The square `ω` of homomorphism data transported along
three such 1-cells is `ωSquareAt`, between the two nested ends.  For a composite `KH` an end of
`K` followed by the image of one of `H` is compared with one of `KH` by `compTensorEnd`, and
`ωSquareAt` of `KH` is, through these comparisons, the pasting of those of `K` and of `H`
(`compωSquareAt`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- A 1-cell into a component of a transformation, followed by an image, moved across the
transformation. -/
def endPost (η : StrongTrans F G) {P : C} {a b : B} (x : P ⟶ F.obj a) (f : a ⟶ b) :
    (x ≫ η.app a) ≫ G.map f ≅ (x ≫ F.map f) ≫ η.app b :=
  α_ _ _ _ ≪≫ whiskerLeftIso x (η.naturality f).symm ≪≫ (α_ _ _ _).symm

/-- Moving a composite is moving its two factors in turn. -/
theorem endPost_comp (η : StrongTrans F G) {P : C} {a b c : B} (x : P ⟶ F.obj a) (f : a ⟶ b)
    (g : b ⟶ c) :
    (η.endPost x (f ≫ g)).hom =
      (x ≫ η.app a) ◁ (G.mapComp f g).hom ≫ (α_ _ _ _).inv ≫
        (η.endPost x f).hom ▷ G.map g ≫ (η.endPost (x ≫ F.map f) g).hom ≫
        ((α_ _ _ _).hom ≫ x ◁ (F.mapComp f g).inv) ▷ η.app c := by
  have h : (η.naturality (f ≫ g)).inv =
      η.app a ◁ (G.mapComp f g).hom ≫ (α_ _ _ _).inv ≫ (η.naturality f).inv ▷ G.map g ≫
        (α_ _ _ _).hom ≫ F.map f ◁ (η.naturality g).inv ≫ (α_ _ _ _).inv ≫
        (F.mapComp f g).inv ▷ η.app c := by
    rw [← cancel_epi (η.naturality (f ≫ g)).hom, Iso.hom_inv_id, ← Category.assoc,
      η.naturality_comp]
    simp
  simp only [endPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, h]
  bicategory

/-- Moving is natural in the 1-cell that is followed. -/
theorem endPost_natural (η : StrongTrans F G) {P : C} {a b : B} {x y : P ⟶ F.obj a} (s : x ⟶ y)
    (f : a ⟶ b) :
    s ▷ η.app a ▷ G.map f ≫ (η.endPost y f).hom =
      (η.endPost x f).hom ≫ s ▷ F.map f ▷ η.app b := by
  simp only [endPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, associator_naturality_left, Category.assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp

/-- Moving is natural in the 1-cell that is moved. -/
theorem endPost_map₂ (η : StrongTrans F G) {P : C} {a b : B} (x : P ⟶ F.obj a) {f g : a ⟶ b}
    (φ : f ⟶ g) :
    (x ≫ η.app a) ◁ G.map₂ φ ≫ (η.endPost x g).hom =
      (η.endPost x f).hom ≫ (x ◁ F.map₂ φ) ▷ η.app b := by
  have hn : η.app a ◁ G.map₂ φ ≫ (η.naturality g).inv =
      (η.naturality f).inv ≫ F.map₂ φ ▷ η.app b := by
    rw [← cancel_epi (η.naturality f).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% η.naturality_naturality φ, Iso.hom_inv_id, Category.comp_id]
  simp only [endPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ x ◁ (η.app a ◁ G.map₂ φ ≫ (η.naturality g).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hn]; bicategory

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- An end followed by an end, with the middle 1-cell moved across and merged. -/
def endStep {D : Type*} [Bicategory D] {E : Type*} [Bicategory E] (K : E ⥤ᵖ D) {P Q Q' : D}
    {R R' T : E} {a : P ⟶ Q} {ga : Q ⟶ Q'} {ac : P ⟶ Q'} {x : Q ⟶ K.obj R} {f : R ⟶ R'}
    {x' : Q' ⟶ K.obj R'} {y : R' ⟶ T} {z : Q' ⟶ K.obj T} (n : ga ≫ x' ≅ x ≫ K.map f)
    (m : a ≫ ga ≅ ac) (e : x' ≫ K.map y ≅ z) : (a ≫ x) ≫ K.map (f ≫ y) ≅ ac ≫ z :=
  whiskerLeftIso _ (K.mapComp f y) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso a ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso m _ ≪≫ whiskerLeftIso ac e

/-- The 2-cell of a step, with the two moves rewritten. -/
theorem core_endStep_hom {D : Type*} [Bicategory D] {E : Type*} [Bicategory E] (K : E ⥤ᵖ D)
    {P Q Q' : D} {R R' T : E} {a : P ⟶ Q} {ga : Q ⟶ Q'} {ac : P ⟶ Q'} {x : Q ⟶ K.obj R}
    {f : R ⟶ R'} {x' : Q' ⟶ K.obj R'} {y : R' ⟶ T} {z : Q' ⟶ K.obj T}
    (n : ga ≫ x' ≅ x ≫ K.map f) (m : a ≫ ga ≅ ac) (e : x' ≫ K.map y ≅ z)
    {u : x ≫ K.map f ⟶ ga ≫ x'} {w : x' ≫ K.map y ⟶ z} (hu : n.inv = u) (hw : e.hom = w) :
    (endStep K n m e).hom =
      (a ≫ x) ◁ (K.mapComp f y).hom ≫ (α_ _ _ _).hom ≫
        a ◁ ((α_ _ _ _).inv ≫ u ▷ K.map y ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ m.hom ▷ (x' ≫ K.map y) ≫ ac ◁ w := by
  subst hu hw
  rfl

/-- 2-cells between the ends of squares composed as in `endStep` commute with their pastings. -/
theorem SquareComm.endStep {D : Type*} [Bicategory D] {E : Type*} [Bicategory E] (K : E ⥤ᵖ D)
    {P Q Q' P₂ Q₂ Q₂' : D} {R R' T R₂ R₂' T₂ : E}
    {a : P ⟶ Q} {ga : Q ⟶ Q'} {ac : P ⟶ Q'} {x : Q ⟶ K.obj R} {f : R ⟶ R'}
    {x' : Q' ⟶ K.obj R'} {y : R' ⟶ T} {z : Q' ⟶ K.obj T}
    {a₂ : P₂ ⟶ Q₂} {ga₂ : Q₂ ⟶ Q₂'} {ac₂ : P₂ ⟶ Q₂'} {x₂ : Q₂ ⟶ K.obj R₂} {f₂ : R₂ ⟶ R₂'}
    {x₂' : Q₂' ⟶ K.obj R₂'} {y₂ : R₂' ⟶ T₂} {z₂ : Q₂' ⟶ K.obj T₂}
    {p : P ⟶ P₂} {q : Q ⟶ Q₂} {q' : Q' ⟶ Q₂'} {r : R ⟶ R₂} {r' : R' ⟶ R₂'} {t : T ⟶ T₂}
    {σ : p ≫ a₂ ≅ a ≫ q} {τ : q ≫ x₂ ≅ x ≫ K.map r} {σ' : r ≫ f₂ ≅ f ≫ r'}
    {τ' : r' ≫ y₂ ≅ y ≫ t} {ρ : q ≫ ga₂ ≅ ga ≫ q'} {τ'' : q' ≫ x₂' ≅ x' ≫ K.map r'}
    {σc : p ≫ ac₂ ≅ ac ≫ q'} {τc : q' ≫ z₂ ≅ z ≫ K.map t}
    (n : ga ≫ x' ≅ x ≫ K.map f) (n₂ : ga₂ ≫ x₂' ≅ x₂ ≫ K.map f₂)
    (m : a ≫ ga ≅ ac) (m₂ : a₂ ≫ ga₂ ≅ ac₂) (e : x' ≫ K.map y ≅ z) (e₂ : x₂' ≫ K.map y₂ ≅ z₂)
    (hn : SquareComm (pasteNat τ (K.mapSquare σ')) (pasteNat ρ τ'') n.inv n₂.inv)
    (hm : SquareComm (pasteNat σ ρ) σc m.hom m₂.hom)
    (he : SquareComm (pasteNat τ'' (K.mapSquare τ')) τc e.hom e₂.hom) :
    SquareComm (pasteNat (pasteNat σ τ) (K.mapSquare (pasteNat σ' τ'))) (pasteNat σc τc)
      (Bicategory.endStep K n m e).hom (Bicategory.endStep K n₂ m₂ e₂).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K σ' τ')).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    (hn.whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  (SquareComm.whiskerRight hm _).comp (SquareComm.whiskerLeft _ he)

/-- Pasted conjugates of two squares against the pasting of the squares. -/
theorem SquareComm.pasteNat_conjSquare {D : Type*} [Bicategory D] {E : Type*} [Bicategory E]
    (K : E ⥤ᵖ D) {a a' : D} {b b' c c' : E} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x y : a ⟶ K.obj b} {x' y' : a' ⟶ K.obj b'} {f g : b ⟶ c} {f' g' : b' ⟶ c'}
    (n : u ≫ x' ≅ x ≫ K.map v) (m : v ≫ f' ≅ f ≫ w) (e : x ≅ y) (e' : x' ≅ y') (d : f ≅ g)
    (d' : f' ≅ g') :
    SquareComm (pasteNat n (K.mapSquare m))
      (pasteNat (conjSquare n e e') (K.mapSquare (conjSquare m d d')))
      (whiskerRightIso e (K.map f) ≪≫ whiskerLeftIso y (K.map₂Iso d)).hom
      (whiskerRightIso e' (K.map f') ≪≫ whiskerLeftIso y' (K.map₂Iso d')).hom :=
  ((conjSquare_squareComm n e e').whiskerRight _).comp
    (SquareComm.whiskerLeft _ (SquareComm.map K (conjSquare_squareComm m d d')))

/-- A split end moved step by step against the same end moved at once, along a transformation
`η : F ⟶ G` of plain homomorphisms: the equation reduces to one between 2-cells of the
images under `F`. -/
theorem core_split_step {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (η : Pseudofunctor.StrongTrans F G)
    {P Q Q' W : D} {a₀ a₁ a₂ : B} {a : P ⟶ Q} {b : Q ⟶ F.obj a₀} {x : P ⟶ F.obj a₀}
    {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂} {fg : a₀ ⟶ a₂} {k₀ k₁ : G.obj a₀ ⟶ W} {k₂ : G.obj a₁ ⟶ W}
    {κ : G.obj a₂ ⟶ W} {ga : Q ⟶ Q'} {b' : Q' ⟶ F.obj a₁} {ac : P ⟶ Q'} {d : Q' ⟶ F.obj a₂}
    {z : P ⟶ F.obj a₂} (s : a ≫ b ⟶ x) (φ : f ≫ g ⟶ fg) (J₁ : k₀ ⟶ k₁)
    (J₂ : k₁ ⟶ G.map fg ≫ κ) (c₁ : k₀ ⟶ G.map f ≫ k₂) (c₂ : k₂ ⟶ G.map g ≫ κ)
    (hJ : J₁ ≫ J₂ = c₁ ≫ G.map f ◁ c₂ ≫ (α_ _ _ _).inv ≫
      ((G.mapComp f g).inv ≫ G.map₂ φ) ▷ κ)
    (N : b ≫ F.map f ⟶ ga ≫ b') (m : a ≫ ga ⟶ ac)
    (E' : b' ≫ F.map g ⟶ d) (Θ : x ≫ F.map fg ⟶ z) (F' : ac ≫ d ⟶ z)
    (hT : s ▷ F.map f ▷ F.map g ≫ (α_ _ _ _).hom ≫ x ◁ ((F.mapComp f g).inv ≫ F.map₂ φ) ≫ Θ =
      ((α_ a b (F.map f)).hom ≫ a ◁ N ≫ (α_ _ _ _).inv ≫ m ▷ b') ▷ F.map g ≫
        (α_ _ _ _).hom ≫ ac ◁ E' ≫ F') :
    (((α_ _ _ _).inv ≫ s ▷ η.app a₀) ▷ k₀ ≫ (x ≫ η.app a₀) ◁ J₁) ≫
        (x ≫ η.app a₀) ◁ J₂ ≫ (α_ _ _ _).inv ≫
        (η.endPost x fg).hom ▷ κ ≫ (α_ _ _ _).hom ≫ Θ ▷ (η.app a₂ ≫ κ) =
      ((a ≫ b ≫ η.app a₀) ◁ c₁ ≫ (α_ _ _ _).hom ≫
          a ◁ ((α_ _ _ _).inv ≫ ((η.endPost b f).hom ≫ N ▷ η.app a₁ ≫ (α_ _ _ _).hom) ▷ k₂ ≫
            (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ m ▷ _ ≫
          ac ◁ ((b' ≫ η.app a₁) ◁ c₂ ≫ (α_ _ _ _).inv ≫
            (η.endPost b' g).hom ▷ κ ≫ (α_ _ _ _).hom ≫ E' ▷ (η.app a₂ ≫ κ))) ≫
        (α_ _ _ _).inv ≫ F' ▷ (η.app a₂ ≫ κ) := by
  have hη : (x ≫ η.app a₀) ◁ ((G.mapComp f g).inv ≫ G.map₂ φ) ≫
        (η.endPost x fg).hom =
      (α_ _ _ _).inv ≫ (η.endPost x f).hom ▷ G.map g ≫
        (η.endPost (x ≫ F.map f) g).hom ≫
        ((α_ _ _ _).hom ≫ x ◁ ((F.mapComp f g).inv ≫ F.map₂ φ)) ▷ η.app a₂ := by
    have hp := η.endPost_map₂ x φ
    rw [whiskerLeft_comp, Category.assoc, hp, η.endPost_comp]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    simp
  have hs := η.endPost_natural (P := P) s f
  have hs' := η.endPost_natural (s ▷ F.map f) g
  have hν := η.endPost_natural ((α_ a b (F.map f)).hom ≫ a ◁ N ≫ (α_ _ _ _).inv ≫ m ▷ b') g
  calc
    _ = ((α_ _ _ _).inv ≫ s ▷ η.app a₀) ▷ k₀ ≫
          (x ≫ η.app a₀) ◁ (J₁ ≫ J₂) ≫ (α_ _ _ _).inv ≫
          (η.endPost x fg).hom ▷ κ ≫ (α_ _ _ _).hom ≫ Θ ▷ (η.app a₂ ≫ κ) := by
      bicategory
    _ = ((α_ _ _ _).inv ≫ s ▷ η.app a₀) ▷ k₀ ≫
          (x ≫ η.app a₀) ◁ (c₁ ≫ G.map f ◁ c₂) ⊗≫
          ((x ≫ η.app a₀) ◁ ((G.mapComp f g).inv ≫ G.map₂ φ) ≫
            (η.endPost x fg).hom) ▷ κ ⊗≫ Θ ▷ (η.app a₂ ≫ κ) := by
      rw [hJ]; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          (s ▷ η.app a₀ ▷ k₀ ≫
            (x ≫ η.app a₀) ◁ (c₁ ≫
              G.map f ◁ c₂)) ⊗≫
          (η.endPost x f).hom ▷ G.map g ▷ κ ⊗≫
          (η.endPost (x ≫ F.map f) g).hom ▷ κ ⊗≫
          ((α_ _ _ _).hom ≫ x ◁ ((F.mapComp f g).inv ≫ F.map₂ φ) ≫ Θ) ▷
            (η.app a₂ ≫ κ) := by
      rw [hη]; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ (c₁ ≫
            G.map f ◁ c₂) ⊗≫
          (s ▷ η.app a₀ ▷ G.map f ≫ (η.endPost x f).hom) ▷
            G.map g ▷ κ ⊗≫
          (η.endPost (x ≫ F.map f) g).hom ▷ κ ⊗≫
          ((α_ _ _ _).hom ≫ x ◁ ((F.mapComp f g).inv ≫ F.map₂ φ) ≫ Θ) ▷
            (η.app a₂ ≫ κ) := by
      rw [← whisker_exchange]; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ (c₁ ≫
            G.map f ◁ c₂) ⊗≫
          (η.endPost (a ≫ b) f).hom ▷ G.map g ▷ κ ⊗≫
          (s ▷ F.map f ▷ η.app a₁ ▷ G.map g ≫
            (η.endPost (x ≫ F.map f) g).hom) ▷ κ ⊗≫
          ((α_ _ _ _).hom ≫ x ◁ ((F.mapComp f g).inv ≫ F.map₂ φ) ≫ Θ) ▷
            (η.app a₂ ≫ κ) := by
      rw [hs]; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ (c₁ ≫
            G.map f ◁ c₂) ⊗≫
          (η.endPost (a ≫ b) f).hom ▷ G.map g ▷ κ ⊗≫
          (η.endPost ((a ≫ b) ≫ F.map f) g).hom ▷ κ ⊗≫
          (s ▷ F.map f ▷ F.map g ≫ (α_ _ _ _).hom ≫
            x ◁ ((F.mapComp f g).inv ≫ F.map₂ φ) ≫ Θ) ▷ (η.app a₂ ≫ κ) := by
      rw [hs']; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ (c₁ ≫
            G.map f ◁ c₂) ⊗≫
          (η.endPost (a ≫ b) f).hom ▷ G.map g ▷ κ ⊗≫
          ((η.endPost ((a ≫ b) ≫ F.map f) g).hom ≫
            ((α_ a b (F.map f)).hom ≫ a ◁ N ≫ (α_ _ _ _).inv ≫ m ▷ b') ▷ F.map g ▷ η.app a₂) ▷
              κ ⊗≫
          ((α_ _ _ _).hom ≫ ac ◁ E' ≫ F') ▷ (η.app a₂ ≫ κ) := by
      rw [hT]; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ c₁ ⊗≫
          (((a ≫ b) ≫ η.app a₀) ≫ G.map f) ◁ c₂ ⊗≫
          ((η.endPost (a ≫ b) f).hom ≫
            ((α_ a b (F.map f)).hom ≫ a ◁ N ≫ (α_ _ _ _).inv ≫ m ▷ b') ▷ η.app a₁) ▷
              (G.map g ≫ κ) ⊗≫
          (η.endPost (ac ≫ b') g).hom ▷ κ ⊗≫
          ((α_ _ _ _).hom ≫ ac ◁ E' ≫ F') ▷ (η.app a₂ ≫ κ) := by
      rw [← hν]; bicategory
    _ = ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ c₁ ⊗≫
          ((η.endPost (a ≫ b) f).hom ≫
            ((α_ a b (F.map f)).hom ≫ a ◁ N ≫ (α_ _ _ _).inv ≫ m ▷ b') ▷ η.app a₁) ▷
              k₂ ⊗≫
          ((ac ≫ b') ≫ η.app a₁) ◁ c₂ ⊗≫
          (η.endPost (ac ≫ b') g).hom ▷ κ ⊗≫
          ((α_ _ _ _).hom ≫ ac ◁ E' ≫ F') ▷ (η.app a₂ ≫ κ) := by
      have hex := whisker_exchange ((η.endPost (a ≫ b) f).hom ≫
            ((α_ a b (F.map f)).hom ≫ a ◁ N ≫ (α_ _ _ _).inv ≫ m ▷ b') ▷ η.app a₁)
        c₂
      refine Eq.trans ?_ (Eq.trans (congrArg (fun t =>
          ((α_ _ _ _).inv ▷ k₀) ⊗≫
          ((a ≫ b) ≫ η.app a₀) ◁ c₁ ⊗≫ t ⊗≫
          (η.endPost (ac ≫ b') g).hom ▷ κ ⊗≫
          ((α_ _ _ _).hom ≫ ac ◁ E' ≫ F') ▷ (η.app a₂ ≫ κ)) hex) ?_)
      · bicategory
      · bicategory
    _ = _ := by
      simp only [Pseudofunctor.StrongTrans.endPost, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom]
      bicategory

/-- The image of a split end, on the composition comparisons. -/
theorem core_map₂_split {B E D : Type*} [Bicategory B] [Bicategory E] [Bicategory D] (T : B ⥤ᵖ E)
    (K : E ⥤ᵖ D) {a₀ a₁ a₂ : B} {W : E} {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂} {fg : a₀ ⟶ a₂}
    (φ : f ≫ g ⟶ fg) (κ : T.obj a₂ ⟶ W) :
    K.map₂ ((α_ (T.map f) (T.map g) κ).inv ≫ ((T.mapComp f g).inv ≫ T.map₂ φ) ▷ κ) ≫
        (K.mapComp (T.map fg) κ).hom =
      (K.mapComp (T.map f) (T.map g ≫ κ)).hom ≫ K.map (T.map f) ◁ (K.mapComp (T.map g) κ).hom ≫
        (α_ _ _ _).inv ≫
          (((K.mapComp (T.map f) (T.map g)).inv ≫ K.map₂ (T.mapComp f g).inv) ≫
            K.map₂ (T.map₂ φ)) ▷ K.map κ := by
  simp [SymBicatComp.core_map₂_associator_inv, Pseudofunctor.map₂_whisker_right]

/-- The equation of `core_split_step` holds for images of cells that satisfy it. -/
theorem core_split_image {D₂ D : Type*} [Bicategory D₂] [Bicategory D] (T : D₂ ⥤ᵖ D)
    {P Q Q' R R' R'' : D₂} {a : P ⟶ Q} {b : Q ⟶ R} {x : P ⟶ R} {f : R ⟶ R'} {g : R' ⟶ R''}
    {fg : R ⟶ R''} {ga : Q ⟶ Q'} {b' : Q' ⟶ R'} {ac : P ⟶ Q'} {d : Q' ⟶ R''} {z : P ⟶ R''}
    (s : a ≫ b ⟶ x) (c : f ≫ g ⟶ fg) (cφ₁ : T.map f ≫ T.map g ⟶ T.map fg)
    (hc : cφ₁ = (T.mapComp f g).inv ≫ T.map₂ c) (n : b ≫ f ⟶ ga ≫ b')
    (N : T.map b ≫ T.map f ⟶ T.map ga ≫ T.map b')
    (hN : N = (T.mapComp b f).inv ≫ T.map₂ n ≫ (T.mapComp ga b').hom)
    (m : a ≫ ga ⟶ ac) (E' : b' ≫ g ⟶ d) (Θ : x ≫ fg ⟶ z) (F' : ac ≫ d ⟶ z)
    (h : s ▷ f ▷ g ≫ (α_ _ _ _).hom ≫ x ◁ c ≫ Θ =
      ((α_ a b f).hom ≫ a ◁ n ≫ (α_ _ _ _).inv ≫ m ▷ b') ▷ g ≫
        (α_ _ _ _).hom ≫ ac ◁ E' ≫ F') :
    ((T.mapComp a b).inv ≫ T.map₂ s) ▷ T.map f ▷ T.map g ≫ (α_ _ _ _).hom ≫
        T.map x ◁ cφ₁ ≫ (T.mapComp x fg).inv ≫ T.map₂ Θ =
      ((α_ (T.map a) (T.map b) (T.map f)).hom ≫ T.map a ◁ N ≫ (α_ _ _ _).inv ≫
          ((T.mapComp a ga).inv ≫ T.map₂ m) ▷ T.map b') ▷ T.map g ≫
        (α_ _ _ _).hom ≫ T.map ac ◁ ((T.mapComp b' g).inv ≫ T.map₂ E') ≫
        (T.mapComp ac d).inv ≫ T.map₂ F' := by
  subst hc hN
  calc
    _ = (T.mapComp a b).inv ▷ T.map f ▷ T.map g ≫ (T.mapComp (a ≫ b) f).inv ▷ T.map g ≫
          (T.mapComp ((a ≫ b) ≫ f) g).inv ≫
          T.map₂ (s ▷ f ▷ g ≫ (α_ _ _ _).hom ≫ x ◁ c ≫ Θ) := by
      simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
        Pseudofunctor.map₂_associator]
    _ = _ := by
      rw [h]
      simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
        Pseudofunctor.map₂_associator, SymBicatComp.core_map₂_associator_inv]

/-- The image of a 2-cell after a composition comparison, under a composite of homomorphisms. -/
theorem core_comp_map₂ {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] (F : B ⥤ᵖ C)
    (T : C ⥤ᵖ D) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {h : a ⟶ c} (φ : f ≫ g ⟶ h) :
    ((F.comp T).mapComp f g).inv ≫ (F.comp T).map₂ φ =
      (T.mapComp (F.map f) (F.map g)).inv ≫ T.map₂ ((F.mapComp f g).inv ≫ F.map₂ φ) := by
  change ((T.mapComp _ _).inv ≫ T.map₂ (F.mapComp f g).inv) ≫ T.map₂ (F.map₂ φ) = _
  simp

/-- The factor of a merged end that carries a tensor comparison. -/
theorem core_split_fst {E D : Type*} [Bicategory E] [Bicategory D] (K : E ⥤ᵖ D) {P Q Q' : D}
    {R R' R'' : E} {a : P ⟶ Q} {b : Q ⟶ K.obj R} {f : R ⟶ R'} {g : R' ⟶ R''} {ga : Q ⟶ Q'}
    {b' : Q' ⟶ K.obj R'} {ac : P ⟶ Q'} (n : ga ≫ b' ≅ b ≫ K.map f) (m : a ≫ ga ≅ ac) :
    (𝟙 (a ≫ b)) ▷ K.map f ▷ K.map g ≫ (α_ _ _ _).hom ≫
        (a ≫ b) ◁ ((K.mapComp f g).inv ≫ K.map₂ (𝟙 (f ≫ g))) ≫
        ((a ≫ b) ◁ (K.mapComp f g).hom ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ a ◁ n.symm.hom ≫ (α_ _ _ _).inv) ▷ K.map g ≫ (α_ _ _ _).hom ≫
          m.hom ▷ (b' ≫ K.map g)) =
      ((α_ a b (K.map f)).hom ≫ a ◁ n.inv ≫ (α_ _ _ _).inv ≫ m.hom ▷ b') ▷ K.map g ≫
        (α_ _ _ _).hom ≫ ac ◁ 𝟙 (b' ≫ K.map g) ≫ 𝟙 (ac ≫ b' ≫ K.map g) := by
  simp

/-- The factor of a merged end that carries a unit. -/
theorem core_split_snd {E D : Type*} [Bicategory E] [Bicategory D] (K : E ⥤ᵖ D) {P : D} {R R' : E}
    {x : P ⟶ K.obj R} {y : R ⟶ R'} {z : P ⟶ K.obj R'} (e : x ≫ K.map y ≅ z) :
    (ρ_ x).hom ▷ K.map y ▷ K.map (𝟙 R') ≫ (α_ _ _ _).hom ≫
        x ◁ ((K.mapComp y (𝟙 R')).inv ≫ K.map₂ (ρ_ y).hom) ≫ e.hom =
      ((α_ x (𝟙 (K.obj R)) (K.map y)).hom ≫ x ◁ (idNat (K.map y)).inv ≫ (α_ _ _ _).inv ≫
          e.hom ▷ 𝟙 (K.obj R')) ▷ K.map (𝟙 R') ≫ (α_ _ _ _).hom ≫
        z ◁ ((λ_ (K.map (𝟙 R'))).hom ≫ (K.mapId R').hom) ≫ (ρ_ z).hom := by
  simp only [idNat, Iso.trans_inv, Iso.symm_inv, Pseudofunctor.map₂_right_unitor,
    Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((x ≫ K.map y) ◁ (K.mapId R').hom ≫ e.hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A step along a square pasted with a naturality square. -/
theorem core_pasteNat_inv {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (η : Pseudofunctor.StrongTrans F G) {Q Q' : D} {a₀ a₁ : B} {f : a₀ ⟶ a₁}
    {b : Q ⟶ F.obj a₀} {ga : Q ⟶ Q'} {b' : Q' ⟶ F.obj a₁} (N : ga ≫ b' ≅ b ≫ F.map f) :
    (pasteNat N (η.naturality f)).inv =
      (η.endPost b f).hom ≫ N.inv ▷ η.app a₁ ≫ (α_ _ _ _).hom := by
  simp [pasteNat, Pseudofunctor.StrongTrans.endPost]

/-- An end of `K` merged after moving its 1-cell, on `endPost`. -/
theorem core_move_merge {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (η : Pseudofunctor.StrongTrans F G) {Q W : D} {a₀ a₁ : B} {g : a₀ ⟶ a₁}
    {b : Q ⟶ F.obj a₀} {κ : G.obj a₁ ⟶ W} {k : G.obj a₀ ⟶ W} {d : Q ⟶ F.obj a₁}
    (c : k ≅ G.map g ≫ κ) (E' : b ≫ F.map g ≅ d) :
    whiskerLeftIso (b ≫ η.app a₀) c ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso b ((α_ _ _ _).symm ≪≫ whiskerRightIso (η.naturality g).symm κ ≪≫
          α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso E' _ =
      whiskerLeftIso (b ≫ η.app a₀) c ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (η.endPost b g) κ ≪≫ α_ _ _ _ ≪≫ whiskerRightIso E' _ := by
  ext
  simp [Pseudofunctor.StrongTrans.endPost]

/-- The merge of two images commutes with images of 2-cells that commute with the merged cells. -/
theorem core_merge_congr {D₂ D : Type*} [Bicategory D₂] [Bicategory D] (T : D₂ ⥤ᵖ D)
    {P R R' : D₂} {x x' : P ⟶ R} {f f' : R ⟶ R'} {z z' : P ⟶ R'} (s : x ⟶ x') (φ : f ⟶ f')
    (e : x ≫ f ⟶ z) (e' : x' ≫ f' ⟶ z') (t : z ⟶ z') (h : (s ▷ f ≫ x' ◁ φ) ≫ e' = e ≫ t) :
    T.map₂ s ▷ T.map f ≫ T.map x' ◁ T.map₂ φ ≫ (T.mapComp x' f').inv ≫ T.map₂ e' =
      ((T.mapComp x f).inv ≫ T.map₂ e) ≫ T.map₂ t := by
  rw [Category.assoc, ← T.map₂_comp, ← h]
  simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left]

/-- The image of a whiskered 2-cell, on the composition comparisons. -/
theorem core_map₂_whiskerRight {E D : Type*} [Bicategory E] [Bicategory D] (K : E ⥤ᵖ D) {a b c : E}
    {f f' : a ⟶ b} (θ : f ⟶ f') (κ : b ⟶ c) :
    K.map₂ (θ ▷ κ) ≫ (K.mapComp f' κ).hom = (K.mapComp f κ).hom ≫ K.map₂ θ ▷ K.map κ := by
  simp [Pseudofunctor.map₂_whisker_right]

/-- The image of a contracted unit end. -/
theorem core_map₂_unit {E D : Type*} [Bicategory E] [Bicategory D] (K : E ⥤ᵖ D) {a b : E}
    {f : a ⟶ a} (θ : f ⟶ 𝟙 a) (κ : a ⟶ b) :
    K.map₂ (θ ▷ κ ≫ (λ_ κ).hom) =
      (K.mapComp f κ).hom ≫ (K.map₂ θ ≫ (K.mapId a).hom) ▷ K.map κ ≫ (λ_ (K.map κ)).hom := by
  simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor]

/-- The merge of an image of an identity and a contracted 1-cell. -/
theorem core_merge_unit {D₂ D : Type*} [Bicategory D₂] [Bicategory D] (T : D₂ ⥤ᵖ D) {a : D₂}
    {f : a ⟶ a} (φ : f ⟶ 𝟙 a) :
    (T.mapComp (𝟙 a) f).inv ≫ T.map₂ ((λ_ f).hom ≫ φ) =
      T.map (𝟙 a) ◁ (T.map₂ φ ≫ (T.mapId a).hom) ≫ (ρ_ (T.map (𝟙 a))).hom := by
  have e : (T.mapId a).hom ▷ T.map (𝟙 a) ≫ (λ_ (T.map (𝟙 a))).hom =
      T.map (𝟙 a) ◁ (T.mapId a).hom ≫ (ρ_ (T.map (𝟙 a))).hom := by
    rw [← cancel_mono (T.mapId a).hom, Category.assoc, Category.assoc, ← leftUnitor_naturality,
      ← rightUnitor_naturality, ← whisker_exchange_assoc, unitors_equal]
  simp [Pseudofunctor.map₂_left_unitor]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, e]

/-- An end moved and merged is natural in the followed and in the moved 1-cell, over plain
cells. -/
theorem core_move_congr {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (η : Pseudofunctor.StrongTrans F G) {P W : D} {a₀ a₁ : B} {x x' : P ⟶ F.obj a₀}
    {f f' : a₀ ⟶ a₁} {k k' : G.obj a₀ ⟶ W} {κ : G.obj a₁ ⟶ W} {z z' : P ⟶ F.obj a₁}
    (s : x ⟶ x') (φ : f ⟶ f') (J : k ⟶ k') (c : k ⟶ G.map f ≫ κ) (c' : k' ⟶ G.map f' ≫ κ)
    (hJ : J ≫ c' = c ≫ G.map₂ φ ▷ κ) (Θ : x ≫ F.map f ⟶ z) (Θ' : x' ≫ F.map f' ⟶ z')
    (t : z ⟶ z') (hT : s ▷ F.map f ≫ x' ◁ F.map₂ φ ≫ Θ' = Θ ≫ t) :
    (s ▷ η.app a₀ ▷ k ≫ (x' ≫ η.app a₀) ◁ J) ≫ (x' ≫ η.app a₀) ◁ c' ≫ (α_ _ _ _).inv ≫
        (η.endPost x' f').hom ▷ κ ≫ (α_ _ _ _).hom ≫ Θ' ▷ (η.app a₁ ≫ κ) =
      ((x ≫ η.app a₀) ◁ c ≫ (α_ _ _ _).inv ≫ (η.endPost x f).hom ▷ κ ≫ (α_ _ _ _).hom ≫
          Θ ▷ (η.app a₁ ≫ κ)) ≫ t ▷ (η.app a₁ ≫ κ) := by
  have hφ := η.endPost_map₂ x' φ
  have hs := η.endPost_natural s f
  calc
    _ = s ▷ η.app a₀ ▷ k ≫ (x' ≫ η.app a₀) ◁ (J ≫ c') ≫ (α_ _ _ _).inv ≫
          (η.endPost x' f').hom ▷ κ ≫ (α_ _ _ _).hom ≫ Θ' ▷ (η.app a₁ ≫ κ) := by bicategory
    _ = (s ▷ η.app a₀ ▷ k ≫ (x' ≫ η.app a₀) ◁ c) ⊗≫
          ((x' ≫ η.app a₀) ◁ G.map₂ φ ≫ (η.endPost x' f').hom) ▷ κ ⊗≫
          Θ' ▷ (η.app a₁ ≫ κ) := by rw [hJ]; bicategory
    _ = (x ≫ η.app a₀) ◁ c ⊗≫ (s ▷ η.app a₀ ▷ G.map f ≫ (η.endPost x' f).hom) ▷ κ ⊗≫
          (x' ◁ F.map₂ φ ≫ Θ') ▷ (η.app a₁ ≫ κ) := by
      rw [hφ, ← whisker_exchange]; bicategory
    _ = (x ≫ η.app a₀) ◁ c ⊗≫ (η.endPost x f).hom ▷ κ ⊗≫
          (s ▷ F.map f ≫ x' ◁ F.map₂ φ ≫ Θ') ▷ (η.app a₁ ≫ κ) := by
      rw [hs]; bicategory
    _ = _ := by rw [hT]; bicategory

/-- An end of identities moved and merged, over plain cells. -/
theorem core_move_unit {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (η : Pseudofunctor.StrongTrans F G) {W : D} {a₀ : B} {x : F.obj a₀ ⟶ F.obj a₀}
    {k : G.obj a₀ ⟶ W} {κ : G.obj a₀ ⟶ W} (u : x ⟶ 𝟙 (F.obj a₀)) (J : k ⟶ κ)
    (c : k ⟶ G.map (𝟙 a₀) ≫ κ) (hJ : J = c ≫ (G.mapId a₀).hom ▷ κ ≫ (λ_ κ).hom)
    (Θ : x ≫ F.map (𝟙 a₀) ⟶ x) (hΘ : Θ = x ◁ (F.mapId a₀).hom ≫ (ρ_ x).hom) :
    (u ▷ η.app a₀ ≫ (λ_ _).hom) ▷ k ≫ η.app a₀ ◁ J =
      ((x ≫ η.app a₀) ◁ c ≫ (α_ _ _ _).inv ≫ (η.endPost x (𝟙 a₀)).hom ▷ κ ≫ (α_ _ _ _).hom ≫
          Θ ▷ (η.app a₀ ≫ κ)) ≫ u ▷ (η.app a₀ ≫ κ) ≫ (λ_ _).hom := by
  subst hJ hΘ
  have hn : (η.naturality (𝟙 a₀)).inv ≫ (F.mapId a₀).hom ▷ η.app a₀ =
      η.app a₀ ◁ (G.mapId a₀).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi (η.naturality (𝟙 a₀)).hom, Iso.hom_inv_id_assoc,
      reassoc_of% η.naturality_id a₀]
    simp
  simp only [Pseudofunctor.StrongTrans.endPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  calc
    _ = (u ▷ η.app a₀ ▷ k ≫ (𝟙 _ ≫ η.app a₀) ◁ c) ⊗≫
          η.app a₀ ◁ (G.mapId a₀).hom ▷ κ ⊗≫ 𝟙 _ := by bicategory
    _ = (x ≫ η.app a₀) ◁ c ⊗≫ (u ▷ (η.app a₀ ≫ G.map (𝟙 a₀)) ≫
          𝟙 _ ◁ (η.app a₀ ◁ (G.mapId a₀).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv)) ▷ κ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = (x ≫ η.app a₀) ◁ c ⊗≫
          x ◁ ((η.naturality (𝟙 a₀)).inv ≫ (F.mapId a₀).hom ▷ η.app a₀) ▷ κ ⊗≫
          u ▷ (η.app a₀ ≫ κ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← hn]; bicategory
    _ = _ := by bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

namespace MonoidalHomomorphismData

variable (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The end `(X ⊗ Y) ≫ χ`. -/
abbrev tensorEnd {P Q : M'} {A B : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) :
    S'.tensorObj P Q ⟶ H.obj (S.tensorObj A B) :=
  S'.tensorHom X Y ≫ H.χApp A B

/-- The end `χ ⊗ 1, χ` preceded by three 1-cells is a nested end. -/
def splitLeft {P Q R : M'} {A B C : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) (Z : R ⟶ H.obj C) :
    S'.tensorHom (S'.tensorHom X Y) Z ≫ H.χLeft A B C ≅ H.tensorEnd (H.tensorEnd X Y) Z :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (Iso.refl _) (ρ_ Z)) _

/-- The end `1 ⊗ χ, χ` preceded by three 1-cells is a nested end. -/
def splitRight {P Q R : M'} {A B C : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) (Z : R ⟶ H.obj C) :
    S'.tensorHom X (S'.tensorHom Y Z) ≫ H.χRight A B C ≅ H.tensorEnd X (H.tensorEnd Y Z) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (ρ_ X) (Iso.refl _)) _

/-- The associativity square transported along three 1-cells. -/
def ωSquareAt {P Q R : M'} {A B C : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) (Z : R ⟶ H.obj C) :
    S'.assocApp P Q R ≫ H.tensorEnd X (H.tensorEnd Y Z) ≅
      H.tensorEnd (H.tensorEnd X Y) Z ≫ H.map (S.assocApp A B C) :=
  conjSquare (pasteNat (S'.assocNat X Y Z).symm (H.ωSquare A B C)) (H.splitLeft X Y Z)
    (H.splitRight X Y Z)

variable {H K} in
/-- The comparison of an end of `K` followed by the image of one of `H` with one of the
composite. -/
def compTensorEnd {P Q : M''} {A' B' : M'} {A B : M} {X₁ : P ⟶ K.obj A'} {X₂ : Q ⟶ K.obj B'}
    {Y₁ : A' ⟶ H.obj A} {Y₂ : B' ⟶ H.obj B} {Z₁ : P ⟶ K.obj (H.obj A)}
    {Z₂ : Q ⟶ K.obj (H.obj B)} (e₁ : X₁ ≫ K.map Y₁ ≅ Z₁) (e₂ : X₂ ≫ K.map Y₂ ≅ Z₂) :
    K.tensorEnd X₁ X₂ ≫ K.map (H.tensorEnd Y₁ Y₂) ≅
      (SymBicatComp.compMonoidal H K).tensorEnd Z₁ Z₂ :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (K.χ.hom.endPost (S''.tensorHom X₁ X₂) (Y₁ ×ₘ Y₂)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (tensorator S''.tensor X₁ (K.map Y₁) X₂ (K.map Y₂) ≪≫
      S''.tensorHomIso e₁ e₂) _

section

variable {P Q R : M''} {A' B' C' : M'} {A B C : M} {X₁ : P ⟶ K.obj A'} {X₂ : Q ⟶ K.obj B'}
  {X₃ : R ⟶ K.obj C'} {Y₁ : A' ⟶ H.obj A} {Y₂ : B' ⟶ H.obj B} {Y₃ : C' ⟶ H.obj C}
  {Z₁ : P ⟶ K.obj (H.obj A)} {Z₂ : Q ⟶ K.obj (H.obj B)} {Z₃ : R ⟶ K.obj (H.obj C)}
  (e₁ : X₁ ≫ K.map Y₁ ≅ Z₁) (e₂ : X₂ ≫ K.map Y₂ ≅ Z₂) (e₃ : X₃ ≫ K.map Y₃ ≅ Z₃)

/-- The comparison of the nested end at the left, step by step. -/
def stepLeft :
    (S''.tensorHom (S''.tensorHom X₁ X₂) X₃ ≫ K.χLeft A' B' C') ≫
        K.map (S'.tensorHom (S'.tensorHom Y₁ Y₂) Y₃ ≫ H.χLeft A B C) ≅
      S''.tensorHom (S''.tensorHom Z₁ Z₂) Z₃ ≫
        (SymBicatComp.compMonoidal H K).χLeft A B C :=
  endStep K.toPseudofunctor
    (pasteNat (S''.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
      (tensorComparisonNat K.χ.hom (S'.tensorHom Y₁ Y₂) Y₃))
    (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₁ e₂) e₃)
    (H.compEndLeft K A B C)

/-- The comparison of the nested end at the right, step by step. -/
def stepRight :
    (S''.tensorHom X₁ (S''.tensorHom X₂ X₃) ≫ K.χRight A' B' C') ≫
        K.map (S'.tensorHom Y₁ (S'.tensorHom Y₂ Y₃) ≫ H.χRight A B C) ≅
      S''.tensorHom Z₁ (S''.tensorHom Z₂ Z₃) ≫
        (SymBicatComp.compMonoidal H K).χRight A B C :=
  endStep K.toPseudofunctor
    (pasteNat (S''.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
      (tensorComparisonNat K.χ.hom Y₁ (S'.tensorHom Y₂ Y₃)))
    (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso e₁ (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₂ e₃))
    (H.compEndRight K A B C)

/-- The comparison of the nested end at the left is made step by step. -/
theorem splitLeft_compTensorEnd :
    (whiskerRightIso (K.splitLeft X₁ X₂ X₃) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (H.splitLeft Y₁ Y₂ Y₃))).hom ≫
      (compTensorEnd (compTensorEnd e₁ e₂) e₃).hom =
    (stepLeft H K e₁ e₂ e₃).hom ≫
      ((SymBicatComp.compMonoidal H K).splitLeft Z₁ Z₂ Z₃).hom := by
  have hn := core_pasteNat_inv K.χ.hom (b := S''.tensorHom (K.χApp A' B') (𝟙 (K.obj C')))
    (f := ((S'.tensorHom Y₁ Y₂) ×ₘ Y₃ : (S'.tensorObj A' B', C') ⟶ _))
    (S''.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
  have he : (H.compEndLeft K A B C).hom = _ := congrArg Iso.hom (core_move_merge K.χ.hom
    (b := S''.tensorHom (K.χApp (H.obj A) (H.obj B)) (𝟙 (K.obj (H.obj C))))
    (g := ((H.χApp A B) ×ₘ 𝟙 (H.obj C) : (S'.tensorObj (H.obj A) (H.obj B), H.obj C) ⟶ _))
    (K.mapComp (S'.tensorHom (H.χApp A B) (𝟙 (H.obj C))) (H.χApp (S.tensorObj A B) C))
    (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso (Iso.refl _) (λ_ _ ≪≫ K.mapId (H.obj C))))
  refine Eq.trans ?_ (core_split_step K.χ.hom _ _ _ _ _ _
    (core_map₂_split S'.tensor K.toPseudofunctor
      (f := ((S'.tensorHom Y₁ Y₂) ×ₘ Y₃ : (S'.tensorObj A' B', C') ⟶ _))
      (g := ((H.χApp A B) ×ₘ 𝟙 (H.obj C) : (S'.tensorObj (H.obj A) (H.obj B), H.obj C) ⟶ _))
      (fg := (H.tensorEnd Y₁ Y₂ ×ₘ Y₃ : (S'.tensorObj A' B', C') ⟶ _))
      (Iso.prod (Iso.refl _) (ρ_ Y₃)).hom (H.χApp (S.tensorObj A B) C))
    _ _ _ _ _
    (core_split_image S''.tensor
      (P := (S''.tensorObj P Q, R)) (Q := (S''.tensorObj (K.obj A') (K.obj B'), K.obj C'))
      (Q' := (S''.tensorObj (K.obj (H.obj A)) (K.obj (H.obj B)), K.obj (H.obj C)))
      (R'' := (K.obj (H.obj (S.tensorObj A B)), K.obj (H.obj C)))
      (a := (S''.tensorHom X₁ X₂ ×ₘ X₃)) (b := (K.χApp A' B' ×ₘ 𝟙 (K.obj C')))
      (ga := (S''.tensorHom (K.map Y₁) (K.map Y₂) ×ₘ K.map Y₃))
      (b' := (K.χApp (H.obj A) (H.obj B) ×ₘ 𝟙 (K.obj (H.obj C))))
      (ac := (S''.tensorHom Z₁ Z₂ ×ₘ Z₃))
      (d := ((SymBicatComp.compMonoidal H K).χApp A B ×ₘ 𝟙 (K.obj (H.obj C))))
      (Iso.prod (Iso.refl _) (ρ_ X₃)).hom
      (((K.toPseudofunctor.prod K.toPseudofunctor).mapComp
          (S'.tensorHom Y₁ Y₂ ×ₘ Y₃ : (S'.tensorObj A' B', C') ⟶ _)
          (H.χApp A B ×ₘ 𝟙 (H.obj C) : (S'.tensorObj (H.obj A) (H.obj B), H.obj C) ⟶ _)).inv ≫
        (K.toPseudofunctor.prod K.toPseudofunctor).map₂ (Iso.prod (Iso.refl _) (ρ_ Y₃)).hom) _
      (core_comp_map₂ _ _ _ _ _)
      (Iso.prod (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃))).inv
      (S''.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃))).inv
      (Category.assoc _ _ _)
      (Iso.prod (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₁ e₂) e₃).hom
      (Iso.prod (Iso.refl _) (λ_ _ ≪≫ K.mapId (H.obj C))).hom
      (Iso.prod (compTensorEnd e₁ e₂) e₃).hom (Iso.prod (Iso.refl _) (ρ_ Z₃)).hom ?_)) |>.trans ?_
  rotate_left
  · exact Prod.ext (core_split_fst K.toPseudofunctor (tensorComparisonNat K.χ.hom Y₁ Y₂)
      (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₁ e₂))
      (core_split_snd K.toPseudofunctor e₃)
  rotate_left
  · rfl
  exact (eq_whisker (core_endStep_hom K.toPseudofunctor
    (pasteNat (S''.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
      (tensorComparisonNat K.χ.hom (S'.tensorHom Y₁ Y₂) Y₃))
    (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₁ e₂) e₃)
    _ hn he) _).symm

/-- The comparison of the nested end at the right is made step by step. -/
theorem splitRight_compTensorEnd :
    (whiskerRightIso (K.splitRight X₁ X₂ X₃) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (H.splitRight Y₁ Y₂ Y₃))).hom ≫
      (compTensorEnd e₁ (compTensorEnd e₂ e₃)).hom =
    (stepRight H K e₁ e₂ e₃).hom ≫
      ((SymBicatComp.compMonoidal H K).splitRight Z₁ Z₂ Z₃).hom := by
  have hn := core_pasteNat_inv K.χ.hom (b := S''.tensorHom (𝟙 (K.obj A')) (K.χApp B' C'))
    (f := (Y₁ ×ₘ (S'.tensorHom Y₂ Y₃) : (A', S'.tensorObj B' C') ⟶ _))
    (S''.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
  have he : (H.compEndRight K A B C).hom = _ := congrArg Iso.hom (core_move_merge K.χ.hom
    (b := S''.tensorHom (𝟙 (K.obj (H.obj A))) (K.χApp (H.obj B) (H.obj C)))
    (g := (𝟙 (H.obj A) ×ₘ (H.χApp B C) : (H.obj A, S'.tensorObj (H.obj B) (H.obj C)) ⟶ _))
    (K.mapComp (S'.tensorHom (𝟙 (H.obj A)) (H.χApp B C)) (H.χApp A (S.tensorObj B C)))
    (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso (λ_ _ ≪≫ K.mapId (H.obj A)) (Iso.refl _)))
  refine Eq.trans ?_ (core_split_step K.χ.hom _ _ _ _ _ _
    (core_map₂_split S'.tensor K.toPseudofunctor
      (f := (Y₁ ×ₘ (S'.tensorHom Y₂ Y₃) : (A', S'.tensorObj B' C') ⟶ _))
      (g := (𝟙 (H.obj A) ×ₘ (H.χApp B C) : (H.obj A, S'.tensorObj (H.obj B) (H.obj C)) ⟶ _))
      (fg := (Y₁ ×ₘ H.tensorEnd Y₂ Y₃ : (A', S'.tensorObj B' C') ⟶ _))
      (Iso.prod (ρ_ Y₁) (Iso.refl _)).hom (H.χApp A (S.tensorObj B C)))
    _ _ _ _ _
    (core_split_image S''.tensor
      (P := (P, S''.tensorObj Q R)) (Q := (K.obj A', S''.tensorObj (K.obj B') (K.obj C')))
      (Q' := (K.obj (H.obj A), S''.tensorObj (K.obj (H.obj B)) (K.obj (H.obj C))))
      (R'' := (K.obj (H.obj A), K.obj (H.obj (S.tensorObj B C))))
      (a := (X₁ ×ₘ S''.tensorHom X₂ X₃)) (b := (𝟙 (K.obj A') ×ₘ K.χApp B' C'))
      (ga := (K.map Y₁ ×ₘ S''.tensorHom (K.map Y₂) (K.map Y₃)))
      (b' := (𝟙 (K.obj (H.obj A)) ×ₘ K.χApp (H.obj B) (H.obj C)))
      (ac := (Z₁ ×ₘ S''.tensorHom Z₂ Z₃))
      (d := (𝟙 (K.obj (H.obj A)) ×ₘ (SymBicatComp.compMonoidal H K).χApp B C))
      (Iso.prod (ρ_ X₁) (Iso.refl _)).hom
      (((K.toPseudofunctor.prod K.toPseudofunctor).mapComp
          (Y₁ ×ₘ S'.tensorHom Y₂ Y₃ : (A', S'.tensorObj B' C') ⟶ _)
          (𝟙 (H.obj A) ×ₘ H.χApp B C : (H.obj A, S'.tensorObj (H.obj B) (H.obj C)) ⟶ _)).inv ≫
        (K.toPseudofunctor.prod K.toPseudofunctor).map₂ (Iso.prod (ρ_ Y₁) (Iso.refl _)).hom) _
      (core_comp_map₂ _ _ _ _ _)
      (Iso.prod (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃)).inv
      (S''.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃)).inv
      (Category.assoc _ _ _)
      (Iso.prod e₁ (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₂ e₃)).hom
      (Iso.prod (λ_ _ ≪≫ K.mapId (H.obj A)) (Iso.refl _)).hom
      (Iso.prod e₁ (compTensorEnd e₂ e₃)).hom (Iso.prod (ρ_ Z₁) (Iso.refl _)).hom ?_)) |>.trans ?_
  rotate_left
  · exact Prod.ext (core_split_snd K.toPseudofunctor e₁)
      (core_split_fst K.toPseudofunctor (tensorComparisonNat K.χ.hom Y₂ Y₃)
        (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₂ e₃))
  rotate_left
  · rfl
  exact (eq_whisker (core_endStep_hom K.toPseudofunctor
    (pasteNat (S''.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
      (tensorComparisonNat K.χ.hom Y₁ (S'.tensorHom Y₂ Y₃)))
    (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso e₁ (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso e₂ e₃)) _ hn he)
    _).symm

/-- The inverse naturality squares of the associator at composites, through 2-cells of the three
factors. -/
theorem assocNat_symm_squareComm (T : TensorAssociator M'') {P₀ Q₀ R₀ P₁ Q₁ R₁ P₂ Q₂ R₂ : M''}
    (f : P₀ ⟶ P₁) (g : Q₀ ⟶ Q₁) (h : R₀ ⟶ R₁) {f' : P₁ ⟶ P₂} {g' : Q₁ ⟶ Q₂} {h' : R₁ ⟶ R₂}
    {p : P₀ ⟶ P₂} {q : Q₀ ⟶ Q₂} {r : R₀ ⟶ R₂} (e : f ≫ f' ≅ p) (d : g ≫ g' ≅ q)
    (c : h ≫ h' ≅ r) :
    SquareComm (pasteNat (T.assocNat f g h).symm (T.assocNat f' g' h').symm)
      (T.assocNat p q r).symm
      (tensorator T.tensor _ _ _ _ ≪≫
        T.tensorHomIso (tensorator T.tensor _ _ _ _ ≪≫ T.tensorHomIso e d) c).hom
      (tensorator T.tensor _ _ _ _ ≪≫
        T.tensorHomIso e (tensorator T.tensor _ _ _ _ ≪≫ T.tensorHomIso d c)).hom := by
  have h₁ : LegsComm (sqVPaste (T.assocNat f g h) (T.assocNat f' g' h'))
      (T.assocNat (f ≫ f') (g ≫ g') (h ≫ h'))
      ((tensorator T.tensor _ _ h h').hom ≫
        T.tensor.map₂ ((tensorator T.tensor f f' g g').hom ×ₘ 𝟙 (h ≫ h')))
      ((tensorator T.tensor f f' _ _).hom ≫
        T.tensor.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator T.tensor g g' h h').hom)) :=
    T.assocNat_comp f g h f' g' h'
  have h₂ : LegsComm (T.assocNat (f ≫ f') (g ≫ g') (h ≫ h')) (T.assocNat p q r)
      (T.tensorHomIso (T.tensorHomIso e d) c).hom (T.tensorHomIso e (T.tensorHomIso d c)).hom :=
    T.associator.hom.naturality_naturality
      (f := (((f ≫ f') ×ₘ (g ≫ g')) ×ₘ (h ≫ h') : ((P₀, Q₀), R₀) ⟶ ((P₂, Q₂), R₂)))
      (g := ((p ×ₘ q) ×ₘ r : ((P₀, Q₀), R₀) ⟶ ((P₂, Q₂), R₂))) (Iso.prod (Iso.prod e d) c).hom
  have h := SquareComm.of_legsComm (h₁.comp h₂)
  rw [sqVPaste_symm] at h
  simp only [Iso.trans_hom, TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.assoc, ← PrelaxFunctor.map₂_comp] at h ⊢
  simpa using h

/-- The transported associativity square of a composite. -/
theorem compωSquareAt :
    SquareComm (pasteNat (K.ωSquareAt X₁ X₂ X₃) (K.mapSquare (H.ωSquareAt Y₁ Y₂ Y₃)))
      ((SymBicatComp.compMonoidal H K).ωSquareAt Z₁ Z₂ Z₃)
      (compTensorEnd (compTensorEnd e₁ e₂) e₃).hom
      (compTensorEnd e₁ (compTensorEnd e₂ e₃)).hom := by
  have hω : SquareComm
      (pasteNat (pasteNat (S''.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
        (tensorComparisonNat K.χ.hom (S'.tensorHom Y₁ Y₂) Y₃))
        (K.mapSquare (S'.assocNat Y₁ Y₂ Y₃)))
      (pasteNat (S''.assocNat (K.map Y₁) (K.map Y₂) (K.map Y₃))
        (pasteNat (S''.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
          (tensorComparisonNat K.χ.hom Y₁ (S'.tensorHom Y₂ Y₃))))
      (K.ωSquare A' B' C').symm.hom (K.ωSquare (H.obj A) (H.obj B) (H.obj C)).symm.hom :=
    (SquareComm.associator_hom _ _ _).comp (K.ω_naturality Y₁ Y₂ Y₃)
  have hn := SquareComm.transpose _ _ _ _ (K.ωSquare A' B' C')
    (K.ωSquare (H.obj A) (H.obj B) (H.obj C)) (SquareComm.inv _ _ hω)
  erw [← K.toPseudofunctor.mapSquare_symm] at hn
  have core := SquareComm.endStep K.toPseudofunctor _ _ _ _ _ _ hn
    (assocNat_symm_squareComm S'' X₁ X₂ X₃ e₁ e₂ e₃) (H.compωSquare K A B C)
  have hpair := SquareComm.inv _ _ (SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (pasteNat (S''.assocNat X₁ X₂ X₃).symm (K.ωSquare A' B' C'))
    (pasteNat (S'.assocNat Y₁ Y₂ Y₃).symm (H.ωSquare A B C))
    (K.splitLeft X₁ X₂ X₃) (K.splitRight X₁ X₂ X₃) (H.splitLeft Y₁ Y₂ Y₃)
    (H.splitRight Y₁ Y₂ Y₃))
  have h := hpair.comp (core.comp (conjSquare_squareComm _
    ((SymBicatComp.compMonoidal H K).splitLeft Z₁ Z₂ Z₃)
    ((SymBicatComp.compMonoidal H K).splitRight Z₁ Z₂ Z₃)))
  have hl := (Iso.inv_comp_eq _).2 (splitLeft_compTensorEnd H K e₁ e₂ e₃).symm
  have hr := (Iso.inv_comp_eq _).2 (splitRight_compTensorEnd H K e₁ e₂ e₃).symm
  exact (congrArg₂ (SquareComm _ _) hl hr).mp h

end

/-- The comparison of an identity 1-cell followed by the image of one. -/
abbrev idEndIso (X : M) : 𝟙 (K.obj (H.obj X)) ≫ K.map (𝟙 (H.obj X)) ≅ 𝟙 (K.obj (H.obj X)) :=
  λ_ _ ≪≫ K.mapId (H.obj X)

/-- The comparison at the left end is a comparison of ends. -/
theorem compEndLeft_eq (A B C : M) :
    H.compEndLeft K A B C = compTensorEnd (H := H) (X₁ := K.χApp (H.obj A) (H.obj B))
      (Y₁ := H.χApp A B) (Iso.refl _) (H.idEndIso K C) :=
  core_move_merge K.χ.hom
    (g := (H.χApp A B ×ₘ 𝟙 (H.obj C) : (S'.tensorObj (H.obj A) (H.obj B), H.obj C) ⟶ _))
    (K.mapComp _ _) _

/-- The comparison at the right end is a comparison of ends. -/
theorem compEndRight_eq (A B C : M) :
    H.compEndRight K A B C = compTensorEnd (H := H) (X₂ := K.χApp (H.obj B) (H.obj C))
      (Y₂ := H.χApp B C) (H.idEndIso K A) (Iso.refl _) :=
  core_move_merge K.χ.hom
    (g := (𝟙 (H.obj A) ×ₘ H.χApp B C : (H.obj A, S'.tensorObj (H.obj B) (H.obj C)) ⟶ _))
    (K.mapComp _ _) _

/-- The square of two squares tensored, through `χ`. -/
def tensorSquare {P P' Q Q' : M'} {A A' B B' : M} {p : P ⟶ P'} {q : Q ⟶ Q'} {X : P ⟶ H.obj A}
    {X' : P' ⟶ H.obj A'} {Y : Q ⟶ H.obj B} {Y' : Q' ⟶ H.obj B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (σ : p ≫ X' ≅ X ≫ H.map f) (τ : q ≫ Y' ≅ Y ≫ H.map g) :
    S'.tensorHom p q ≫ H.tensorEnd X' Y' ≅ H.tensorEnd X Y ≫ H.map (S.tensorHom f g) :=
  pasteNat (S'.tensorNat σ τ) (tensorComparisonNat H.χ.hom f g)

variable {H K} in
/-- Tensored squares of a composite. -/
theorem compTensorSquare {P P₂ Q Q₂ : M''} {A' A₂' B' B₂' : M'} {A A₂ B B₂ : M} {p : P ⟶ P₂}
    {q : Q ⟶ Q₂} {p' : A' ⟶ A₂'} {q' : B' ⟶ B₂'} {f : A ⟶ A₂} {g : B ⟶ B₂}
    {X₁ : P ⟶ K.obj A'} {X₁' : P₂ ⟶ K.obj A₂'} {X₂ : Q ⟶ K.obj B'} {X₂' : Q₂ ⟶ K.obj B₂'}
    {Y₁ : A' ⟶ H.obj A} {Y₁' : A₂' ⟶ H.obj A₂} {Y₂ : B' ⟶ H.obj B} {Y₂' : B₂' ⟶ H.obj B₂}
    {Z₁ : P ⟶ K.obj (H.obj A)} {Z₁' : P₂ ⟶ K.obj (H.obj A₂)} {Z₂ : Q ⟶ K.obj (H.obj B)}
    {Z₂' : Q₂ ⟶ K.obj (H.obj B₂)} {e₁ : X₁ ≫ K.map Y₁ ≅ Z₁} {e₁' : X₁' ≫ K.map Y₁' ≅ Z₁'}
    {e₂ : X₂ ≫ K.map Y₂ ≅ Z₂} {e₂' : X₂' ≫ K.map Y₂' ≅ Z₂'}
    {σK : p ≫ X₁' ≅ X₁ ≫ K.map p'} {τK : q ≫ X₂' ≅ X₂ ≫ K.map q'}
    {σH : p' ≫ Y₁' ≅ Y₁ ≫ H.map f} {τH : q' ≫ Y₂' ≅ Y₂ ≫ H.map g}
    {σc : p ≫ Z₁' ≅ Z₁ ≫ K.map (H.map f)} {τc : q ≫ Z₂' ≅ Z₂ ≫ K.map (H.map g)}
    (hσ : SquareComm (pasteNat σK (K.mapSquare σH)) σc e₁.hom e₁'.hom)
    (hτ : SquareComm (pasteNat τK (K.mapSquare τH)) τc e₂.hom e₂'.hom) :
    SquareComm (pasteNat (K.tensorSquare σK τK) (K.mapSquare (H.tensorSquare σH τH)))
      ((SymBicatComp.compMonoidal H K).tensorSquare σc τc) (compTensorEnd e₁ e₂).hom
      (compTensorEnd e₁' e₂').hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.inv _ _ (SymBicatComp.aux2_chiMove K σH τH))).comp
      (SquareComm.associator_inv _ _ _)) _).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm hσ hτ)) _

/-- The isomorphism of tensored ends. -/
abbrev tensorEndIso {P Q : M'} {A B : M} {X X' : P ⟶ H.obj A} {Y Y' : Q ⟶ H.obj B} (e : X ≅ X')
    (d : Y ≅ Y') : H.tensorEnd X Y ≅ H.tensorEnd X' Y' :=
  whiskerRightIso (S'.tensorHomIso e d) _

/-- The end of two identities is `χ`. -/
def unitEnd (A B : M) : H.tensorEnd (𝟙 (H.obj A)) (𝟙 (H.obj B)) ≅ H.χApp A B :=
  whiskerRightIso (S'.tensorIdIso _ _) _ ≪≫ λ_ _

variable {H K} in
/-- The comparison of ends is natural in the 1-cells. -/
theorem compTensorEnd_congr {P Q : M''} {A' B' : M'} {A B : M} {X₁ X₁' : P ⟶ K.obj A'}
    {X₂ X₂' : Q ⟶ K.obj B'} {Y₁ Y₁' : A' ⟶ H.obj A} {Y₂ Y₂' : B' ⟶ H.obj B}
    {Z₁ Z₁' : P ⟶ K.obj (H.obj A)} {Z₂ Z₂' : Q ⟶ K.obj (H.obj B)}
    {e₁ : X₁ ≫ K.map Y₁ ≅ Z₁} {e₁' : X₁' ≫ K.map Y₁' ≅ Z₁'} {e₂ : X₂ ≫ K.map Y₂ ≅ Z₂}
    {e₂' : X₂' ≫ K.map Y₂' ≅ Z₂'} {x₁ : X₁ ≅ X₁'} {x₂ : X₂ ≅ X₂'} {y₁ : Y₁ ≅ Y₁'} {y₂ : Y₂ ≅ Y₂'}
    {z₁ : Z₁ ≅ Z₁'} {z₂ : Z₂ ≅ Z₂'}
    (h₁ : (whiskerRightIso x₁ _ ≪≫ whiskerLeftIso _ (K.map₂Iso y₁)).hom ≫ e₁'.hom =
      e₁.hom ≫ z₁.hom)
    (h₂ : (whiskerRightIso x₂ _ ≪≫ whiskerLeftIso _ (K.map₂Iso y₂)).hom ≫ e₂'.hom =
      e₂.hom ≫ z₂.hom) :
    (whiskerRightIso (K.tensorEndIso x₁ x₂) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (H.tensorEndIso y₁ y₂))).hom ≫ (compTensorEnd e₁' e₂').hom =
      (compTensorEnd e₁ e₂).hom ≫
        ((SymBicatComp.compMonoidal H K).tensorEndIso z₁ z₂).hom := by
  exact core_move_congr K.χ.hom
    (x := S''.tensorHom X₁ X₂) (f := (Y₁ ×ₘ Y₂ : (A', B') ⟶ _))
    (f' := (Y₁' ×ₘ Y₂' : (A', B') ⟶ _)) (S''.tensorHomIso x₁ x₂).hom (Iso.prod y₁ y₂).hom
    (K.map₂ (H.tensorEndIso y₁ y₂).hom) _ (K.mapComp _ _).hom (core_map₂_whiskerRight _ _ _) _ _
    (S''.tensorHomIso z₁ z₂).hom
    (core_merge_congr S''.tensor (x := (X₁ ×ₘ X₂ : (P, Q) ⟶ _)) (x' := (X₁' ×ₘ X₂' : (P, Q) ⟶ _))
      (f := (K.map Y₁ ×ₘ K.map Y₂ : (K.obj A', K.obj B') ⟶ _))
      (f' := (K.map Y₁' ×ₘ K.map Y₂' : (K.obj A', K.obj B') ⟶ _))
      (z := (Z₁ ×ₘ Z₂ : (P, Q) ⟶ _)) (z' := (Z₁' ×ₘ Z₂' : (P, Q) ⟶ _)) (Iso.prod x₁ x₂).hom
      (Iso.prod (K.map₂Iso y₁) (K.map₂Iso y₂)).hom (Iso.prod e₁ e₂).hom
      (Iso.prod e₁' e₂').hom (Iso.prod z₁ z₂).hom (Prod.ext h₁ h₂))

/-- The comparison of two identity ends. -/
theorem unitEnd_compTensorEnd (A B : M) :
    (whiskerRightIso (K.unitEnd (H.obj A) (H.obj B)) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (H.unitEnd A B))).hom =
      (compTensorEnd (H.idEndIso K A) (H.idEndIso K B)).hom ≫
        ((SymBicatComp.compMonoidal H K).unitEnd A B).hom := by
  exact core_move_unit K.χ.hom (a₀ := (H.obj A, H.obj B)) (S''.tensorIdIso _ _).hom
    (K.map₂ (H.unitEnd A B).hom) (K.mapComp _ _).hom (core_map₂_unit _ _ _) _
    (core_merge_unit S''.tensor (a := (K.obj (H.obj A), K.obj (H.obj B)))
      (f := (K.map (𝟙 (H.obj A)) ×ₘ K.map (𝟙 (H.obj B)) : (K.obj (H.obj A), K.obj (H.obj B)) ⟶ _))
      (Iso.prod (K.mapId (H.obj A)) (K.mapId (H.obj B))).hom)

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
