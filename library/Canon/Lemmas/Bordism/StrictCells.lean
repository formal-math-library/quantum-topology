/-
Strict homomorphisms into the oriented bordism bicategory, cell by cell.
-/
import Canon.Lemmas.Bordism.Oriented.LineCells

/-!
# Strict homomorphisms into the oriented bordism bicategory, cell by cell

The three maps of a strict homomorphism (`BordismB.BicategoryCells`, `BordismB.MonoidalCells`)
preserve each operation.  Its values have the types of the operations of the oriented bordism
bicategory only up to equalities of manifolds and bordisms, so a cell is said to lie over one of
that bicategory, and what is proved there is carried back.

## Main definitions

* `BordismB.BicategoryCells.LiesOver hom f F`: the 1-cell `f` lies over the bordism `F`.
* `BordismB.BicategoryCells.LinesOver hom f F L M`: so do lines `L` of its bordism over lines `M`.

## Main results

* `BordismB.BicategoryCells.map_id`, `map₂_comp`, `map₂_whiskerLeft`, `map₂_associator` and the
  like: the operations of a bicategory are preserved.
* `BordismB.BicategoryCells.isLineClass_of_linesOver`, `BordismB.BicategoryCells.exists_squareMap`:
  the diffeomorphisms behind the 2-cells are carried back.
* `BordismB.MonoidalCells.liesOver_assoc` and the like: the structure 1-cells.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismB

variable {m : ℕ}

namespace BicategoryCells

section Strict

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C → Oriented.CobBicat m}
  {hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
  (K : BicategoryCells m C obj hom hom₂) {a b c d : C}

include K

/-- What holds for all strict pseudofunctors holds for the three maps. -/
theorem of_strictPseudofunctor {P : PrelaxFunctorStruct C (Oriented.CobBicat m) → Prop}
    (h : ∀ F : StrictPseudofunctor C (Oriented.CobBicat m), P F.toPrelaxFunctorStruct) :
    P { obj := obj, map := hom, map₂ := hom₂ } := by
  obtain ⟨F, e⟩ := K.exists_strictPseudofunctor
  exact e ▸ h F

/-- The bordism of an identity is the identity. -/
theorem map_id (a : C) : hom (𝟙 a) = 𝟙 (obj a) :=
  K.of_strictPseudofunctor (P := fun G => G.map (𝟙 a) = 𝟙 (G.obj a)) fun F => F.map_id a

/-- The class of an identity is the identity. -/
theorem map₂_id (f : a ⟶ b) : hom₂ (𝟙 f) = 𝟙 (hom f) :=
  K.of_strictPseudofunctor (P := fun G => G.map₂ (𝟙 f) = 𝟙 (G.map f)) fun F => F.map₂_id f

/-- The class of a composite is the composite of the classes. -/
theorem map₂_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) : hom₂ (η ≫ θ) = hom₂ η ≫ hom₂ θ :=
  K.of_strictPseudofunctor (P := fun G => G.map₂ (η ≫ θ) = G.map₂ η ≫ G.map₂ θ)
    fun F => F.map₂_comp η θ

/-- Whiskering on the left is preserved. -/
theorem map₂_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    HEq (hom₂ (f ◁ η)) (hom f ◁ hom₂ η) :=
  K.of_strictPseudofunctor (P := fun G => HEq (G.map₂ (f ◁ η)) (G.map f ◁ G.map₂ η)) fun F => by
    simp [F.map₂_whisker_left, F.mapComp_eq_eqToIso]

/-- Whiskering on the right is preserved. -/
theorem map₂_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    HEq (hom₂ (η ▷ h)) (hom₂ η ▷ hom h) :=
  K.of_strictPseudofunctor (P := fun G => HEq (G.map₂ (η ▷ h)) (G.map₂ η ▷ G.map h)) fun F => by
    simp [F.map₂_whisker_right, F.mapComp_eq_eqToIso]

/-- The associators are preserved. -/
theorem map₂_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (hom₂ (α_ f g h).hom) (α_ (hom f) (hom g) (hom h)).hom :=
  K.of_strictPseudofunctor
    (P := fun G => HEq (G.map₂ (α_ f g h).hom) (α_ (G.map f) (G.map g) (G.map h)).hom) fun F => by
    simp [F.map₂_associator, F.mapComp_eq_eqToIso]

/-- The left unitors are preserved. -/
theorem map₂_leftUnitor (f : a ⟶ b) : HEq (hom₂ (λ_ f).hom) (λ_ (hom f)).hom :=
  K.of_strictPseudofunctor (P := fun G => HEq (G.map₂ (λ_ f).hom) (λ_ (G.map f)).hom) fun F => by
    simp [F.map₂_left_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]

/-- The right unitors are preserved. -/
theorem map₂_rightUnitor (f : a ⟶ b) : HEq (hom₂ (ρ_ f).hom) (ρ_ (hom f)).hom :=
  K.of_strictPseudofunctor (P := fun G => HEq (G.map₂ (ρ_ f).hom) (ρ_ (G.map f)).hom) fun F => by
    simp [F.map₂_right_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]

end Strict

section Gluing

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C → ClosedOrientedManifold m}
  {hom : ∀ {a b : C}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : BicategoryCells m C obj hom hom₂) {a b c d : C}

/-- The inclusion of the first piece of a composite is that of the gluing. -/
theorem inl_heq (f : a ⟶ b) (g : b ⟶ c) : HEq (K.inl f g) (glueL (hom f) (hom g)) :=
  cast_heq _ _

/-- The inclusion of the second piece of a composite is that of the gluing. -/
theorem inr_heq (f : a ⟶ b) (g : b ⟶ c) : HEq (K.inr f g) (glueR (hom f) (hom g)) :=
  cast_heq _ _

end Gluing

section Over

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C → Oriented.CobBicat m}
  {hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
  {a b c d : C} {X Y Z W : Oriented.CobBicat m}

/-- The 1-cell `f` lies over the bordism `F`: its ends and its bordism are those of `F`. -/
def LiesOver (hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)) (f : a ⟶ b) (F : X ⟶ Y) : Prop :=
  obj a = X ∧ obj b = Y ∧ HEq (hom f) F

/-- A 1-cell lies over its own bordism. -/
theorem LiesOver.refl (f : a ⟶ b) : LiesOver hom f (hom f) :=
  ⟨rfl, rfl, HEq.rfl⟩

/-- The bordism of a 1-cell has the points of the bordism which it lies over. -/
theorem LiesOver.carrier_eq {f : a ⟶ b} {F : X ⟶ Y} (h : LiesOver hom f F) :
    BordismB.carrier (hom f) = BordismB.carrier F := by
  obtain ⟨rfl, rfl, hf⟩ := h
  obtain rfl := eq_of_heq hf
  rfl

/-- A composite lies over the composite. -/
theorem LiesOver.comp (K : BicategoryCells m C obj hom hom₂) {f : a ⟶ b} {g : b ⟶ c} {F : X ⟶ Y}
    {G : Y ⟶ Z} (hf : LiesOver hom f F) (hg : LiesOver hom g G) :
    LiesOver hom (f ≫ g) (F ≫ G) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, rfl, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨rfl, rfl, heq_of_eq (K.hom_comp f g)⟩

/-- An identity lies over the identity. -/
theorem liesOver_id (K : BicategoryCells m C obj hom hom₂) (h : obj a = X) :
    LiesOver hom (𝟙 a) (𝟙 X) := by
  subst h
  exact ⟨rfl, rfl, heq_of_eq (K.map_id a)⟩

/-- The lines `L` of the bordism of `f` are the lines `M` of the bordism `F` which it lies over. -/
def LinesOver (hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)) (f : a ⟶ b) (F : X ⟶ Y)
    (L : BordismB.carrier (hom f) → (obj a).as.carrier ⊕ (obj b).as.carrier → Prop)
    (M : BordismB.carrier F → X.as.carrier ⊕ Y.as.carrier → Prop) : Prop :=
  LiesOver hom f F ∧ HEq L M

/-- The lines of a product depend on the bordism only. -/
theorem LiesOver.productLines {f : a ⟶ b} {F : X ⟶ Y} (h : LiesOver hom f F) :
    LinesOver hom f F productLines productLines := by
  refine ⟨h, ?_⟩
  obtain ⟨rfl, rfl, hf⟩ := h
  obtain rfl := eq_of_heq hf
  rfl

/-- The lines of a composite depend on the two bordisms and their lines only. -/
theorem LinesOver.comp (K : BicategoryCells m C obj hom hom₂) {f : a ⟶ b} {g : b ⟶ c}
    {F : X ⟶ Y} {G : Y ⟶ Z} {L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {L' : (hom g).carrier → (obj b).carrier ⊕ (obj c).carrier → Prop}
    {M : BordismB.carrier F → X.carrier ⊕ Y.carrier → Prop}
    {M' : BordismB.carrier G → Y.carrier ⊕ Z.carrier → Prop} (hf : LinesOver hom f F L M)
    (hg : LinesOver hom g G L' M') :
    LinesOver hom (f ≫ g) (F ≫ G) (K.compLines (f := f) (g := g) L L')
      ((Oriented.CobBicat.bicategoryCells m).compLines (f := F) (g := G) M M') := by
  refine ⟨hf.1.comp K hg.1, ?_⟩
  obtain ⟨⟨rfl, rfl, hf⟩, hL⟩ := hf
  obtain ⟨⟨-, rfl, hg⟩, hL'⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hL'
  have e := K.hom_comp f g
  have hl := K.inl_heq f g
  have hr := K.inr_heq f g
  beta_reduce
  unfold compLines
  generalize K.inl f g = i at *
  generalize K.inr f g = j at *
  generalize hom (f ≫ g) = S at *
  subst e
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  rfl

/-- A 2-cell whose class follows the lines of the bordisms below follows the lines of the
bordisms of its ends. -/
theorem isLineClass_of_linesOver {f g : a ⟶ b} {η : f ⟶ g} {F G : X ⟶ Y} {ζ : F ⟶ G}
    {L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {L' : (hom g).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {M : BordismB.carrier F → X.carrier ⊕ Y.carrier → Prop}
    {M' : BordismB.carrier G → X.carrier ⊕ Y.carrier → Prop} (hf : LinesOver hom f F L M)
    (hg : LinesOver hom g G L' M') (hη : HEq (hom₂ η) ζ)
    (h : TwoBordism.Class.IsLineClass M M' ζ) :
    TwoBordism.Class.IsLineClass L L' (hom₂ η) := by
  obtain ⟨⟨rfl, rfl, hf⟩, hL⟩ := hf
  obtain ⟨⟨-, -, hg⟩, hL'⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hL'
  obtain rfl := eq_of_heq hη
  exact h

/-- The inverse of an invertible 2-cell lies over the inverse. -/
theorem inv_heq (K : BicategoryCells m C obj hom hom₂) {f g : a ⟶ b} {e : f ≅ g} {F G : X ⟶ Y}
    {ε : F ≅ G} (hf : LiesOver hom f F) (hg : LiesOver hom g G) (h : HEq (hom₂ e.hom) ε.hom) :
    HEq (hom₂ e.inv) ε.inv := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, -, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  refine heq_of_eq ?_
  rw [← cancel_epi ε.hom, ε.hom_inv_id, ← eq_of_heq h]
  exact (K.map₂_comp e.hom e.inv).symm.trans ((congrArg hom₂ e.hom_inv_id).trans (K.map₂_id f))

/-- A 2-cell over the class of a mapping cylinder of a square of bordisms comes from a square map,
which matches the same pieces. -/
theorem exists_squareMap (K : BicategoryCells m C obj hom hom₂) {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c}
    {G : c ⟶ d} {η : F ≫ P ⟶ Q ≫ G} {F' : X ⟶ Y} {P' : Y ⟶ W} {Q' : X ⟶ Z} {G' : Z ⟶ W}
    {η' : F' ≫ P' ⟶ Q' ≫ G'} (hF : LiesOver hom F F') (hP : LiesOver hom P P')
    (hQ : LiesOver hom Q Q') (hG : LiesOver hom G G') (hη : HEq (hom₂ η) η')
    {Θ' : BordismB.carrier (F' ≫ P') → BordismB.carrier (Q' ≫ G')}
    (h₁ : TwoBordism.Class.IsMappingCylinder η' Θ')
    (h₂ : IsLineMap ((Oriented.CobBicat.bicategoryCells m).compLines collarLines productLines)
      ((Oriented.CobBicat.bicategoryCells m).compLines productLines collarLines) Θ') :
    ∃ Θ : K.SquareMap η, ∀ {M₀ N₀ : ClosedOrientedManifold m} (S : BordismB M₀ N₀)
      (i : S.carrier → (hom F).carrier) (i' : S.carrier → (hom G).carrier)
      (j : S.carrier → BordismB.carrier F') (j' : S.carrier → BordismB.carrier G'), HEq i j →
      HEq i' j' → IsPieceMap Θ' S (fun p => glueL F' P' (j p)) (fun p => glueR Q' G' (j' p)) →
        Θ.Matches S i i' := by
  obtain ⟨rfl, rfl, hF⟩ := hF
  obtain ⟨-, rfl, hP⟩ := hP
  obtain ⟨-, rfl, hQ⟩ := hQ
  obtain ⟨-, -, hG⟩ := hG
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hG
  suffices h : ∃ Θ : (hom (F ≫ P)).carrier → (hom (Q ≫ G)).carrier,
      (TwoBordism.Class.IsMappingCylinder (hom₂ η) Θ ∧
        IsLineMap (K.compLines (f := F) (g := P) collarLines productLines)
          (K.compLines (f := Q) (g := G) productLines collarLines) Θ) ∧
      ∀ {M₀ N₀ : ClosedOrientedManifold m} (S : BordismB M₀ N₀) (i : S.carrier → (hom F).carrier)
        (i' : S.carrier → (hom G).carrier),
        IsPieceMap Θ' S (fun p => glueL (hom F) (hom P) (i p))
          (fun p => glueR (hom Q) (hom G) (i' p)) →
        IsPieceMap Θ S (fun p => K.inl F P (i p)) (fun p => K.inr Q G (i' p)) by
    obtain ⟨Θ, h, h'⟩ := h
    refine ⟨⟨Θ, h⟩, fun S i i' j j' hi hi' hS => ?_⟩
    obtain rfl := eq_of_heq hi
    obtain rfl := eq_of_heq hi'
    exact h' S i i' hS
  have l₁ : HEq (K.compLines (f := F) (g := P) collarLines productLines) _ :=
    (LinesOver.comp K ⟨⟨rfl, rfl, HEq.rfl⟩, HEq.rfl⟩ ⟨⟨rfl, rfl, HEq.rfl⟩, HEq.rfl⟩).2
  have l₂ : HEq (K.compLines (f := Q) (g := G) productLines collarLines) _ :=
    (LinesOver.comp K ⟨⟨rfl, rfl, HEq.rfl⟩, HEq.rfl⟩ ⟨⟨rfl, rfl, HEq.rfl⟩, HEq.rfl⟩).2
  have e₁ := K.hom_comp F P
  have e₂ := K.hom_comp Q G
  have hl := K.inl_heq F P
  have hr := K.inr_heq Q G
  generalize K.compLines (f := F) (g := P) collarLines productLines = L at *
  generalize K.compLines (f := Q) (g := G) productLines collarLines = L' at *
  generalize K.inl F P = i at *
  generalize K.inr Q G = j at *
  generalize hom₂ η = η₁ at *
  generalize hom (F ≫ P) = S₁ at *
  generalize hom (Q ≫ G) = S₂ at *
  subst e₁ e₂
  obtain rfl := eq_of_heq l₁
  obtain rfl := eq_of_heq l₂
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hη
  exact ⟨Θ', ⟨h₁, h₂⟩, fun _ _ _ h => h⟩

/-- A 1-cell over a product is a product. -/
theorem LiesOver.isProductOver {f : a ⟶ b} {F : X ⟶ Y} (h : LiesOver hom f F) {α β : Type}
    {e : α → β} (hF : IsProductOver F e) : IsProductOver (hom f) e := by
  obtain ⟨rfl, rfl, hf⟩ := h
  obtain rfl := eq_of_heq hf
  exact hF

/-- When `f` and `g` lie over the bordisms of a diffeomorphism and of its inverse, and `η`, `ε` over
the cancellations of these, then `η` and `ε` follow the segments. -/
theorem isLineClass_unit (K : BicategoryCells m C obj hom hom₂) {f : a ⟶ b} {g : b ⟶ a}
    {φ : Oriented.CobBicat.Tight X Y}
    (h : LiesOver hom f (Oriented.CobBicat.companion φ) ∧
      LiesOver hom g (Oriented.CobBicat.companion φ.symm))
    {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hη : HEq (hom₂ η) (Oriented.CobBicat.cancelMarks (Oriented.CobBicat.Tight.trans_symm φ)).inv)
    (hε : HEq (hom₂ ε) (Oriented.CobBicat.cancelMarks (Oriented.CobBicat.Tight.symm_trans φ)).hom) :
    TwoBordism.Class.IsLineClass productLines K.productLines₂ (hom₂ η) ∧
      TwoBordism.Class.IsLineClass K.productLines₂ productLines (hom₂ ε) :=
  ⟨isLineClass_of_linesOver (liesOver_id K h.1.1).productLines
      (h.1.productLines.comp K h.2.productLines) hη (Oriented.CobBicat.isLineClass_cancelMarks _).2,
    isLineClass_of_linesOver (h.2.productLines.comp K h.1.productLines)
      (liesOver_id K h.1.2.1).productLines hε (Oriented.CobBicat.isLineClass_cancelMarks _).1⟩

end Over

end BicategoryCells

namespace MonoidalCells

open Oriented Oriented.CobBicat BicategoryCells

/-- Composites of equal maps are equal. -/
theorem comp_heq {α β γ β' γ' : Type} {u : β → γ} {v : α → β} {u' : β' → γ'} {v' : α → β'}
    (hβ : β = β') (hγ : γ = γ') (hu : HEq u u') (hv : HEq v v') : HEq (u ∘ v) (u' ∘ v') := by
  subst hβ hγ
  rw [eq_of_heq hu, eq_of_heq hv]

section Over

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → (BordismBicat m).carrier}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c d : M.carrier} {X X' Y Y' Z W : CobBicat m}

include K

/-- A tensor product of 1-cells lies over the disjoint union. -/
theorem liesOver_tensor {f : a ⟶ a'} {g : b ⟶ b'} {F : X ⟶ X'} {G : Y ⟶ Y'}
    (hf : LiesOver hom f F) (hg : LiesOver hom g G) :
    LiesOver hom (M.monoidal.tensorHom f g) (homSum F G) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨rfl, rfl, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨K.map_tensorObj a b, K.map_tensorObj a' b', K.map_tensorHom f g⟩

/-- The manifold of a tensor product is the disjoint union. -/
theorem obj_tensor_of_eq (ha : obj a = X) (hb : obj b = Y) :
    obj (M.monoidal.tensorObj a b) = X.sum Y := by
  subst ha hb
  exact K.map_tensorObj a b

/-- The associator and its inverse lie over the bordisms of the canonical diffeomorphisms. -/
theorem liesOver_assoc (ha : obj a = X) (hb : obj b = Y) (hc : obj c = Z) :
    LiesOver hom (M.monoidal.assocApp a b c) (companion (Tight.sumAssoc X Y Z)) ∧
      LiesOver hom (M.monoidal.assocInvApp a b c) (companion (Tight.sumAssoc X Y Z).symm) := by
  subst ha hb hc
  have h₁ := K.obj_tensor_of_eq (K.map_tensorObj a b) (rfl : obj c = obj c)
  have h₂ := K.obj_tensor_of_eq (rfl : obj a = obj a) (K.map_tensorObj b c)
  exact ⟨⟨h₁, h₂, (K.map_associator a b c).1⟩, h₂, h₁, (K.map_associator a b c).2.1⟩

/-- The left unitor and its inverse lie over the bordisms of the canonical diffeomorphisms. -/
theorem liesOver_leftUnitor (ha : obj a = X) :
    LiesOver hom (M.monoidal.tensorUnit.lApp a) (companion (Tight.emptySum X)) ∧
      LiesOver hom (M.monoidal.tensorUnit.leftUnitor.inv.app a)
        (companion (Tight.emptySum X).symm) := by
  subst ha
  have h := K.obj_tensor_of_eq K.map_tensorUnit (rfl : obj a = obj a)
  exact ⟨⟨h, rfl, (K.map_leftUnitor a).1⟩, rfl, h, (K.map_leftUnitor a).2.1⟩

/-- The right unitor and its inverse lie over the bordisms of the canonical diffeomorphisms. -/
theorem liesOver_rightUnitor (ha : obj a = X) :
    LiesOver hom (M.monoidal.tensorUnit.rApp a) (companion (Tight.sumEmpty X)) ∧
      LiesOver hom (M.monoidal.tensorUnit.rightUnitor.inv.app a)
        (companion (Tight.sumEmpty X).symm) := by
  subst ha
  have h := K.obj_tensor_of_eq (rfl : obj a = obj a) K.map_tensorUnit
  exact ⟨⟨h, rfl, (K.map_rightUnitor a).1⟩, rfl, h, (K.map_rightUnitor a).2.1⟩

/-- The braiding and its inverse lie over the bordisms of the canonical diffeomorphisms. -/
theorem liesOver_braiding (ha : obj a = X) (hb : obj b = Y) :
    LiesOver hom (M.symmetric.braiding.bApp a b) (companion (Tight.sumComm X Y)) ∧
      LiesOver hom (M.symmetric.braiding.bInvApp a b) (companion (Tight.sumComm X Y).symm) := by
  subst ha hb
  exact ⟨⟨K.map_tensorObj a b, K.map_tensorObj b a, (K.map_braiding a b).1⟩,
    K.map_tensorObj b a, K.map_tensorObj a b, (K.map_braiding a b).2.1⟩

end Over

end MonoidalCells

end BordismB
