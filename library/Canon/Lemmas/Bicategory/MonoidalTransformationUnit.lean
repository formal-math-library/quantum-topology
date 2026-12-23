/-
Each of the two unit axioms of a monoidal transformation follows from the other one.
-/
import Canon.Lemmas.Bicategory.PrintedUnitAxiom
import Canon.Lemmas.Bicategory.WhiskeredTransformation

/-!
# The unit axioms of a monoidal transformation determine each other

Let `θ` be monoidal transformation data between homomorphism data `H₁`, `H₂` that satisfy
(HTA2).  If `θ` satisfies (MBTA1), then (MBTA2) and (MBTA3) are equivalent.

The axioms are read as cubes (`AssocCube`, `LeftUnitCube`, `RightUnitCube`).  By (HTA2) the
stack of the cubes over the three squares `unitFirst`, `unitMiddle`, `unitLast` is the cube of
the middle 2-unitors, which commutes because the middle 2-unitor is a modification
(`unitTotalCube`).  The middle cube commutes by (MBTA1), so either outer cube gives the other
after cancelling whiskering by equivalences (`SquareComm.of_stack_left`,
`SquareComm.of_stack_right`).  A factor `1 ⊗ −` is cancelled at the unit object, where it is
faithful after precomposition with `ι` (`TensorUnit.tensor_cancel_left`).

## Main results

* `MonoidalTransformationData.leftUnitCube_of_rightUnitCube`
* `MonoidalTransformationData.rightUnitCube_of_leftUnitCube`
* `MonoidalTransformationData.mbta2_of_mbta3`, `MonoidalTransformationData.mbta3_of_mbta2`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Cancellation

variable {C : Type*} [Bicategory C]

/-- Whiskering on the left with a 1-cell that has a left inverse is faithful. -/
theorem eq_of_whiskerLeft {a b c : C} {z : a ⟶ b} {r : b ⟶ a} (ε : r ≫ z ≅ 𝟙 b) {f g : b ⟶ c}
    {p q : f ⟶ g} (h : z ◁ p = z ◁ q) : p = q := by
  have h' : (r ≫ z) ◁ p = (r ≫ z) ◁ q := by rw [comp_whiskerLeft, comp_whiskerLeft, h]
  have h'' : 𝟙 b ◁ p = 𝟙 b ◁ q := by
    rw [← cancel_epi (ε.hom ▷ f), ← whisker_exchange, ← whisker_exchange, h']
  simpa [id_whiskerLeft] using h''

/-- Whiskering on the right with a 1-cell that has a right inverse is faithful. -/
theorem eq_of_whiskerRight {a b c : C} {z : b ⟶ c} {r : c ⟶ b} (η : z ≫ r ≅ 𝟙 b) {f g : a ⟶ b}
    {p q : f ⟶ g} (h : p ▷ z = q ▷ z) : p = q := by
  have h' : p ▷ (z ≫ r) = q ▷ (z ≫ r) := by rw [whiskerRight_comp, whiskerRight_comp, h]
  have h'' : p ▷ 𝟙 b = q ▷ 𝟙 b := by
    rw [← cancel_epi (f ◁ η.hom), whisker_exchange, whisker_exchange, h']
  simpa [whiskerRight_id] using h''

namespace SquareComm

variable {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'}

/-- A commuting 2-cell is cancelled from the left of a composite. -/
theorem of_comp_left {x y z : a ⟶ b} {x' y' z' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {n₃ : u ≫ z' ≅ z ≫ v} {σ : x ≅ y} {σ' : x' ≅ y'} {τ : y ⟶ z}
    {τ' : y' ⟶ z'} (h₁ : SquareComm n₁ n₂ σ.hom σ'.hom)
    (h : SquareComm n₁ n₃ (σ.hom ≫ τ) (σ'.hom ≫ τ')) : SquareComm n₂ n₃ τ τ' := by
  simpa using (inv σ σ' h₁).comp h

/-- A commuting 2-cell is cancelled from the right of a composite. -/
theorem of_comp_right {x y z : a ⟶ b} {x' y' z' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {n₃ : u ≫ z' ≅ z ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'} {τ : y ≅ z}
    {τ' : y' ≅ z'} (h₂ : SquareComm n₂ n₃ τ.hom τ'.hom)
    (h : SquareComm n₁ n₃ (σ ≫ τ.hom) (σ' ≫ τ'.hom)) : SquareComm n₁ n₂ σ σ' := by
  simpa using h.comp (inv τ τ' h₂)

/-- A whiskering on the left by a 1-cell with a left inverse is cancelled. -/
theorem of_whiskerLeft {a₀ a₀' : C} {u₀ : a₀ ⟶ a₀'} {z : a₀ ⟶ a} {z' : a₀' ⟶ a'}
    (p : u₀ ≫ z' ≅ z ≫ u) {r : a ⟶ a₀} (ε : r ≫ z ≅ 𝟙 a) {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (pasteNat p n₁) (pasteNat p n₂) (z ◁ σ) (z' ◁ σ')) :
    SquareComm n₁ n₂ σ σ' := by
  unfold SquareComm at *
  apply eq_of_whiskerLeft ε
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h
  rw [← cancel_epi ((α_ u₀ z' x').inv ≫ p.hom ▷ x' ≫ (α_ z u x').hom),
    ← cancel_mono (α_ z y v).inv]
  calc _ = u₀ ◁ z' ◁ σ' ≫ (α_ u₀ z' y').inv ≫ p.hom ▷ y' ≫ (α_ z u y').hom ≫
        z ◁ n₂.hom ≫ (α_ z y v).inv := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A whiskering on the right by a 1-cell with a right inverse is cancelled. -/
theorem of_whiskerRight {b₁ b₁' : C} {w : b₁ ⟶ b₁'} {z : b ⟶ b₁} {z' : b' ⟶ b₁'}
    (q : v ≫ z' ≅ z ≫ w) {r : b₁' ⟶ b'} (η : z' ≫ r ≅ 𝟙 b') {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (pasteNat n₁ q) (pasteNat n₂ q) (σ ▷ z) (σ' ▷ z')) :
    SquareComm n₁ n₂ σ σ' := by
  unfold SquareComm at *
  apply eq_of_whiskerRight η
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h
  rw [← cancel_epi (α_ u x' z').inv,
    ← cancel_mono ((α_ y v z').hom ≫ y ◁ q.hom ≫ (α_ y z w).inv)]
  calc _ = u ◁ (σ' ▷ z') ≫ (α_ u y' z').inv ≫ n₂.hom ▷ z' ≫ (α_ y v z').hom ≫ y ◁ q.hom ≫
        (α_ y z w).inv := by bicategory
    _ = (α_ u x' z').inv ≫ n₁.hom ▷ z' ≫ (α_ x v z').hom ≫
        (x ◁ q.hom ≫ σ ▷ (z ≫ w)) ≫ (α_ y z w).inv := by
        rw [h]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end SquareComm

section Stack

variable {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : C}
  {a : a₀ ⟶ a₁} {e : a₁ ⟶ a₂} {a' : c₀ ⟶ c₁} {e' : c₁ ⟶ c₂}
  {n : b₀ ⟶ b₁} {p : b₁ ⟶ b₂} {n' : d₀ ⟶ d₁} {p' : d₁ ⟶ d₂}
  {x : a₀ ⟶ b₀} {y : a₁ ⟶ b₁} {z : a₂ ⟶ b₂} {x' : c₀ ⟶ d₀} {y' : c₁ ⟶ d₁} {z' : c₂ ⟶ d₂}
  {m₀ : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {m₂ : a₂ ⟶ c₂} {k₀ : b₀ ⟶ d₀} {k₁ : b₁ ⟶ d₁} {k₂ : b₂ ⟶ d₂}
  {A₁ : m₀ ≫ a' ≅ a ≫ m₁} {A₂ : m₁ ≫ e' ≅ e ≫ m₂} {N₁ : k₀ ≫ n' ≅ n ≫ k₁}
  {N₂ : k₁ ≫ p' ≅ p ≫ k₂} {X : m₀ ≫ x' ≅ x ≫ k₀} {Y : m₁ ≫ y' ≅ y ≫ k₁}
  {Z : m₂ ≫ z' ≅ z ≫ k₂} {w₁ : a ≫ y ≅ x ≫ n} {w₂ : e ≫ z ≅ y ≫ p} {w₁' : a' ≫ y' ≅ x' ≫ n'}
  {w₂' : e' ≫ z' ≅ y' ≫ p'}

/-- Two cubes stacked along a common face give a cube on the squares pasted along ends. -/
theorem SquareComm.stack
    (h₁ : SquareComm (pasteNat A₁ Y) (pasteNat X N₁) w₁.hom w₁'.hom)
    (h₂ : SquareComm (pasteNat A₂ Z) (pasteNat Y N₂) w₂.hom w₂'.hom) :
    SquareComm (pasteNat (pasteNat A₁ A₂) Z) (pasteNat X (pasteNat N₁ N₂))
      (Bicategory.sqVPaste w₁ w₂).hom (Bicategory.sqVPaste w₁' w₂').hom :=
  (associator_hom A₁ A₂ Z).comp <| (h₂.whiskerLeft A₁).comp <| (associator_inv A₁ Y N₂).comp <|
    (h₁.whiskerRight N₂).comp (associator_hom X N₁ N₂)

/-- A stack of cubes and its first cube give its second cube. -/
theorem SquareComm.of_stack_right {r : a₁ ⟶ a₀} (ε : r ≫ a ≅ 𝟙 a₁)
    (h₁ : SquareComm (pasteNat A₁ Y) (pasteNat X N₁) w₁.hom w₁'.hom)
    (h : SquareComm (pasteNat (pasteNat A₁ A₂) Z) (pasteNat X (pasteNat N₁ N₂))
      (Bicategory.sqVPaste w₁ w₂).hom (Bicategory.sqVPaste w₁' w₂').hom) :
    SquareComm (pasteNat A₂ Z) (pasteNat Y N₂) w₂.hom w₂'.hom :=
  SquareComm.of_whiskerLeft A₁ ε <|
    SquareComm.of_comp_right
      (τ := (α_ _ _ _).symm ≪≫ whiskerRightIso w₁ p ≪≫ α_ _ _ _)
      (τ' := (α_ _ _ _).symm ≪≫ whiskerRightIso w₁' p' ≪≫ α_ _ _ _)
      ((associator_inv A₁ Y N₂).comp ((h₁.whiskerRight N₂).comp (associator_hom X N₁ N₂))) <|
    SquareComm.of_comp_left (associator_hom A₁ A₂ Z) h

/-- A stack of cubes and its second cube give its first cube. -/
theorem SquareComm.of_stack_left {r : d₂ ⟶ d₁} (η : p' ≫ r ≅ 𝟙 d₁)
    (h₂ : SquareComm (pasteNat A₂ Z) (pasteNat Y N₂) w₂.hom w₂'.hom)
    (h : SquareComm (pasteNat (pasteNat A₁ A₂) Z) (pasteNat X (pasteNat N₁ N₂))
      (Bicategory.sqVPaste w₁ w₂).hom (Bicategory.sqVPaste w₁' w₂').hom) :
    SquareComm (pasteNat A₁ Y) (pasteNat X N₁) w₁.hom w₁'.hom :=
  SquareComm.of_whiskerRight N₂ η <|
    SquareComm.of_comp_right (associator_hom X N₁ N₂) <|
    SquareComm.of_comp_left (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm)
      (associator_inv A₁ Y N₂) <|
    SquareComm.of_comp_left (σ := whiskerLeftIso a w₂) (σ' := whiskerLeftIso a' w₂')
      (h₂.whiskerLeft A₁) <|
    SquareComm.of_comp_left (associator_hom A₁ A₂ Z) h

/-- A cube transports backwards along 2-cells between the legs of its squares. -/
theorem SquareComm.congr_legs {A : m₀ ≫ a' ≅ a ≫ m₁} {N : k₀ ≫ n' ≅ n ≫ k₁}
    {f : a₀ ⟶ a₁} {f' : c₀ ⟶ c₁} {g : b₀ ⟶ b₁} {g' : d₀ ⟶ d₁} {A₀ : m₀ ≫ f' ≅ f ≫ m₁}
    {N₀ : k₀ ≫ g' ≅ g ≫ k₁} {W : a ≫ y ≅ x ≫ n} {W' : a' ≫ y' ≅ x' ≫ n'} {V : f ≫ y ≅ x ≫ g}
    {V' : f' ≫ y' ≅ x' ≫ g'} {s : a ≅ f} {t : n ≅ g} {s' : a' ≅ f'} {t' : n' ≅ g'}
    (hA : SquareComm A A₀ s.hom s'.hom) (hN : SquareComm N N₀ t.hom t'.hom)
    (hW : LegsComm W V s.hom t.hom) (hW' : LegsComm W' V' s'.hom t'.hom)
    (hV : SquareComm (pasteNat A₀ Y) (pasteNat X N₀) V.hom V'.hom) :
    SquareComm (pasteNat A Y) (pasteNat X N) W.hom W'.hom := by
  have e : W.hom = s.hom ▷ y ≫ V.hom ≫ x ◁ t.inv := by
    rw [← Category.assoc, hW, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  have e' : W'.hom = s'.hom ▷ y' ≫ V'.hom ≫ x' ◁ t'.inv := by
    rw [← Category.assoc, hW', Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [e, e']
  exact (hA.whiskerRight Y).comp (hV.comp ((SquareComm.inv t t' hN).whiskerLeft X))

end Stack

/-- The component at `X` of the unit of an adjoint equivalence of pseudofunctors. -/
def Equivalence.appUnitIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ C} (e : F ≌ G) (X : B) :
    e.hom.app X ≫ e.inv.app X ≅ 𝟙 (F.obj X) where
  hom := e.unit.inv.as.app X
  inv := e.unit.hom.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) e.unit.inv_hom_id
  inv_hom_id := congrArg (fun m => m.as.app X) e.unit.hom_inv_id

/-- The tensor of two right inverses is a right inverse. -/
def TensorAssociator.tensorRightInverse (S : TensorAssociator C) {a b c d : C} {f : a ⟶ b}
    {f' : b ⟶ a} {g : c ⟶ d} {g' : d ⟶ c} (η : f ≫ f' ≅ 𝟙 a) (ζ : g ≫ g' ≅ 𝟙 c) :
    S.tensorHom f g ≫ S.tensorHom f' g' ≅ 𝟙 (S.tensorObj a c) :=
  tensorator S.tensor f f' g g' ≪≫ S.tensorHomIso η ζ ≪≫ S.tensorIdIso a c

/-- The tensor with an identity is faithful on 2-cells if the identity is that of the unit. -/
theorem _root_.CategoryTheory.TensorUnit.eq_of_map₂_left {S : TensorAssociator C}
    (U : TensorUnit S) {a b : C}
    {f g : a ⟶ b} {p q : f ⟶ g}
    (h : S.tensor.map₂ (f := 𝟙 U.unit ×ₘ f) (g := 𝟙 U.unit ×ₘ g) (𝟙 (𝟙 U.unit) ×ₘ p) =
      S.tensor.map₂ (f := 𝟙 U.unit ×ₘ f) (g := 𝟙 U.unit ×ₘ g) (𝟙 (𝟙 U.unit) ×ₘ q)) : p = q := by
  have hn : ∀ p : f ⟶ g, S.tensor.map₂ (𝟙 (𝟙 U.unit) ×ₘ p) ▷ U.lApp b ≫ (U.lNat g).hom =
      (U.lNat f).hom ≫ U.lApp a ◁ p :=
    fun p => U.leftUnitor.hom.naturality_naturality p
  apply eq_of_whiskerLeft (z := U.lApp a) (r := U.leftUnitor.inv.app a)
    { hom := U.leftUnitor.counit.hom.as.app a
      inv := U.leftUnitor.counit.inv.as.app a
      hom_inv_id := congrArg (fun m => m.as.app a) U.leftUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app a) U.leftUnitor.counit.inv_hom_id }
  rw [← cancel_epi (U.lNat f).hom, ← hn, ← hn, h]

/-- The tensor with an identity of the unit on the right is faithful on 2-cells. -/
theorem _root_.CategoryTheory.TensorUnit.eq_of_map₂_right {S : TensorAssociator C}
    (U : TensorUnit S) {a b : C}
    {f g : a ⟶ b} {p q : f ⟶ g}
    (h : S.tensor.map₂ (f := f ×ₘ 𝟙 U.unit) (g := g ×ₘ 𝟙 U.unit) (p ×ₘ 𝟙 (𝟙 U.unit)) =
      S.tensor.map₂ (f := f ×ₘ 𝟙 U.unit) (g := g ×ₘ 𝟙 U.unit) (q ×ₘ 𝟙 (𝟙 U.unit))) : p = q := by
  have hn : ∀ p : f ⟶ g, S.tensor.map₂ (p ×ₘ 𝟙 (𝟙 U.unit)) ▷ U.rApp b ≫ (U.rNat g).hom =
      (U.rNat f).hom ≫ U.rApp a ◁ p :=
    fun p => U.rightUnitor.hom.naturality_naturality p
  apply eq_of_whiskerLeft (z := U.rApp a) (r := U.rInvApp a) (U.rCounitIso a)
  rw [← cancel_epi (U.rNat f).hom, ← hn, ← hn, h]

/-- A factor that becomes invertible after precomposition from the unit cancels on the left. -/
theorem _root_.CategoryTheory.TensorUnit.tensor_cancel_left {S : TensorAssociator C}
    (U : TensorUnit S) {a b c d : C}
    {f f' : a ⟶ b} (e : f ≅ f') {x : U.unit ⟶ a} {X : U.unit ⟶ b} {Y : b ⟶ U.unit}
    (i : x ≫ f ≅ X) (η : X ≫ Y ≅ 𝟙 U.unit) {g g' : c ⟶ d} {p q : g ⟶ g'}
    (h : S.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (e.hom ×ₘ p) =
      S.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (e.hom ×ₘ q)) : p = q := by
  have h₁ : S.tensor.map₂ (f := f ×ₘ g) (g := f ×ₘ g') (𝟙 f ×ₘ p) =
      S.tensor.map₂ (f := f ×ₘ g) (g := f ×ₘ g') (𝟙 f ×ₘ q) := by
    have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (e.hom ×ₘ p) ≫
        (S.tensorHomIso e (Iso.refl g')).inv =
        S.tensor.map₂ (f := f ×ₘ g) (g := f ×ₘ g') (𝟙 f ×ₘ p) := fun p => by
      simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv,
        ← PrelaxFunctor.map₂_comp]
      congr 1
      exact Prod.ext e.hom_inv_id (Category.comp_id p)
    rw [← key, ← key, h]
  have h₂ : S.tensor.map₂ (f := (x ≫ f) ×ₘ (𝟙 c ≫ g)) (g := (x ≫ f) ×ₘ (𝟙 c ≫ g'))
      (x ◁ 𝟙 f ×ₘ 𝟙 c ◁ p) = S.tensor.map₂ (f := (x ≫ f) ×ₘ (𝟙 c ≫ g))
      (g := (x ≫ f) ×ₘ (𝟙 c ≫ g')) (x ◁ 𝟙 f ×ₘ 𝟙 c ◁ q) := by
    have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := (x ≫ f) ×ₘ (𝟙 c ≫ g))
        (g := (x ≫ f) ×ₘ (𝟙 c ≫ g')) (x ◁ 𝟙 f ×ₘ 𝟙 c ◁ p) =
        (S.tensor.mapComp (x ×ₘ 𝟙 c) (f ×ₘ g)).hom ≫
          S.tensorHom x (𝟙 c) ◁ S.tensor.map₂ (f := f ×ₘ g) (g := f ×ₘ g') (𝟙 f ×ₘ p) ≫
          (S.tensor.mapComp (x ×ₘ 𝟙 c) (f ×ₘ g')).inv :=
      fun p => S.tensor.map₂_whisker_left (g := f ×ₘ g) (h := f ×ₘ g') (x ×ₘ 𝟙 c) (𝟙 f ×ₘ p)
    rw [key, key, h₁]
  have h₃ : S.tensor.map₂ (f := X ×ₘ g) (g := X ×ₘ g') (𝟙 X ×ₘ p) =
      S.tensor.map₂ (f := X ×ₘ g) (g := X ×ₘ g') (𝟙 X ×ₘ q) := by
    have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := X ×ₘ g) (g := X ×ₘ g') (𝟙 X ×ₘ p) =
        (S.tensorHomIso i (λ_ g)).inv ≫ S.tensor.map₂ (f := (x ≫ f) ×ₘ (𝟙 c ≫ g))
            (g := (x ≫ f) ×ₘ (𝟙 c ≫ g')) (x ◁ 𝟙 f ×ₘ 𝟙 c ◁ p) ≫
          (S.tensorHomIso i (λ_ g')).hom := fun p => by
      simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv,
        PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [key, key, h₂]
  apply U.eq_of_map₂_left
  apply eq_of_whiskerRight (S.tensorRightInverse η (λ_ (𝟙 d)))
  have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := 𝟙 U.unit ×ₘ g) (g := 𝟙 U.unit ×ₘ g')
      (𝟙 (𝟙 U.unit) ×ₘ p) ▷ S.tensorHom X (𝟙 d) =
      ((tensorator S.tensor (𝟙 U.unit) X g (𝟙 d)) ≪≫ S.tensorHomIso (λ_ X) (ρ_ g)).hom ≫
        S.tensor.map₂ (f := X ×ₘ g) (g := X ×ₘ g') (𝟙 X ×ₘ p) ≫
        ((tensorator S.tensor (𝟙 U.unit) X g' (𝟙 d)) ≪≫ S.tensorHomIso (λ_ X) (ρ_ g')).inv :=
    fun p => by
      have hw := S.tensor.map₂_whisker_right (f := 𝟙 U.unit ×ₘ g) (g := 𝟙 U.unit ×ₘ g')
        (𝟙 (𝟙 U.unit) ×ₘ p) (X ×ₘ 𝟙 d)
      simp only [TensorAssociator.tensorHomIso, tensorator, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom,
        Category.assoc]
      rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
      rw [← cancel_epi (S.tensor.mapComp (𝟙 U.unit ×ₘ g) (X ×ₘ 𝟙 d)).hom,
        ← cancel_mono (S.tensor.mapComp (𝟙 U.unit ×ₘ g') (X ×ₘ 𝟙 d)).inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← hw]
      congr 1
      exact Prod.ext (by simp) (by simp)
  rw [key, key, h₃]

/-- A factor that becomes invertible after precomposition from the unit cancels on the right. -/
theorem _root_.CategoryTheory.TensorUnit.tensor_cancel_right {S : TensorAssociator C}
    (U : TensorUnit S) {a b c d : C}
    {f f' : a ⟶ b} (e : f ≅ f') {x : U.unit ⟶ a} {X : U.unit ⟶ b} {Y : b ⟶ U.unit}
    (i : x ≫ f ≅ X) (η : X ≫ Y ≅ 𝟙 U.unit) {g g' : c ⟶ d} {p q : g ⟶ g'}
    (h : S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f') (p ×ₘ e.hom) =
      S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f') (q ×ₘ e.hom)) : p = q := by
  have h₁ : S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f) (p ×ₘ 𝟙 f) =
      S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f) (q ×ₘ 𝟙 f) := by
    have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f') (p ×ₘ e.hom) ≫
        (S.tensorHomIso (Iso.refl g') e).inv =
        S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f) (p ×ₘ 𝟙 f) := fun p => by
      simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv,
        ← PrelaxFunctor.map₂_comp]
      congr 1
      exact Prod.ext (Category.comp_id p) e.hom_inv_id
    rw [← key, ← key, h]
  have h₂ : S.tensor.map₂ (f := (𝟙 c ≫ g) ×ₘ (x ≫ f)) (g := (𝟙 c ≫ g') ×ₘ (x ≫ f))
      (𝟙 c ◁ p ×ₘ x ◁ 𝟙 f) = S.tensor.map₂ (f := (𝟙 c ≫ g) ×ₘ (x ≫ f))
      (g := (𝟙 c ≫ g') ×ₘ (x ≫ f)) (𝟙 c ◁ q ×ₘ x ◁ 𝟙 f) := by
    have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := (𝟙 c ≫ g) ×ₘ (x ≫ f))
        (g := (𝟙 c ≫ g') ×ₘ (x ≫ f)) (𝟙 c ◁ p ×ₘ x ◁ 𝟙 f) =
        (S.tensor.mapComp (𝟙 c ×ₘ x) (g ×ₘ f)).hom ≫
          S.tensorHom (𝟙 c) x ◁ S.tensor.map₂ (f := g ×ₘ f) (g := g' ×ₘ f) (p ×ₘ 𝟙 f) ≫
          (S.tensor.mapComp (𝟙 c ×ₘ x) (g' ×ₘ f)).inv :=
      fun p => S.tensor.map₂_whisker_left (g := g ×ₘ f) (h := g' ×ₘ f) (𝟙 c ×ₘ x) (p ×ₘ 𝟙 f)
    rw [key, key, h₁]
  have h₃ : S.tensor.map₂ (f := g ×ₘ X) (g := g' ×ₘ X) (p ×ₘ 𝟙 X) =
      S.tensor.map₂ (f := g ×ₘ X) (g := g' ×ₘ X) (q ×ₘ 𝟙 X) := by
    have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := g ×ₘ X) (g := g' ×ₘ X) (p ×ₘ 𝟙 X) =
        (S.tensorHomIso (λ_ g) i).inv ≫ S.tensor.map₂ (f := (𝟙 c ≫ g) ×ₘ (x ≫ f))
            (g := (𝟙 c ≫ g') ×ₘ (x ≫ f)) (𝟙 c ◁ p ×ₘ x ◁ 𝟙 f) ≫
          (S.tensorHomIso (λ_ g') i).hom := fun p => by
      simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv,
        PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [key, key, h₂]
  apply U.eq_of_map₂_right
  apply eq_of_whiskerRight (S.tensorRightInverse (λ_ (𝟙 d)) η)
  have key : ∀ p : g ⟶ g', S.tensor.map₂ (f := g ×ₘ 𝟙 U.unit) (g := g' ×ₘ 𝟙 U.unit)
      (p ×ₘ 𝟙 (𝟙 U.unit)) ▷ S.tensorHom (𝟙 d) X =
      ((tensorator S.tensor g (𝟙 d) (𝟙 U.unit) X) ≪≫ S.tensorHomIso (ρ_ g) (λ_ X)).hom ≫
        S.tensor.map₂ (f := g ×ₘ X) (g := g' ×ₘ X) (p ×ₘ 𝟙 X) ≫
        ((tensorator S.tensor g' (𝟙 d) (𝟙 U.unit) X) ≪≫ S.tensorHomIso (ρ_ g') (λ_ X)).inv :=
    fun p => by
      have hw := S.tensor.map₂_whisker_right (f := g ×ₘ 𝟙 U.unit) (g := g' ×ₘ 𝟙 U.unit)
        (p ×ₘ 𝟙 (𝟙 U.unit)) (𝟙 d ×ₘ X)
      simp only [TensorAssociator.tensorHomIso, tensorator, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom,
        Category.assoc]
      rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
      rw [← cancel_epi (S.tensor.mapComp (g ×ₘ 𝟙 U.unit) (𝟙 d ×ₘ X)).hom,
        ← cancel_mono (S.tensor.mapComp (g' ×ₘ 𝟙 U.unit) (𝟙 d ×ₘ X)).inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← hw]
      congr 1
      exact Prod.ext (by simp) (by simp)
  rw [key, key, h₃]

end Cancellation

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- The image of a square under a composite is the iterated image. -/
theorem mapSquare_comp (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {a b c d : A} {u : a ⟶ b} {y : b ⟶ d}
    {x : a ⟶ c} {v : c ⟶ d} (σ : u ≫ y ≅ x ≫ v) :
    (F.comp G).mapSquare σ = G.mapSquare (F.mapSquare σ) := by
  ext
  change ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp u y).inv) ≫ G.map₂ (F.map₂ σ.hom) ≫
      G.map₂ (F.mapComp x v).hom ≫ (G.mapComp _ _).hom =
    (G.mapComp _ _).inv ≫ G.map₂ ((F.mapComp u y).inv ≫ F.map₂ σ.hom ≫ (F.mapComp x v).hom) ≫
      (G.mapComp _ _).hom
  simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

namespace MonoidalTransformationData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section Cubes

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} {H₁ H₂ : MonoidalHomomorphismData U U'}
  (θ : MonoidalTransformationData H₁ H₂)

/-- The face `θ_A` between identity ends. -/
abbrev idFace (A : M) : θ.app A ≫ 𝟙 (H₂.obj A) ≅ 𝟙 (H₁.obj A) ≫ θ.app A :=
  idNat (θ.app A)

/-- The face of the unit modification. -/
abbrev unitFace : 𝟙 U'.unit ≫ H₂.ι.hom ≅ H₁.ι.hom ≫ θ.app U.unit :=
  (θ.unitMod ≪≫ (λ_ _).symm).symm

/-- The face between tensored ends. -/
abbrev endFace {P P' Q Q' : M'} {A B : M} {m : P ⟶ P'} {m' : Q ⟶ Q'} {X : P ⟶ H₁.obj A}
    {X' : P' ⟶ H₂.obj A} {Y : Q ⟶ H₁.obj B} {Y' : Q' ⟶ H₂.obj B} (σ : m ≫ X' ≅ X ≫ θ.app A)
    (τ : m' ≫ Y' ≅ Y ≫ θ.app B) :
    S'.tensorHom m m' ≫ H₂.tensorEnd X' Y' ≅ H₁.tensorEnd X Y ≫ θ.app (S.tensorObj A B) :=
  pasteNat (S'.tensorNat σ τ) (θ.tensorMod A B)

/-- The comparison of identity ends commutes with the faces. -/
theorem unitEnd_squareComm (A B : M) :
    SquareComm (θ.endFace (θ.idFace A) (θ.idFace B)) (θ.tensorMod A B) (H₁.unitEnd A B).hom
      (H₂.unitEnd A B).hom :=
  ((SquareComm.mapId_hom S'.tensor (a := (H₁.obj A, H₁.obj B)) (a' := (H₂.obj A, H₂.obj B))
    (θ.app A ×ₘ θ.app B)).whiskerRight _).comp (SquareComm.leftUnitor_hom _)

/-- The identity squares close a cube. -/
theorem idSquareCube (A : M) :
    SquareComm (pasteNat (idNat (θ.app A)) (θ.idFace A))
      (pasteNat (θ.idFace A) (θ.naturality (𝟙 A)).symm) (H₁.idSquare A).hom
      (H₂.idSquare A).hom :=
  (SquareComm.inv _ _ (θ.naturality_symm_mapId A)).whiskerLeft _

/-- The naturality squares of `χ` close a cube with `Π`. -/
theorem χCube {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    SquareComm
      (pasteNat (S'.tensorNat (θ.naturality f).symm (θ.naturality g).symm) (θ.tensorMod A' B'))
      (pasteNat (θ.tensorMod A B) (θ.naturality (S.tensorHom f g)).symm)
      (tensorComparisonNat H₁.χ.hom f g).hom (tensorComparisonNat H₂.χ.hom f g).hom :=
  SquareComm.inv (tensorComparisonNat H₁.χ.hom f g).symm (tensorComparisonNat H₂.χ.hom f g).symm
    (θ.tensorMod_move f g)

section Tensor

variable {P₀ P₁ Q₀ Q₁ P₀' P₁' Q₀' Q₁' : M'} {A A' B B' : M} {f : A ⟶ A'} {g : B ⟶ B'}
  {p : P₀ ⟶ P₁} {q : Q₀ ⟶ Q₁} {X : P₀ ⟶ H₁.obj A} {Y : P₁ ⟶ H₁.obj A'} {X₂ : Q₀ ⟶ H₁.obj B}
  {Y₂ : Q₁ ⟶ H₁.obj B'} {p' : P₀' ⟶ P₁'} {q' : Q₀' ⟶ Q₁'} {X' : P₀' ⟶ H₂.obj A}
  {Y' : P₁' ⟶ H₂.obj A'} {X₂' : Q₀' ⟶ H₂.obj B} {Y₂' : Q₁' ⟶ H₂.obj B'}
  {m₀ : P₀ ⟶ P₀'} {m₁ : P₁ ⟶ P₁'} {k₀ : Q₀ ⟶ Q₀'} {k₁ : Q₁ ⟶ Q₁'}
  {A₁ : m₀ ≫ p' ≅ p ≫ m₁} {A₂ : k₀ ≫ q' ≅ q ≫ k₁}
  {L₁ : m₀ ≫ X' ≅ X ≫ θ.app A} {R₁ : m₁ ≫ Y' ≅ Y ≫ θ.app A'}
  {L₂ : k₀ ≫ X₂' ≅ X₂ ≫ θ.app B} {R₂ : k₁ ≫ Y₂' ≅ Y₂ ≫ θ.app B'}
  {σ : p ≫ Y ≅ X ≫ H₁.map f} {σ' : p' ≫ Y' ≅ X' ≫ H₂.map f}
  {τ : q ≫ Y₂ ≅ X₂ ≫ H₁.map g} {τ' : q' ≫ Y₂' ≅ X₂' ≫ H₂.map g}

/-- Two cubes tensored give a cube. -/
theorem tensorSquareCube
    (hσ : SquareComm (pasteNat A₁ R₁) (pasteNat L₁ (θ.naturality f).symm) σ.hom σ'.hom)
    (hτ : SquareComm (pasteNat A₂ R₂) (pasteNat L₂ (θ.naturality g).symm) τ.hom τ'.hom) :
    SquareComm (pasteNat (S'.tensorNat A₁ A₂) (θ.endFace R₁ R₂))
      (pasteNat (θ.endFace L₁ L₂) (θ.naturality (S.tensorHom f g)).symm)
      (H₁.tensorSquare σ τ).hom (H₂.tensorSquare σ' τ').hom :=
  (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((S'.tensorator_squareComm A₁ R₁ A₂ R₂).comp <|
      (S'.tensorNat_squareComm hσ hτ).comp <|
        SquareComm.inv _ _ (S'.tensorator_squareComm L₁ (θ.naturality f).symm L₂
          (θ.naturality g).symm)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    ((θ.χCube f g).whiskerLeft _).comp (SquareComm.associator_inv _ _ _)

/-- A tensored cube gives the equation of the tensored sides. -/
theorem map₂_eq_of_tensorSquareCube
    (h : SquareComm (pasteNat (S'.tensorNat A₁ A₂) (θ.endFace R₁ R₂))
      (pasteNat (θ.endFace L₁ L₂) (θ.naturality (S.tensorHom f g)).symm)
      (H₁.tensorSquare σ τ).hom (H₂.tensorSquare σ' τ').hom) :
    S'.tensor.map₂ (f := (m₀ ≫ p' ≫ Y') ×ₘ (k₀ ≫ q' ≫ Y₂'))
        (g := ((X ≫ H₁.map f) ≫ θ.app A') ×ₘ ((X₂ ≫ H₁.map g) ≫ θ.app B'))
        ((m₀ ◁ σ'.hom ≫ (pasteNat L₁ (θ.naturality f).symm).hom) ×ₘ
          (k₀ ◁ τ'.hom ≫ (pasteNat L₂ (θ.naturality g).symm).hom)) =
      S'.tensor.map₂ (f := (m₀ ≫ p' ≫ Y') ×ₘ (k₀ ≫ q' ≫ Y₂'))
        (g := ((X ≫ H₁.map f) ≫ θ.app A') ×ₘ ((X₂ ≫ H₁.map g) ≫ θ.app B'))
        (((pasteNat A₁ R₁).hom ≫ σ.hom ▷ θ.app A') ×ₘ
          ((pasteNat A₂ R₂).hom ≫ τ.hom ▷ θ.app B')) := by
  have h' : SquareComm (S'.tensorNat (pasteNat A₁ R₁) (pasteNat A₂ R₂))
      (S'.tensorNat (pasteNat L₁ (θ.naturality f).symm) (pasteNat L₂ (θ.naturality g).symm))
      (S'.tensor.map₂ (σ.hom ×ₘ τ.hom)) (S'.tensor.map₂ (σ'.hom ×ₘ τ'.hom)) :=
    SquareComm.of_comp_right
      (τ := (tensorator S'.tensor _ _ _ _).symm) (τ' := (tensorator S'.tensor _ _ _ _).symm)
      (SquareComm.inv _ _ (S'.tensorator_squareComm L₁ (θ.naturality f).symm L₂
        (θ.naturality g).symm)) <|
    SquareComm.of_comp_left (S'.tensorator_squareComm A₁ R₁ A₂ R₂) <|
    SquareComm.of_whiskerRight (θ.tensorMod A' B') (H₂.χ.appUnitIso (A', B')) <|
    SquareComm.of_comp_right
      (τ := α_ _ _ _ ≪≫ whiskerLeftIso _ (tensorComparisonNat H₁.χ.hom f g) ≪≫ (α_ _ _ _).symm)
      (τ' := α_ _ _ _ ≪≫ whiskerLeftIso _ (tensorComparisonNat H₂.χ.hom f g) ≪≫ (α_ _ _ _).symm)
      ((SquareComm.associator_hom _ _ _).comp
        (((θ.χCube f g).whiskerLeft _).comp (SquareComm.associator_inv _ _ _))) <|
    SquareComm.of_comp_left (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm)
      (SquareComm.associator_inv _ _ _) h
  unfold SquareComm at h'
  simp only [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h'
  have hl := S'.tensor.map₂_whisker_left (g := (p' ≫ Y') ×ₘ (q' ≫ Y₂'))
    (h := (X' ≫ H₂.map f) ×ₘ (X₂' ≫ H₂.map g)) (m₀ ×ₘ k₀) (σ'.hom ×ₘ τ'.hom)
  have hr := S'.tensor.map₂_whisker_right (f := (p ≫ Y) ×ₘ (q ≫ Y₂))
    (g := (X ≫ H₁.map f) ×ₘ (X₂ ≫ H₁.map g)) (σ.hom ×ₘ τ.hom) (θ.app A' ×ₘ θ.app B')
  change S'.tensor.map₂ (((m₀ ×ₘ k₀) ◁ (σ'.hom ×ₘ τ'.hom :
        ((p' ≫ Y') ×ₘ (q' ≫ Y₂') : (P₀', Q₀') ⟶ _) ⟶ (X' ≫ H₂.map f) ×ₘ (X₂' ≫ H₂.map g))) ≫
      ((pasteNat L₁ (θ.naturality f).symm).hom ×ₘ (pasteNat L₂ (θ.naturality g).symm).hom)) =
    S'.tensor.map₂ (((pasteNat A₁ R₁).hom ×ₘ (pasteNat A₂ R₂).hom) ≫
      ((σ.hom ×ₘ τ.hom :
        ((p ≫ Y) ×ₘ (q ≫ Y₂) : (P₀, Q₀) ⟶ _) ⟶ (X ≫ H₁.map f) ×ₘ (X₂ ≫ H₁.map g)) ▷
        (θ.app A' ×ₘ θ.app B')))
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, hl, hr]
  rw [← cancel_epi (S'.tensor.mapComp (m₀ ×ₘ k₀) ((p' ≫ Y') ×ₘ (q' ≫ Y₂'))).inv,
    ← cancel_mono (S'.tensor.mapComp ((X ≫ H₁.map f) ×ₘ (X₂ ≫ H₁.map g))
      (θ.app A' ×ₘ θ.app B')).hom]
  simpa using h'

end Tensor

/-- The associator closes a cube with three squares tensored in the two ways. -/
theorem assocFaceCube {P Q R P' Q' R' : M'} {A B C : M} {m₁ : P ⟶ P'} {m₂ : Q ⟶ Q'}
    {m₃ : R ⟶ R'} {X : P ⟶ H₁.obj A} {Y : Q ⟶ H₁.obj B} {Z : R ⟶ H₁.obj C}
    {X' : P' ⟶ H₂.obj A} {Y' : Q' ⟶ H₂.obj B} {Z' : R' ⟶ H₂.obj C}
    (σ₁ : m₁ ≫ X' ≅ X ≫ θ.app A) (σ₂ : m₂ ≫ Y' ≅ Y ≫ θ.app B) (σ₃ : m₃ ≫ Z' ≅ Z ≫ θ.app C) :
    SquareComm (pasteNat (S'.assocNat m₁ m₂ m₃) (S'.tensorNat σ₁ (S'.tensorNat σ₂ σ₃)))
      (pasteNat (S'.tensorNat (S'.tensorNat σ₁ σ₂) σ₃)
        (S'.assocNat (θ.app A) (θ.app B) (θ.app C)))
      (S'.assocNat X Y Z).symm.hom (S'.assocNat X' Y' Z').symm.hom := by
  let σ : ((m₁ ×ₘ m₂) ×ₘ m₃ : ((P, Q), R) ⟶ ((P', Q'), R')) ≫ ((X' ×ₘ Y') ×ₘ Z') ≅
      ((X ×ₘ Y) ×ₘ Z) ≫ ((θ.app A ×ₘ θ.app B) ×ₘ θ.app C) := Iso.prod (Iso.prod σ₁ σ₂) σ₃
  have h := SquareComm.inv _ _
    (SquareComm.transpose _ _ _ _ _ _ (S'.associator.hom.naturality_cube σ))
  have e₁ : (tensorLeftAssoc S'.tensor).mapSquare σ =
      S'.tensorNat (S'.tensorNat σ₁ σ₂) σ₃ := by
    refine (Pseudofunctor.mapSquare_comp _ _ σ).trans (congrArg S'.tensor.mapSquare ?_)
    refine Iso.ext (Prod.ext rfl ?_)
    change 𝟙 _ ≫ σ₃.hom ≫ 𝟙 _ = σ₃.hom
    simp
  have e₂ : (tensorRightAssoc S'.tensor).mapSquare σ =
      S'.tensorNat σ₁ (S'.tensorNat σ₂ σ₃) := by
    refine (Pseudofunctor.mapSquare_comp _ _ σ).trans ?_
    refine (Pseudofunctor.mapSquare_comp _ _ _).trans (congrArg S'.tensor.mapSquare ?_)
    refine Iso.ext (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ (𝟙 _ ≫ σ₁.hom ≫ 𝟙 _) ≫ 𝟙 _ = σ₁.hom
      simp
    · change (S'.tensor.mapComp (m₂ ×ₘ m₃) (Y' ×ₘ Z')).inv ≫
          S'.tensor.map₂ ((𝟙 _ ≫ σ₂.hom ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ σ₃.hom ≫ 𝟙 _)) ≫
          (S'.tensor.mapComp (Y ×ₘ Z) (θ.app B ×ₘ θ.app C)).hom = _
      simp
      rfl
  rw [e₁, e₂] at h
  exact h

/-- The transported associativity squares close a cube. -/
theorem ωAtCube (hω : θ.AssocCube) {P Q R P' Q' R' : M'} {A B C : M} {m₁ : P ⟶ P'}
    {m₂ : Q ⟶ Q'} {m₃ : R ⟶ R'} {X : P ⟶ H₁.obj A} {Y : Q ⟶ H₁.obj B} {Z : R ⟶ H₁.obj C}
    {X' : P' ⟶ H₂.obj A} {Y' : Q' ⟶ H₂.obj B} {Z' : R' ⟶ H₂.obj C}
    (σ₁ : m₁ ≫ X' ≅ X ≫ θ.app A) (σ₂ : m₂ ≫ Y' ≅ Y ≫ θ.app B) (σ₃ : m₃ ≫ Z' ≅ Z ≫ θ.app C) :
    SquareComm (pasteNat (S'.assocNat m₁ m₂ m₃) (θ.endFace σ₁ (θ.endFace σ₂ σ₃)))
      (pasteNat (θ.endFace (θ.endFace σ₁ σ₂) σ₃) (θ.naturality (S.assocApp A B C)).symm)
      (H₁.ωSquareAt X Y Z).hom (H₂.ωSquareAt X' Y' Z').hom :=
  ((θ.assocFaceCube σ₁ σ₂ σ₃).pasteNat_cube (hω A B C)).congr_cube
    ((SquareComm.associator_inv _ _ _).comp <|
      SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
        (S'.tensorNat_squareComm (SquareComm.rightUnitor_hom _) (SquareComm.refl _))) _)
    ((SquareComm.associator_inv _ _ _).comp <|
      SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
        (S'.tensorNat_squareComm (SquareComm.refl _) (SquareComm.rightUnitor_hom _))) _)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)

/-- The counit of the right unitor commutes with the naturality squares at `θ`. -/
theorem rCounit_squareComm (A : M) :
    SquareComm (pasteNat (U'.rInvNat (θ.app A)) (U'.rNat (θ.app A))) (idNat (θ.app A))
      (U'.rCounitIso (H₁.obj A)).hom (U'.rCounitIso (H₂.obj A)).hom :=
  U'.rightUnitor.counit.hom.as.naturality (θ.app A)

/-- The image of the unit of the right unitor commutes with the naturality squares of `θ`. -/
theorem mapUnit_squareComm (A : M) :
    SquareComm (idNat (θ.app (S.tensorObj A U.unit)))
      (pasteNat (θ.naturality (U.rApp A)).symm (θ.naturality (U.rInvApp A)).symm)
      (H₁.mapUnitIso (U.rUnitIso A).symm).hom (H₂.mapUnitIso (U.rUnitIso A).symm).hom :=
  (SquareComm.inv _ _ (θ.naturality_symm_mapId _)).comp
    ((θ.naturality_symm_map₂ _).comp (θ.naturality_symm_mapComp _ _))

/-- The mates of the right unit squares close a cube with `θ`. -/
def MateRightUnitCube : Prop :=
  ∀ A : M, SquareComm (pasteNat (U'.rInvNat (θ.app A)) (θ.endFace (θ.idFace A) θ.unitFace))
    (pasteNat (θ.idFace A) (θ.naturality (U.rInvApp A)).symm)
    (H₁.δSquare A).hom (H₂.δSquare A).hom

/-- The cube of the right unit squares and that of their mates are equivalent. -/
theorem rightUnitCube_iff_mate : θ.RightUnitCube ↔ θ.MateRightUnitCube := by
  refine forall_congr' fun A => ?_
  simp only [SymBicatGeneral.unitSquareR, TensorAssociator.tensorNat_symm,
    MonoidalHomomorphismData.δSquare, Bicategory.mateSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  have hα := SquareComm.associator_inv (θ.endFace (θ.idFace A) θ.unitFace)
    (θ.naturality (U.rApp A)).symm (θ.naturality (U.rInvApp A)).symm
  have hε : SquareComm
      (pasteNat (U'.rInvNat (θ.app A)) (pasteNat (U'.rNat (θ.app A))
        (pasteNat (θ.idFace A) (θ.naturality (U.rInvApp A)).symm)))
      (pasteNat (θ.idFace A) (θ.naturality (U.rInvApp A)).symm)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (U'.rCounitIso (H₁.obj A))
        (𝟙 _ ≫ H₁.map (U.rInvApp A)) ≪≫ λ_ _).hom
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (U'.rCounitIso (H₂.obj A))
        (𝟙 _ ≫ H₂.map (U.rInvApp A)) ≪≫ λ_ _).hom :=
    (SquareComm.associator_inv _ _ _).comp <|
      ((θ.rCounit_squareComm A).whiskerRight _).comp (SquareComm.leftUnitor_hom _)
  constructor
  · intro h
    exact (SquareComm.whiskerLeft _ <| (SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)).comp <|
      ((θ.mapUnit_squareComm A).whiskerLeft _).comp <| hα.comp <|
      ((SquareComm.inv _ _ h).whiskerRight _).comp (SquareComm.associator_hom _ _ _)).comp hε
  · intro h
    have h₁ := SquareComm.of_whiskerLeft (U'.rInvNat (θ.app A)) (U'.rUnitIso (H₁.obj A))
      (SquareComm.of_comp_right hε h)
    have h₂ := SquareComm.of_comp_left (σ := (ρ_ _).symm) (σ' := (ρ_ _).symm)
      (SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)) h₁
    have h₃ := SquareComm.of_comp_left (σ := whiskerLeftIso _ (H₁.mapUnitIso (U.rUnitIso A).symm))
      (σ' := whiskerLeftIso _ (H₂.mapUnitIso (U.rUnitIso A).symm))
      ((θ.mapUnit_squareComm A).whiskerLeft _) h₂
    have h₄ := SquareComm.of_comp_left (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm) hα h₃
    have h₅ := SquareComm.of_whiskerRight (θ.naturality (U.rInvApp A)).symm
      (H₂.mapCounitIso (U.rCounitIso A))
      (SquareComm.of_comp_right (SquareComm.associator_hom _ _ _) h₄)
    exact SquareComm.inv (H₁.δEndSquare A).symm (H₂.δEndSquare A).symm h₅

/-- The left unit cube with the unit face written as a tensored end. -/
theorem leftUnitCube_iff :
    θ.LeftUnitCube ↔ ∀ A : M, SquareComm (pasteNat (U'.lNat (θ.app A)) (θ.idFace A))
      (pasteNat (θ.endFace θ.unitFace (θ.idFace A)) (θ.naturality (U.lApp A)).symm)
      (H₁.γSquare A).hom (H₂.γSquare A).hom := by
  refine forall_congr' fun A => ?_
  simp only [SymBicatGeneral.unitSquareL, TensorAssociator.tensorNat_symm]
  rfl

/-- The first unit squares close a cube. -/
theorem unitFirstCube (h : θ.MateRightUnitCube) (A B : M) :
    SquareComm (pasteNat (S'.tensorNat (U'.rInvNat (θ.app A)) (idNat (θ.app B)))
        (θ.endFace (θ.endFace (θ.idFace A) θ.unitFace) (θ.idFace B)))
      (pasteNat (θ.tensorMod A B) (θ.naturality (S.tensorHom (U.rInvApp A) (𝟙 B))).symm)
      (H₁.unitFirst A B).hom (H₂.unitFirst A B).hom :=
  (θ.tensorSquareCube (h A) (θ.idSquareCube B)).congr_cube
    (eR := Iso.refl _) (eR' := Iso.refl _) (SquareComm.refl _) (θ.unitEnd_squareComm A B)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)

/-- The last unit squares close a cube. -/
theorem unitLastCube (h : θ.LeftUnitCube) (A B : M) :
    SquareComm (pasteNat (S'.tensorNat (idNat (θ.app A)) (U'.lNat (θ.app B))) (θ.tensorMod A B))
      (pasteNat (θ.endFace (θ.idFace A) (θ.endFace θ.unitFace (θ.idFace B)))
        (θ.naturality (S.tensorHom (𝟙 A) (U.lApp B))).symm)
      (H₁.unitLast A B).hom (H₂.unitLast A B).hom :=
  (θ.tensorSquareCube (θ.idSquareCube A) (θ.leftUnitCube_iff.1 h B)).congr_cube
    (eL := Iso.refl _) (eL' := Iso.refl _) (θ.unitEnd_squareComm A B) (SquareComm.refl _)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)

end Cubes

section Main

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H₁ H₂ : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  (θ : MonoidalTransformationData H₁ H₂)

/-- The three unit squares stacked close a cube, by (HTA2) and the modification laws of the
middle 2-unitors. -/
theorem unitTotalCube (h₁ : H₁.HTA2 MB MB') (h₂ : H₂.HTA2 MB MB') (A B : M) :
    SquareComm
      (pasteNat (pasteNat
          (MB'.tensorNat (MB'.tensorUnit.rInvNat (θ.app A)) (idNat (θ.app B)))
          (pasteNat (MB'.assocNat (θ.app A) (𝟙 MB'.tensorUnit.unit) (θ.app B))
            (MB'.tensorNat (idNat (θ.app A)) (MB'.tensorUnit.lNat (θ.app B)))))
        (θ.tensorMod A B))
      (pasteNat (θ.tensorMod A B)
        (pasteNat (θ.naturality (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 B))).symm
          (pasteNat (θ.naturality (MB.assocApp A MB.tensorUnit.unit B)).symm
            (θ.naturality (MB.tensorHom (𝟙 A) (MB.tensorUnit.lApp B))).symm)))
      (sqVPaste (H₁.unitFirst A B) (sqVPaste (H₁.unitMiddle A B) (H₁.unitLast A B))).hom
      (sqVPaste (H₂.unitFirst A B) (sqVPaste (H₂.unitMiddle A B) (H₂.unitLast A B))).hom := by
  refine SquareComm.congr_legs (s := MB'.twoUnitors.μFig (H₁.obj A) (H₁.obj B))
    (s' := MB'.twoUnitors.μFig (H₂.obj A) (H₂.obj B)) ?_ ?_
    ((MonoidalHomomorphismData.hta2_iff H₁).1 h₁ A B)
    ((MonoidalHomomorphismData.hta2_iff H₂).1 h₂ A B)
    ((SquareComm.leftUnitor_hom _).comp (SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)))
  · exact (SquareComm.whiskerLeft _ (MB'.twoUnitors.middle_naturality (θ.app A) (θ.app B))).comp <|
      (MB'.tensorator_squareComm _ _ _ _).comp <|
      (MB'.tensorNat_squareComm (θ.rCounit_squareComm A) (SquareComm.leftUnitor_hom _)).comp <|
      SquareComm.mapId_hom MB'.tensor (a := (H₁.obj A, H₁.obj B)) (a' := (H₂.obj A, H₂.obj B))
        (θ.app A ×ₘ θ.app B)
  · exact ((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp <|
      (θ.naturality_symm_map₂ _).comp (θ.naturality_symm_mapId _)

/-- (MBTA1) and the right unit cube give the left unit cube. -/
theorem leftUnitCube_of_rightUnitCube (h₁ : H₁.HTA2 MB MB') (h₂ : H₂.HTA2 MB MB')
    (hω : θ.AssocCube) (hδ : θ.RightUnitCube) : θ.LeftUnitCube := by
  rw [leftUnitCube_iff]
  intro C
  let I := MB.tensorUnit.unit
  let U' := MB'.tensorUnit
  have h := SquareComm.of_stack_right (MB'.assocCounitIso (H₁.obj I) U'.unit (H₁.obj C))
      (θ.ωAtCube hω (θ.idFace I) θ.unitFace (θ.idFace C))
    (SquareComm.of_stack_right
      (MB'.tensorRightInverse (U'.rUnitIso (H₁.obj I)) (λ_ (𝟙 (H₁.obj C))))
      (θ.unitFirstCube (θ.rightUnitCube_iff_mate.1 hδ) I C) (θ.unitTotalCube h₁ h₂ I C))
  have ht : SquareComm
      (pasteNat (MB'.tensorNat (idNat (θ.app I)) (U'.lNat (θ.app C)))
        (θ.endFace (θ.idFace I) (θ.idFace C)))
      (pasteNat (θ.endFace (θ.idFace I) (θ.endFace θ.unitFace (θ.idFace C)))
        (θ.naturality (MB.tensorHom (𝟙 I) (MB.tensorUnit.lApp C))).symm)
      (H₁.tensorSquare (H₁.idSquare I) (H₁.γSquare C)).hom
      (H₂.tensorSquare (H₂.idSquare I) (H₂.γSquare C)).hom :=
    h.congr_cube (eR := (H₁.unitEnd I C).symm) (eR' := (H₂.unitEnd I C).symm)
      (eL := (Iso.refl _).symm) (eL' := (Iso.refl _).symm)
      (SquareComm.inv _ _ (θ.unitEnd_squareComm I C))
      (SquareComm.inv (Iso.refl _) (Iso.refl _) (SquareComm.refl _))
      (SquareComm.inv _ _ (conjSquare_squareComm _ _ _))
      (SquareComm.inv _ _ (conjSquare_squareComm _ _ _))
  have e := θ.map₂_eq_of_tensorSquareCube ht
  have e₁ := θ.idSquareCube I
  unfold SquareComm at e₁ ⊢
  rw [← e₁] at e
  exact U'.tensor_cancel_left (x := H₁.ι.hom)
    (whiskerLeftIso (θ.app I) (H₂.idSquare I) ≪≫
      pasteNat (θ.idFace I) (θ.naturality (𝟙 I)).symm)
    (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _) ≪≫ ρ_ _) ≪≫ θ.unitMod) H₂.ι.unit.symm e

/-- (MBTA1) and the left unit cube give the right unit cube. -/
theorem rightUnitCube_of_leftUnitCube (h₁ : H₁.HTA2 MB MB') (h₂ : H₂.HTA2 MB MB')
    (hω : θ.AssocCube) (hγ : θ.LeftUnitCube) : θ.RightUnitCube := by
  rw [rightUnitCube_iff_mate]
  intro A
  let I := MB.tensorUnit.unit
  let U' := MB'.tensorUnit
  have h := SquareComm.of_stack_left
    (r := H₂.map (MB.tensorHom (𝟙 A) (MB.tensorUnit.leftUnitor.inv.app I)) ≫
      H₂.map (MB.assocInvApp A MB.tensorUnit.unit I))
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso
        (H₂.mapCounitIso (MB.tensorRightInverse (λ_ (𝟙 A))
          (MB.tensorUnit.leftUnitor.appUnitIso I))) _ ≪≫ λ_ _) ≪≫
      H₂.mapCounitIso (MB.assocUnitIso A MB.tensorUnit.unit I).symm)
    ((θ.ωAtCube hω (θ.idFace A) θ.unitFace (θ.idFace I)).stack (θ.unitLastCube hγ A I))
    (θ.unitTotalCube h₁ h₂ A I)
  have ht : SquareComm
      (pasteNat (MB'.tensorNat (U'.rInvNat (θ.app A)) (idNat (θ.app I)))
        (θ.endFace (θ.endFace (θ.idFace A) θ.unitFace) (θ.idFace I)))
      (pasteNat (θ.endFace (θ.idFace A) (θ.idFace I))
        (θ.naturality (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 I))).symm)
      (H₁.tensorSquare (H₁.δSquare A) (H₁.idSquare I)).hom
      (H₂.tensorSquare (H₂.δSquare A) (H₂.idSquare I)).hom :=
    h.congr_cube (eL := (H₁.unitEnd A I).symm) (eL' := (H₂.unitEnd A I).symm)
      (eR := (Iso.refl _).symm) (eR' := (Iso.refl _).symm)
      (SquareComm.inv (Iso.refl _) (Iso.refl _) (SquareComm.refl _))
      (SquareComm.inv _ _ (θ.unitEnd_squareComm A I))
      (SquareComm.inv _ _ (conjSquare_squareComm _ _ _))
      (SquareComm.inv _ _ (conjSquare_squareComm _ _ _))
  have e := θ.map₂_eq_of_tensorSquareCube ht
  have e₁ := θ.idSquareCube I
  unfold SquareComm at e₁ ⊢
  rw [← e₁] at e
  exact U'.tensor_cancel_right (x := H₁.ι.hom)
    (whiskerLeftIso (θ.app I) (H₂.idSquare I) ≪≫
      pasteNat (θ.idFace I) (θ.naturality (𝟙 I)).symm)
    (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _) ≪≫ ρ_ _) ≪≫ θ.unitMod) H₂.ι.unit.symm e

/-- (MBTA1) and (MBTA3) give (MBTA2). -/
theorem mbta2_of_mbta3 (h₁ : H₁.HTA2 MB MB') (h₂ : H₂.HTA2 MB MB') (hω : θ.MBTA1)
    (hδ : θ.MBTA3) : θ.MBTA2 :=
  θ.mbta2_iff_leftUnitCube.2
    (θ.leftUnitCube_of_rightUnitCube h₁ h₂ (θ.mbta1_iff_assocCube.1 hω)
      (θ.mbta3_iff_rightUnitCube.1 hδ))

/-- (MBTA1) and (MBTA2) give (MBTA3). -/
theorem mbta3_of_mbta2 (h₁ : H₁.HTA2 MB MB') (h₂ : H₂.HTA2 MB MB') (hω : θ.MBTA1)
    (hγ : θ.MBTA2) : θ.MBTA3 :=
  θ.mbta3_iff_rightUnitCube.2
    (θ.rightUnitCube_of_leftUnitCube h₁ h₂ (θ.mbta1_iff_assocCube.1 hω)
      (θ.mbta2_iff_leftUnitCube.1 hγ))

end Main

end MonoidalTransformationData

end CategoryTheory.Bicategory
