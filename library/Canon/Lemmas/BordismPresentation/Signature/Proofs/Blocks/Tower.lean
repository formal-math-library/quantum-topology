/-
A row of handles in the category of a modular object, on the products of pairs of dual objects.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Blocks.Handle
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.Blocks.Formulas

/-!
# Rows of handles

In the data of a modular object made of cells of a braided category the row of `g` handles sends
`X` to the sum, over the colourings of the handles, of `X ⊗ p₁ ⊗ p₁ᘁ ⊗ ⋯ ⊗ p_g ⊗ p_gᘁ`.  An
automorphism of one handle, or of two neighbouring ones, acts on the pairs of these handles.

## Main definitions and results

* `SignatureTheory.towerIn`: the summands of a row, with `exists_towerProj`.
* `SignatureTheory.towerIn_torusAt`, `SignatureTheory.towerIn_joinAt`: the actions.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory TensorCat MappingClass

open ReshetikhinTuraev.ExtendedTheory (pairWord pairsMap joinMap)

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type*}
  (o : ι → C)

/-- Identities of the pairs give the identity of the word. -/
theorem pairsMap_id : ∀ {g : ℕ} (i : Fin g → ι),
    pairsMap o (i := i) (j := i) (fun l => 𝟙 (o (i l) ⊗ ((o (i l))ᘁ : C))) =
      𝟙 (tensorWord (pairWord o i))
  | 0, _ => rfl
  | g + 1, i => by
    have h : ∀ (p q : C) {R : C} {r : R ⟶ R}, r = 𝟙 R →
        (α_ p q R).inv ≫ (𝟙 (p ⊗ q) ⊗ₘ r) ≫ (α_ p q R).hom = 𝟙 (p ⊗ q ⊗ R) := by
      rintro p q R r rfl
      simp
    exact h _ _ (pairsMap_id fun l => i l.succ)

/-- The first pair of a word moved to the object before it. -/
def pairSplit {g : ℕ} (i : Fin (g + 1) → ι) (X : C) :
    X ⊗ tensorWord (pairWord o i) ⟶
      (X ⊗ (o (i 0) ⊗ ((o (i 0))ᘁ : C))) ⊗ tensorWord (pairWord o fun l => i l.succ) :=
  X ◁ (α_ (o (i 0)) ((o (i 0))ᘁ : C) (tensorWord (pairWord o fun l => i l.succ))).inv ≫
    (α_ X (o (i 0) ⊗ ((o (i 0))ᘁ : C)) (tensorWord (pairWord o fun l => i l.succ))).inv

/-- Moving the first pair is natural. -/
theorem pairSplit_natural {g : ℕ} (i : Fin (g + 1) → ι) {X Y : C} (f : X ⟶ Y) :
    f ▷ tensorWord (pairWord o i) ≫ pairSplit o i Y =
      pairSplit o i X ≫
        f ▷ (o (i 0) ⊗ ((o (i 0))ᘁ : C)) ▷ tensorWord (pairWord o fun l => i l.succ) := by
  have h : ∀ p q R : C, f ▷ (p ⊗ q ⊗ R) ≫ Y ◁ (α_ p q R).inv ≫ (α_ Y (p ⊗ q) R).inv =
      (X ◁ (α_ p q R).inv ≫ (α_ X (p ⊗ q) R).inv) ≫ f ▷ (p ⊗ q) ▷ R := fun p q R => by
    rw [← whisker_exchange_assoc, associator_inv_naturality_left, Category.assoc]
  exact h _ _ _

/-- A map of the pairs after the first pair is moved. -/
theorem whiskerLeft_pairsMap_pairSplit {g : ℕ} {i j : Fin (g + 1) → ι}
    (f : ∀ l, o (i l) ⊗ ((o (i l))ᘁ : C) ⟶ o (j l) ⊗ ((o (j l))ᘁ : C)) (X : C) :
    X ◁ pairsMap o f ≫ pairSplit o j X =
      pairSplit o i X ≫ (X ◁ f 0) ▷ tensorWord (pairWord o fun l => i l.succ) ≫
        (X ⊗ (o (j 0) ⊗ ((o (j 0))ᘁ : C))) ◁ pairsMap o fun l => f l.succ := by
  have h : ∀ {p p' q q' R R' : C} (a : p ⊗ q ⟶ p' ⊗ q') (b : R ⟶ R'),
      X ◁ ((α_ p q R).inv ≫ (a ⊗ₘ b) ≫ (α_ p' q' R').hom) ≫
          X ◁ (α_ p' q' R').inv ≫ (α_ X (p' ⊗ q') R').inv =
        (X ◁ (α_ p q R).inv ≫ (α_ X (p ⊗ q) R).inv) ≫
          (X ◁ a) ▷ R ≫ (X ⊗ (p' ⊗ q')) ◁ b := fun a b => by
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  exact h (f 0) (pairsMap o fun l => f l.succ)

end Words

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [RightRigidCategory A.carrier] (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The row of `g` handles of the data, as a 1-cell of the category. -/
abbrev row (g : ℕ) : A ⟶ A :=
  tower (data K θ adjm adje tA t₂ t₁) g

/-- The component of a cell between two rows. -/
abbrev rowApp {g g' : ℕ}
    (a : tower (data K θ adjm adje tA t₂ t₁) g ⟶ tower (data K θ adjm adje tA t₂ t₁) g')
    (X : A.carrier) :
    (row K θ adjm adje tA t₂ t₁ g).functor.obj X ⟶ (row K θ adjm adje tA t₂ t₁ g').functor.obj X :=
  NatTrans.app (show row K θ adjm adje tA t₂ t₁ g ⟶ row K θ adjm adje tA t₂ t₁ g' from a) X

/-- The component of an automorphism of one handle. -/
abbrev handleApp (a : Aut (torus (data K θ adjm adje tA t₂ t₁))) (X : A.carrier) :
    K.m.functor.obj (Δ.functor.obj X) ⟶ K.m.functor.obj (Δ.functor.obj X) :=
  NatTrans.app (show (Δ ≫ K.m : A ⟶ A) ⟶ Δ ≫ K.m from a.hom) X

variable {ι : Type*} (o : ι → A.carrier)

/-- The summand of a colouring of a row of handles. -/
def towerIn : ∀ {g : ℕ} (i : Fin g → ι) (X : A.carrier),
    X ⊗ tensorWord (pairWord o i) ⟶ (row K θ adjm adje tA t₂ t₁ g).functor.obj X
  | 0, _, X => (ρ_ X).hom
  | g + 1, i, X =>
    pairSplit o i X ≫ towerIn (fun l => i l.succ) (X ⊗ (o (i 0) ⊗ ((o (i 0))ᘁ : A.carrier))) ≫
      (row K θ adjm adje tA t₂ t₁ g).functor.map (handleIn K θ adjm X (o (i 0)))

/-- Three squares side by side. -/
theorem comp_map_of_squares {E D : Type*} [Category E] [Category D] (R : E ⥤ D)
    {P P' Q Q' : D} {U U' Z Z' : E} {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : P ⟶ P'} {c : Q ⟶ Q'}
    {t : Q ⟶ R.obj U} {t' : Q' ⟶ R.obj U'} {w : U ⟶ U'} {h : U ⟶ Z} {h' : U' ⟶ Z'} {z : Z ⟶ Z'}
    (h₁ : b ≫ a' = a ≫ c) (h₂ : c ≫ t' = t ≫ R.map w) (h₃ : w ≫ h' = h ≫ z) :
    b ≫ a' ≫ t' ≫ R.map h' = (a ≫ t ≫ R.map h) ≫ R.map z := by
  rw [reassoc_of% h₁, reassoc_of% h₂, ← R.map_comp, h₃, R.map_comp]
  simp only [Category.assoc]

/-- The summands of a row are natural. -/
theorem towerIn_natural : ∀ {g : ℕ} (i : Fin g → ι) {X Y : A.carrier} (f : X ⟶ Y),
    f ▷ tensorWord (pairWord o i) ≫ towerIn K θ adjm adje tA t₂ t₁ o i Y =
      towerIn K θ adjm adje tA t₂ t₁ o i X ≫ (row K θ adjm adje tA t₂ t₁ g).functor.map f
  | 0, _, _, _, f => rightUnitor_naturality f
  | g + 1, i, _, _, f =>
    comp_map_of_squares (row K θ adjm adje tA t₂ t₁ g).functor (pairSplit_natural o i f)
      (towerIn_natural (fun l => i l.succ) (f ▷ (o (i 0) ⊗ ((o (i 0))ᘁ : A.carrier))))
      (handleIn_natural K θ adjm f (o (i 0)))

/-- A map of the pairs followed by a summand. -/
theorem whiskerLeft_pairsMap_comp_towerIn {g : ℕ} {i j : Fin (g + 1) → ι}
    (f : ∀ l, o (i l) ⊗ ((o (i l))ᘁ : A.carrier) ⟶ o (j l) ⊗ ((o (j l))ᘁ : A.carrier))
    (X : A.carrier) :
    X ◁ pairsMap o f ≫ towerIn K θ adjm adje tA t₂ t₁ o j X =
      pairSplit o i X ≫
        ((X ⊗ (o (i 0) ⊗ ((o (i 0))ᘁ : A.carrier))) ◁ pairsMap o (fun l => f l.succ) ≫
          towerIn K θ adjm adje tA t₂ t₁ o (fun l => j l.succ)
            (X ⊗ (o (i 0) ⊗ ((o (i 0))ᘁ : A.carrier)))) ≫
        (row K θ adjm adje tA t₂ t₁ g).functor.map
          (X ◁ f 0 ≫ handleIn K θ adjm X (o (j 0))) := by
  have h : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] (R : E ⥤ D)
      {P P' Q Q' T T' : D} {U U' Z : E} {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : P ⟶ P'} {c₁ : Q ⟶ T}
      {c₂ : T ⟶ Q'} {d : Q ⟶ T'} {e : T' ⟶ Q'} {t' : Q' ⟶ R.obj U'} {t : T' ⟶ R.obj U}
      {w : U ⟶ U'} {h' : U' ⟶ Z},
      b ≫ a' = a ≫ c₁ ≫ c₂ → c₁ ≫ c₂ = d ≫ e → e ≫ t' = t ≫ R.map w →
        b ≫ a' ≫ t' ≫ R.map h' = a ≫ (d ≫ t) ≫ R.map (w ≫ h') := by
    intro E D _ _ R P P' Q Q' T T' U U' Z a a' b c₁ c₂ d e t' t w h' h₁ h₂ h₃
    rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, R.map_comp]
    simp only [Category.assoc]
  exact h _ (whiskerLeft_pairsMap_pairSplit o f X) (whisker_exchange _ _).symm
    (towerIn_natural K θ adjm adje tA t₂ t₁ o (fun l => j l.succ) (X ◁ f 0))

/-- A map of the pairs which changes nothing does not change a summand. -/
theorem whiskerLeft_pairsMap_towerIn {g : ℕ} {i j : Fin g → ι}
    (f : ∀ l, o (i l) ⊗ ((o (i l))ᘁ : A.carrier) ⟶ o (j l) ⊗ ((o (j l))ᘁ : A.carrier))
    (hf : ∀ l, ∃ h : i l = j l, f l = eqToHom (by rw [h])) (X : A.carrier) :
    X ◁ pairsMap o f ≫ towerIn K θ adjm adje tA t₂ t₁ o j X =
      towerIn K θ adjm adje tA t₂ t₁ o i X := by
  obtain rfl : i = j := funext fun l => (hf l).1
  have h : f = fun l => 𝟙 _ := funext fun l => (hf l).2.trans (eqToHom_refl _ _)
  rw [h, pairsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- The action of an automorphism of one handle on the summands of a row. -/
theorem towerIn_torusAt (ξ : Aut (torus (data K θ adjm adje tA t₂ t₁))) {κ : Type*} [Fintype κ] :
    ∀ {g : ℕ} (i : Fin g → ι) (n : Fin g) (j : κ → Fin g → ι) (c : κ → k)
      (f : ∀ q l, o (i l) ⊗ ((o (i l))ᘁ : A.carrier) ⟶ o (j q l) ⊗ ((o (j q l))ᘁ : A.carrier)),
      (∀ q l, l ≠ n → ∃ h : i l = j q l, f q l = eqToHom (by rw [h])) →
      (∀ Y : A.carrier, handleIn K θ adjm Y (o (i n)) ≫ handleApp K θ adjm adje tA t₂ t₁ ξ Y =
        ∑ q, c q • (Y ◁ f q n ≫ handleIn K θ adjm Y (o (j q n)))) →
      ∀ X : A.carrier, towerIn K θ adjm adje tA t₂ t₁ o i X ≫
          rowApp K θ adjm adje tA t₂ t₁
            (torusAt (data K θ adjm adje tA t₂ t₁) g (n + 1) ξ).hom X =
        ∑ q, c q • (X ◁ pairsMap o (f q) ≫ towerIn K θ adjm adje tA t₂ t₁ o (j q) X) := by
  intro g
  induction g with
  | zero => exact fun i n => n.elim0
  | succ g ih =>
    intro i n j c f hf hξ X
    have hid : ∀ {a b : ι} (e : o a ⊗ ((o a)ᘁ : A.carrier) ⟶ o b ⊗ ((o b)ᘁ : A.carrier)),
        (∃ h : a = b, e = eqToHom (by rw [h])) →
          X ◁ e ≫ handleIn K θ adjm X (o b) = handleIn K θ adjm X (o a) := by
      rintro a b e ⟨rfl, rfl⟩
      rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨n, rfl⟩
    · have h : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] [Preadditive E] [Linear k E]
          [Preadditive D] [Linear k D] (R : E ⥤ D) [R.Additive] [R.Linear k] {P Q : D} {U Z : E}
          (a : P ⟶ Q) (t : Q ⟶ R.obj U) (h₀ : U ⟶ Z) (z : Z ⟶ Z) (w : κ → (U ⟶ Z)),
          h₀ ≫ z = ∑ q, c q • w q →
            (a ≫ t ≫ R.map h₀) ≫ R.map z = ∑ q, c q • (a ≫ t ≫ R.map (w q)) := by
        intro E D _ _ _ _ _ _ R _ _ P Q U Z a t h₀ z w hw
        simp [← R.map_comp, hw, Preadditive.comp_sum]
      refine (h _ _ _ _ _ _ (hξ X)).trans (Finset.sum_congr rfl fun q _ => congrArg (c q • ·) ?_)
      rw [whiskerLeft_pairsMap_comp_towerIn, whiskerLeft_pairsMap_towerIn K θ adjm adje tA
        t₂ t₁ o (fun l => f q l.succ) (fun l => hf q l.succ (Fin.succ_ne_zero l))]
    · have h : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] [Preadditive D] [Linear k D]
          (R : E ⥤ D) {P Q : D} {U Z : E} (a : P ⟶ Q) (t : Q ⟶ R.obj U) (h₀ : U ⟶ Z)
          (η : R ⟶ R) (w : κ → (Q ⟶ R.obj U)),
          t ≫ η.app U = ∑ q, c q • w q →
            (a ≫ t ≫ R.map h₀) ≫ η.app Z = ∑ q, c q • (a ≫ w q ≫ R.map h₀) := by
        intro E D _ _ _ _ R P Q U Z a t h₀ η w hw
        simp only [Category.assoc, η.naturality]
        rw [reassoc_of% hw]
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
      refine (h _ _ _ _ _ _ (ih (fun l => i l.succ) n (fun q l => j q l.succ) c
        (fun q l => f q l.succ) (fun q l hl => hf q l.succ fun e => hl (Fin.succ_injective _ e))
        hξ _)).trans (Finset.sum_congr rfl fun q _ => congrArg (c q • ·) ?_)
      rw [whiskerLeft_pairsMap_comp_towerIn, hid _ (hf q 0 (Fin.succ_ne_zero n).symm)]
      rfl

/-- The map of a joining curve on two neighbouring pairs `p`, `q`, after an object `Y`: `θ` on the
product of the two middle letters. -/
def joinStep (Y p q : A.carrier) :
    (Y ⊗ (p ⊗ (pᘁ : A.carrier))) ⊗ (q ⊗ (qᘁ : A.carrier)) ⟶
      (Y ⊗ (p ⊗ (pᘁ : A.carrier))) ⊗ (q ⊗ (qᘁ : A.carrier)) :=
  let t : (pᘁ : A.carrier) ⊗ q ⟶ (pᘁ : A.carrier) ⊗ q := θ.hom.app _
  𝟙 _ ⊗≫ (Y ⊗ p) ◁ t ▷ (qᘁ : A.carrier) ⊗≫ 𝟙 _

/-- The summand of two neighbouring handles. -/
def handlePair (Y p q : A.carrier) : (Y ⊗ (p ⊗ (pᘁ : A.carrier))) ⊗ (q ⊗ (qᘁ : A.carrier)) ⟶
    K.m.functor.obj (Δ.functor.obj (K.m.functor.obj (Δ.functor.obj Y))) :=
  handleIn K θ adjm (Y ⊗ (p ⊗ (pᘁ : A.carrier))) q ≫
    K.m.functor.map (Δ.functor.map (handleIn K θ adjm Y p))

/-- The component of an automorphism of two neighbouring handles. -/
abbrev pairApp (a : Aut (torus (data K θ adjm adje tA t₂ t₁) ≫
      torus (data K θ adjm adje tA t₂ t₁))) (Y : A.carrier) :
    K.m.functor.obj (Δ.functor.obj (K.m.functor.obj (Δ.functor.obj Y))) ⟶
      K.m.functor.obj (Δ.functor.obj (K.m.functor.obj (Δ.functor.obj Y))) :=
  NatTrans.app (show ((Δ ≫ K.m) ≫ Δ ≫ K.m : A ⟶ A) ⟶ (Δ ≫ K.m) ≫ Δ ≫ K.m from a.hom) Y

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- A twist about a joining curve, acting on the middle letters of two neighbouring pairs, acts so
on the summands of a row. -/
theorem towerIn_joinAt (hθ : IsTwist θ)
    (ξ : Aut (torus (data K θ adjm adje tA t₂ t₁) ≫ torus (data K θ adjm adje tA t₂ t₁)))
    (hξ : ∀ Y a b, handlePair K θ adjm Y (o a) (o b) ≫ pairApp K θ adjm adje tA t₂ t₁ ξ Y =
      joinStep θ Y (o a) (o b) ≫ handlePair K θ adjm Y (o a) (o b)) :
    ∀ {g : ℕ} (i : Fin g → ι) (n : ℕ) (hn : n + 1 < g) (X : A.carrier),
      towerIn K θ adjm adje tA t₂ t₁ o i X ≫
          rowApp K θ adjm adje tA t₂ t₁
            (joinAt (data K θ adjm adje tA t₂ t₁) g (n + 1) ξ).hom X =
        X ◁ joinMap o θ i n hn ≫ towerIn K θ adjm adje tA t₂ t₁ o i X := by
  intro g
  induction g with
  | zero => exact fun i n hn => absurd hn (Nat.not_lt_zero _)
  | succ g ih =>
    intro i n hn X
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    match n with
    | 0 =>
      have h : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] (R : E ⥤ D) {P Q Q' : D}
          {U U' Z : E} (a : P ⟶ Q) (b : Q ⟶ Q') (c : Q' ⟶ Q') (w : P ⟶ P) (t : Q' ⟶ R.obj U)
          (J : U ⟶ U) (h₁ : U ⟶ U') (h₂ : U' ⟶ Z) (z : Z ⟶ Z),
          w ≫ a ≫ b = a ≫ b ≫ c → c ≫ t = t ≫ R.map J →
          (h₁ ≫ h₂) ≫ z = J ≫ h₁ ≫ h₂ →
            (a ≫ (b ≫ t ≫ R.map h₁) ≫ R.map h₂) ≫ 𝟙 _ ≫ R.map z ≫ 𝟙 _ =
              w ≫ a ≫ (b ≫ t ≫ R.map h₁) ≫ R.map h₂ := by
        intro E D _ _ R P Q Q' U U' Z a b c w t J h₁ h₂ z e₁ e₂ e₃
        simp only [Category.assoc, Category.id_comp, Category.comp_id, ← R.map_comp] at e₃ ⊢
        rw [reassoc_of% e₁, reassoc_of% e₂, e₃, R.map_comp]
      have hc : ∀ {a₀ a₁ b₀ b₁ R : A.carrier} (t : a₁ ⊗ b₀ ⟶ a₁ ⊗ b₀),
          t = (β_ a₁ b₀).hom ≫ (β_ b₀ a₁).hom ≫ (θ.hom.app a₁ ⊗ₘ θ.hom.app b₀) →
          X ◁ a₀ ◁ ((show a₁ ⟶ a₁ from θ.hom.app a₁) ▷ (b₀ ⊗ b₁ ⊗ R) ≫
              a₁ ◁ ((show b₀ ⟶ b₀ from θ.hom.app b₀) ▷ (b₁ ⊗ R)) ≫
              ((α_ a₁ b₀ (b₁ ⊗ R)).inv ≫ (β_ a₁ b₀).hom ▷ (b₁ ⊗ R) ≫
                (α_ b₀ a₁ (b₁ ⊗ R)).hom) ≫
              ((α_ b₀ a₁ (b₁ ⊗ R)).inv ≫ (β_ b₀ a₁).hom ▷ (b₁ ⊗ R) ≫
                (α_ a₁ b₀ (b₁ ⊗ R)).hom)) ≫
            (X ◁ (α_ a₀ a₁ (b₀ ⊗ b₁ ⊗ R)).inv ≫ (α_ X (a₀ ⊗ a₁) (b₀ ⊗ b₁ ⊗ R)).inv) ≫
              ((X ⊗ (a₀ ⊗ a₁)) ◁ (α_ b₀ b₁ R).inv ≫
                (α_ (X ⊗ (a₀ ⊗ a₁)) (b₀ ⊗ b₁) R).inv) =
          (X ◁ (α_ a₀ a₁ (b₀ ⊗ b₁ ⊗ R)).inv ≫ (α_ X (a₀ ⊗ a₁) (b₀ ⊗ b₁ ⊗ R)).inv) ≫
              ((X ⊗ (a₀ ⊗ a₁)) ◁ (α_ b₀ b₁ R).inv ≫
                (α_ (X ⊗ (a₀ ⊗ a₁)) (b₀ ⊗ b₁) R).inv) ≫
            (𝟙 _ ⊗≫ (X ⊗ a₀) ◁ t ▷ b₁ ⊗≫ 𝟙 ((X ⊗ (a₀ ⊗ a₁)) ⊗ (b₀ ⊗ b₁))) ▷ R := by
        intro a₀ a₁ b₀ b₁ R t ht
        have e : t = (show a₁ ⟶ a₁ from θ.hom.app a₁) ▷ b₀ ≫
            a₁ ◁ (show b₀ ⟶ b₀ from θ.hom.app b₀) ≫ (β_ a₁ b₀).hom ≫ (β_ b₀ a₁).hom := by
          rw [ht, ← Category.assoc, ← Category.assoc _ (_ ◁ _), ← MonoidalCategory.tensorHom_def,
            BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
          exact Category.assoc _ _ _
        rw [e]
        monoidal
      exact h _ _ _ _ _ _ _ _ _ _ (hc _ (hθ _ _))
        (towerIn_natural K θ adjm adje tA t₂ t₁ o (fun l => i l.succ.succ) (joinStep θ X _ _))
        (hξ X (i 0) (i 1))
    | n + 1 =>
      have h : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] (R : E ⥤ D) {P Q : D}
          {U Z : E} (a : P ⟶ Q) (w : P ⟶ P) (c : Q ⟶ Q) (t : Q ⟶ R.obj U) (h₀ : U ⟶ Z)
          (η : R ⟶ R), w ≫ a = a ≫ c → t ≫ η.app U = c ≫ t →
            (a ≫ t ≫ R.map h₀) ≫ η.app Z = w ≫ a ≫ t ≫ R.map h₀ := by
        intro E D _ _ R P Q U Z a w c t h₀ η e₁ e₂
        simp only [Category.assoc, η.naturality]
        rw [reassoc_of% e₂, reassoc_of% e₁]
      have hc : ∀ {a₀ a₁ R R' : A.carrier} (J : R ⟶ R'),
          X ◁ a₀ ◁ a₁ ◁ J ≫ X ◁ (α_ a₀ a₁ R').inv ≫ (α_ X (a₀ ⊗ a₁) R').inv =
            (X ◁ (α_ a₀ a₁ R).inv ≫ (α_ X (a₀ ⊗ a₁) R).inv) ≫ (X ⊗ (a₀ ⊗ a₁)) ◁ J := by
        intro a₀ a₁ R R' J
        monoidal
      exact h _ _ _ _ _ _ _ (hc _)
        (ih (fun l => i l.succ) n (Nat.lt_of_succ_lt_succ hn) _)

variable [IsAlgClosed k] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)]

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- Two direct sums one inside the other. -/
theorem exists_nestedProj {E D : Type u} [Category.{v} E] [Category.{v} D] [Preadditive E]
    [Preadditive D] (R : E ⥤ D) [R.Additive] {P Q : Type*} [Fintype P] [Fintype Q] {M : E}
    {W : P → E} {h : ∀ p, W p ⟶ M} {π : ∀ p, M ⟶ W p} (hid : ∀ p, h p ≫ π p = 𝟙 _)
    (hne : ∀ p p', p' ≠ p → h p' ≫ π p = 0) (htot : ∑ p, π p ≫ h p = 𝟙 M) {S : P → Q → D}
    {t : ∀ p q, S p q ⟶ R.obj (W p)} {τ : ∀ p q, R.obj (W p) ⟶ S p q}
    (tid : ∀ p q, t p q ≫ τ p q = 𝟙 _) (tne : ∀ p q q', q' ≠ q → t p q' ≫ τ p q = 0)
    (ttot : ∀ p, ∑ q, τ p q ≫ t p q = 𝟙 (R.obj (W p))) {Z : P × Q → D}
    (e : ∀ pq, Z pq ≅ S pq.1 pq.2) :
    ∃ ρ : ∀ pq, R.obj M ⟶ Z pq,
      (∀ pq, ((e pq).hom ≫ t pq.1 pq.2 ≫ R.map (h pq.1)) ≫ ρ pq = 𝟙 _) ∧
      (∀ pq pq', pq' ≠ pq → ((e pq').hom ≫ t pq'.1 pq'.2 ≫ R.map (h pq'.1)) ≫ ρ pq = 0) ∧
      ∑ pq, ρ pq ≫ (e pq).hom ≫ t pq.1 pq.2 ≫ R.map (h pq.1) = 𝟙 _ := by
  refine ⟨fun pq => R.map (π pq.1) ≫ τ pq.1 pq.2 ≫ (e pq).inv, fun pq => ?_, fun pq pq' hpq => ?_,
    ?_⟩
  · simp only [Category.assoc]
    rw [← R.map_comp_assoc, hid, R.map_id, Category.id_comp, reassoc_of% (tid pq.1 pq.2),
      Iso.hom_inv_id]
  · simp only [Category.assoc]
    by_cases hp : pq'.1 = pq.1
    · obtain ⟨p', q'⟩ := pq'
      obtain ⟨p, q⟩ := pq
      subst hp
      rw [← R.map_comp_assoc, hid, R.map_id, Category.id_comp,
        reassoc_of% (tne _ _ _ fun hq => hpq (Prod.ext rfl hq))]
      simp
    · rw [← R.map_comp_assoc, hne _ _ hp, R.map_zero]
      simp
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [Fintype.sum_prod_type, ← R.map_id, ← htot, R.map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc _ = R.map (π p) ≫ (∑ q, τ p q ≫ t p q) ≫ R.map (h p) := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := by rw [ttot, Category.id_comp, R.map_comp]

/-- **A row is the direct sum of its summands.** -/
theorem exists_towerProj [DecidableEq (TensorCat.SimpleClass A.carrier)] :
    ∀ (g : ℕ) (X : A.carrier),
    ∃ π : ∀ i : Fin g → TensorCat.SimpleClass A.carrier,
        (row K θ adjm adje tA t₂ t₁ g).functor.obj X ⟶
          X ⊗ tensorWord (pairWord (fun p => p.out) i),
      (∀ i, towerIn K θ adjm adje tA t₂ t₁ (fun p => p.out) i X ≫ π i = 𝟙 _) ∧
      (∀ i j, j ≠ i → towerIn K θ adjm adje tA t₂ t₁ (fun p => p.out) j X ≫ π i = 0) ∧
      ∑ i, π i ≫ towerIn K θ adjm adje tA t₂ t₁ (fun p => p.out) i X = 𝟙 _
  | 0, X => by
    refine ⟨fun _ => (ρ_ X).inv, fun _ => Iso.hom_inv_id _,
      fun i j h => absurd (Subsingleton.elim j i) h, ?_⟩
    rw [Fintype.sum_unique]
    exact Iso.inv_hom_id _
  | g + 1, X => by
    obtain ⟨π, hid, hne, htot⟩ := exists_handleProj K θ adjm X
    choose τ tid tne ttot using fun p : TensorCat.SimpleClass A.carrier =>
      exists_towerProj g (X ⊗ (p.out ⊗ ((p.out)ᘁ : A.carrier)))
    let eqv := Fin.consEquiv fun _ : Fin (g + 1) => TensorCat.SimpleClass A.carrier
    let e : ∀ pq : TensorCat.SimpleClass A.carrier × (Fin g → TensorCat.SimpleClass A.carrier),
        X ⊗ tensorWord (pairWord (fun p => p.out) (eqv pq)) ≅
          (X ⊗ (pq.1.out ⊗ ((pq.1.out)ᘁ : A.carrier))) ⊗
            tensorWord (pairWord (fun p => p.out) pq.2) := fun pq =>
      whiskerLeftIso X (α_ _ _ _).symm ≪≫ (α_ X _ _).symm
    obtain ⟨ρ, rid, rne, rtot⟩ := exists_nestedProj (row K θ adjm adje tA t₂ t₁ g).functor hid hne
      htot tid tne ttot e
    have key : ∀ a b, (h : a = b) → ρ a ≫ eqToHom (by rw [h]) = ρ b := by
      rintro a _ rfl
      simp
    obtain ⟨π', hπ'⟩ : ∃ π' : ∀ i, (row K θ adjm adje tA t₂ t₁ g).functor.obj
        (K.m.functor.obj (Δ.functor.obj X)) ⟶ X ⊗ tensorWord (pairWord (fun p => p.out) i),
        ∀ pq, π' (eqv pq) = ρ pq :=
      ⟨fun i => ρ (eqv.symm i) ≫ eqToHom (by rw [Equiv.apply_symm_apply]),
        fun pq => key _ _ (eqv.symm_apply_apply pq)⟩
    refine ⟨π', ?_, ?_, ?_⟩
    · intro i
      obtain ⟨pq, rfl⟩ := eqv.surjective i
      exact (congrArg (_ ≫ ·) (hπ' pq)).trans (rid pq)
    · intro i j h
      obtain ⟨pq, rfl⟩ := eqv.surjective i
      obtain ⟨pq', rfl⟩ := eqv.surjective j
      exact (congrArg (_ ≫ ·) (hπ' pq)).trans (rne pq pq' fun he => h (congrArg eqv he))
    · refine ((eqv.sum_comp _).symm.trans (Finset.sum_congr rfl fun pq _ => ?_)).trans rtot
      exact congrArg (· ≫ _) (hπ' pq)

end BordismPresentation.SignatureTheory
