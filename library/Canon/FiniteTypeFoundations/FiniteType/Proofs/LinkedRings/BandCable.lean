/-
A band replaced by a product of bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandBlocks

/-!
# Cabling one band

Words of crossings are natural in the bands.  So a morphism between a band and a product of bands
passes a pure word, which becomes its cable, and the cable of a deep word is deep.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.BandMap`: a morphism for each band.
* `FiniteTypeFoundations.LinkedRings.cableWord`, `intoBlock`, `outOfBlock`.

## Main results

* `FiniteTypeFoundations.LinkedRings.wordMap_intoBlock`, `wordMap_outOfBlock`.
* `FiniteTypeFoundations.LinkedRings.isDeepMap_cableWord`: the cable of a deep word is deep.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism for each band. -/
inductive BandMap : List C → List C → Type (max u v)
  | nil : BandMap [] []
  | cons {a b : C} {L M : List C} (f : a ⟶ b) (r : BandMap L M) : BandMap (a :: L) (b :: M)

namespace BandMap

/-- The identities. -/
def id : ∀ L : List C, BandMap L L
  | [] => .nil
  | a :: L => .cons (𝟙 a) (id L)

/-- The product of the morphisms. -/
def hom : ∀ {L M : List C}, BandMap L M → (prodList L ⟶ prodList M)
  | _, _, .nil => 𝟙 _
  | _, _, .cons f r => f ⊗ₘ r.hom

theorem hom_id : ∀ L : List C, (id L).hom = 𝟙 (prodList L)
  | [] => rfl
  | a :: L => by
    show (𝟙 a ⊗ₘ (id L).hom) = _
    rw [hom_id L]
    exact id_tensorHom_id _ _

/-- The morphisms after two neighbours change places. -/
def swap : ∀ (i : ℕ) {L M : List C}, BandMap L M → BandMap (swapAt i L) (swapAt i M)
  | 0, _, _, .cons f (.cons g r) => .cons g (.cons f r)
  | i + 1, _, _, .cons f r => .cons f (swap i r)
  | 0, _, _, .nil => .nil
  | 0, _, _, .cons f .nil => .cons f .nil
  | _ + 1, _, _, .nil => .nil

/-- The morphisms after a word of crossings. -/
def permute : ∀ (w : List (ℕ × Bool)) {L M : List C}, BandMap L M →
    BandMap (permuteBy w L) (permuteBy w M)
  | [], _, _, r => r
  | c :: w, _, _, r => permute w (swap c.1 r)

/-- The list of the morphisms. -/
def arrows : ∀ {L M : List C}, BandMap L M → List (Arrow C)
  | _, _, .nil => []
  | _, _, .cons f r => Arrow.mk f :: r.arrows

omit [MonoidalCategory C] in
theorem arrows_swap : ∀ (i : ℕ) {L M : List C} (r : BandMap L M),
    (swap i r).arrows = swapAt i r.arrows
  | 0, _, _, .cons _ (.cons _ _) => rfl
  | i + 1, _, _, .cons f r => congrArg (Arrow.mk f :: ·) (arrows_swap i r)
  | 0, _, _, .nil => rfl
  | 0, _, _, .cons _ .nil => rfl
  | _ + 1, _, _, .nil => rfl

omit [MonoidalCategory C] in
theorem arrows_permute : ∀ (w : List (ℕ × Bool)) {L M : List C} (r : BandMap L M),
    (permute w r).arrows = permuteBy w r.arrows
  | [], _, _, _ => rfl
  | c :: w, _, _, r => (arrows_permute w _).trans (congrArg (permuteBy w) (arrows_swap c.1 r))

omit [MonoidalCategory C] in
theorem length_arrows : ∀ {L M : List C} (r : BandMap L M), r.arrows.length = L.length
  | _, _, .nil => rfl
  | _, _, .cons _ r => congrArg Nat.succ r.length_arrows

omit [MonoidalCategory C] in
theorem length_eq : ∀ {L M : List C}, BandMap L M → L.length = M.length
  | _, _, .nil => rfl
  | _, _, .cons _ r => congrArg Nat.succ r.length_eq

omit [MonoidalCategory C] in
theorem eq_of_arrows : ∀ {L M : List C} (r r' : BandMap L M), r.arrows = r'.arrows → r = r'
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons f r, .cons g r', h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [(Arrow.mk_injective _ _ h1 : f = g), eq_of_arrows r r' h2]

theorem hom_cast : ∀ {L L' M M' : List C} (r : BandMap L M) (r' : BandMap L' M')
    (hL : L' = L) (hM : M' = M), r'.arrows = r.arrows →
    r'.hom ≫ eqToHom (congrArg prodList hM) = eqToHom (congrArg prodList hL) ≫ r.hom := by
  intro L L' M M' r r' hL hM h
  subst hL hM
  rw [eq_of_arrows r' r h]
  simp

variable [BraidedCategory C]

theorem crossList_natural (p : Bool) : ∀ (i : ℕ) {L M : List C} (r : BandMap L M),
    crossList p i L ≫ (swap i r).hom = r.hom ≫ crossList p i M
  | 0, _, _, .cons (a := a) (b := a') f (.cons (a := b) (b := b') (L := L) (M := M) g r) => by
    show ((α_ a b (prodList L)).inv ≫ crossPair p a b ▷ prodList L ≫
        (α_ b a (prodList L)).hom) ≫ (g ⊗ₘ (f ⊗ₘ r.hom)) =
      (f ⊗ₘ (g ⊗ₘ r.hom)) ≫ (α_ a' b' (prodList M)).inv ≫ crossPair p a' b' ▷ prodList M ≫
        (α_ b' a' (prodList M)).hom
    have hx : crossPair p a b ≫ (g ⊗ₘ f) = (f ⊗ₘ g) ≫ crossPair p a' b' := by
      cases p <;> simp [crossPair]
    rw [Category.assoc, Category.assoc, ← associator_naturality, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hx, associator_inv_naturality_assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  | i + 1, _, _, .cons (a := a) (b := a') (L := L) (M := M) f r => by
    show a ◁ crossList p i L ≫ (f ⊗ₘ (swap i r).hom) = (f ⊗ₘ r.hom) ≫ a' ◁ crossList p i M
    calc _ = (f ⊗ₘ (crossList p i L ≫ (swap i r).hom)) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = _ := by
          rw [crossList_natural p i r, ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.comp_id]
  | 0, _, _, .nil => by
    show 𝟙 (prodList ([] : List C)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (prodList ([] : List C))
    rfl
  | 0, _, _, .cons (a := a) (b := a') f .nil => by
    show 𝟙 (prodList [a]) ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) = (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 (prodList [a'])
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | _ + 1, _, _, .nil => by
    show 𝟙 (prodList ([] : List C)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (prodList ([] : List C))
    rfl

theorem crossWord_natural : ∀ (w : List (ℕ × Bool)) {L M : List C} (r : BandMap L M),
    crossWord w L ≫ (permute w r).hom = r.hom ≫ crossWord w M
  | [], _, _, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | c :: w, L, M, r => by
    show (crossList c.2 c.1 L ≫ crossWord w (swapAt c.1 L)) ≫ (permute w (swap c.1 r)).hom =
      r.hom ≫ crossList c.2 c.1 M ≫ crossWord w (swapAt c.1 M)
    rw [Category.assoc, crossWord_natural w, reassoc_of% (crossList_natural c.2 c.1 r)]

/-- **A pure word is natural in the bands.** -/
theorem wordMap_natural {L M : List C} (r : BandMap L M) {w : List (ℕ × Bool)}
    (hw : permuteBy w (List.range L.length) = List.range L.length) :
    wordMap w L ≫ r.hom = r.hom ≫ wordMap w M := by
  have hL : permuteBy w L = L := permuteBy_eq_self hw rfl
  have hM : permuteBy w M = M := permuteBy_eq_self hw r.length_eq.symm
  have hr := hom_cast r (permute w r) hL hM
    ((arrows_permute w r).trans (permuteBy_eq_self hw r.length_arrows))
  rw [wordMap, wordMap, dif_pos hL, dif_pos hM, Category.assoc, ← hr,
    reassoc_of% (crossWord_natural w r)]

end BandMap

variable [BraidedCategory C]

/-- The word on the members when the band at the place `l` is a block of `b` members. -/
def cableWord (l b r : ℕ) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  liftWord w (List.replicate l 1 ++ b :: List.replicate r 1)

/-- A band goes into a block. -/
def intoBlock (A B R : List C) {a : C} (φ : a ⟶ prodList B) :
    prodList (A ++ a :: R) ⟶ prodList (A ++ (B ++ R)) :=
  (appendIso A (a :: R)).inv ≫ prodList A ◁ (φ ▷ prodList R ≫ (appendIso B R).hom) ≫
    (appendIso A (B ++ R)).hom

/-- A block goes out to a band. -/
def outOfBlock (A B R : List C) {a : C} (ψ : prodList B ⟶ a) :
    prodList (A ++ (B ++ R)) ⟶ prodList (A ++ a :: R) :=
  (appendIso A (B ++ R)).inv ≫ prodList A ◁ ((appendIso B R).inv ≫ ψ ▷ prodList R) ≫
    (appendIso A (a :: R)).hom

/-- The cable of a pure word is pure. -/
theorem permuteBy_cableWord {l b r : ℕ} {w : List (ℕ × Bool)}
    (hw : permuteBy w (List.range (l + (r + 1))) = List.range (l + (r + 1))) :
    permuteBy (cableWord l b r w) (List.range (l + (b + r))) = List.range (l + (b + r)) := by
  obtain ⟨Ns, h₁, h₂⟩ := exists_blocks (List.replicate l 1 ++ b :: List.replicate r 1)
    (List.range (l + (b + r))) (by simp)
  have hN : Ns.length = l + (r + 1) := by simpa using congrArg List.length h₁
  have h := permuteBy_liftWord w Ns
  rwa [h₁, h₂, permuteBy_eq_self hw hN, h₂] at h

/-- The bands of a list as blocks of one band. -/
private def singles (R : List C) : List (List C) := R.map fun a => [a]

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
private theorem flatten_singles (R : List C) : (singles R).flatten = R := by
  induction R with
  | nil => rfl
  | cons a R ih => show a :: (singles R).flatten = _; rw [ih]

/-- The bands as products of their singletons. -/
private def toSingles : ∀ R : List C, BandMap R ((singles R).map prodList)
  | [] => .nil
  | a :: R => .cons (ρ_ a).inv (toSingles R)

/-- The products of the singletons as bands. -/
private def ofSingles : ∀ R : List C, BandMap ((singles R).map prodList) R
  | [] => .nil
  | a :: R => .cons (ρ_ a).hom (ofSingles R)

omit [BraidedCategory C] in
private theorem unit_pass {a P Q Q' R : C} (X : P ⟶ Q) (Y : Q ⟶ Q') (E : Q' ⟶ R) :
    ((ρ_ a).inv ⊗ₘ X) ≫ ((a ⊗ 𝟙_ C) ◁ Y ≫ ((α_ a (𝟙_ C) Q').hom ≫ a ◁ (λ_ Q').hom)) ≫ a ◁ E =
      a ◁ (X ≫ Y ≫ E) := by
  simp only [MonoidalCategory.tensorHom_def]; monoidal

omit [BraidedCategory C] in
private theorem unit_pass_inv {a P Q Q' R : C} (E : P ⟶ Q) (Y : Q ⟶ Q') (X : Q' ⟶ R) :
    a ◁ E ≫ ((a ◁ (λ_ Q).inv ≫ (α_ a (𝟙_ C) Q).inv) ≫ (a ⊗ 𝟙_ C) ◁ Y) ≫ ((ρ_ a).hom ⊗ₘ X) =
      a ◁ (E ≫ Y ≫ X) := by
  simp only [MonoidalCategory.tensorHom_def']; monoidal

omit [BraidedCategory C] in
private theorem block_pass {b P Q Q' R R' : C} (X : P ⟶ Q ⊗ Q') (Y : Q' ⟶ R')
    (Z : Q ⊗ R' ⟶ R) : (b ◁ X ≫ (α_ b Q Q').inv) ≫ (b ⊗ Q) ◁ Y ≫ ((α_ b Q R').hom ≫ b ◁ Z) =
      b ◁ (X ≫ Q ◁ Y ≫ Z) := by
  monoidal

omit [BraidedCategory C] in
private theorem toSingles_flattenIso : ∀ R : List C,
    (toSingles R).hom ≫ (flattenIso (singles R)).hom ≫
      eqToHom (congrArg prodList (flatten_singles R)) = 𝟙 (prodList R)
  | [] => by
    show 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    simp
  | a :: R => by
    have he : ∀ {L M : List C} (h : L = M) (h' : a ⊗ prodList L = a ⊗ prodList M),
        eqToHom h' = a ◁ eqToHom (congrArg prodList h) := by
      intro L M h h'; subst h; simp
    have ih := toSingles_flattenIso R
    show ((ρ_ a).inv ⊗ₘ (toSingles R).hom) ≫ ((a ⊗ 𝟙_ C) ◁ (flattenIso (singles R)).hom ≫
      ((α_ a (𝟙_ C) _).hom ≫ a ◁ (λ_ _).hom)) ≫
      eqToHom (congrArg (fun L => a ⊗ prodList L) (flatten_singles R)) = 𝟙 (a ⊗ prodList R)
    rw [he (flatten_singles R)]
    exact ((unit_pass _ _ _).trans (congrArg (a ◁ ·) ih)).trans (whiskerLeft_id _ _)

omit [BraidedCategory C] in
private theorem flattenIso_ofSingles : ∀ R : List C,
    eqToHom (congrArg prodList (flatten_singles R).symm) ≫ (flattenIso (singles R)).inv ≫
      (ofSingles R).hom = 𝟙 (prodList R)
  | [] => by
    show 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    simp
  | a :: R => by
    have he : ∀ {L M : List C} (h : L = M) (h' : a ⊗ prodList L = a ⊗ prodList M),
        eqToHom h' = a ◁ eqToHom (congrArg prodList h) := by
      intro L M h h'; subst h; simp
    have ih := flattenIso_ofSingles R
    show eqToHom (congrArg (fun L => a ⊗ prodList L) (flatten_singles R).symm) ≫
      ((a ◁ (λ_ _).inv ≫ (α_ a (𝟙_ C) _).inv) ≫ (a ⊗ 𝟙_ C) ◁ (flattenIso (singles R)).inv) ≫
      ((ρ_ a).hom ⊗ₘ (ofSingles R).hom) = 𝟙 (a ⊗ prodList R)
    rw [he (flatten_singles R).symm]
    exact ((unit_pass_inv _ _ _).trans (congrArg (a ◁ ·) ih)).trans (whiskerLeft_id _ _)

/-- The blocks of a band which goes into a block. -/
private def intoBlocks {a : C} (B R : List C) (φ : a ⟶ prodList B) : ∀ A : List C,
    BandMap (A ++ a :: R) ((singles A ++ B :: singles R).map prodList)
  | [] => .cons φ (toSingles R)
  | b :: A => .cons (ρ_ b).inv (intoBlocks B R φ A)

/-- The blocks of a block which goes out to a band. -/
private def outBlocks {a : C} (B R : List C) (ψ : prodList B ⟶ a) : ∀ A : List C,
    BandMap ((singles A ++ B :: singles R).map prodList) (A ++ a :: R)
  | [] => .cons ψ (ofSingles R)
  | b :: A => .cons (ρ_ b).hom (outBlocks B R ψ A)

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
private theorem flatten_cable (A B R : List C) :
    (singles A ++ B :: singles R).flatten = A ++ (B ++ R) := by
  simp [flatten_singles]

omit [BraidedCategory C] in
private theorem intoBlocks_hom {a : C} (B R : List C) (φ : a ⟶ prodList B) : ∀ A : List C,
    (intoBlocks B R φ A).hom ≫ (flattenIso (singles A ++ B :: singles R)).hom ≫
      eqToHom (congrArg prodList (flatten_cable A B R)) = intoBlock A B R φ
  | [] => by
    have hc : ∀ {L M : List C} (h : L = M) (h' : prodList (B ++ L) = prodList (B ++ M)),
        (appendIso B L).hom ≫ eqToHom h' =
          prodList B ◁ eqToHom (congrArg prodList h) ≫ (appendIso B M).hom := by
      intro L M h h'; subst h; simp
    show (φ ⊗ₘ (toSingles R).hom) ≫ (prodList B ◁ (flattenIso (singles R)).hom ≫
      (appendIso B _).hom) ≫ eqToHom (by rw [flatten_singles] :
        prodList (B ++ (singles R).flatten) = prodList (B ++ R)) =
      (λ_ _).inv ≫ 𝟙_ C ◁ (φ ▷ prodList R ≫ (appendIso B R).hom) ≫ (λ_ _).hom
    rw [Category.assoc, hc (flatten_singles R), ← MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, toSingles_flattenIso]
    simp
  | b :: A => by
    have he : ∀ {L M : List C} (h : L = M) (h' : b ⊗ prodList L = b ⊗ prodList M),
        eqToHom h' = b ◁ eqToHom (congrArg prodList h) := by
      intro L M h h'; subst h; simp
    have ih := intoBlocks_hom B R φ A
    show ((ρ_ b).inv ⊗ₘ (intoBlocks B R φ A).hom) ≫
      ((b ⊗ 𝟙_ C) ◁ (flattenIso (singles A ++ B :: singles R)).hom ≫
        ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) ≫
      eqToHom (congrArg (fun L => b ⊗ prodList L) (flatten_cable A B R)) =
      (b ◁ (appendIso A (a :: R)).inv ≫ (α_ b (prodList A) (a ⊗ prodList R)).inv) ≫
        (b ⊗ prodList A) ◁ (φ ▷ prodList R ≫ (appendIso B R).hom) ≫
        ((α_ b (prodList A) (prodList (B ++ R))).hom ≫ b ◁ (appendIso A (B ++ R)).hom)
    rw [he (flatten_cable A B R)]
    exact ((unit_pass _ _ _).trans (congrArg (b ◁ ·) ih)).trans (block_pass _ _ _).symm

omit [BraidedCategory C] in
private theorem outBlocks_hom {a : C} (B R : List C) (ψ : prodList B ⟶ a) : ∀ A : List C,
    eqToHom (congrArg prodList (flatten_cable A B R).symm) ≫
      (flattenIso (singles A ++ B :: singles R)).inv ≫ (outBlocks B R ψ A).hom =
        outOfBlock A B R ψ
  | [] => by
    have hc : ∀ {L M : List C} (h : L = M) (h' : prodList (B ++ L) = prodList (B ++ M)),
        eqToHom h' ≫ (appendIso B M).inv =
          (appendIso B L).inv ≫ prodList B ◁ eqToHom (congrArg prodList h) := by
      intro L M h h'; subst h; simp
    show eqToHom (by rw [flatten_singles] :
        prodList (B ++ R) = prodList (B ++ (singles R).flatten)) ≫
      ((appendIso B _).inv ≫ prodList B ◁ (flattenIso (singles R)).inv) ≫
        (ψ ⊗ₘ (ofSingles R).hom) =
      (λ_ _).inv ≫ 𝟙_ C ◁ ((appendIso B R).inv ≫ ψ ▷ prodList R) ≫ (λ_ _).hom
    rw [Category.assoc, reassoc_of% (hc (flatten_singles R).symm),
      MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, flattenIso_ofSingles]
    simp
  | b :: A => by
    have he : ∀ {L M : List C} (h : L = M) (h' : b ⊗ prodList L = b ⊗ prodList M),
        eqToHom h' = b ◁ eqToHom (congrArg prodList h) := by
      intro L M h h'; subst h; simp
    have ih := outBlocks_hom B R ψ A
    show eqToHom (congrArg (fun L => b ⊗ prodList L) (flatten_cable A B R).symm) ≫
      ((b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫
        (b ⊗ 𝟙_ C) ◁ (flattenIso (singles A ++ B :: singles R)).inv) ≫
      ((ρ_ b).hom ⊗ₘ (outBlocks B R ψ A).hom) =
      (b ◁ (appendIso A (B ++ R)).inv ≫ (α_ b (prodList A) (prodList (B ++ R))).inv) ≫
        (b ⊗ prodList A) ◁ ((appendIso B R).inv ≫ ψ ▷ prodList R) ≫
        ((α_ b (prodList A) (a ⊗ prodList R)).hom ≫ b ◁ (appendIso A (a :: R)).hom)
    rw [he (flatten_cable A B R).symm]
    exact ((unit_pass_inv _ _ _).trans (congrArg (b ◁ ·) ih)).trans (block_pass _ _ _).symm

private theorem wordMap_flatten (A B R : List C) {w : List (ℕ × Bool)}
    (hw : permuteBy w (List.range (A.length + (R.length + 1))) =
      List.range (A.length + (R.length + 1))) :
    (flattenIso (singles A ++ B :: singles R)).inv ≫
        wordMap w ((singles A ++ B :: singles R).map prodList) ≫
          (flattenIso (singles A ++ B :: singles R)).hom =
      eqToHom (congrArg prodList (flatten_cable A B R)) ≫
        wordMap (cableWord A.length B.length R.length w) (A ++ (B ++ R)) ≫
          eqToHom (congrArg prodList (flatten_cable A B R).symm) := by
  have hk : (singles A ++ B :: singles R).map List.length =
      List.replicate A.length 1 ++ B.length :: List.replicate R.length 1 := by
    simp [singles, Function.comp_def]
  have hn : (singles A ++ B :: singles R).length = A.length + (R.length + 1) := by
    simp [singles]
  have hw' : permuteBy w (singles A ++ B :: singles R) = singles A ++ B :: singles R :=
    permuteBy_eq_self hw hn
  have h := exists_liftWord w (singles A ++ B :: singles R)
  rw [hw', hk] at h
  obtain ⟨g, h₁, h₂⟩ := h
  rw [wordMap_eq h₁, ← wordMap_eq h₂]
  have key : ∀ (L L' : List C) (h : L = L') (u : List (ℕ × Bool)),
      wordMap u L = eqToHom (congrArg prodList h) ≫ wordMap u L' ≫
        eqToHom (congrArg prodList h.symm) := by
    intro L L' h u; subst h; simp
  exact key _ _ (flatten_cable A B R) _

/-- **A band going into a block passes a pure word, which becomes the cable.** -/
theorem wordMap_intoBlock (A B R : List C) {a : C} (φ : a ⟶ prodList B) {w : List (ℕ × Bool)}
    (hw : permuteBy w (List.range (A.length + (R.length + 1))) =
      List.range (A.length + (R.length + 1))) :
    wordMap w (A ++ a :: R) ≫ intoBlock A B R φ =
      intoBlock A B R φ ≫ wordMap (cableWord A.length B.length R.length w) (A ++ (B ++ R)) := by
  have hn : (A ++ a :: R).length = A.length + (R.length + 1) := by simp
  have h := BandMap.wordMap_natural (intoBlocks B R φ A) (w := w) (by rw [hn]; exact hw)
  rw [← intoBlocks_hom B R φ A, reassoc_of% h]
  have k := congrArg (fun m => (flattenIso (singles A ++ B :: singles R)).hom ≫ m ≫
    eqToHom (congrArg prodList (flatten_cable A B R))) (wordMap_flatten A B R hw)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] at k
  rw [k]
  simp

/-- **A block going out to a band passes the cable of a pure word, which becomes the word.** -/
theorem wordMap_outOfBlock (A B R : List C) {a : C} (ψ : prodList B ⟶ a) {w : List (ℕ × Bool)}
    (hw : permuteBy w (List.range (A.length + (R.length + 1))) =
      List.range (A.length + (R.length + 1))) :
    outOfBlock A B R ψ ≫ wordMap w (A ++ a :: R) =
      wordMap (cableWord A.length B.length R.length w) (A ++ (B ++ R)) ≫
        outOfBlock A B R ψ := by
  have h := BandMap.wordMap_natural (outBlocks B R ψ A) (w := w)
    (by simpa [singles] using hw)
  rw [← outBlocks_hom B R ψ A, Category.assoc, Category.assoc, ← h]
  have k := congrArg (fun m => eqToHom (congrArg prodList (flatten_cable A B R).symm) ≫ m ≫
    (flattenIso (singles A ++ B :: singles R)).inv) (wordMap_flatten A B R hw)
  simp only [Category.assoc, Iso.hom_inv_id, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] at k
  rw [reassoc_of% k]

/-- **The cable of a deep word is deep.** -/
theorem isDeepMap_cableWord {n k : ℕ} (A B R : List C) {v : List (Fin (n - 1) × Bool)}
    (hn : n = A.length + (R.length + 1))
    (hv : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n)
    (hx : (⟨_, hv⟩ : ↥(PureBraidGroup n)) ∈ pureLCS n k) :
    IsDeepMap k (A ++ (B ++ R))
      (wordMap (cableWord A.length B.length R.length (positions v)) (A ++ (B ++ R))) := by
  have hw := permuteBy_positions_of_mem hv (L := List.range (A.length + (R.length + 1)))
    (List.length_range.trans hn.symm)
  let e : prodList (A ++ prodList B :: R) ≅ prodList (A ++ (B ++ R)) :=
    (appendIso A (prodList B :: R)).symm ≪≫ whiskerLeftIso (prodList A) (appendIso B R) ≪≫
      appendIso A (B ++ R)
  have he : intoBlock A B R (𝟙 (prodList B)) = e.hom := by
    show (appendIso A (prodList B :: R)).inv ≫
      prodList A ◁ (𝟙 (prodList B) ▷ prodList R ≫ (appendIso B R).hom) ≫ _ = _
    rw [id_whiskerRight]
    exact congrArg (fun m => _ ≫ prodList A ◁ m ≫ _) (Category.id_comp _)
  have h0 := isDeepMap_wordMap (L := A ++ prodList B :: R) (by simp [hn]) hv hx
  have h1 := h0.map e.conj.toMonoidHom fun w hw' => by
    refine ⟨cableWord A.length B.length R.length w, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at hw' ⊢
      exact permuteBy_cableWord hw'
    · show e.inv ≫ wordMap w _ ≫ e.hom = _
      rw [← he, wordMap_intoBlock A B R _ (by simpa using hw'), he, Iso.inv_hom_id_assoc]
  have h2 : e.conj.toMonoidHom (wordMap (positions v) (A ++ prodList B :: R)) =
      wordMap (cableWord A.length B.length R.length (positions v)) (A ++ (B ++ R)) := by
    show e.inv ≫ wordMap (positions v) _ ≫ e.hom = _
    rw [← he, wordMap_intoBlock A B R _ hw, he, Iso.inv_hom_id_assoc]
  exact h2 ▸ h1

end FiniteTypeFoundations.LinkedRings

end
