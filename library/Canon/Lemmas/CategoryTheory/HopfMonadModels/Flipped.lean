/-
The pair groupoid of the integers with matrix coefficients in flipped coordinates.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Relations

/-!
# Flipped coordinates

On the monad of the pair groupoid of the integers, two further comultiplications of matrix
coefficients, in the coordinates `(2a - 3b, a - 2b)`. For them the map
`(a, b) ↦ (4b - 3a, 5b - 4a)` is inverse to the identity for convolution on the left only, so it
satisfies the evaluation law of an antipode and fails the coevaluation law.

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory MonoidalCategoryStruct

namespace RelObj

/-- The first coordinate `2a - 3b` of `(a, b)`. -/
abbrev srcFlip (p : ℤ × ℤ) : ℤ := 2 * p.1 - 3 * p.2

/-- The second coordinate `a - 2b` of `(a, b)`. -/
abbrev tgtFlip (p : ℤ × ℤ) : ℤ := p.1 - 2 * p.2

/-- The comultiplication of matrix coefficients in the coordinates `(2a - 3b, a - 2b)`. -/
def pairsCopyFlip (X Y : RelObj) : pairs (X ⊗ Y) ⟶ pairs X ⊗ pairs Y :=
  ⟨fun p q => srcFlip p.1 = srcFlip q.1.1 ∧ tgtFlip q.1.1 = srcFlip q.2.1 ∧
    tgtFlip q.2.1 = tgtFlip p.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2⟩

/-- The same with the two factors exchanged. -/
def pairsCopyFlipRev (X Y : RelObj) : pairs (X ⊗ Y) ⟶ pairs X ⊗ pairs Y :=
  ⟨fun p q => srcFlip p.1 = srcFlip q.2.1 ∧ tgtFlip q.2.1 = srcFlip q.1.1 ∧
    tgtFlip q.1.1 = tgtFlip p.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2⟩

/-- The comultiplication on elements. -/
theorem pairsCopyFlip_rel {X Y : RelObj} (p : (pairs (X ⊗ Y)).carrier)
    (q : (pairs X ⊗ pairs Y).carrier) :
    (pairsCopyFlip X Y).rel p q ↔ srcFlip p.1 = srcFlip q.1.1 ∧
      tgtFlip q.1.1 = srcFlip q.2.1 ∧ tgtFlip q.2.1 = tgtFlip p.1 ∧ p.2.1 = q.1.2 ∧
      p.2.2 = q.2.2 :=
  Iff.rfl

/-- The exchanged comultiplication on elements. -/
theorem pairsCopyFlipRev_rel {X Y : RelObj} (p : (pairs (X ⊗ Y)).carrier)
    (q : (pairs X ⊗ pairs Y).carrier) :
    (pairsCopyFlipRev X Y).rel p q ↔ srcFlip p.1 = srcFlip q.2.1 ∧
      tgtFlip q.2.1 = srcFlip q.1.1 ∧ tgtFlip q.1.1 = tgtFlip p.1 ∧ p.2.1 = q.1.2 ∧
      p.2.2 = q.2.2 :=
  Iff.rfl

/-- The same monad, to carry the flipped comultiplication. -/
def pairMonadFlip : Monad RelObj :=
  pairMonad

/-- The same monad, to carry the flipped and exchanged comultiplication. -/
def pairMonadFlipRev : Monad RelObj :=
  pairMonad

/-- The opmonoidal structure of `pairsCopyFlip`. -/
instance pairsFlipOplax : pairMonadFlip.toFunctor.OplaxMonoidal where
  η := pairsForget
  δ := pairsCopyFlip
  δ_natural_left f X' := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x x' =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonadFlip, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopyFlip_rel,
        whiskerRight_rel]
      aesop)
  δ_natural_right X' f := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x' x =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonadFlip, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopyFlip_rel,
        whiskerLeft_rel]
      aesop)
  oplax_associativity X Y Z := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 <|
    forall_tensor.2 fun x y z => forall_tensor.2 <| forall_pairs.2 fun c d x' => forall_tensor.2 <|
      forall_pairs.2 fun e g y' => forall_pairs.2 fun i j z' => by
        simp [pairMonadFlip, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopyFlip_rel,
          whiskerLeft_rel, whiskerRight_rel, associator_hom_rel]
        erw [Prod.mk.injEq, Prod.mk.injEq]
        constructor <;> rintro ⟨u, v, h⟩
        · exact ⟨2 * srcFlip (e, g) - 3 * tgtFlip (i, j), srcFlip (e, g) - 2 * tgtFlip (i, j),
            by grind⟩
        · exact ⟨2 * srcFlip (c, d) - 3 * tgtFlip (e, g), srcFlip (c, d) - 2 * tgtFlip (e, g),
            by grind⟩)
  oplax_left_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 fun u =>
    forall_pairs.2 fun c d y => by
      simp [pairMonadFlip, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopyFlip_rel, pairsForget_rel, whiskerRight_rel, leftUnitor_inv_rel]
      constructor
      · intro h
        exact ⟨-srcFlip (a, b), by grind⟩
      · rintro ⟨u, h⟩; grind)
  oplax_right_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 <|
    forall_pairs.2 fun c d y u => by
      simp [pairMonadFlip, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopyFlip_rel, pairsForget_rel, whiskerLeft_rel, rightUnitor_inv_rel]
      constructor
      · intro h
        exact ⟨by grind, -tgtFlip (a, b), by grind⟩
      · rintro ⟨h', u, h⟩; grind)

/-- The opmonoidal structure of `pairsCopyFlipRev`. -/
instance pairsFlipRevOplax : pairMonadFlipRev.toFunctor.OplaxMonoidal where
  η := pairsForget
  δ := pairsCopyFlipRev
  δ_natural_left f X' := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x x' =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonadFlipRev, pairMonad, comp_rel, exists_tensor, pairsMap_rel,
        pairsCopyFlipRev_rel, whiskerRight_rel]
      aesop)
  δ_natural_right X' f := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x' x =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonadFlipRev, pairMonad, comp_rel, exists_tensor, pairsMap_rel,
        pairsCopyFlipRev_rel, whiskerLeft_rel]
      aesop)
  oplax_associativity X Y Z := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 <|
    forall_tensor.2 fun x y z => forall_tensor.2 <| forall_pairs.2 fun c d x' => forall_tensor.2 <|
      forall_pairs.2 fun e g y' => forall_pairs.2 fun i j z' => by
        simp [pairMonadFlipRev, pairMonad, comp_rel, exists_tensor, pairsMap_rel,
          pairsCopyFlipRev_rel, whiskerLeft_rel, whiskerRight_rel, associator_hom_rel]
        erw [Prod.mk.injEq, Prod.mk.injEq]
        constructor <;> rintro ⟨u, v, h⟩
        · exact ⟨2 * srcFlip (i, j) - 3 * tgtFlip (e, g), srcFlip (i, j) - 2 * tgtFlip (e, g),
            by grind⟩
        · exact ⟨2 * srcFlip (e, g) - 3 * tgtFlip (c, d), srcFlip (e, g) - 2 * tgtFlip (c, d),
            by grind⟩)
  oplax_left_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 fun u =>
    forall_pairs.2 fun c d y => by
      simp [pairMonadFlipRev, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopyFlipRev_rel, pairsForget_rel, whiskerRight_rel, leftUnitor_inv_rel]
      constructor
      · intro h
        exact ⟨by grind, -tgtFlip (a, b), by grind⟩
      · rintro ⟨h', u, h⟩; grind)
  oplax_right_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 <|
    forall_pairs.2 fun c d y u => by
      simp [pairMonadFlipRev, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopyFlipRev_rel, pairsForget_rel, whiskerLeft_rel, rightUnitor_inv_rel]
      constructor
      · intro h
        exact ⟨-srcFlip (a, b), by grind⟩
      · rintro ⟨u, h⟩; grind)

/-- The map `(a, b) ↦ (4b - 3a, 5b - 4a)`, inverse on one side to the identity for
convolution. -/
abbrev flipAntipode (p : ℤ × ℤ) : ℤ × ℤ :=
  (4 * p.2 - 3 * p.1, 5 * p.2 - 4 * p.1)

/-- The components `(m, (c, x)) ↦ x` for `c = S m`. -/
def flipFamily (X : RelObj) : pairs (pairs X) ⟶ X :=
  ⟨fun p x => p.2.2 = x ∧ p.2.1 = flipAntipode p.1⟩

/-- The components on elements. -/
theorem flipFamily_rel {X : RelObj} (p : (pairs (pairs X)).carrier) (x : X.carrier) :
    (flipFamily X).rel p x ↔ p.2.2 = x ∧ p.2.1 = flipAntipode p.1 :=
  Iff.rfl

/-- The family satisfies the evaluation law of a left antipode for the flipped comultiplication. -/
theorem flipFamily_evaluation (X : RelObj) :
    pairsMap ((rightAdjointMate (pairsUnit X) : pairs X ⟶ X) ▷ X ≫ ε_ X X) ≫ pairsForget =
      pairsCopyFlip (pairs X) X ≫ (pairsMap (rightAdjointMate (pairsMul X) :
        pairs X ⟶ pairs (pairs X)) ≫ flipFamily (pairs X)) ▷ pairs X ≫ ε_ (pairs X) (pairs X) := by
  refine hom_ext (forall_pairs.2 fun a b => forall_tensor.2 <| forall_pairs.2 fun c d x x' u => ?_)
  simp [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsMul_rel,
    pairsMap_rel, pairsCopyFlip_rel, pairsForget_rel, flipFamily_rel, whiskerRight_rel,
    rightAdjointMate_rel, evaluation_rel]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨4 * b - 3 * c, 3 * b - 2 * c, 2 * c - b, c, by grind, ((c, 2 * c - b), ((2 * c - b, c), x')), ⟨rfl, rfl, rfl, rfl⟩, rfl, by grind⟩
  · rintro ⟨a₁, b₁, a₂, b₂, h, p, ⟨h₁, h₂, h₃, h₄⟩, hp, hq⟩
    obtain ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩, z⟩ := p
    obtain ⟨hp, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
    refine ⟨?_, ?_, h₄⟩ <;> simp only [srcFlip, tgtFlip] at * <;> omega

/-- The family satisfies the evaluation law of a right antipode for the flipped and exchanged
comultiplication. -/
theorem flipFamily_evaluation_rev (X : RelObj) :
    pairsMap (X ◁ (leftAdjointMate (pairsUnit X) : pairs X ⟶ X) ≫ ε_ X X) ≫ pairsForget =
      pairsCopyFlipRev X (pairs X) ≫ pairs X ◁ (pairsMap (leftAdjointMate (pairsMul X) :
        pairs X ⟶ pairs (pairs X)) ≫ flipFamily (pairs X)) ≫ ε_ (pairs X) (pairs X) := by
  refine hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x' => forall_pairs.2 fun c d x u => ?_)
  simp [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsMul_rel,
    pairsMap_rel, pairsCopyFlipRev_rel, pairsForget_rel, flipFamily_rel, whiskerLeft_rel,
    leftAdjointMate_rel, evaluation_rel]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨2 * c - b, c, 4 * b - 3 * c, 3 * b - 2 * c, by grind,
      ((c, 2 * c - b), ((2 * c - b, c), x')), ⟨rfl, rfl, rfl, rfl⟩, rfl, by grind⟩
  · rintro ⟨a₂, b₂, a₁, b₁, h, p, ⟨h₁, h₂, h₃, h₄⟩, hp, hq⟩
    obtain ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩, z⟩ := p
    obtain ⟨hp, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
    refine ⟨?_, ?_, ?_⟩ <;> simp only [srcFlip, tgtFlip] at * <;> omega

/-- The family is natural for the transposes on the right. -/
theorem flipFamily_naturality {X Y : RelObj} (f : X ⟶ Y) :
    pairsMap (rightAdjointMate (pairsMap f) : pairs Y ⟶ pairs X) ≫ flipFamily X =
      flipFamily Y ≫ rightAdjointMate f := by
  refine hom_ext (forall_pairs.2 fun a b => forall_pairs.2 fun c d y x => ?_)
  simp [comp_rel, pairsMap_rel, rightAdjointMate_rel, flipFamily_rel]
  constructor
  · rintro ⟨p, ⟨hq, hf⟩, hx, hp⟩
    subst hx
    exact ⟨by grind, by grind⟩
  · rintro ⟨h, h'⟩
    exact ⟨((c, d), x), ⟨rfl, h'⟩, rfl, Prod.ext h.1 h.2⟩

end RelObj

end CategoryTheory.Monad.HopfMonadSanity
