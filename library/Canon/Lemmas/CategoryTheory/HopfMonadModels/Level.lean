/-
Sets and relations with levels, and families that satisfy the laws of an antipode without being
natural.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Relations

/-!
# Sets and relations with levels

A set of the form `(ℤ × ℤ)ⁿ × B` is recorded by `B` and its level `n`, so that the monad of the
pair groupoid of the integers raises the level by one and a set of positive level has the form
`T X` in one way only. Therefore a family of relations can treat the sets `T X` and the sets of
level `0` differently. In this way the one-sided inverse `halfFamily` is enlarged to families
that satisfy both laws of an antipode; they are not natural, and there are two that differ at
level `0`.

Used by the counter-proofs of `Canon.CategoryTheory.Monad.HopfMonad`, so nothing here imports that
module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory MonoidalCategoryStruct RelObj

namespace RelObj

/-- The pairs `(m, c)` for which `3` does not divide the sum of `src m` and the first entry of `c`.
Then `c` is not `halfAntipode m`, and a family may relate `(m, (c, x))` to anything without
disturbing the coevaluation law of an antipode. -/
def IsFree (m c : ℤ × ℤ) : Prop := ¬ 3 ∣ src m + c.1

/-- The relation `halfFamily (pairs X)`, enlarged on free pairs by diagonals so that the evaluation
law of an antipode holds at `X`. -/
def enlargedHalf (X : RelObj) : pairs (pairs (pairs X)) ⟶ pairs X :=
  ⟨fun p x => p.2.2 = x ∧ p.2.1 = halfAntipode p.1 ∨
    IsFree p.1 p.2.1 ∧ p.1.1 = p.1.2 ∧ p.2.1.1 = p.2.1.2 ∧ p.2.2.1.1 = p.2.2.1.2 ∧
      x.1.1 = x.1.2 ∧ p.2.2.2 = x.2⟩

variable {X : RelObj}

/-- The coevaluation law on elements, for a relation that enlarges `halfFamily X` on free pairs. -/
theorem half_coevaluation_iff (s : pairs (pairs X) ⟶ X)
    (h₁ : ∀ p x, (halfFamily X).rel p x → s.rel p x)
    (h₂ : ∀ p x, s.rel p x → (halfFamily X).rel p x ∨ IsFree p.1 p.2.1) (m n c d : ℤ)
    (x y : X.carrier) :
    m = n ∧ c = d ∧ x = y ↔ ∃ e a b : ℤ, (src (m, n) = src (c, e) ∧ tgt (c, e) = src (a, b) ∧
      tgt (a, b) = tgt (m, n)) ∧ s.rel ((a, b), (e, d), y) x := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨2 * c - m, 3 * m - 2 * c, 4 * m - 3 * c, by grind,
      h₁ _ _ ⟨rfl, by simp only [Prod.mk.injEq]; grind⟩⟩
  · rintro ⟨e, a, b, ⟨h, h', h''⟩, hs⟩
    rcases h₂ _ _ hs with ⟨hx, hc⟩ | hf
    · simp only [Prod.mk.injEq] at hc
      exact ⟨by grind, by grind, hx.symm⟩
    · exact absurd ⟨e - c, by simp only; grind⟩ hf

/-- The evaluation law on elements, for the enlarged relation. -/
theorem half_evaluation_iff (m n c d : ℤ) (x y : X.carrier) :
    n = m ∧ c = d ∧ x = y ↔ ∃ a b a' b' : ℤ, (src (m, n) = src (a, b) ∧
      tgt (a, b) = src (a', b') ∧ tgt (a', b') = tgt (m, n)) ∧
        ∃ q : (ℤ × ℤ) × (ℤ × ℤ) × X.carrier,
          (q.1.2 = q.2.1.1 ∧ q.1.1 = c ∧ q.2.1.2 = d ∧ q.2.2 = y) ∧
            (enlargedHalf X).rel ((a, b), q) ((a', b'), x) := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    by_cases hf : 3 ∣ src (n, n) + c
    · obtain ⟨t, ht⟩ := hf
      simp only [src] at ht
      exact ⟨n - t, n - 2 * t, n + 2 * t, n + 3 * t, by grind,
        ((c, n + 2 * t), ((n + 2 * t, c), x)), ⟨rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨by grind, by simp only [Prod.mk.injEq]; grind⟩⟩
    · exact ⟨n, n, n, n, by grind, ((c, c), ((c, c), x)), ⟨rfl, rfl, rfl, rfl⟩,
        Or.inr ⟨hf, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨a, b, e, g, h, ⟨⟨i, j⟩, ⟨k, l⟩, z⟩, ⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆⟩ | h₅⟩ <;>
      simp only [Prod.mk.injEq] at * <;> grind

end RelObj

/-- The set `(ℤ × ℤ)ⁿ × B`, recorded by `B` and `n`. -/
structure LevelObj where
  /-- The set `B`. -/
  base : Type
  /-- The number `n`. -/
  level : ℕ

namespace LevelObj

/-- The set `(ℤ × ℤ)ⁿ × B`. -/
def tower (B : Type) : ℕ → RelObj
  | 0 => ⟨B⟩
  | n + 1 => pairs (tower B n)

/-- The underlying set. -/
abbrev toRel (X : LevelObj) : RelObj := tower X.base X.level

instance : Category LevelObj where
  Hom X Y := X.toRel ⟶ Y.toRel
  id X := 𝟙 X.toRel
  comp {X Y Z} f g := CategoryStruct.comp (obj := RelObj) (X := X.toRel) (Y := Y.toRel)
    (Z := Z.toRel) f g
  id_comp {X Y} f := Category.id_comp (obj := RelObj) (X := X.toRel) (Y := Y.toRel) f
  comp_id {X Y} f := Category.comp_id (obj := RelObj) (X := X.toRel) (Y := Y.toRel) f
  assoc {W X Y Z} f g h := Category.assoc (obj := RelObj) (W := W.toRel) (X := X.toRel)
    (Y := Y.toRel) (Z := Z.toRel) f g h

/-- An isomorphism of the underlying sets. -/
def mkIso {X Y : LevelObj} (e : X.toRel ≅ Y.toRel) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

instance : MonoidalCategoryStruct LevelObj where
  tensorObj X Y := ⟨(X.toRel ⊗ Y.toRel).carrier, 0⟩
  whiskerLeft X Y Y' f := MonoidalCategoryStruct.whiskerLeft (C := RelObj) X.toRel
    (Y₁ := Y.toRel) (Y₂ := Y'.toRel) f
  whiskerRight {X X'} f Y := MonoidalCategoryStruct.whiskerRight (C := RelObj) (X₁ := X.toRel)
    (X₂ := X'.toRel) f Y.toRel
  tensorHom {X X' Y Y'} f g := MonoidalCategoryStruct.tensorHom (C := RelObj) (X₁ := X.toRel)
    (Y₁ := X'.toRel) (X₂ := Y.toRel) (Y₂ := Y'.toRel) f g
  tensorUnit := ⟨PUnit, 0⟩
  associator X Y Z := mkIso (α_ X.toRel Y.toRel Z.toRel)
  leftUnitor X := mkIso (λ_ X.toRel)
  rightUnitor X := mkIso (ρ_ X.toRel)

instance : MonoidalCategory LevelObj where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := MonoidalCategory.tensorHom_def (C := RelObj)
    (X₁ := X₁.toRel) (Y₁ := Y₁.toRel) (X₂ := X₂.toRel) (Y₂ := Y₂.toRel) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id X.toRel Y.toRel
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := RelObj) (X₁ := X₁.toRel) (Y₁ := Y₁.toRel)
      (Z₁ := Z₁.toRel) (X₂ := X₂.toRel) (Y₂ := Y₂.toRel) (Z₂ := Z₂.toRel) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id X.toRel Y.toRel
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight X.toRel Y.toRel
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ :=
    MonoidalCategory.associator_naturality (C := RelObj) (X₁ := X₁.toRel) (X₂ := X₂.toRel)
      (X₃ := X₃.toRel) (Y₁ := Y₁.toRel) (Y₂ := Y₂.toRel) (Y₃ := Y₃.toRel) f₁ f₂ f₃
  leftUnitor_naturality {X Y} f :=
    MonoidalCategory.leftUnitor_naturality (C := RelObj) (X := X.toRel) (Y := Y.toRel) f
  rightUnitor_naturality {X Y} f :=
    MonoidalCategory.rightUnitor_naturality (C := RelObj) (X := X.toRel) (Y := Y.toRel) f
  pentagon W X Y Z := MonoidalCategory.pentagon W.toRel X.toRel Y.toRel Z.toRel
  triangle X Y := MonoidalCategory.triangle X.toRel Y.toRel

/-- Every object is its own dual. -/
instance (X : LevelObj) : ExactPairing X X where
  coevaluation' := η_ X.toRel X.toRel
  evaluation' := ε_ X.toRel X.toRel
  coevaluation_evaluation' := ExactPairing.coevaluation_evaluation X.toRel X.toRel
  evaluation_coevaluation' := ExactPairing.evaluation_coevaluation X.toRel X.toRel

instance : RightRigidCategory LevelObj where
  rightDual X := ⟨X⟩

instance : LeftRigidCategory LevelObj where
  leftDual X := ⟨X⟩

/-- The set `(ℤ × ℤ) × X`, one level higher than `X`. -/
abbrev up (X : LevelObj) : LevelObj := ⟨X.base, X.level + 1⟩

/-- The monad of the pair groupoid of the integers, raising the level by one. -/
def levelMonad : Monad LevelObj where
  obj := up
  map {X Y} f := pairsMap (X := X.toRel) (Y := Y.toRel) f
  map_id X := pairMonad.map_id X.toRel
  map_comp {X Y Z} f g := pairMonad.map_comp (X := X.toRel) (Y := Y.toRel) (Z := Z.toRel) f g
  η :=
    { app X := pairsUnit X.toRel
      naturality X Y f := pairMonad.η.naturality (X := X.toRel) (Y := Y.toRel) f }
  μ :=
    { app X := pairsMul X.toRel
      naturality X Y f := pairMonad.μ.naturality (X := X.toRel) (Y := Y.toRel) f }
  assoc X := pairMonad.assoc X.toRel
  left_unit X := pairMonad.left_unit X.toRel
  right_unit X := pairMonad.right_unit X.toRel

/-- The opmonoidal structure of `pairsCopy`. -/
instance levelOplax : levelMonad.toFunctor.OplaxMonoidal where
  η := pairsForget
  δ X Y := pairsCopy X.toRel Y.toRel
  δ_natural_left {X Y} f X' := Functor.OplaxMonoidal.δ_natural_left (F := pairMonad.toFunctor)
    (X := X.toRel) (Y := Y.toRel) f X'.toRel
  δ_natural_right {X Y} X' f := Functor.OplaxMonoidal.δ_natural_right (F := pairMonad.toFunctor)
    (X := X.toRel) (Y := Y.toRel) X'.toRel f
  oplax_associativity X Y Z :=
    Functor.OplaxMonoidal.associativity (F := pairMonad.toFunctor) X.toRel Y.toRel Z.toRel
  oplax_left_unitality X :=
    Functor.OplaxMonoidal.left_unitality (F := pairMonad.toFunctor) X.toRel
  oplax_right_unitality X :=
    Functor.OplaxMonoidal.right_unitality (F := pairMonad.toFunctor) X.toRel

/-- The same monad, to carry the exchanged comultiplication. -/
def levelMonadRev : Monad LevelObj :=
  levelMonad

/-- The opmonoidal structure of `pairsCopyRev`. -/
instance levelRevOplax : levelMonadRev.toFunctor.OplaxMonoidal where
  η := pairsForget
  δ X Y := pairsCopyRev X.toRel Y.toRel
  δ_natural_left {X Y} f X' := Functor.OplaxMonoidal.δ_natural_left (F := pairMonadRev.toFunctor)
    (X := X.toRel) (Y := Y.toRel) f X'.toRel
  δ_natural_right {X Y} X' f := Functor.OplaxMonoidal.δ_natural_right (F := pairMonadRev.toFunctor)
    (X := X.toRel) (Y := Y.toRel) X'.toRel f
  oplax_associativity X Y Z :=
    Functor.OplaxMonoidal.associativity (F := pairMonadRev.toFunctor) X.toRel Y.toRel Z.toRel
  oplax_left_unitality X :=
    Functor.OplaxMonoidal.left_unitality (F := pairMonadRev.toFunctor) X.toRel
  oplax_right_unitality X :=
    Functor.OplaxMonoidal.right_unitality (F := pairMonadRev.toFunctor) X.toRel

/-- The family `halfFamily` enlarged on free pairs: at level `0` by all relations if `b` holds and
by none otherwise, and at `T X` as the evaluation law at `X` requires. -/
def enlarged (b : Prop) : ∀ X : LevelObj, up (up X) ⟶ X
  | ⟨B, 0⟩ => ⟨fun (p : (ℤ × ℤ) × (ℤ × ℤ) × B) (x : B) =>
      p.2.2 = x ∧ p.2.1 = halfAntipode p.1 ∨ b ∧ IsFree p.1 p.2.1⟩
  | ⟨B, n + 1⟩ => enlargedHalf (tower B n)

/-- The two families differ at level `0`. -/
theorem enlarged_ne : enlarged True ⟨PUnit, 0⟩ ≠ enlarged False ⟨PUnit, 0⟩ := fun h => by
  have h' := congrArg
    (fun r : RelObj.RelHom _ _ => r.rel ((0, 0), ((1, 1), PUnit.unit)) PUnit.unit) h
  simp [enlarged, IsFree] at h'
  exact absurd h' (by decide)

/-- The families contain `halfFamily`. -/
theorem enlarged_of_half (b : Prop) (X : LevelObj) (p : (pairs (pairs X.toRel)).carrier)
    (x : X.toRel.carrier) (h : (halfFamily X.toRel).rel p x) : (enlarged b X).rel p x := by
  obtain ⟨B, _ | n⟩ := X <;> exact Or.inl h

/-- Outside of the free pairs the families are `halfFamily`. -/
theorem half_of_enlarged (b : Prop) (X : LevelObj) (p : (pairs (pairs X.toRel)).carrier)
    (x : X.toRel.carrier) (h : (enlarged b X).rel p x) :
    (halfFamily X.toRel).rel p x ∨ IsFree p.1 p.2.1 := by
  obtain ⟨B, _ | n⟩ := X
  · exact h.imp_right And.right
  · exact h.imp_right And.left

/-- The families satisfy the coevaluation law of a left antipode. -/
theorem enlarged_coevaluation (b : Prop) (X : LevelObj) :
    Functor.OplaxMonoidal.η levelMonad.toFunctor ≫ η_ X Xᘁ ≫ levelMonad.η.app X ▷ Xᘁ =
      levelMonad.map (η_ (levelMonad.obj X) (levelMonad.obj X)ᘁ) ≫
        Functor.OplaxMonoidal.δ levelMonad.toFunctor (levelMonad.obj X) (levelMonad.obj X)ᘁ ≫
          (levelMonad.μ.app X ⊗ₘ enlarged b X) := by
  let s : pairs (pairs X.toRel) ⟶ X.toRel := enlarged b X
  change pairsForget ≫ η_ X.toRel X.toRel ≫ pairsUnit X.toRel ▷ X.toRel =
    pairsMap (η_ (pairs X.toRel) (pairs X.toRel)) ≫
      pairsCopy (pairs X.toRel) (pairs X.toRel) ≫ (pairsMul X.toRel ⊗ₘ s)
  refine hom_ext (forall_pairs.2 fun m n u => forall_tensor.2 <| forall_pairs.2 fun c d y x => ?_)
  simpa [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsForget_rel, pairsMap_rel,
    pairsCopy_rel, pairsMul_rel, coevaluation_rel, whiskerRight_rel, tensorHom_rel] using
    half_coevaluation_iff s (enlarged_of_half b X) (half_of_enlarged b X) m n c d x y

/-- The families satisfy the evaluation law of a left antipode. -/
theorem enlarged_evaluation (b : Prop) (X : LevelObj) :
    levelMonad.map (rightAdjointMate (levelMonad.η.app X) ▷ X ≫ ε_ X Xᘁ) ≫
        Functor.OplaxMonoidal.η levelMonad.toFunctor =
      Functor.OplaxMonoidal.δ levelMonad.toFunctor (levelMonad.obj X)ᘁ X ≫
        (levelMonad.map (rightAdjointMate (levelMonad.μ.app X)) ≫
          enlarged b (levelMonad.obj X)) ▷ levelMonad.obj X ≫
            ε_ (levelMonad.obj X) (levelMonad.obj X)ᘁ := by
  change pairsMap ((rightAdjointMate (pairsUnit X.toRel) : pairs X.toRel ⟶ X.toRel) ▷ X.toRel ≫
      ε_ X.toRel X.toRel) ≫ pairsForget =
    pairsCopy (pairs X.toRel) X.toRel ≫
      (pairsMap (rightAdjointMate (pairsMul X.toRel) : pairs X.toRel ⟶ pairs (pairs X.toRel)) ≫
        enlargedHalf X.toRel) ▷ pairs X.toRel ≫ ε_ (pairs X.toRel) (pairs X.toRel)
  refine hom_ext (forall_pairs.2 fun m n => forall_tensor.2 <| forall_pairs.2 fun c d y x u => ?_)
  simp [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsForget_rel, pairsMap_rel,
    pairsCopy_rel, pairsMul_rel, evaluation_rel, rightAdjointMate_rel, whiskerRight_rel]
  exact half_evaluation_iff m n c d x y

/-- The families satisfy the coevaluation law of a right antipode, for the exchanged
comultiplication. -/
theorem enlarged_coevaluation_rev (b : Prop) (X : LevelObj) :
    Functor.OplaxMonoidal.η levelMonadRev.toFunctor ≫ η_ (ᘁX) X ≫ (ᘁX) ◁ levelMonadRev.η.app X =
      levelMonadRev.map (η_ (ᘁ(levelMonadRev.obj X)) (levelMonadRev.obj X)) ≫
        Functor.OplaxMonoidal.δ levelMonadRev.toFunctor (ᘁ(levelMonadRev.obj X))
          (levelMonadRev.obj X) ≫ (enlarged b X ⊗ₘ levelMonadRev.μ.app X) := by
  let s : pairs (pairs X.toRel) ⟶ X.toRel := enlarged b X
  change pairsForget ≫ η_ X.toRel X.toRel ≫ X.toRel ◁ pairsUnit X.toRel =
    pairsMap (η_ (pairs X.toRel) (pairs X.toRel)) ≫
      pairsCopyRev (pairs X.toRel) (pairs X.toRel) ≫ (s ⊗ₘ pairsMul X.toRel)
  refine hom_ext (forall_pairs.2 fun m n u => forall_tensor.2 fun x =>
    forall_pairs.2 fun c d y => ?_)
  simpa [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsForget_rel, pairsMap_rel,
    pairsCopyRev_rel, pairsMul_rel, coevaluation_rel, whiskerLeft_rel, tensorHom_rel] using
    half_coevaluation_iff s (enlarged_of_half b X) (half_of_enlarged b X) m n c d x y

/-- The families satisfy the evaluation law of a right antipode, for the exchanged
comultiplication. -/
theorem enlarged_evaluation_rev (b : Prop) (X : LevelObj) :
    levelMonadRev.map (X ◁ leftAdjointMate (levelMonadRev.η.app X) ≫ ε_ (ᘁX) X) ≫
        Functor.OplaxMonoidal.η levelMonadRev.toFunctor =
      Functor.OplaxMonoidal.δ levelMonadRev.toFunctor X (ᘁ(levelMonadRev.obj X)) ≫
        levelMonadRev.obj X ◁ (levelMonadRev.map (leftAdjointMate (levelMonadRev.μ.app X)) ≫
          enlarged b (levelMonadRev.obj X)) ≫
            ε_ (ᘁ(levelMonadRev.obj X)) (levelMonadRev.obj X) := by
  change pairsMap (X.toRel ◁ (leftAdjointMate (pairsUnit X.toRel) : pairs X.toRel ⟶ X.toRel) ≫
      ε_ X.toRel X.toRel) ≫ pairsForget =
    pairsCopyRev X.toRel (pairs X.toRel) ≫
      pairs X.toRel ◁
        (pairsMap (leftAdjointMate (pairsMul X.toRel) : pairs X.toRel ⟶ pairs (pairs X.toRel)) ≫
          enlargedHalf X.toRel) ≫ ε_ (pairs X.toRel) (pairs X.toRel)
  refine hom_ext (forall_pairs.2 fun m n => forall_tensor.2 fun x =>
    forall_pairs.2 fun c d y u => ?_)
  simp [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsForget_rel, pairsMap_rel,
    pairsCopyRev_rel, pairsMul_rel, evaluation_rel, leftAdjointMate_rel, whiskerLeft_rel]
  rw [half_evaluation_iff]
  exact ⟨fun ⟨a, b, a', b', h⟩ => ⟨a', b', a, b, h⟩, fun ⟨a, b, a', b', h⟩ => ⟨a', b', a, b, h⟩⟩

end LevelObj

end CategoryTheory.Monad.HopfMonadSanity
