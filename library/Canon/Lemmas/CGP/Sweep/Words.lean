/-
The sweeps of the crossing of two rows and of the full twist of a row.
-/
import Canon.Lemmas.CGP.Sweep.Realize

/-!
# Crossings and full twists of rows as sweeps

The crossing of two rows of strands and the full twist of a row are drawn, strand by strand, by
the sweeps `RibbonDiagramB.Sweep.crossRows` and `RibbonDiagramB.Sweep.fullTwist`.  Their events
are those of `RibbonDiagramB.SweepEvent.crossRows` and `RibbonDiagramB.SweepEvent.fullTwist`, and
they realise the braiding and the twist of the category of ribbon graphs.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Generic

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

/-- The double braiding followed by a tensor product of two endomorphisms is the two
endomorphisms, one after the other, followed by the double braiding. -/
theorem monodromy_comp_tensorHom {X Y : D} (a : X ⟶ X) (b : Y ⟶ Y) :
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ (a ⊗ₘ b) =
      a ▷ Y ≫ X ◁ b ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  rw [← tensorHom_def_assoc, BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality]

/-- The inverse of an automorphism of `X ⊗ Y` that is the double braiding followed by the tensor
product of two automorphisms is the two inverses, one after the other, followed by the inverse
of the double braiding. -/
theorem inv_monodromy_comp_tensorHom {X Y : D} (a : X ≅ X) (b : Y ≅ Y) (t : X ⊗ Y ≅ X ⊗ Y)
    (ht : t.hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (a.hom ⊗ₘ b.hom)) :
    t.inv = a.inv ▷ Y ≫ X ◁ b.inv ≫ (β_ Y X).inv ≫ (β_ X Y).inv := by
  rw [← cancel_epi t.hom, Iso.hom_inv_id, ht, ← tensorHom_def_assoc]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id]
  simp

/-- The twist of a tensor product is the twists of the two factors followed by the double
braiding. -/
theorem twist_hom_app_tensor {θ : 𝟭 D ≅ 𝟭 D} (h : TensorCat.IsTwist θ) (X Y : D) :
    θ.hom.app (X ⊗ Y) =
      θ.hom.app X ▷ Y ≫ X ◁ θ.hom.app Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom :=
  (h X Y).trans (monodromy_comp_tensorHom _ _)

/-- The inverse of the twist of a tensor product is the inverses of the twists of the two factors
followed by the inverse of the double braiding. -/
theorem twist_inv_app_tensor {θ : 𝟭 D ≅ 𝟭 D} (h : TensorCat.IsTwist θ) (X Y : D) :
    θ.inv.app (X ⊗ Y) =
      θ.inv.app X ▷ Y ≫ X ◁ θ.inv.app Y ≫ (β_ Y X).inv ≫ (β_ X Y).inv :=
  inv_monodromy_comp_tensorHom (θ.app X) (θ.app Y) (θ.app (X ⊗ Y)) (h X Y)

omit [BraidedCategory D] in
/-- If the twist of the unit object is the identity, so is its inverse. -/
theorem twist_inv_app_tensorUnit {θ : 𝟭 D ≅ 𝟭 D} (h : θ.hom.app (𝟙_ D) = 𝟙 _) :
    θ.inv.app (𝟙_ D) = 𝟙 _ := by
  rw [← cancel_epi (θ.hom.app (𝟙_ D)), Iso.hom_inv_id_app, h, Category.id_comp]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A composite of five morphisms with an identity in front, bracketed in two ways. -/
theorem comp₅_aux {X₀ X₁ X₂ X₃ X₄ X₅ : D} (a₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (a₁ : X₂ ⟶ X₃)
    (f₂ : X₃ ⟶ X₄) (a₂ : X₄ ⟶ X₅) :
    𝟙 _ ≫ ((a₀ ≫ f₁ ≫ a₁) ≫ f₂) ≫ a₂ = a₀ ≫ f₁ ≫ a₁ ≫ f₂ ≫ a₂ := by
  simp

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A composite of five morphisms with an identity at the end, bracketed in two ways. -/
theorem comp₄_aux {X₀ X₁ X₂ X₃ X₄ X₅ : D} (a₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (a₁ : X₂ ⟶ X₃)
    (f₂ : X₃ ⟶ X₄) (a₂ : X₄ ⟶ X₅) :
    a₀ ≫ (f₁ ≫ a₁ ≫ f₂ ≫ a₂) ≫ 𝟙 _ = a₀ ≫ f₁ ≫ a₁ ≫ f₂ ≫ a₂ := by
  simp

end Generic

section Defs

variable {C : Type u}

namespace Sweep

/-- The sweep in which a strand crosses the strands of a row on its right, one after the
other. -/
def crossOne (o : Bool) (a : C × Bool) :
    (m l : List (C × Bool)) → Sweep C (a :: (m ++ l)) (m ++ a :: l)
  | [], l => nil (a :: l)
  | b :: m, l => cons (SweepStep.cross o a b (m ++ l)) ((crossOne o a m l).shift b)

/-- The sweep in which the strands of a row cross the strands of a row on their right: the
last strand of the first row crosses first. -/
def crossRows (o : Bool) :
    (k m l : List (C × Bool)) → Sweep C (k ++ (m ++ l)) (m ++ (k ++ l))
  | [], m, l => nil (m ++ l)
  | a :: k, m, l => ((crossRows o k m l).shift a).append (crossOne o a m (k ++ l))

/-- The sweep of the full twist of a row: a curl on its first strand, the full twist of the
other strands, and the first strand round the others. -/
def fullTwist (o : Bool) : (m l : List (C × Bool)) → Sweep C (m ++ l) (m ++ l)
  | [], l => nil l
  | a :: m, l =>
    cons (SweepStep.curl o a (m ++ l))
      (((fullTwist o m l).shift a).append ((crossRows o [a] m l).append (crossRows o m [a] l)))

/-- The events of the sweep in which a strand crosses the strands of a row are those of
`SweepEvent.crossOne`. -/
theorem eventsAt_crossOne (o : Bool) (a : C × Bool) : ∀ (m l : List (C × Bool)) (p : ℕ),
    (crossOne o a m l).eventsAt p = SweepEvent.crossOne o p m.length
  | [], _, _ => rfl
  | b :: m, l, p =>
    congrArg (SweepEvent.cross p o :: ·)
      ((eventsAt_shift b (crossOne o a m l) p).trans (eventsAt_crossOne o a m l (p + 1)))

/-- The events of the sweep in which the strands of a row cross those of a row are those of
`SweepEvent.crossRows`. -/
theorem eventsAt_crossRows (o : Bool) : ∀ (k m l : List (C × Bool)) (p : ℕ),
    (crossRows o k m l).eventsAt p = SweepEvent.crossRows o p k.length m.length
  | [], _, _, _ => rfl
  | a :: k, m, l, p =>
    (eventsAt_append _ _ p).trans (congrArg₂ (· ++ ·)
      ((eventsAt_shift a (crossRows o k m l) p).trans (eventsAt_crossRows o k m l (p + 1)))
      (eventsAt_crossOne o a m (k ++ l) p))

/-- The events of the sweep of the full twist of a row are those of `SweepEvent.fullTwist`. -/
theorem eventsAt_fullTwist (o : Bool) : ∀ (m l : List (C × Bool)) (p : ℕ),
    (fullTwist o m l).eventsAt p = SweepEvent.fullTwist o p m.length
  | [], _, _ => rfl
  | a :: m, l, p =>
    congrArg (SweepEvent.curl p o :: ·) ((eventsAt_append _ _ p).trans (congrArg₂ (· ++ ·)
      ((eventsAt_shift a (fullTwist o m l) p).trans (eventsAt_fullTwist o m l (p + 1)))
      ((eventsAt_append _ _ p).trans (congrArg₂ (· ++ ·)
        (eventsAt_crossRows o [a] m l p)
        ((eventsAt_crossRows o m [a] l p))))))

end Sweep

end Defs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Row

/-- A morphism equal to a rebracketing is a rebracketing. -/
theorem IsStruct.of_eq {X Y : Row C} {a b : X ⟶ Y} (h : a = b) (hb : IsStruct b) : IsStruct a :=
  h ▸ hb

/-- The crossing of a row with two rows one after the other is its crossing with the first
followed by its crossing with the second, up to rebracketing. -/
theorem swap_tensor_right (o : Bool) (X Y Z : Row C) :
    swap o X (Y ⊗ Z) =
      (α_ X Y Z).inv ≫ swap o X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ swap o X Z ≫ (α_ Y Z X).inv := by
  cases o
  · exact BraidedCategory.braiding_tensor_right_hom X Y Z
  · exact BraidedCategory.braiding_tensor_left_inv Y Z X

/-- The crossing of two rows one after the other with a row is the crossing of the second
followed by the crossing of the first, up to rebracketing. -/
theorem swap_tensor_left (o : Bool) (X Y Z : Row C) :
    swap o (X ⊗ Y) Z =
      (α_ X Y Z).hom ≫ X ◁ swap o Y Z ≫ (α_ X Z Y).inv ≫ swap o X Z ▷ Y ≫ (α_ Z X Y).hom := by
  cases o
  · exact BraidedCategory.braiding_tensor_left_hom X Y Z
  · exact BraidedCategory.braiding_tensor_right_inv Z X Y

/-- The crossing of a row with the empty row is a rebracketing. -/
theorem isStruct_swap_unit_right (o : Bool) (X : Row C) : IsStruct (swap o X (𝟙_ (Row C))) := by
  cases o
  · exact IsStruct.of_eq (braiding_tensorUnit_right X)
      ((IsStruct.rightUnitor_hom X).comp (IsStruct.leftUnitor_inv X))
  · exact IsStruct.of_eq (braiding_inv_tensorUnit_left X)
      ((IsStruct.rightUnitor_hom X).comp (IsStruct.leftUnitor_inv X))

/-- The crossing of the empty row with a row is a rebracketing. -/
theorem isStruct_swap_unit_left (o : Bool) (X : Row C) : IsStruct (swap o (𝟙_ (Row C)) X) := by
  cases o
  · exact IsStruct.of_eq (braiding_tensorUnit_left X)
      ((IsStruct.leftUnitor_hom X).comp (IsStruct.rightUnitor_inv X))
  · exact IsStruct.of_eq (braiding_inv_tensorUnit_right X)
      ((IsStruct.leftUnitor_hom X).comp (IsStruct.rightUnitor_inv X))

/-- Every graph slides through the crossing of two rows along the first row. -/
theorem swap_naturality_left (o : Bool) {X X' : Row C} (u : X ⟶ X') (Y : Row C) :
    u ▷ Y ≫ swap o X' Y = swap o X Y ≫ Y ◁ u := by
  cases o
  · exact BraidedCategory.braiding_naturality_left u Y
  · exact BraidedCategory.braiding_inv_naturality_left u Y

/-- Every graph slides through the crossing of two rows along the second row. -/
theorem swap_naturality_right (o : Bool) (X : Row C) {Y Y' : Row C} (u : Y ⟶ Y') :
    X ◁ u ≫ swap o X Y' = swap o X Y ≫ u ▷ X := by
  cases o
  · exact BraidedCategory.braiding_naturality_right X u
  · exact BraidedCategory.braiding_inv_naturality_right X u

/-- The crossing of two rows does not see an empty row after the first of them. -/
theorem swap_conj_rightUnitor_left (o : Bool) (X Y : Row C) :
    (ρ_ X).inv ▷ Y ≫ swap o (X ⊗ 𝟙_ (Row C)) Y ≫ Y ◁ (ρ_ X).hom = swap o X Y := by
  rw [← Category.assoc, swap_naturality_left, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The crossing of two rows does not see an empty row after the second of them. -/
theorem swap_conj_rightUnitor_right (o : Bool) (X Y : Row C) :
    X ◁ (ρ_ Y).inv ≫ swap o X (Y ⊗ 𝟙_ (Row C)) ≫ (ρ_ Y).hom ▷ X = swap o X Y := by
  rw [← Category.assoc, swap_naturality_right, Category.assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The full twist of two rows one after the other is the full twists of the two rows followed by
their two crossings. -/
theorem tw_tensor (o : Bool) (X Y : Row C) :
    tw o (X ⊗ Y) = tw o X ▷ Y ≫ X ◁ tw o Y ≫ swap o X Y ≫ swap o Y X := by
  cases o
  · exact twist_hom_app_tensor isTwist X Y
  · exact twist_inv_app_tensor isTwist X Y

/-- The full twist of the empty row is a rebracketing. -/
theorem isStruct_tw_unit (o : Bool) : IsStruct (tw o (𝟙_ (Row C))) := by
  cases o
  · exact IsStruct.of_eq (ModifiedTrace.twist_app_tensorUnit (isTwist (C := C))) (IsStruct.id _)
  · exact IsStruct.of_eq
      (twist_inv_app_tensorUnit (ModifiedTrace.twist_app_tensorUnit (isTwist (C := C))))
      (IsStruct.id _)

/-- The flat row of two lists one after the other is the tensor product of their flat rows, up
to rebracketing. -/
theorem exists_isStruct_flat_append (k m : List (C × Bool)) :
    ∃ c : flat (k ++ m) ⟶ flat k ⊗ flat m, IsStruct c :=
  IsStruct.exists_of_letters_eq ((letters_flatRow (k ++ m)).trans
    (congrArg₂ (· ++ ·) (letters_flatRow k).symm (letters_flatRow m).symm))

end Row

namespace Sweep

/-- The sweep in which a strand crosses a row realises the braiding of the strand with the
row. -/
theorem realizes_crossOne (o : Bool) (a : C × Bool) : ∀ m l : List (C × Bool),
    (crossOne o a m l).Realizes (Row.swap o (Row.of a) (Row.flat m)) (Row.flat l)
  | [], l =>
    realizes_ofEq rfl (Row.isStruct_swap_unit_right o (Row.of a))
      (a := (ρ_ (Row.of a)).inv ▷ Row.flat l) (by repeat' first | assumption | constructor)
  | b :: m, l => by
    obtain ⟨c, hc⟩ := Row.exists_isStruct_flat_append m l
    have h1 := (realizes_cross o a b (m ++ l)).changeRow hc
    have h2 := ((realizes_crossOne o a m l).shift b).conj
      (Row.IsStruct.associator_hom (Row.of b) (Row.of a) (Row.flat m))
      (Row.IsStruct.associator_inv (Row.of b) (Row.flat m) (Row.of a))
    have h3 := (h1.comp h2).conj
      (Row.IsStruct.associator_inv (Row.of a) (Row.of b) (Row.flat m)) (Row.IsStruct.id _)
    exact h3.congr ((comp₄_aux _ _ _ _ _).trans (Row.swap_tensor_right o _ _ _).symm)

/-- The sweep in which a row crosses a row realises the braiding of the two rows. -/
theorem realizes_crossRows (o : Bool) : ∀ k m l : List (C × Bool),
    (crossRows o k m l).Realizes (Row.swap o (Row.flat k) (Row.flat m)) (Row.flat l)
  | [], m, l => by
    obtain ⟨c, hc⟩ := Row.exists_isStruct_flat_append m l
    exact realizes_ofEq rfl (Row.isStruct_swap_unit_left o (Row.flat m))
      (a := c ≫ (λ_ (Row.flat m)).inv ▷ Row.flat l) (by repeat' first | assumption | constructor)
  | a :: k, m, l => by
    obtain ⟨c, hc⟩ := Row.exists_isStruct_flat_append k l
    have h1 := ((realizes_crossRows o k m l).shift a).conj
      (Row.IsStruct.associator_hom (Row.of a) (Row.flat k) (Row.flat m))
      (Row.IsStruct.associator_inv (Row.of a) (Row.flat m) (Row.flat k))
    have h2 := (realizes_crossOne o a m (k ++ l)).changeRow hc
    have h3 := (h1.comp h2).conj (Row.IsStruct.id _)
      (Row.IsStruct.associator_hom (Row.flat m) (Row.of a) (Row.flat k))
    exact h3.congr ((comp₅_aux _ _ _ _ _).trans (Row.swap_tensor_left o _ _ _).symm)

/-- The sweep of the full twist of a row realises the twist of the row. -/
theorem realizes_fullTwist (o : Bool) : ∀ m l : List (C × Bool),
    (fullTwist o m l).Realizes (Row.tw o (Row.flat m)) (Row.flat l)
  | [], l =>
    realizes_ofEq rfl (Row.isStruct_tw_unit o) (Row.IsStruct.leftUnitor_inv (Row.flat l))
  | a :: m, l => by
    obtain ⟨c, hc⟩ := Row.exists_isStruct_flat_append m l
    have h1 := (realizes_curl o a (m ++ l)).changeRow hc
    have h2 := (realizes_fullTwist o m l).shift a
    have h3 := ((realizes_crossRows o [a] m l).conj
      ((Row.IsStruct.rightUnitor_inv (Row.of a)).whiskerRight (Row.flat m))
      (Row.IsStruct.whiskerLeft (Row.flat m) (Row.IsStruct.rightUnitor_hom (Row.of a)))).congr
      (Row.swap_conj_rightUnitor_left o (Row.of a) (Row.flat m))
    have h4 := ((realizes_crossRows o m [a] l).conj
      (Row.IsStruct.whiskerLeft (Row.flat m) (Row.IsStruct.rightUnitor_inv (Row.of a)))
      ((Row.IsStruct.rightUnitor_hom (Row.of a)).whiskerRight (Row.flat m))).congr
      (Row.swap_conj_rightUnitor_right o (Row.flat m) (Row.of a))
    exact (h1.comp (h2.comp (h3.comp h4))).congr (Row.tw_tensor o (Row.of a) (Row.flat m)).symm

end Sweep

end RibbonDiagramB
