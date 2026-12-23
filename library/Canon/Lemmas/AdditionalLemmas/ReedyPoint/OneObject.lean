import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.DirectCategory

/-!
# The arrow of a category with one morphism

For a category `I` with one object and one morphism the boundary of `(i, 1)` in `I × [1]` has one
object, the morphism from `(i, 0)`.

## Main results

* `AdditionalLemmas.ReedyPoint.objLength_eq_zero`
* `AdditionalLemmas.ReedyPoint.isTerminalBoundary`
-/

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace AdditionalLemmas.ReedyPoint

/-- The nerve of a category with one object and one morphism is terminal. -/
noncomputable def isTerminalNerve (D : Type u) [SmallCategory D] [Unique D] [Quiver.IsThin D] :
    IsTerminal (nerve D) :=
  have h (n) : Subsingleton ((nerve D).obj n) :=
    ⟨fun F G => CategoryTheory.Functor.ext (F := (F : ComposableArrows D n.unop.len))
      (G := (G : ComposableArrows D n.unop.len)) (fun _ => Subsingleton.elim _ _)
      fun _ _ _ => Subsingleton.elim _ _⟩
  IsTerminal.ofUniqueHom (fun _ =>
    { app _ := ↾fun _ => (CategoryTheory.Functor.const _).obj default
      naturality _ _ _ := rfl }) fun _ _ =>
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun _ => (h n).elim _ _)

/-- The nerve of an empty category is initial. -/
noncomputable def isInitialNerve (D : Type u) [SmallCategory D] [IsEmpty D] : IsInitial (nerve D) :=
  have h (n) : IsEmpty ((nerve D).obj n) := ⟨fun x => isEmptyElim (x.obj 0)⟩
  IsInitial.ofUniqueHom (fun _ =>
    { app n := ↾fun x => (h n).elim x
      naturality n _ _ := ConcreteCategory.hom_ext _ _ fun x => (h n).elim x }) fun _ _ =>
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => (h n).elim x)

section Length

variable {J : Type u} [Category.{v} J]

/-- A function that every morphism other than an identity raises bounds the length. -/
theorem objLength_le_of_height (h : J → ℕ)
    (hh : ∀ {a b : J} (f : a ⟶ b), ¬ MorphismProperty.identities J f → h a < h b) (i : J) :
    objLength i ≤ h i := by
  unfold objLength
  refine iInf₂_le (h i) fun m F hF hne => ?_
  have key : ∀ (k : ℕ) (hk : k ≤ m), k ≤ h (F.obj' k hk) := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih => exact fun hk =>
        Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (hh _ (hne k (by omega))))
  exact (key m le_rfl).trans_eq (congrArg h hF)

/-- A morphism other than an identity ends at an object of positive length. -/
theorem one_le_objLength {a b : J} (f : a ⟶ b) (hf : ¬ MorphismProperty.identities J f) :
    1 ≤ objLength b := by
  unfold objLength
  refine le_iInf₂ fun n hn => ?_
  exact_mod_cast hn 1 (ComposableArrows.mk₁ f) rfl fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hf

/-- In a thin category a morphism from an object to itself is an identity. -/
theorem identities_of_eq [Quiver.IsThin J] {a b : J} (f : a ⟶ b) (h : a = b) :
    MorphismProperty.identities J f := by
  subst h
  rw [Subsingleton.elim f (𝟙 a)]
  exact ⟨a⟩

end Length

variable {I : Type u} [SmallCategory I] [Unique I] [Quiver.IsThin I]

/-- The object of a category with one morphism has length zero. -/
theorem objLength_eq_zero (i : I) : objLength i = 0 :=
  le_antisymm (objLength_le_of_height (fun _ => 0)
    (fun f hf => absurd (identities_of_eq f (Subsingleton.elim _ _)) hf) i) zero_le

/-- A slice of a thin category is thin. -/
theorem isThin_over {J : Type u} [Category.{v} J] [Quiver.IsThin J] (j : J) :
    Quiver.IsThin (Over j) :=
  fun _ _ => ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

omit [Unique I] in
/-- The product of a thin category and the arrow is thin. -/
theorem isThin_arrow : Quiver.IsThin (I × ULift.{u} (Fin 2)) :=
  fun _ _ => ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- An object of the slice over `(i, 1)` is determined by its second coordinate. -/
theorem over_ext {i : I} {X Y : Over ((i, ULift.up 1) : I × ULift.{u} (Fin 2))}
    (h : X.left.2 = Y.left.2) : X = Y := by
  obtain ⟨⟨a, x⟩, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨⟨b, y⟩, ⟨⟨⟩⟩, g⟩ := Y
  obtain rfl : a = b := Subsingleton.elim _ _
  obtain rfl : x = y := h
  obtain rfl : f = g := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rfl

/-- The morphism `(i, 0) ⟶ (i, 1)`, as an object of the slice. -/
def below (i : I) : Over ((i, ULift.up 1) : I × ULift.{u} (Fin 2)) :=
  Over.mk (Y := (i, ULift.up 0)) (𝟙 i, homOfLE (Fin.zero_le 1))

/-- A morphism between different objects is not an identity. -/
theorem not_identities {J : Type u} [Category.{v} J] {a b : J} (f : a ⟶ b) (h : a ≠ b) :
    ¬ MorphismProperty.identities J f := by
  rintro ⟨⟩
  exact h rfl

/-- An object of the slice over `(i, 1)` lies in the boundary exactly if it is `(i, 0)`. -/
theorem objLength_lt_iff {i : I} (X : Over ((i, ULift.up 1) : I × ULift.{u} (Fin 2))) :
    objLength X < objLength ((i, ULift.up 1) : I × ULift.{u} (Fin 2)) ↔
      X.left.2 = ULift.up 0 := by
  have : Quiver.IsThin (I × ULift.{u} (Fin 2)) := isThin_arrow
  have := isThin_over ((i, ULift.up 1) : I × ULift.{u} (Fin 2))
  have h1 : objLength ((i, ULift.up 1) : I × ULift.{u} (Fin 2)) = 1 := by
    refine le_antisymm (objLength_le_of_height
      (fun p : I × ULift.{u} (Fin 2) => p.2.down.val) (fun {a b} f hf => ?_) _)
      (one_le_objLength (below i).hom (not_identities _ fun h => ?_))
    · have hab : a.2 ≤ b.2 := leOfHom f.2
      refine lt_of_le_of_ne hab fun h => hf ?_
      exact identities_of_eq f (Prod.ext (Subsingleton.elim _ _) (ULift.ext _ _ (Fin.ext h)))
    · exact Fin.zero_ne_one (congrArg (fun p : I × ULift.{u} (Fin 2) => p.2.down) h)
  rw [h1]
  constructor
  · intro h
    by_contra h0
    have hX : X = Over.mk (𝟙 _) := over_ext (ULift.ext _ _ (by
      have : X.left.2.down ≠ 0 := fun h => h0 (ULift.ext _ _ h)
      change X.left.2.down = 1
      omega))
    subst hX
    refine absurd (one_le_objLength (Over.homMk (below i).hom : below i ⟶ Over.mk (𝟙 _))
      (not_identities _ fun h => ?_)) (not_le_of_gt h)
    exact Fin.zero_ne_one (congrArg (fun X : Over _ => X.left.2.down) h)
  · intro h
    refine lt_of_le_of_lt (objLength_le_of_height (fun X => X.left.2.down.val)
      (fun {a b} f hf => ?_) X) ?_
    · have hab : a.left.2 ≤ b.left.2 := leOfHom f.left.2
      refine lt_of_le_of_ne hab fun h => hf ?_
      exact identities_of_eq f (over_ext (ULift.ext _ _ (Fin.ext h)))
    · rw [h]
      exact_mod_cast Nat.zero_lt_one

/-- The boundary at `(i, 1)` has one object, the morphism `(i, 0) ⟶ (i, 1)`. -/
theorem boundary_eq {i : I} (X : Over.Boundary ((i, ULift.up 1) : I × ULift.{u} (Fin 2))) :
    X.obj = below i :=
  over_ext ((objLength_lt_iff X.obj).1 X.property)

/-- The diagram at the boundary of `(i, 1)` has one vertex. -/
noncomputable def isTerminalBoundary (i : I) :
    IsTerminal (nerve (Over.Boundary ((i, ULift.up 1) : I × ULift.{u} (Fin 2)))ᵒᵖ) :=
  letI : Unique (Over.Boundary ((i, ULift.up 1) : I × ULift.{u} (Fin 2)))ᵒᵖ :=
    { default := op ⟨below i, (objLength_lt_iff _).2 rfl⟩
      uniq := fun X => Opposite.unop_injective (ObjectProperty.FullSubcategory.ext
        (boundary_eq X.unop)) }
  haveI : Quiver.IsThin (Over.Boundary ((i, ULift.up 1) : I × ULift.{u} (Fin 2)))ᵒᵖ :=
    haveI : Quiver.IsThin (I × ULift.{u} (Fin 2)) := isThin_arrow
    haveI := isThin_over ((i, ULift.up 1) : I × ULift.{u} (Fin 2))
    fun _ _ => ⟨fun _ _ => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩
  isTerminalNerve _

end AdditionalLemmas.ReedyPoint
