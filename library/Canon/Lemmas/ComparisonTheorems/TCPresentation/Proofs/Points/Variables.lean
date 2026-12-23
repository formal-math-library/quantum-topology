import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Strings
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Level

/-!
# Small finite categories in `Rex_k` and functors that depend on some of their variables

The objects of `Rex_k` have a large type of objects, and the categories of cells of a collage a
small one.  This file enlarges them, and it studies the functors of several variables that depend
only on some of the variables, and are right exact and linear in each of them.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.big`: the category of a code as an object of `Rex_k`.
* `ComparisonTheorems.TCPresentation.Points.DependsOn`: a functor depends only on given variables.
-/

universe w

noncomputable section

open CategoryTheory CategoryTheory.Limits Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k]

/-! ### Small finite categories as objects of `Rex_k` -/

section Big

attribute [local instance] uliftCategory

/-- The category of a code, with its objects in a larger universe, is preadditive. -/
abbrev preadditiveBig (A : FiniteCode k) : Preadditive (ULift.{w + 1} A.Obj) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.down ⟶ Y.down))
  add_comp X Y Z := Preadditive.add_comp X.down Y.down Z.down
  comp_add X Y Z := Preadditive.comp_add X.down Y.down Z.down

attribute [local instance] preadditiveBig

/-- The category of a code, with its objects in a larger universe, as an object of `Rex_k`. -/
def big (A : FiniteCode k) : RexCat.{w, w, w + 1} k where
  carrier := ULift.{w + 1} A.Obj
  linear :=
    { homModule := fun X Y => inferInstanceAs (Module k (X.down ⟶ Y.down))
      smul_comp := fun X Y Z => Linear.smul_comp X.down Y.down Z.down
      comp_smul := fun X Y Z => Linear.comp_smul X.down Y.down Z.down }
  hasFiniteColimits := ⟨fun _ _ _ =>
    Adjunction.hasColimitsOfShape_of_equivalence (ULift.equivalence (C := A.Obj)).inverse⟩
  essentiallySmall := ⟨A.Obj, inferInstance, ⟨ULift.equivalence.symm⟩⟩

/-- The functor from the category of a code to the category with objects in a larger universe. -/
def up (A : FiniteCode k) : A.Obj ⥤ big A := ULift.upFunctor

/-- The functor to the category of a code from the category with objects in a larger universe. -/
def down (A : FiniteCode k) : big A ⥤ A.Obj := ULift.downFunctor

instance (A : FiniteCode k) : (up A).IsEquivalence :=
  inferInstanceAs (ULift.equivalence (C := A.Obj)).functor.IsEquivalence

instance (A : FiniteCode k) : (down A).IsEquivalence :=
  inferInstanceAs (ULift.equivalence (C := A.Obj)).inverse.IsEquivalence

instance (A : FiniteCode k) : (up A).Additive := ⟨rfl⟩
instance (A : FiniteCode k) : (down A).Additive := ⟨rfl⟩
instance (A : FiniteCode k) : (up A).Linear k := ⟨fun _ _ => rfl⟩
instance (A : FiniteCode k) : (down A).Linear k := ⟨fun _ _ => rfl⟩

end Big

variable {A B C : FiniteCode k}

/-- A functor between the categories of codes, on the categories with objects in a larger
universe. -/
def bigFunctor (F : A.Obj ⥤ B.Obj) : big A ⥤ big B :=
  down A ⋙ F ⋙ up B

/-- The functor on the categories with objects in a larger universe is right exact and linear. -/
theorem rexFunctors_bigFunctor {F : A.Obj ⥤ B.Obj} (hF : IsRightExactLinear k F) :
    TensorCat.rexFunctors k (big A) (big B) (bigFunctor F) := by
  obtain ⟨_, _, _⟩ := hF
  have : PreservesFiniteColimits (F ⋙ up B) := comp_preservesFiniteColimits F (up B)
  exact ⟨inferInstanceAs (down A ⋙ F ⋙ up B).Additive,
    inferInstanceAs ((down A ⋙ F ⋙ up B).Linear k),
    comp_preservesFiniteColimits (down A) (F ⋙ up B)⟩

/-- A functor of two variables between the categories of codes, on the categories with objects in a
larger universe. -/
def bigBifunctor (T : A.Obj ⥤ B.Obj ⥤ C.Obj) : big A ⥤ big B ⥤ big C :=
  down A ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj (down B) ⋙
    (Functor.whiskeringRight _ _ _).obj (up C)

/-- The functor of two variables on the categories with objects in a larger universe is right exact
and linear in each variable. -/
theorem rexBifunctors_bigBifunctor {T : A.Obj ⥤ B.Obj ⥤ C.Obj}
    (h : ∀ X, IsRightExactLinear k (T.obj X)) (h' : ∀ Y, IsRightExactLinear k (T.flip.obj Y)) :
    TensorCat.rexBifunctors k (big A) (big B) (big C) (bigBifunctor T) :=
  ⟨fun X => rexFunctors_bigFunctor (h ((down A).obj X)),
    fun Y => rexFunctors_bigFunctor (h' ((down B).obj Y))⟩

/-! ### Functors that depend on some of their variables -/

section Variables

variable {I : Type} [DecidableEq I] {C : I → Type (w + 1)} [∀ i, Category.{w} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {D D₁ D₂ : Type (w + 1)} [Category.{w} D]
  [Category.{w} D₁] [Category.{w} D₂] [Preadditive D] [Preadditive D₁] [Preadditive D₂] [Linear k D]
  [Linear k D₁] [Linear k D₂]

variable (k) in
/-- The functor `F` of several variables *depends only on the variables in `A`*, and it is right
exact and linear in each of them. -/
def DependsOn (A : I → Prop) (F : (∀ i, C i) ⥤ D) : Prop :=
  ∃ G : (∀ i : {i // A i}, C i.1) ⥤ D, IsRightExactMultilinear k G ∧
    F = Pi.comap C Subtype.val ⋙ G

/-- A constant functor depends on no variable. -/
theorem dependsOn_const (d : D) :
    DependsOn k (fun _ => False) ((Functor.const (∀ i, C i)).obj d) :=
  ⟨(Functor.const _).obj d, fun i => i.2.elim, rfl⟩

/-- The projection to a variable depends on this variable alone. -/
theorem dependsOn_eval (i : I) : DependsOn k (fun j => j = i) (Pi.eval C i) :=
  ⟨Pi.eval (fun j : {j // j = i} => C j.1) ⟨i, rfl⟩,
    isRightExactMultilinear_eval (C := fun j : {j // j = i} => C j.1) _ fun j => Subtype.ext j.2,
    rfl⟩

/-- Composition with a right exact linear functor does not change the variables. -/
theorem DependsOn.comp {A : I → Prop} {F : (∀ i, C i) ⥤ D₁} (h : DependsOn k A F) {H : D₁ ⥤ D}
    (hH : TensorCat.rexFunctors k D₁ D H) : DependsOn k A (F ⋙ H) := by
  obtain ⟨G, hG, rfl⟩ := h
  exact ⟨G ⋙ H,
    fun i x => TensorCat.rexFunctors_comp k D (F := PrTensor.single x i ⋙ G) (hG i x) hH, rfl⟩

/-- A functor of two variables, applied to functors of disjoint sets of variables, depends on all of
these. -/
theorem DependsOn.prod {A₁ A₂ A : I → Prop} (hA : ∀ i, A i ↔ A₁ i ∨ A₂ i)
    (hA' : ∀ i, A₁ i → ¬ A₂ i) {F₁ : (∀ i, C i) ⥤ D₁} (h₁ : DependsOn k A₁ F₁)
    {F₂ : (∀ i, C i) ⥤ D₂} (h₂ : DependsOn k A₂ F₂) {T : D₁ ⥤ D₂ ⥤ D}
    (hT : TensorCat.rexBifunctors k D₁ D₂ D T) :
    DependsOn k A (F₁.prod' F₂ ⋙ Functor.uncurry.obj T) := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  refine ⟨_, isRightExactMultilinear_prod' (C := fun i : {i // A i} => C i.1)
    (ι₁ := fun i : {i // A₁ i} => ⟨i.1, (hA _).2 (.inl i.2)⟩)
    (ι₂ := fun i : {i // A₂ i} => ⟨i.1, (hA _).2 (.inr i.2)⟩)
    (fun i j h => Subtype.ext (congrArg (fun i : {i // A i} => i.1) h))
    (fun i j h => Subtype.ext (congrArg (fun i : {i // A i} => i.1) h))
    (fun i j h => hA' _ i.2 ((congrArg (fun i : {i // A i} => i.1) h : i.1 = j.1) ▸ j.2))
    (fun i => ((hA _).1 i.2).imp (fun h => ⟨⟨i.1, h⟩, rfl⟩) fun h => ⟨⟨i.1, h⟩, rfl⟩)
    hG₁ hG₂ hT, rfl⟩

/-- The set of variables can be described in another way. -/
theorem DependsOn.congr {A B : I → Prop} (h : ∀ i, A i ↔ B i) {F : (∀ i, C i) ⥤ D}
    (hF : DependsOn k A F) : DependsOn k B F := by
  obtain rfl : A = B := funext fun i => propext (h i)
  exact hF

end Variables

end ComparisonTheorems.TCPresentation.Points
