/-
The operations between finite families of finitely cocomplete linear categories and the functors
of several variables that they stand for.
-/
import Canon.TensorCat.TC.Presentation.Rex
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Data.Fin.VecNotation

/-!
# Operations and functors of several variables

A 1-cell of `RexOp k` is a map of index sets and a functor between the products of two families.
This file builds the 1-cells and the 2-cells from functors of several variables and natural
transformations, and reads them back.

## Main definitions

* `RexOp.empty k`, `RexOp.one C`, `RexOp.pair A B`: the families of no, one and two categories.
* `RexOp.Hom.ofFamily`: the 1-cell with a given index map and given functors of several variables.
* `RexOp.Hom.ofMulti`, and its special cases `ofObj`, `ofFunctor`, `ofBifunctor`: the 1-cell to a
  one-member family defined by a functor of all the variables; `multi`, `toObj`, `toFunctor` and
  `toBifunctor` read it back.
* `RexOp.Hom.proj`: the projection of a family to one of its members, through which the 1-cells that
  use only this member factor (`existsUnique_proj_comp_eq`).
* `RexOp.Hom.multiEquiv`: the 2-cells between two 1-cells to a one-member family with the same
  index map are the natural transformations of their functors of all the variables; for no, one and
  two variables see `existsUnique_toObj`, `existsUnique_toFunctor`, `existsUnique_toBifunctor`.
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

open PrTensor (single single_comp_eval_self single_comp_eval_of_ne single_comp_comap)

variable {k : Type w} [CommRing k]

/-- A functor of several variables that is isomorphic, in each variable, to a right exact functor
is right exact in each variable. -/
theorem isRightExactMultilinear_of_forall_iso {I : Type} [DecidableEq I] {C : I → Type (w + 1)}
    [∀ i, Category.{w} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {E : Type (w + 1)}
    [Category.{w} E] [Preadditive E] [Linear k E] (F : (∀ i, C i) ⥤ E)
    (h : ∀ (i : I) (x : ∀ j, C j), ∃ H : C i ⥤ E, TensorCat.rexFunctors k (C i) E H ∧
      Nonempty (H ≅ single x i ⋙ F)) : IsRightExactMultilinear k F := by
  intro i x
  obtain ⟨H, ⟨h₁, h₂, h₃⟩, ⟨e⟩⟩ := h i x
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesFiniteColimits_of_natIso e⟩

/-- Along a full and essentially surjective functor `P` every natural transformation between
`P ⋙ G` and `P ⋙ G'` is the whiskering of exactly one natural transformation from `G` to `G'`. -/
theorem existsUnique_whiskerLeft_eq {A B E : Type*} [Category A] [Category B] [Category E]
    (P : A ⥤ B) [P.Full] [P.EssSurj] {G G' : B ⥤ E} (θ : P ⋙ G ⟶ P ⋙ G') :
    ∃! η : G ⟶ G', Functor.whiskerLeft P η = θ := by
  have key : ∀ {a a' : A} (g : P.obj a ⟶ P.obj a'),
      G.map g ≫ θ.app a' = θ.app a ≫ G'.map g := fun {a a'} g => by
    rw [← P.map_preimage g]
    exact θ.naturality _
  refine ⟨{ app := fun b => G.map (P.objObjPreimageIso b).inv ≫ θ.app (P.objPreimage b) ≫
              G'.map (P.objObjPreimageIso b).hom
            naturality := fun b b' g => ?_ }, ?_, fun η hη => ?_⟩
  · have h := key ((P.objObjPreimageIso b).hom ≫ g ≫ (P.objObjPreimageIso b').inv)
    simp only [Functor.map_comp, Category.assoc] at h
    rw [← cancel_epi (G.map (P.objObjPreimageIso b).hom)]
    rw [← cancel_mono (G'.map (P.objObjPreimageIso b').inv)]
    simpa using h
  · ext a
    have h := key (P.objObjPreimageIso (P.obj a)).inv
    change G.map _ ≫ θ.app _ ≫ G'.map _ = θ.app a
    rw [← Category.assoc, h, Category.assoc, ← G'.map_comp, Iso.inv_hom_id, G'.map_id]
    exact Category.comp_id _
  · ext b
    subst hη
    simp

section Comap

variable {I : Type*} (C : I → Type*) [∀ i, Category (C i)] (p : I → Prop)

/-- The functor that forgets some of the variables is essentially surjective when every category
has an object. -/
theorem essSurj_comap_val [∀ i, Nonempty (C i)] :
    (Pi.comap C (Subtype.val : {i // p i} → I)).EssSurj := by
  classical
  refine Functor.essSurj_of_surj fun y => ⟨fun i => if h : p i then y ⟨i, h⟩ else
    Classical.arbitrary (C i), funext fun i => dif_pos i.2⟩

/-- The functor that forgets some of the variables is full when there are zero morphisms. -/
theorem full_comap_val [∀ i, HasZeroMorphisms (C i)] :
    (Pi.comap C (Subtype.val : {i // p i} → I)).Full := by
  classical
  exact ⟨fun {x y} g => ⟨fun i => if h : p i then g ⟨i, h⟩ else 0, funext fun i => dif_pos i.2⟩⟩

end Comap

namespace RexOp

/-! ### Families -/

variable (k) in
/-- The empty family. -/
abbrev empty : RexOp.{w} k :=
  ⟨0, fun i => i.elim0⟩

/-- The family with the single member `C`. -/
abbrev one (C : RexCat.{w, w, w + 1} k) : RexOp.{w} k :=
  ⟨1, fun _ => C⟩

/-- The family of the two categories `A` and `B`, in this order. -/
abbrev pair (A B : RexCat.{w, w, w + 1} k) : RexOp.{w} k :=
  ⟨2, ![A, B]⟩

/-- Every member of a family has an object: it has an initial one. -/
theorem nonempty_cat (X : RexOp.{w} k) (i : Fin X.size) : Nonempty (X.cat i) :=
  ⟨⊥_ (X.cat i : Type (w + 1))⟩

namespace Hom

variable {X Y Z : RexOp.{w} k} {A B C D : RexCat.{w, w, w + 1} k}

/-! ### 1-cells -/

/-- The `j`-th coordinate of the value of a 1-cell depends only on the variables whose index is
sent to `j`. -/
theorem functor_obj_congr (f : X ⟶ Y) (j : Fin Y.size) {x x' : X.total}
    (h : ∀ i, f.index i = some j → x i = x' i) :
    f.functor.obj x j = f.functor.obj x' j := by
  obtain ⟨G, -, hG⟩ := f.2 j
  have h₃ : (Pi.comap (fun i => (X.cat i : Type (w + 1)))
      (Subtype.val : {i : Fin X.size // f.index i = some j} → Fin X.size)).obj x =
        (Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val).obj x' :=
    funext fun i => h i.1 i.2
  exact (Functor.congr_obj hG x).trans ((congrArg G.obj h₃).trans (Functor.congr_obj hG x').symm)

/-- The `j`-th coordinate of the functor of a 1-cell is right exact and linear in each variable
whose index is sent to `j`. -/
theorem rexFunctors_single_comp (f : X ⟶ Y) {i : Fin X.size} {j : Fin Y.size}
    (hi : f.index i = some j) (x : X.total) :
    TensorCat.rexFunctors k (X.cat i) (Y.cat j)
      (single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j) := by
  obtain ⟨G, hG, hGeq⟩ := f.2 j
  have h : f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j =
      Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G := hGeq
  rw [h]
  have key := hG ⟨i, hi⟩ fun i' => x i'.1
  rw [← single_comp_comap x (ι := fun i' : {i : Fin X.size // f.1.1 i = some j} => i'.1)
    Subtype.val_injective ⟨i, hi⟩] at key
  exact key

/-- The 1-cell defined by a map `α` from the indices of `X` to the indices of `Y` with a base point
added and, for every index `j` of `Y`, a functor `G j` of the variables `i` with `α i = j` that is
right exact and linear in each variable. -/
def ofFamily (α : Fin X.size → Option (Fin Y.size))
    (G : ∀ j : Fin Y.size, (∀ i : {i : Fin X.size // α i = some j}, X.cat i.1) ⥤ Y.cat j)
    (hG : ∀ j, IsRightExactMultilinear k (G j)) : X ⟶ Y :=
  ⟨(α, Functor.pi' fun j => Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G j),
    fun j => ⟨G j, hG j, rfl⟩⟩

/-- A functor of all the variables of `X` that is right exact and linear in each of them satisfies
the condition on 1-cells to a single category. -/
theorem isHom_ofMulti (G : X.total ⥤ D) (hG : IsRightExactMultilinear k G) :
    IsHom X (one D) (fun _ => some 0, Functor.pi' fun _ => G) := by
  intro j
  have hj : some (0 : Fin 1) = some j := congrArg some (Subsingleton.elim _ _)
  refine ⟨Pi.comap (fun i : {_i : Fin X.size // some (0 : Fin 1) = some j} =>
    (X.cat i.1 : Type (w + 1))) (fun i => ⟨i, hj⟩) ⋙ G, ?_, rfl⟩
  rintro ⟨i, hi⟩ x
  rw [← Functor.assoc, single_comp_comap x (ι := fun i : Fin X.size =>
    (⟨i, hj⟩ : {_i : Fin X.size // some (0 : Fin 1) = some j}))
    (fun a b hab => congrArg Subtype.val hab) i]
  exact hG i _

/-- The 1-cell from a family `X` to the family with the single member `D` defined by a functor `G`
of all the variables of `X` that is right exact and linear in each variable. Its index map sends
every index of `X` to the index of `D`. -/
def ofMulti (G : X.total ⥤ D) (hG : IsRightExactMultilinear k G) : X ⟶ one D :=
  ⟨(fun _ => some 0, Functor.pi' fun _ => G), isHom_ofMulti G hG⟩

/-- The functor of all the variables of `X` that underlies a 1-cell from `X` to the family with the
single member `D`. -/
def multi (f : X ⟶ one D) : X.total ⥤ D :=
  f.functor ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0

/-- Two 1-cells to a one-member family that send every index to the index of the target and have
the same functor of all the variables are equal. -/
theorem eq_of_multi_eq {f g : X ⟶ one D} (hf : ∀ i, f.index i = some 0)
    (hg : ∀ i, g.index i = some 0) (h : multi f = multi g) : f = g :=
  hom_ext (funext fun i => (hf i).trans (hg i).symm) (Functor.pi_ext _ _ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h)

/-- The 1-cell from the empty family to the family with the single member `D` defined by an object
of `D`. -/
def ofObj (d : D) : empty k ⟶ one D :=
  ofMulti ((Functor.const (empty k).total).obj d) fun i => i.elim0

/-- The object of `D` that a 1-cell from the empty family to the family with the single member `D`
stands for. -/
def toObj (f : empty k ⟶ one D) : D :=
  (multi f).obj fun i => i.elim0

/-- A 1-cell from the empty family to a one-member family is the one defined by its object. -/
theorem ofObj_toObj (f : empty k ⟶ one D) : ofObj (toObj f) = f := by
  refine hom_ext (funext fun i => i.elim0) (Functor.pi_ext _ _ fun j => ?_)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hx : ∀ x : (empty k).total, x = fun i => i.elim0 := fun x => funext fun i => i.elim0
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y g => ?_
  · rw [hx x]
    rfl
  · obtain rfl := hx x
    obtain rfl := hx y
    obtain rfl : g = 𝟙 _ := funext fun i => i.elim0
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      eqToHom_trans]
    rfl

/-- The 1-cell between one-member families defined by a right exact linear functor. -/
def ofFunctor (F : C ⥤ D) (hF : TensorCat.rexFunctors k C D F) : one C ⟶ one D :=
  ofMulti (Pi.eval (fun _ : Fin 1 => (C : Type (w + 1))) 0 ⋙ F) fun i x => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← Functor.assoc, single_comp_eval_self]
    exact hF

/-- The functor from `C` to `D` that underlies a 1-cell between the one-member families of `C` and
of `D`. -/
def toFunctor (f : one C ⟶ one D) : C ⥤ D :=
  (Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))) ⋙ multi f

/-- For a family with one member, the functor that lets its only variable vary is the
identification of the member with the product of the family. -/
theorem single_eq_pi' (x : (one C).total) :
    single x (0 : Fin 1) = Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1)) :=
  Functor.pi_ext _ _ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact single_comp_eval_self x 0

/-- The functor of a 1-cell between one-member families that sends the index to the index is right
exact and linear. -/
theorem rexFunctors_toFunctor (f : one C ⟶ one D) (hf : f.index (0 : Fin 1) = some 0) :
    TensorCat.rexFunctors k C D (toFunctor f) := by
  have h := rexFunctors_single_comp f hf fun _ => ⊥_ (C : Type (w + 1))
  rwa [single_eq_pi'] at h

/-- A 1-cell between one-member families that sends the index to the index is the one defined by
its functor. -/
theorem ofFunctor_toFunctor (f : one C ⟶ one D) (hf : f.index (0 : Fin 1) = some 0) :
    ofFunctor (toFunctor f) (rexFunctors_toFunctor f hf) = f := by
  refine eq_of_multi_eq (fun _ => rfl)
    (fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact hf) ?_
  have h : Pi.eval (fun _ : Fin 1 => (C : Type (w + 1))) 0 ⋙
      (Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))) = 𝟭 (one C).total :=
    Functor.pi_ext _ _ fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  change Pi.eval (fun _ : Fin 1 => (C : Type (w + 1))) 0 ⋙
    (Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))) ⋙ multi f = _
  rw [← Functor.assoc, h]
  rfl

/-- The functor of two variables `(a, b) ↦ T a b`, as a functor on the product of the family of the
two categories `A` and `B`. -/
def uncurry₂ (T : A ⥤ B ⥤ D) : (pair A B).total ⥤ D :=
  Functor.prod' (Pi.eval (fun i => ((pair A B).cat i : Type (w + 1))) (0 : Fin 2))
    (Pi.eval (fun i => ((pair A B).cat i : Type (w + 1))) (1 : Fin 2)) ⋙ Functor.uncurry.obj T

/-- A functor of two variables that is right exact and linear in each variable, as a functor on the
product of a family of two categories. -/
theorem isRightExactMultilinear_uncurry₂ (T : A ⥤ B ⥤ D)
    (hT : TensorCat.rexBifunctors k A B D T) : IsRightExactMultilinear k (uncurry₂ T) := by
  refine isRightExactMultilinear_of_forall_iso _ fun i x => ?_
  fin_cases i
  · exact ⟨T.flip.obj (x 1), hT.2 (x 1), ⟨NatIso.ofComponents (fun a => Iso.refl _)
      fun f => PrTensor.bifunctor_map_fst T f (x 1)⟩⟩
  · exact ⟨T.obj (x 0), hT.1 (x 0), ⟨NatIso.ofComponents (fun a => Iso.refl _)
      fun f => PrTensor.bifunctor_map_snd T (x 0) f⟩⟩

/-- The 1-cell from the family of the two categories `A` and `B` to the family with the single
member `D` defined by a functor of two variables, in curried form, that is right exact and linear
in each variable. -/
def ofBifunctor (T : A ⥤ B ⥤ D) (hT : TensorCat.rexBifunctors k A B D T) : pair A B ⟶ one D :=
  ofMulti (uncurry₂ T) (isRightExactMultilinear_uncurry₂ T hT)

/-- The functor from the product of two categories `A` and `B` to the product of the family of the
two categories `A` and `B`, which sends `(a, b)` to the family `(a, b)`. -/
def pairFunctor (A B : RexCat.{w, w, w + 1} k) : A × B ⥤ (pair A B).total :=
  Functor.pi' fun i => match i with
    | 0 => CategoryTheory.Prod.fst A B
    | 1 => CategoryTheory.Prod.snd A B

/-- The functor of two variables, in curried form, that underlies a 1-cell from the family of the
two categories `A` and `B` to the family with the single member `D`. -/
def toBifunctor (f : pair A B ⟶ one D) : A ⥤ B ⥤ D :=
  Functor.curry.obj (pairFunctor A B ⋙ multi f)

/-- Fixing the first variable of the identification of the product of two categories with the
product of the family of the two lets the second variable of the family vary. -/
theorem sectR_comp_pairFunctor (a : A) (b : B) :
    Prod.sectR a B ⋙ pairFunctor A B = single ((pairFunctor A B).obj (a, b)) (1 : Fin 2) :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact (single_comp_eval_of_ne ((pairFunctor A B).obj (a, b))
        (by decide : (1 : Fin 2) ≠ 0)).symm
    · exact (single_comp_eval_self ((pairFunctor A B).obj (a, b)) (1 : Fin 2)).symm

/-- Fixing the second variable of the identification of the product of two categories with the
product of the family of the two lets the first variable of the family vary. -/
theorem sectL_comp_pairFunctor (a : A) (b : B) :
    Prod.sectL A b ⋙ pairFunctor A B = single ((pairFunctor A B).obj (a, b)) (0 : Fin 2) :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact (single_comp_eval_self ((pairFunctor A B).obj (a, b)) (0 : Fin 2)).symm
    · exact (single_comp_eval_of_ne ((pairFunctor A B).obj (a, b))
        (by decide : (0 : Fin 2) ≠ 1)).symm

/-- The functor of two variables of a 1-cell from a family of two categories to a one-member family
that sends both indices to the index of the target is right exact and linear in each variable. -/
theorem rexBifunctors_toBifunctor (f : pair A B ⟶ one D)
    (hf : ∀ i : Fin 2, f.index i = some 0) :
    TensorCat.rexBifunctors k A B D (toBifunctor f) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have h := rexFunctors_single_comp f (hf 1) ((pairFunctor A B).obj (a, ⊥_ (B : Type (w + 1))))
    rw [← sectR_comp_pairFunctor] at h
    exact h
  · have h := rexFunctors_single_comp f (hf 0) ((pairFunctor A B).obj (⊥_ (A : Type (w + 1)), b))
    rw [← sectL_comp_pairFunctor] at h
    exact h

/-- The functor of two variables of the 1-cell defined by a functor of two variables `T` is
isomorphic to `T`, with identities as components. -/
def toBifunctorOfBifunctorIso (T : A ⥤ B ⥤ D) (hT : TensorCat.rexBifunctors k A B D T) :
    toBifunctor (ofBifunctor T hT) ≅ T :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun g => (Category.comp_id _).trans
      ((PrTensor.bifunctor_map_snd' T a g).trans (Category.id_comp _).symm))
    fun f => NatTrans.ext (funext fun b => (Category.comp_id _).trans
      ((PrTensor.bifunctor_map_fst' T f b).trans (Category.id_comp _).symm))

/-! ### Projections -/

/-- The projection to one member of a family satisfies the condition on 1-cells. -/
theorem isHom_proj (X : RexOp.{w} k) (i : Fin X.size) :
    IsHom X (one (X.cat i)) (fun i' => if i' = i then some 0 else none,
      Functor.pi' fun _ => Pi.eval (fun i => (X.cat i : Type (w + 1))) i) := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨Pi.eval (fun i' : {i' : Fin X.size //
    (if i' = i then some (0 : Fin 1) else none) = some 0} => (X.cat i'.1 : Type (w + 1)))
      ⟨i, if_pos rfl⟩, fun i' x => ?_, rfl⟩
  obtain rfl : i' = ⟨i, if_pos rfl⟩ := Subtype.ext (by
    by_contra h
    have h' : (if i'.1 = i then some (0 : Fin 1) else none) = some 0 := i'.2
    rw [if_neg h] at h'
    cases h')
  rw [single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The projection of a family to its `i`-th member: its functor sends `(x_j)` to `x_i`, and its
index map sends `i` to the index of the one-member family and the other indices to the base
point. -/
def proj (X : RexOp.{w} k) (i : Fin X.size) : X ⟶ one (X.cat i) :=
  ⟨(fun i' => if i' = i then some 0 else none,
    Functor.pi' fun _ => Pi.eval (fun i => (X.cat i : Type (w + 1))) i), isHom_proj X i⟩

/-- A 1-cell is determined by its composites with the projections of its target. -/
theorem ext_proj {f g : X ⟶ Y} (h : ∀ j, f ≫ proj Y j = g ≫ proj Y j) : f = g := by
  refine hom_ext (funext fun i => ?_) (Functor.pi_ext _ _ fun j =>
    congrArg (fun e : X ⟶ one (Y.cat j) => multi e) (h j))
  have key : ∀ j, ((f.index i).bind fun j' => if j' = j then some (0 : Fin 1) else none) =
      (g.index i).bind fun j' => if j' = j then some 0 else none := fun j =>
    congrFun (congrArg (fun e : X ⟶ one (Y.cat j) => e.index) (h j)) i
  cases hf : f.index i with
  | none =>
    cases hg : g.index i with
    | none => rfl
    | some j => simpa [hf, hg] using key j
  | some j =>
    cases hg : g.index i with
    | none => simpa [hf, hg] using key j
    | some j' =>
      by_contra h'
      have := key j
      rw [hf, hg] at this
      change (if j = j then some (0 : Fin 1) else none) = if j' = j then some 0 else none at this
      rw [if_pos rfl, if_neg fun h'' => h' (congrArg some h''.symm)] at this
      cases this

/-- If the index map of a 1-cell to a one-member family sends only `i` to the index of the target,
then its functor of all the variables is the projection to the `i`-th variable followed by the
functor obtained by fixing the other variables. -/
theorem eval_comp_single_comp_multi (g : X ⟶ one D) (i : Fin X.size)
    (hg : ∀ j, g.index j = some (0 : Fin 1) → j = i) (x : X.total) :
    Pi.eval (fun j => (X.cat j : Type (w + 1))) i ⋙ single x i ⋙ multi g = multi g := by
  obtain ⟨G, -, hG⟩ := g.2 (0 : Fin 1)
  have h : multi g = Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G := hG
  have h' : Pi.eval (fun j => (X.cat j : Type (w + 1))) i ⋙ single x i ⋙
      Pi.comap (fun i => (X.cat i : Type (w + 1)))
        (Subtype.val : {j : Fin X.size // g.index j = some (0 : Fin 1)} → Fin X.size) =
          Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val :=
    Functor.pi_ext _ _ fun j => by
      obtain ⟨j, hj⟩ := j
      obtain rfl := hg j hj
      change Pi.eval (fun j => (X.cat j : Type (w + 1))) j ⋙ single x j ⋙
        Pi.eval (fun j => (X.cat j : Type (w + 1))) j = _
      rw [single_comp_eval_self]
      rfl
  rw [h]
  exact congrArg (· ⋙ G) h'

/-- The 1-cells from a family `X` to a one-member family whose index map sends `i` to the index of
the target and the other indices to the base point are the composites of the projection of `X` to
its `i`-th member with the 1-cells from the `i`-th member that send the index to the index. -/
theorem existsUnique_proj_comp_eq (i : Fin X.size) (g : X ⟶ one D)
    (hg : ∀ j, g.index j = if j = i then some (0 : Fin 1) else none) :
    ∃! h : one (X.cat i) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧ proj X i ≫ h = g := by
  have hi : g.index i = some (0 : Fin 1) := by rw [hg i, if_pos rfl]
  have hg' : ∀ j, g.index j = some (0 : Fin 1) → j = i := fun j hj => by
    by_contra h
    rw [hg j, if_neg h] at hj
    cases hj
  let x₀ : X.total := fun j => (nonempty_cat X j).some
  refine ⟨ofFunctor (single x₀ i ⋙ multi g) (rexFunctors_single_comp g hi x₀), ⟨rfl, ?_⟩, ?_⟩
  · refine hom_ext (funext fun j => ?_) (Functor.pi_ext _ _ fun j' => ?_)
    · rw [hg j]
      change (if j = i then some (0 : Fin 1) else none).bind (fun _ => some (0 : Fin 1)) = _
      split_ifs <;> rfl
    · obtain rfl : j' = (0 : Fin 1) := Subsingleton.elim _ _
      exact eval_comp_single_comp_multi g i hg' x₀
  · rintro h' ⟨hh', rfl⟩
    refine (ofFunctor_toFunctor h' hh').symm.trans ?_
    congr 1
    change toFunctor h' = single x₀ i ⋙ Pi.eval (fun j => (X.cat j : Type (w + 1))) i ⋙ toFunctor h'
    rw [← Functor.assoc, single_comp_eval_self]
    rfl

/-! ### 2-cells -/

/-- The 2-cells between two 1-cells that are given by the same index map and two families of
functors of several variables are the families of natural transformations between these functors. -/
theorem existsUnique_natTrans_ofFamily {α : Fin X.size → Option (Fin Y.size)}
    {G G' : ∀ j : Fin Y.size, (∀ i : {i : Fin X.size // α i = some j}, X.cat i.1) ⥤ Y.cat j}
    {hG : ∀ j, IsRightExactMultilinear k (G j)} {hG' : ∀ j, IsRightExactMultilinear k (G' j)}
    (η : ofFamily α G hG ⟶ ofFamily α G' hG') (j : Fin Y.size) :
    ∃! θ : G j ⟶ G' j, ∀ x : X.total, η.natTrans.app x j = θ.app fun i => x i.1 := by
  have := fun i => nonempty_cat X i
  have := essSurj_comap_val (fun i => (X.cat i : Type (w + 1))) fun i => α i = some j
  have := full_comap_val (fun i => (X.cat i : Type (w + 1))) fun i => α i = some j
  obtain ⟨θ, hθ, h⟩ := existsUnique_whiskerLeft_eq
    (Pi.comap (fun i => (X.cat i : Type (w + 1))) (Subtype.val : {i // α i = some j} → Fin X.size))
    (G := G j) (G' := G' j) (Functor.whiskerRight η.natTrans (Pi.eval _ j))
  exact ⟨θ, fun x => (NatTrans.congr_app hθ x).symm,
    fun θ' h' => h θ' (NatTrans.ext (funext fun x => (h' x).symm))⟩

/-- The 2-cells between two 1-cells to a one-member family with the same index map are the natural
transformations between their functors of all the variables. -/
def multiEquiv (f g : X ⟶ one D) (h : f.index = g.index) : (f ⟶ g) ≃ (multi f ⟶ multi g) where
  toFun η := Functor.whiskerRight η.natTrans _
  invFun θ := ⟨NatTrans.pi' fun j => match j with | 0 => θ, h⟩
  left_inv η := hom₂_ext (NatTrans.ext (funext fun x => funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl))
  right_inv _ := rfl

/-- The 2-cells between two 1-cells to a one-member family with the same index map are the natural
transformations between their functors of all the variables, restricted along a full and essentially
surjective functor. -/
theorem existsUnique_whiskerLeft_multi_eq {E : Type*} [Category E] (P : E ⥤ X.total) [P.Full]
    [P.EssSurj] {f g : X ⟶ one D} (h : f.index = g.index) (θ : P ⋙ multi f ⟶ P ⋙ multi g) :
    ∃! η : f ⟶ g, ∀ e, η.natTrans.app (P.obj e) (0 : Fin 1) = θ.app e := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_whiskerLeft_eq P θ
  refine ⟨(multiEquiv f g h).symm η, fun e => NatTrans.congr_app hη e, fun η' hη' => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact huniq _ (NatTrans.ext (funext hη'))

/-- The 2-cells between two 1-cells from the empty family to a one-member family are the morphisms
between their objects. -/
theorem existsUnique_toObj (f g : empty k ⟶ one D) (a : toObj f ⟶ toObj g) :
    ∃! η : f ⟶ g, η.natTrans.app (fun i => i.elim0) (0 : Fin 1) = a := by
  let P : Discrete PUnit.{1} ⥤ (empty k).total := (Functor.const _).obj fun i => i.elim0
  have : P.Full := ⟨fun {x y} _ => ⟨eqToHom (Subsingleton.elim x y), funext fun i => i.elim0⟩⟩
  have : P.EssSurj := Functor.essSurj_of_surj fun _ => ⟨⟨⟨⟩⟩, funext fun i => i.elim0⟩
  obtain ⟨η, hη, huniq⟩ := existsUnique_whiskerLeft_multi_eq P (f := f) (g := g)
    (funext fun i => i.elim0)
    { app := fun _ => a
      naturality := fun x y b => by
        obtain rfl : x = y := Subsingleton.elim _ _
        obtain rfl : b = 𝟙 _ := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp a).trans (Category.comp_id a).symm }
  exact ⟨η, hη ⟨⟨⟩⟩, fun η' h' => huniq η' fun _ => h'⟩

/-- The 2-cells between two 1-cells between one-member families with the same index map are the
natural transformations between their functors. -/
theorem existsUnique_toFunctor {f g : one C ⟶ one D} (h : f.index = g.index)
    (θ : toFunctor f ⟶ toFunctor g) :
    ∃! η : f ⟶ g, ∀ c : C, η.natTrans.app (fun _ => c) (0 : Fin 1) = θ.app c := by
  let P : C ⥤ (one C).total := Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))
  have : P.Full := ⟨fun {x y} a => ⟨a (0 : Fin 1), funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    rfl⟩⟩
  have : P.EssSurj := Functor.essSurj_of_surj fun x => ⟨x (0 : Fin 1), funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    rfl⟩
  exact existsUnique_whiskerLeft_multi_eq P h θ

/-- The 2-cells between two 1-cells from a family of two categories to a one-member family with the
same index map are the natural transformations between their functors of two variables. -/
theorem existsUnique_toBifunctor {f g : pair A B ⟶ one D} (h : f.index = g.index)
    (θ : toBifunctor f ⟶ toBifunctor g) :
    ∃! η : f ⟶ g, ∀ (a : A) (b : B),
      η.natTrans.app ((pairFunctor A B).obj (a, b)) (0 : Fin 1) = (θ.app a).app b := by
  have : (pairFunctor A B).Full :=
    ⟨fun {x y} a => ⟨(a (0 : Fin 2), a (1 : Fin 2)), funext fun j => by fin_cases j <;> rfl⟩⟩
  have : (pairFunctor A B).EssSurj := Functor.essSurj_of_surj fun x =>
    ⟨(x (0 : Fin 2), x (1 : Fin 2)), funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨η, hη, huniq⟩ := existsUnique_whiskerLeft_multi_eq (pairFunctor A B) h
    (Functor.currying.inverse.preimage θ)
  have hθ : ∀ (a : A) (b : B), (Functor.currying.inverse.preimage θ).app (a, b) = (θ.app a).app b :=
    fun a b => NatTrans.congr_app (NatTrans.congr_app (Functor.currying.inverse.map_preimage θ) a) b
  exact ⟨η, fun a b => (hη (a, b)).trans (hθ a b), fun η' h' => huniq η' fun e =>
    (h' e.1 e.2).trans (hθ e.1 e.2).symm⟩

end Hom

end RexOp

end ComparisonTheorems.TCPresentation
