/-
The completion of the 2-fold simplicial space of an invertible 2-cell.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ColumnCompletion
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.PreorderNerve

/-!
# The completion of the 2-category with an invertible 2-cell

Let `C` be the 2-category with two objects `x`, `y`, two 1-morphisms `f, g : x ⟶ y` beside the
identities and one invertible 2-cell `f ⟹ g`.  Its 2-fold Segal space is not complete, and its
completion is the category `[1] = {x < y}`, in which `f` and `g` are one 1-morphism, as a 2-category
without 2-cells but the identities.

## Main definitions

* `CategoryTheory.NFoldSimplicialObject.nerveFirst`: the nerve of a preorder as a 2-fold simplicial
  space.
* `CategoryTheory.NFoldSimplicialObject.twoCellMap`: the map from the 2-fold simplicial space of `C`
  to that of `[1]`.

## Main statements

* `CategoryTheory.NFoldSimplicialObject.isCompleteSegalSpace_nerveFirst`
* `CategoryTheory.NFoldSimplicialObject.bijective_twoCellMap_comp`
-/

universe u

open Opposite Simplicial SimplexCategory

namespace CategoryTheory.NFoldSimplicialObject

open SimplicialDiagram CategoryTheory.SimplicialObject
  CategoryTheory.SimplicialObject.preorderNerveSpace

/-! ### Partial orders as (∞,2)-categories -/

/-- The nerve of a preorder, with discrete levels, as a 2-fold simplicial space that is constant in
the second direction. -/
abbrev nerveFirst (P : Type u) [Preorder P] : NFoldSimplicialObject 2 DeltaGenerated.{u} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerve P ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- A level of the nerve of a preorder, as a constant simplicial space, is a complete Segal
space. -/
theorem isCompleteSegalSpace_const_comp (P : Type u) [Preorder P] (c : SimplexCategoryᵒᵖ) :
    SimplicialObject.IsCompleteSegalSpace ((Functor.const _).obj c ⋙ preorderNerveSpace P) := by
  let X : SimplicialObject TopCat.{u} := (Functor.const _).obj c ⋙ preorderNerveSpace P
  have h : ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : X.obj k), X.map θ x = x := fun θ x =>
    congrArg (fun f => f.hom x) ((preorderNerveSpace P).map_id c)
  refine ⟨isSegalSpace_of_forall_joined_eq X discreteSpace.eq_of_joined discreteSpace.eq_of_joined
    (fun n s t hst => ?_) fun n e he => ⟨e 0, fun i => ?_⟩,
    isComplete_of_forall_joined_eq (X := X) discreteSpace.eq_of_joined fun f _ =>
      ⟨X.δ 0 f, (h (SimplexCategory.σ 0).op _).trans (h _ f)⟩⟩
  · have := hst 0
    rwa [h, h] at this
  · rw [h]
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact ih.trans ((h (SimplexCategory.δ 0).op _).symm.trans ((he i).trans (h _ _)))

/-- The nerve of a partial order, constant in the second direction, is an (∞,2)-category. -/
theorem isCompleteSegalSpace_nerveFirst (P : Type u) [PartialOrder P] :
    IsCompleteSegalSpace (nerveFirst P) := by
  have h : ∀ F : Fin 2 → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ,
      (F 0 = 𝟭 _ ∨ ∃ c, F 0 = (Functor.const _).obj c) → SimplicialObject.IsCompleteSegalSpace
        (Functor.pi' F ⋙ nerveFirst P ⋙ DeltaGenerated.deltaGeneratedToTop) := fun F hF => by
    change SimplicialObject.IsCompleteSegalSpace (F 0 ⋙ preorderNerveSpace P)
    obtain h | ⟨c, h⟩ := hF
    · rw [h]
      exact ⟨isSegalSpace_preorderNerveSpace,
        isComplete_preorderNerveSpace_iff.2 fun _ _ => le_antisymm⟩
    · rw [h]
      exact isCompleteSegalSpace_const_comp P c
  have h' : ∀ (F : Fin 2 → (Fin 2 → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ) (c : SimplexCategoryᵒᵖ),
      F 0 = (Functor.const _).obj c → ∀ {k l} (θ : k ⟶ l), DeltaGenerated.weakHomotopyEquivalences
        ((Functor.pi' F ⋙ nerveFirst P).map θ) := fun F c hF k l θ => by
    change DeltaGenerated.weakHomotopyEquivalences
      ((F 0 ⋙ nerve P ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated).map θ)
    rw [hF]
    exact (Functor.map_id (nerve P ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) c).symm ▸
      ConstPlumbing.weakHomotopyEquivalences_id _
  refine ⟨⟨fun p k => (h _ ?_).1, fun p k l => ?_⟩, fun p k => (h _ ?_).2⟩ <;> fin_cases p
  exacts [.inl (by rfl), .inr ⟨k 0, by rfl⟩, h' _ (op ⦋0⦌) (by rfl) _, h' _ (k 0) (by rfl) _,
    .inl (by rfl), .inr ⟨k 0, by rfl⟩]

/-! ### The completion of the 2-fold simplicial space of `C` -/

namespace TwoCellSimplex

variable {a b : ℕ}

/-- A simplex of the 2-fold simplicial set of `C` with the 1-morphism `f` put before its chain of
2-cells. -/
def cons (z : TwoCellSimplex a b) : TwoCellSimplex a (b + 1) :=
  ⟨(z.1.1, Fin.cons false z.1.2), fun h => by
    rw [z.2 h]
    exact funext (Fin.cases rfl fun _ => rfl)⟩

/-- Putting `f` before a chain of 2-cells commutes with maps that keep the new vertex. -/
theorem pull_cons {a' b' : ℕ} (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : ⦋b'⦌ ⟶ ⦋b⦌)
    (z : TwoCellSimplex a b) :
    pull φ (consVertex.map ψ).toOrderHom z.cons = (pull φ ψ.toOrderHom z).cons := by
  refine ext rfl ?_
  by_cases h : z.1.1 (φ 0) = z.1.1 (φ (Fin.last a'))
  · exact (pull_snd_of_eq φ _ z.cons h).trans ((pull φ ψ.toOrderHom z).cons.2 h).symm
  · refine (pull_snd_of_ne φ _ z.cons h).trans (funext (Fin.cases rfl fun j => ?_))
    exact (congrFun (pull_snd_of_ne φ ψ.toOrderHom z h) j).symm

/-- All 2-cells of `C` are invertible. -/
theorem isInvertible (f : TwoCellSimplex a 1) : (twoCellColumn (op ⦋a⦌)).IsInvertible f := by
  let c : ∀ {b}, (Fin (b + 1) → Fin 2) → TwoCellSimplex a b := fun ψ =>
    ⟨(f.1.1, f.1.2 ∘ ψ), fun h => by rw [f.2 h]; rfl⟩
  have k : ∀ {b b'} (θ : Fin (b' + 1) →o Fin (b + 1)) (ψ : Fin (b + 1) → Fin 2) ψ',
      (∀ j, ψ (θ j) = ψ' j) → pull OrderHom.id θ (c ψ) = c ψ' := fun θ ψ ψ' h =>
    ext rfl ((pull_id_snd _ _).trans (funext fun j => congrArg f.1.2 (h j)))
  refine isInvertible_of_faces (X := twoCellColumn (op ⦋a⦌)) (g := c ![1, 0])
    ((k _ _ ![1] ?_).trans (k _ id ![1] ?_).symm) ((k _ _ ![0] ?_).trans (k _ id ![0] ?_).symm)
    (c ![0, 1, 0]) (c ![1, 0, 1]) (k _ _ id ?_) (k (b' := 1) _ _ _ ?_)
    ((k _ _ ![0, 0] ?_).trans ((congrArg (pull _ _) (k _ id ![0] ?_)).trans (k _ _ _ ?_)).symm)
    (k (b' := 1) _ _ _ ?_) (k _ _ id ?_)
    ((k _ _ ![1, 1] ?_).trans ((congrArg (pull _ _) (k _ id ![1] ?_)).trans (k _ _ _ ?_)).symm)
  all_goals exact fun j => by fin_cases j <;> rfl

end TwoCellSimplex

/-- The 2-fold simplicial set of `C` as a diagram with the second direction as the simplicial
one. -/
abbrev twoCellDiagram : (Fin 1 → SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ ⥤ Type :=
  Functor.pi' ![Prod.fst _ _ ⋙ Pi.eval _ 0, Prod.snd _ _] ⋙ twoCellSet

/-- The map from the 2-fold simplicial set of `C` to the nerve of `[1]`. -/
def twoCellDiagramMap : twoCellDiagram ⟶ Prod.fst _ _ ⋙ Pi.eval _ 0 ⋙ nerve (Fin 2) where
  app k := TypeCat.ofHom fun z : TwoCellSimplex (k.1 0).unop.len k.2.unop.len =>
    (z.1.1.monotone.functor : Fin ((k.1 0).unop.len + 1) ⥤ Fin 2)
  naturality _ _ _ := rfl

/-- The 1-morphism `f` put before all chains of 2-cells. -/
def twoCellDiagramCons : twoCellDiagram ⟶ SimplicialDiagram.shift ⋙ twoCellDiagram where
  app k := TypeCat.ofHom (TwoCellSimplex.cons (a := (k.1 0).unop.len) (b := k.2.unop.len))
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z =>
    (TwoCellSimplex.pull_cons (θ.1 0).unop.toOrderHom θ.2.unop z).symm

/-- The map from the 2-fold simplicial space of `C` to that of `[1]`: it forgets the 2-cells. -/
def twoCellMap : twoCell ⟶ nerveFirst (Fin 2) :=
  Functor.whiskerLeft (lastDirection 1).functor
    (Functor.whiskerRight twoCellDiagramMap (TopCat.discrete ⋙ TopCat.toDeltaGenerated))

/-- **The completion of the 2-category with an invertible 2-cell is `[1]`.** Maps in the homotopy
category from the 2-fold simplicial space of `C` to an (∞,2)-category are those from that of
`[1]`. -/
theorem bijective_twoCellMap_comp {X : NFoldSimplicialObject 2 DeltaGenerated.{0}}
    (hX : IsCompleteSegalSpace X) :
    Function.Bijective fun g : (levelwiseWeakEquivalences 2).Q.obj (nerveFirst (Fin 2)) ⟶
        (levelwiseWeakEquivalences 2).Q.obj X =>
      (levelwiseWeakEquivalences 2).Q.map twoCellMap ≫ g := by
  let F := TopCat.discrete.{0} ⋙ TopCat.toDeltaGenerated
  let t : Prod.fst _ _ ⋙ Pi.eval _ 0 ⋙ nerve (Fin 2) ⟶ toZero ⋙ twoCellDiagram :=
    { app k := TypeCat.ofHom fun ρ : Fin ((k.1 0).unop.len + 1) ⥤ Fin 2 =>
        (⟨(⟨ρ.obj, ρ.monotone⟩, fun _ => false), fun _ => rfl⟩ :
          TwoCellSimplex (k.1 0).unop.len 0)
      naturality k l θ := by
        refine ConcreteCategory.hom_ext _ _ fun _ =>
          (TwoCellSimplex.ext (a := (l.1 0).unop.len) (b := 0) ?_ ?_).symm
        · rfl
        · exact (TwoCellSimplex.pull_snd _ _ _).elim id id }
  refine bijective_comp_of_column (Functor.whiskerRight twoCellDiagramCons F) ?_
    (Functor.whiskerRight twoCellDiagramMap F) (Functor.whiskerRight t F) ?_ rfl
    (fun _ f => TwoCellSimplex.isInvertible f) hX
  all_goals
    ext k : 2
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact TwoCellSimplex.ext (a := (k.1 0).unop.len) rfl (TwoCellSimplex.pull_id_snd _ _)

end CategoryTheory.NFoldSimplicialObject
