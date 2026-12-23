import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# Pullback squares of a cube

If two opposite squares of a cube in a quasicategory and one of the other squares are pullback
squares, so is the square opposite to the third one.

## Main results

* `ComplementaryLemmas.isPullbackMap_outer`: pasting of pullback squares.
* `ComplementaryLemmas.isPullbackMap_cubeSide`: three pullback squares of a cube give a fourth.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The map `z` of the square is a pullback square. -/
abbrev IsPullbackMap (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop :=
  IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)

/-- **Pasting**: if the two small squares are pullback squares, so is the outer square. -/
theorem isPullbackMap_outer [Quasicategory X] {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hl : IsPullbackMap (stdSimplex.δ 2 ▷ Δ[1] ≫ D))
    (hr : IsPullbackMap (stdSimplex.δ 0 ▷ Δ[1] ≫ D)) :
    IsPullbackMap (stdSimplex.δ 1 ▷ Δ[1] ≫ D) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  let D' : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ X.op :=
    lift (fst _ _ ≫ (stdSimplexOpIso 2).inv) (snd _ _ ≫ intervalReverse) ≫ opPair _ _ ≫
      opFunctor.map D
  have hD : ∀ i : Fin 3, stdSimplex.δ i ▷ (Δ[1] : SSet.{u}) ≫ D' =
      squareTransposition ≫ opSquare (stdSimplex.δ i.rev ▷ (Δ[1] : SSet.{u}) ≫ D) := fun i => by
    ext d x
    refine congrArg (fun v => opObjEquiv.symm (D.app _ v)) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun l => Fin.rev_succAbove _ _
  unfold IsPullbackMap at hl hr ⊢
  rw [isPullbackSquare_iff_opSquare, ← isPushoutSquare_transposition_iff] at hl hr ⊢
  rw [show (2 : Fin 3) = (0 : Fin 3).rev from rfl, ← hD] at hl
  rw [show (0 : Fin 3) = (2 : Fin 3).rev from rfl, ← hD] at hr
  rw [show (1 : Fin 3) = (1 : Fin 3).rev from rfl, ← hD]
  exact isPushoutSquare_outer hr hl

/-- The sides of the cube in the first direction. -/
noncomputable def cubeSide (ε : Fin 2) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (const (stdSimplex.obj₀Equiv.symm ε)) (snd _ _)) (fst _ _)

/-- A path in the first and the last direction of the cube, times the second direction. -/
noncomputable def cubePath (i j : Fin 2) :
    (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ stdSimplex.σ i) (snd _ _)) (fst _ _ ≫ stdSimplex.σ j)

/-- The faces of a path, read on coordinates. -/
theorem δ_cubePath (i j : Fin 2) (k : Fin 3)
    {φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]}
    (h₁ : ∀ d x l, stdSimplex.asOrderHom (φ.app d x).1.1 l =
      i.predAbove (k.succAbove (stdSimplex.asOrderHom x.1 l)))
    (h₂ : ∀ d x, (φ.app d x).1.2 = x.2)
    (h₃ : ∀ d x l, stdSimplex.asOrderHom (φ.app d x).2 l =
      j.predAbove (k.succAbove (stdSimplex.asOrderHom x.1 l))) :
    stdSimplex.δ k ▷ Δ[1] ≫ cubePath i j = φ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (Prod.ext ?_ (h₂ d x).symm) ?_ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  exacts [(h₁ d x l).symm, (h₃ d x l).symm]

/-- The faces of the two paths; they have the same outer square. -/
theorem cubePath_faces : stdSimplex.δ 2 ▷ Δ[1] ≫ cubePath.{u} 1 0 = ι₀ ∧
    stdSimplex.δ 0 ▷ Δ[1] ≫ cubePath.{u} 1 0 = cubeSide 1 ∧
    stdSimplex.δ 2 ▷ Δ[1] ≫ cubePath.{u} 0 1 = cubeSide 0 ∧
    stdSimplex.δ 0 ▷ Δ[1] ≫ cubePath.{u} 0 1 = ι₁ ∧
    stdSimplex.δ 1 ▷ Δ[1] ≫ cubePath.{u} 0 1 = stdSimplex.δ 1 ▷ Δ[1] ≫ cubePath.{u} 1 0 := by
  have k₁ : ∀ a : Fin 2, a = Fin.predAbove (1 : Fin 2) (Fin.succAbove 2 a) ∧
    0 = Fin.predAbove (0 : Fin 2) (Fin.succAbove 2 a) ∧
    1 = Fin.predAbove (1 : Fin 2) (Fin.succAbove 0 a) ∧
    a = Fin.predAbove (0 : Fin 2) (Fin.succAbove 0 a) ∧
    Fin.predAbove (1 : Fin 2) (Fin.succAbove 1 a) =
      Fin.predAbove (0 : Fin 2) (Fin.succAbove 1 a) := by
    decide
  refine ⟨δ_cubePath _ _ _ (fun d x l => (k₁ _).1) (fun _ _ => rfl) fun d x l => (k₁ _).2.1,
    δ_cubePath _ _ _ (fun d x l => (k₁ _).2.2.1) (fun _ _ => rfl) fun d x l => (k₁ _).2.2.2.1,
    δ_cubePath _ _ _ (fun d x l => (k₁ _).2.1) (fun _ _ => rfl) fun d x l => (k₁ _).1,
    δ_cubePath _ _ _ (fun d x l => (k₁ _).2.2.2.1) (fun _ _ => rfl) fun d x l => (k₁ _).2.2.1,
    δ_cubePath _ _ _ (fun d x l => (k₁ _).2.2.2.2) (fun _ _ => rfl)
      fun d x l => (k₁ _).2.2.2.2.symm⟩

/-- **Three pullback squares of a cube give a fourth.** -/
theorem isPullbackMap_cubeSide [Quasicategory X] {W : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X}
    (h₀ : IsPullbackMap (ι₀ ≫ W)) (h₁ : IsPullbackMap (ι₁ ≫ W))
    (hs : IsPullbackMap (cubeSide 1 ≫ W)) : IsPullbackMap (cubeSide 0 ≫ W) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := cubePath_faces.{u}
  rw [← e₁, Category.assoc] at h₀
  rw [← e₂, Category.assoc] at hs
  rw [← e₄, Category.assoc] at h₁
  have ho := isPullbackMap_outer h₀ hs
  rw [← Category.assoc, ← e₅, Category.assoc] at ho
  rw [← e₃, Category.assoc]
  exact isPullbackSquare_left h₁ ho

end ComplementaryLemmas
