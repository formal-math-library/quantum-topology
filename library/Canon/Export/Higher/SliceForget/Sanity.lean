import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.Export.Higher.SliceForget
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Tests for the projection from the slice over a vertex

* `forget_app_eq_δ_last`: an `n`-simplex, an `(n + 1)`-simplex ending at the vertex, goes to its
  face opposite to the last vertex; `forget_vertex`: an object goes to the source of its edge.
* `exists_forget_eq_iff`: the vertices in the image are those with an edge to the vertex; the
  vertex itself is one, and the final vertex of `Δ[1]` is not one over the initial vertex.
* `exists_forget_eq_nerve_iff`: in a nerve the image is the objects with an arrow to the vertex.
-/

namespace Export.SliceForgetSanity

open CategoryTheory MonoidalCategory Simplicial Opposite SSet.JoinSliceSanity
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl)

universe u

variable {C : SSet.{u}} (x : C _⦋0⦌)

/-- An `n`-simplex of the slice goes to the face of its cone opposite to the cone point. -/
theorem forget_app_eq_δ_last (n : ℕ) (v : (SSet.sliceOverVertex x) _⦋n⦌) :
    (sliceOverVertexForget x).app (op ⦋n⦌) v =
      C.δ (Fin.last (n + 1)) (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋n + 1⦌) := by
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have hσ : (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj (Δ[0] : SSet.{u}))).map g pt0 =
      Limits.Types.terminalIso.inv PUnit.unit :=
    Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  have key : (ρ_ (inclusion.obj ⦋n⦌)).inv ≫
      inclusion.obj ⦋n⦌ ◁ WithInitial.starInitial.to (WithInitial.of ⦋0⦌) =
      (inclusion.map (SimplexCategory.δ (Fin.last (n + 1))) :
        inclusion.obj ⦋n⦌ ⟶ inclusion.obj ⦋n⦌ ⊗ WithInitial.of ⦋0⦌) := by
    change (inl (WithInitial.of ⦋n⦌) (WithInitial.of ⦋0⦌) : ⦋n⦌ ⟶ ⦋n + 1⦌) =
      SimplexCategory.δ (Fin.last (n + 1))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    exact Fin.ext (congrArg Fin.val (Fin.succAbove_last_apply i)).symm
  refine (congrArg (C'.map (ρ_ (inclusion.obj ⦋n⦌)).inv.op)
    ((congrArg _ hσ.symm).trans (NatTrans.naturality_apply v.1 g pt0))).trans ?_
  let y : C'.obj (op (inclusion.obj ⦋n⦌ ⊗ WithInitial.of ⦋0⦌)) :=
    v.1.app (op (WithInitial.of ⦋0⦌)) pt0
  change C'.map _ (C'.map
    (inclusion.obj ⦋n⦌ ◁ WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op y) = _
  refine ((Functor.map_comp_apply C' _ _ _).symm.trans ?_)
  exact congrArg (fun φ ↦ C'.map φ.op y) key

/-- An object of the slice goes to the source of its edge. -/
theorem forget_vertex (v : (SSet.sliceOverVertex x) _⦋0⦌) :
    (sliceOverVertexForget x).app (op ⦋0⦌) v =
      C.δ 1 (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) :=
  forget_app_eq_δ_last x 0 v

/-- A vertex is in the image exactly when an edge leads from it to `x`. -/
theorem exists_forget_eq_iff (y : C _⦋0⦌) :
    (∃ v, (sliceOverVertexForget x).app (op ⦋0⦌) v = y) ↔
      ∃ e : C _⦋1⦌, C.δ 1 e = y ∧ C.δ 0 e = x := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (forget_vertex x v).symm, (SSet.sliceOverVertex_vertex_iff x _).1 ⟨v, rfl⟩⟩
  · rintro ⟨e, rfl, he⟩
    obtain ⟨v, rfl⟩ := (SSet.sliceOverVertex_vertex_iff x e).2 he
    exact ⟨v, forget_vertex x v⟩

/-- The vertex `x` itself is in the image. -/
theorem exists_forget_eq_self : ∃ v, (sliceOverVertexForget x).app (op ⦋0⦌) v = x := by
  refine (exists_forget_eq_iff x x).2 ⟨C.σ 0 x, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (C.δ_comp_σ_succ (i := 0)) x
  · exact ConcreteCategory.congr_hom (C.δ_comp_σ_self (i := 0)) x

/-- In the nerve of a category an object is in the image exactly when it has an arrow to `x`. -/
theorem exists_forget_eq_nerve_iff (D : Type u) [Category.{u} D] (a b : D) :
    (∃ v, (sliceOverVertexForget (C := nerve D) (ComposableArrows.mk₀ b)).app (op ⦋0⦌) v =
      ComposableArrows.mk₀ a) ↔ Nonempty (a ⟶ b) := by
  refine (exists_forget_eq_iff _ _).trans ?_
  refine ⟨fun ⟨e, h₁, h₀⟩ ↦ ?_, fun ⟨φ⟩ ↦
    ⟨ComposableArrows.mk₁ φ, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩⟩
  obtain ⟨p, q, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : p = a := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) h₁
  obtain rfl : q = b := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) h₀
  exact ⟨φ⟩

/-- Over the initial vertex of `Δ[1]` the final vertex is not in the image. -/
theorem not_exists_forget_eq_stdSimplex_one :
    ¬ ∃ v, (sliceOverVertexForget (SSet.stdSimplex.obj₀Equiv.symm 0 :
      (Δ[1] : SSet.{u}) _⦋0⦌)).app (op ⦋0⦌) v = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  rw [exists_forget_eq_iff]
  rintro ⟨e, h₁, h₀⟩
  have h := (SSet.stdSimplex.asOrderHom e).monotone (Fin.zero_le 1)
  have h10 : (1 : Fin 2) ≤ 0 :=
    ((congrArg SSet.stdSimplex.obj₀Equiv h₁).trans (Equiv.apply_symm_apply _ _)).symm.le.trans
      (h.trans ((congrArg SSet.stdSimplex.obj₀Equiv h₀).trans (Equiv.apply_symm_apply _ _)).le)
  exact absurd h10 (by decide)

end Export.SliceForgetSanity
