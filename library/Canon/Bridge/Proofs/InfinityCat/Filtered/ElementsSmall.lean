import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.Lemmas.SSet.ContractibleCompact

/-!
# The elements of a presheaf on a small category form a small simplicial set

Where prescribed vertices leave few simplices, the comma object of a vertex and a map out of a
small simplicial set is small: a simplex of it is a simplex of the base with a cylinder whose
vertices are prescribed. So the elements of a presheaf of spaces on a small simplicial set are
small, as is needed to index a colimit by them.

## Main results

* `InfinityCat.HasSmallSimplices.small_comma`: the comma object is small.
* `InfinityCat.small_elements`: the elements of a presheaf are small.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits SSet

namespace InfinityCat

/-- The comma object of a vertex and a map out of a small simplicial set is small when prescribed
vertices leave few simplices. -/
theorem HasSmallSimplices.small_comma {Y B : SSet.{u}} (hY : HasSmallSimplices.{w} Y)
    [∀ n, Small.{w} (B.obj n)] (x : Y _⦋0⦌) (F : B ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((comma (SSet.const (X := (Δ[0] : SSet.{u})) x) F).obj n) := by
  obtain ⟨⟨k⟩⟩ := n
  let W := (Δ[1] ⊗ Δ[k] : SSet.{u})
  let e : B _⦋k⦌ → ∀ m, W.obj m → Fin (m.unop.len + 1) → Y _⦋0⦌ := fun b m z j ↦
    if stdSimplex.asOrderHom z.1 j = 0 then x else
      F.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (stdSimplex.asOrderHom z.2 j)).op b)
  have hW : ∀ m, Small.{w} (W.obj m) := fun m ↦ by
    have : Small.{w} ((Δ[1] : SSet.{u}).obj m) := small_map stdSimplex.objEquiv
    have : Small.{w} ((Δ[k] : SSet.{u}).obj m) := small_map stdSimplex.objEquiv
    exact small_prod (α := (Δ[1] : SSet.{u}).obj m) (β := (Δ[k] : SSet.{u}).obj m)
  have : ∀ b m z, Small.{w} {y : Y.obj m //
      ∀ j, Y.map (SimplexCategory.const ⦋0⦌ m.unop j).op y = e b m z j} :=
    fun b m z ↦ hY m (e b m z)
  let proj := comma.toProd (SSet.const (X := (Δ[0] : SSet.{u})) x) F ≫ snd _ _
  let H := fun s : (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) F) _⦋k⦌ ↦
    uncurry (SSet.yonedaEquiv.symm s ≫ comma.toArrow _ _)
  refine small_of_injective (β := Σ b : B _⦋k⦌, ∀ m z, {y : Y.obj m //
      ∀ j, Y.map (SimplexCategory.const ⦋0⦌ m.unop j).op y = e b m z j})
    (f := fun s ↦ ⟨proj.app _ s, fun m z ↦ ⟨(H s).app m z, fun j ↦ ?_⟩⟩) fun s s' h ↦ ?_
  · obtain ⟨h₀, h₁⟩ := comma_ends (SSet.const (X := (Δ[0] : SSet.{u})) x) F (SSet.yonedaEquiv.symm s)
    rw [← NatTrans.naturality_apply]
    let v : (Δ[k] : SSet.{u}) _⦋0⦌ :=
      stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom z.2 j)
    have hz : W.map (SimplexCategory.const ⦋0⦌ m.unop j).op z =
        (stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom z.1 j), v) :=
      Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ rfl) (SSet.stdSimplex.ext _ _ fun i ↦ rfl)
    rw [hz]
    dsimp only [e]
    split_ifs with ht
    · rw [ht]
      refine (congrArg (fun φ : (Δ[k] : SSet.{u}) ⟶ Y ↦ φ.app _ v) h₀).trans ?_
      exact congrArg (fun φ : (Δ[k] : SSet.{u}) ⟶ Y ↦ φ.app _ v)
        (show SSet.yonedaEquiv.symm s ≫ comma.toProd _ _ ≫ fst _ _ ≫ SSet.const x = SSet.const x by
          simp only [comp_const])
        |>.trans (InfinityCat.const_app_vertex x v)
    · have ht : stdSimplex.asOrderHom z.1 j = 1 := (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left ht
      rw [ht]
      refine (congrArg (fun φ : (Δ[k] : SSet.{u}) ⟶ Y ↦ φ.app _ v) h₁).trans ?_
      refine congrArg (F.app _) ?_
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[k] : SSet.{u}) ⟶ B ↦ φ.app _ v)
        (show SSet.yonedaEquiv.symm s ≫ proj = SSet.yonedaEquiv.symm (proj.app _ s) from
          SSet.yonedaEquiv.injective (by simp)))
      rfl
  · apply SSet.yonedaEquiv.symm.injective
    have hb : proj.app _ s = proj.app _ s' := congrArg Sigma.fst h
    have hH : ∀ m z, (H s).app m z = (H s').app m z := fun m z ↦
      congrArg (fun t : Σ b : B _⦋k⦌, ∀ m z, {y : Y.obj m //
        ∀ j, Y.map (SimplexCategory.const ⦋0⦌ m.unop j).op y = e b m z j} ↦ (t.2 m z).1) h
    refine pullback.hom_ext (uncurry_injective (SSet.hom_ext fun m ↦
      ConcreteCategory.hom_ext _ _ (hH m))) (CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    change (SSet.yonedaEquiv.symm s ≫ comma.toProd _ _) ≫ snd _ _ =
      (SSet.yonedaEquiv.symm s' ≫ comma.toProd _ _) ≫ snd _ _
    rw [Category.assoc, Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hb

/-- The elements of a presheaf on a small simplicial set are small. -/
theorem small_elements {C : SSet.{u + 1}} [∀ n, Small.{u} (C.obj n)]
    (X : (presheaves.{u} C) _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((presheaves.elements X).obj n) := by
  have : ∀ n, Small.{u} (C.op.obj n) := fun n ↦ inferInstanceAs (Small.{u} (C.obj _))
  exact (hasSmallSimplices_simplicialNerve _).small_comma _ _ n

/-- The opposite of the elements of a presheaf on a small simplicial set is small. -/
theorem small_elements_op {C : SSet.{u + 1}} [∀ n, Small.{u} (C.obj n)]
    (X : (presheaves.{u} C) _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((presheaves.elements X).op.obj n) :=
  small_elements X _

end InfinityCat
