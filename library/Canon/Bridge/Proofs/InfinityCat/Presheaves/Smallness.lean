import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Few simplices with prescribed vertices

In the coherent nerve of Kan complexes the simplices with prescribed vertices form a small set,
and this passes to maps out of a small simplicial set.  So in a category of presheaves on a small
infinity-category the slices over a vertex on a small set of vertices are small simplicial sets:
a presheaf is a colimit of a small diagram of representables.

See more: Lurie, *Higher topos theory*, Definition 5.1.0.1 and Lemma 5.1.5.3.

## Main definitions

* `InfinityCat.HasSmallSimplices`: the simplices with prescribed vertices form small sets.

## Main results

* `InfinityCat.hasSmallSimplices_presheaves`
* `InfinityCat.HasSmallSimplices.small_slice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open Canon.RelativeExtension (slice)

universe w v u

noncomputable section

namespace InfinityCat

/-- For every family of vertices, the simplices with these vertices form a small set. -/
def HasSmallSimplices (X : SSet.{u}) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (v : Fin (n.unop.len + 1) → X _⦋0⦌),
    Small.{w} {σ : X.obj n //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = v i}

/-- In a simplicial nerve the simplices with prescribed vertices are given by maps between fixed
mapping spaces, so there are few of them. -/
theorem hasSmallSimplices_simplicialNerve (C : Type u) [Category.{w} C] [SimplicialCategory C] :
    HasSmallSimplices.{w} (SimplicialNerve C) := by
  intro n v
  let o : SimplicialThickening (ULift.{w} (Fin (n.unop.len + 1))) → C := fun i ↦
    (v i.as.down).obj ⟨⟨0⟩⟩
  have ho : ∀ (σ : {σ : (SimplicialNerve C).obj n //
      ∀ i, (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = v i}) i,
      σ.1.obj i = o i := fun σ i ↦
    congrArg (fun z : (SimplicialNerve C) _⦋0⦌ ↦ z.obj ⟨⟨0⟩⟩) (σ.2 i.as.down)
  refine small_of_injective (β := ∀ i j : SimplicialThickening (ULift.{w} (Fin (n.unop.len + 1))),
      EnrichedCategory.Hom (V := SSet.{w}) i j ⟶ EnrichedCategory.Hom (V := SSet.{w}) (o i) (o j))
    (f := fun σ i j ↦ σ.1.map i j ≫ eqToHom (by rw [ho σ i, ho σ j])) fun σ τ h ↦ ?_
  refine Subtype.ext (EnrichedFunctor.ext _ (fun i ↦ (ho σ i).trans (ho τ i).symm) fun i j ↦ ?_)
  have hij := congrFun (congrFun h i) j
  replace hij := congrArg
    (· ≫ eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{w})) (ho τ i).symm (ho τ j).symm)) hij
  simpa using hij

/-- If `K` is small, maps out of `K` keep the property that prescribed vertices leave few
simplices. -/
theorem HasSmallSimplices.ihom {X : SSet.{u}} (hX : HasSmallSimplices.{w} X) (K : SSet.{u})
    [∀ n, Small.{w} (K.obj n)] : HasSmallSimplices.{w} ((ihom K).obj X) := by
  intro n v
  obtain ⟨n⟩ := n
  -- the vertices of the value at a simplex of `K ⊗ Δ[n]`
  let e : ∀ m : SimplexCategoryᵒᵖ, (K ⊗ SSet.stdSimplex.obj n).obj m →
      Fin (m.unop.len + 1) → X _⦋0⦌ := fun m x j ↦
    (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (v (SSet.stdSimplex.asOrderHom x.2 j)))).app _
      (K.map (SimplexCategory.const ⦋0⦌ m.unop j).op x.1, SSet.stdSimplex.obj₀Equiv.symm 0)
  have : ∀ m, Small.{w} ((K ⊗ SSet.stdSimplex.obj n).obj m) := fun m ↦ by
    have : Small.{w} ((SSet.stdSimplex.{u}.obj n).obj m) := small_map SSet.stdSimplex.objEquiv
    exact small_prod (α := K.obj m) (β := (SSet.stdSimplex.{u}.obj n).obj m)
  have : ∀ m x, Small.{w} {y : X.obj m //
      ∀ j, X.map (SimplexCategory.const ⦋0⦌ m.unop j).op y = e m x j} := fun m x ↦ hX m (e m x)
  refine small_of_injective (β := ∀ m x, {y : X.obj m //
      ∀ j, X.map (SimplexCategory.const ⦋0⦌ m.unop j).op y = e m x j})
    (f := fun σ m x ↦ ⟨(MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ.1)).app m x,
      fun j ↦ ?_⟩) fun σ τ h ↦ ?_
  · dsimp only [e]
    rw [← σ.2, ← SSet.yonedaEquiv_symm_naturality_left, MonoidalClosed.uncurry_natural_left,
      ← NatTrans.naturality_apply]
    refine congrArg ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ.1)).app _)
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k ↦ ?_))
    rfl
  · refine Subtype.ext (SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_))
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      congrArg Subtype.val (congrFun (congrFun h m) x)

/-- In presheaves of spaces on a small simplicial set, prescribed vertices leave few simplices. -/
theorem hasSmallSimplices_presheaves (C : SSet.{u + 1}) [∀ n, Small.{u} (C.obj n)] :
    HasSmallSimplices.{u} (SSet.presheaves.{u} C) := by
  have : ∀ n, Small.{u} (C.op.obj n) := fun n ↦ inferInstanceAs (Small.{u} (C.obj _))
  exact (hasSmallSimplices_simplicialNerve _).ihom C.op

/-- The full part on a small set of vertices is small. -/
theorem HasSmallSimplices.small_fullSubcomplex {X : SSet.{u}} (hX : HasSmallSimplices.{w} X)
    (P : X _⦋0⦌ → Prop) [Small.{w} {x // P x}] (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((X.fullSubcomplex_o P : SSet.{u}).obj n) := by
  have : ∀ v : Fin (n.unop.len + 1) → {x // P x}, Small.{w} {σ : X.obj n //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = (v i).1} := fun v ↦ hX n _
  refine small_of_injective (β := Σ v : Fin (n.unop.len + 1) → {x // P x}, {σ : X.obj n //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = (v i).1})
    (f := fun σ ↦ ⟨fun i ↦ ⟨_, σ.2 i⟩, σ.1, fun _ ↦ rfl⟩) fun σ τ h ↦ ?_
  exact Subtype.ext (congrArg (fun z : Σ v : Fin (n.unop.len + 1) → {x // P x}, {σ : X.obj n //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = (v i).1} ↦ z.2.1) h)

/-- The slice over a vertex on a small set of vertices is small. -/
theorem HasSmallSimplices.small_slice {X : SSet.{u}} (hX : HasSmallSimplices.{w} X)
    (P : X _⦋0⦌ → Prop) [Small.{w} {x // P x}] (x : X _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((slice P x : SSet.{u}).obj n) := by
  let V := fun v : Fin (n.unop.len + 1) → {x // P x} ↦
    Fin.lastCases (motive := fun _ ↦ X _⦋0⦌) x fun i ↦ (v i).1
  have : ∀ v, Small.{w} {σ : X _⦋n.unop.len + 1⦌ //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ i).op σ = V v i} := fun v ↦
    hX (op ⦋n.unop.len + 1⦌) _
  refine small_of_injective (β := Σ v, {σ : X _⦋n.unop.len + 1⦌ //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ i).op σ = V v i})
    (f := fun σ ↦ ⟨fun i ↦ ⟨_, Canon.RelativeExtension.forget_mem P σ i⟩, σ.1.1, fun i ↦ ?_⟩)
    fun σ τ h ↦ ?_
  · dsimp only [V]
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact σ.1.2
    | cast i =>
      rw [Fin.lastCases_castSucc]
      refine Eq.trans ?_ (X.map_comp_apply _ _ _)
      rfl
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : Σ v, {σ : X _⦋n.unop.len + 1⦌ //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ i).op σ = V v i} ↦ z.2.1) h))

end InfinityCat
