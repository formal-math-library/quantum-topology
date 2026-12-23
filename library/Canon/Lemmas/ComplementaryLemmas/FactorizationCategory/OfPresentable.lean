import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.Lax
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Pushforward
import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.OverNerve
import Canon.Lemmas.InfinityCat.CommutativeModules.Values
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# Factorization categories from families of presentable infinity-categories

Let a map from the nerve of the finite families of finite sets to the operad of presentable
infinity-categories take a family to the family of the infinity-categories `C_S` of its members.
Its values at the empty sets are an infinity-category `V` with a symmetric tensor product, and each
`C_S` is a module over it, because the union of `S` with the empty set is `S`.  So the map is a lax
unital factorization category over `V`.

## Main definitions

* `ComplementaryLemmas.baseOfPresentable`: the infinity-category `V`.
* `ComplementaryLemmas.ofPresentable`: the lax unital factorization category, with
  `ComplementaryLemmas.toPresentable_ofPresentable`.
-/

universe w v u

open CategoryTheory InfinityCat SSet Simplicial Opposite

noncomputable section

namespace ComplementaryLemmas

namespace PointFamily

variable {P : Type u} {J J' : Type*} [Category* J] [Category* J']

/-- The sources of a diagram of semi-inert maps. -/
abbrev sources (t : J ⥤ FinPtd.SemiInertArrow.{v}) : J ⥤ FinPtd.{v} :=
  t ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc

/-- The targets of a diagram of semi-inert maps. -/
abbrev targets (t : J ⥤ FinPtd.SemiInertArrow.{v}) : J ⥤ FinPtd.{v} :=
  t ⋙ ObjectProperty.ι _ ⋙ Arrow.rightFunc

variable (x : J ⥤ PointFamily P) (t : J ⥤ FinPtd.SemiInertArrow.{v}) (h : indices x = sources t)

/-- The semi-inert maps out of the indices of the families. -/
def outOfIndices : indices x ⟶ targets t :=
  eqToHom h ≫ Functor.whiskerLeft t (Functor.whiskerLeft (ObjectProperty.ι _) Arrow.leftToRight)

/-- The map out of the indices of one family. -/
theorem outOfIndices_app (i : J) :
    (outOfIndices x t h).app i = eqToHom (Functor.congr_obj h i) ≫ (t.obj i).obj.hom :=
  congrArg (· ≫ (t.obj i).obj.hom) (eqToHom_app h i)

/-- The maps out of the indices are semi-inert. -/
theorem isSemiInert_outOfIndices (i : J) : FinPtd.IsSemiInert ((outOfIndices x t h).app i) := by
  rw [outOfIndices_app]
  exact FinPtd.IsSemiInert.eqToHom_comp _ (t.obj i).property

/-- A diagram of families, carried along a diagram of semi-inert maps out of its indices. -/
def pushAlong : J ⥤ PointFamily P :=
  push x (outOfIndices x t h) (isSemiInert_outOfIndices x t h)

/-- Diagrams of families are carried in the same way along equal maps. -/
theorem push_congr {B : J ⥤ FinPtd.{v}} {α β : indices x ⟶ B} (e : α = β)
    (hα : ∀ i, FinPtd.IsSemiInert (α.app i)) (hβ : ∀ i, FinPtd.IsSemiInert (β.app i)) :
    push x α hα = push x β hβ := by
  subst e
  rfl

/-- Restriction of the diagram commutes with carrying it along semi-inert maps. -/
theorem comp_pushAlong (g : J' ⥤ J) (h' : indices (g ⋙ x) = sources (g ⋙ t)) :
    pushAlong (g ⋙ x) (g ⋙ t) h' = g ⋙ pushAlong x t h :=
  push_congr (g ⋙ x) (β := Functor.whiskerLeft g (outOfIndices x t h)) (by
    ext i : 2
    exact (outOfIndices_app _ _ _ _).trans (outOfIndices_app x t h (g.obj i)).symm) _
    fun i => isSemiInert_outOfIndices x t h (g.obj i)

variable (P) in
/-- The pointed sets of the indices of a chain of families, in the next universe. -/
abbrev toNFinSucc : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶ NFin.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.map (toNFin P) ≫ NFin.ofULift

variable (P) in
/-- The families of empty sets over a chain of pointed sets. -/
def ofNFinSucc : NFin.{u + 1} ⟶ SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) where
  app Δ := ↾fun x => ⟨((x : ComposableArrows FinPtd.{u + 1} Δ.unop.len) ⋙
    FinPtd.changeUniverse) ⋙ empty P⟩
  naturality _ _ _ := rfl

/-- The families of empty sets have the given indices. -/
theorem ofNFinSucc_toNFinSucc : ofNFinSucc P ≫ toNFinSucc P = 𝟙 _ :=
  rfl

/-- The families of empty sets do not depend on the universe. -/
theorem ofULift_ofNFinSucc : NFin.ofULift ≫ ofNFinSucc P =
    SSet.uliftFunctor.{u + 1, u}.map (ofNFin P) :=
  rfl

variable (P) in
/-- The families carried along semi-inert maps out of their indices. -/
def pushPairs : (matchedPairs (toNFinSucc P) semiInertArrows.source : SSet.{u + 1}) ⟶
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) where
  app Δ := ↾fun p => ⟨pushAlong (p.1.1.down : ComposableArrows (PointFamily P) Δ.unop.len)
    (p.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u + 1} Δ.unop.len) p.2⟩
  naturality Δ Δ' θ := by
    ext p
    exact congrArg ULift.up (comp_pushAlong _ _ _ _ _)

/-- A chain of families is carried along null maps to families of empty sets. -/
theorem pushPairs_app_of_mem_null {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (toNFinSucc P) semiInertArrows.source : SSet.{u + 1}).obj Δ)
    (hp : p.1.2 ∈ semiInertArrows.null.obj Δ) :
    (pushPairs P).app Δ p = (ofNFinSucc P).app Δ (semiInertArrows.target.app Δ p.1.2) := by
  refine congrArg ULift.up (push_eq_empty _ _ _ fun i a b hab => ?_)
  obtain ⟨a', -, ha'⟩ := Option.bind_eq_some_iff.1
    ((congrFun (outOfIndices_app _ _ _ i) a).symm.trans hab)
  exact nomatch (hp i a').symm.trans ha'

/-- A chain of families of empty sets is carried to such a chain. -/
theorem pushPairs_app_of_eq_empty {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (toNFinSucc P) semiInertArrows.source : SSet.{u + 1}).obj Δ)
    (y : NFin.{u + 1}.obj Δ) (hp : p.1.1 = (ofNFinSucc P).app Δ y) :
    (pushPairs P).app Δ p = (ofNFinSucc P).app Δ (semiInertArrows.target.app Δ p.1.2) := by
  obtain ⟨⟨_, t⟩, h⟩ := p
  obtain rfl := hp
  exact congrArg ULift.up (push_eq_empty _ _ _ fun i a b hab => rfl)

/-- A chain of families is carried to itself along the identities. -/
theorem pushPairs_app_diagonal {Δ : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P))).obj Δ)
    (hx : (x, semiInertArrows.diagonal.app Δ ((toNFinSucc P).app Δ x)) ∈
      (matchedPairs (toNFinSucc P) semiInertArrows.source).obj Δ) :
    (pushPairs P).app Δ ⟨_, hx⟩ = x :=
  congrArg ULift.up ((push_congr _ (by
    ext i : 2
    exact outOfIndices_app _ _ _ i) _ _).trans
    (push_id (x.down : ComposableArrows (PointFamily P) Δ.unop.len)))

/-- The identity of a family adds no points. -/
theorem isUnion_id (S : PointFamily P) : Hom.IsUnion (𝟙 S) :=
  fun j _ hp => ⟨j, rfl, hp⟩

/-- Edges that add no points are carried to such edges. -/
theorem isUnionEdge_pushPairs (p : (matchedPairs (toNFinSucc P) semiInertArrows.source :
    SSet.{u + 1}) _⦋1⦌) (hp : IsUnionEdge p.1.1.down) :
    IsUnionEdge ((pushPairs P).app _ p).down :=
  isUnion_push_map _ _ (isSemiInert_outOfIndices _ _ p.2) _ hp

/-- Degenerate edges add no points. -/
theorem isUnionEdge_σ (x : (nerve (PointFamily P)) _⦋0⦌) :
    IsUnionEdge ((nerve (PointFamily P)).σ 0 x) := by
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective x
  exact isUnion_id S

end PointFamily

open PointFamily

variable {P : Type u} (G : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶
    PrLTensor.{w, u}) (hG : G ≫ PrLTensor.proj = toNFinSucc P)
  (hi : ∀ e : (nerve (PointFamily P)) _⦋1⦌, IsUnionEdge e →
    NFin.IsInertEdge ((toNFin P).app _ e) → IsCoCartesianEdge PrLTensor.proj (G.app _ ⟨e⟩))

include hG hi in
/-- The values at the families of empty sets are a commutative algebra. -/
theorem isOperadMap_ofNFinSucc :
    IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj (ofNFinSucc P ≫ G) := by
  have h : (ofNFinSucc P ≫ G) ≫ PrLTensor.proj = 𝟙 _ :=
    congrArg (ofNFinSucc P ≫ ·) hG
  refine ⟨h, fun e he => ⟨?_, ?_⟩⟩
  · rw [← NatTrans.comp_app_apply, h]
    exact he.1
  · exact hi _ (isUnionEdge_ofNFin _) he.1

/-- The presentable infinity-category with a symmetric tensor product at the empty set. -/
def baseOfPresentable : PresentableBase.{w, u} :=
  algebraOfOperadMap (isOperadMap_ofNFinSucc G hG hi)

include hi in
/-- For one family, arrows of semi-inert maps with inert targets go to coCartesian edges. -/
theorem isCoCartesianEdge_pushPairs (x) (p : (matchedPairs (toNFinSucc P) semiInertArrows.source :
    SSet.{u + 1}) _⦋1⦌)
    (hx : p.1.1 = (SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P))).σ 0 x)
    (hp : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2)) :
    IsCoCartesianEdge PrLTensor.proj (G.app _ ((pushPairs P).app _ p)) :=
  hi _ (isUnionEdge_pushPairs p (by
    rw [hx]
    exact isUnionEdge_σ _)) hp

/-- The infinity-categories of the members of the families, as modules over that of the empty
set. -/
def modulesOfPresentable : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶
    (commutativeModulesOver PrLTensor.proj (baseOfPresentable G hG hi) : SSet.{u + 1}) :=
  commutativeModules.insertion (k := toNFinSucc P) (pushPairs P) (ofNFinSucc P) G
    (congrArg (pushPairs P ≫ ·) hG)
    (fun Δ p hp => congrArg (G.app Δ) (pushPairs_app_of_mem_null p hp))
    (isCoCartesianEdge_pushPairs G hi) (isOperadMap_ofNFinSucc G hG hi)

/-- **Factorization categories from families of presentable infinity-categories**: a map over the
pointed sets that carries the inert morphisms that add no points to coCartesian edges is a lax
unital factorization category over its value at the empty set. -/
def ofPresentable : LaxFactorizationCategory P (baseOfPresentable G hG hi) where
  toMap := modulesOfPresentable G hG hi
  toMap_proj := commutativeModules.insertion_proj _ _ _ _ _ _ _
  isCoCartesianEdge_of_isInert e he he' := by
    have := PrLTensor.innerFibration_proj.{w, u}
    refine commutativeModules.isCoCartesianEdge_ofValues (k := toNFinSucc P)
      (isOperadMap_ofNFinSucc G hG hi) (pushPairs P ≫ G) (congrArg (pushPairs P ≫ ·) hG)
      (fun Δ p hp => congrArg (G.app Δ) (pushPairs_app_of_mem_null p hp))
      (isCoCartesianEdge_pushPairs G hi) ⟨e⟩ he' fun t ht ⟨T, hT⟩ => ?_
    refine hi _ (isUnionEdge_pushPairs ⟨(⟨e⟩, t), ht⟩ he) ?_
    change NFin.IsInertEdge (semiInertArrows.target.app _ t)
    rw [hT]
    exact NFin.isInertEdge_σ T
  toMap_empty := by
    rw [← ofULift_ofNFinSucc, Category.assoc]
    refine congrArg (NFin.ofULift ≫ ·) (commutativeModules.section_comp_insertion _ _ _ _ _ _ _
      ofNFinSucc_toNFinSucc ?_)
    ext Δ p
    exact pushPairs_app_of_eq_empty _ _ rfl

/-- The infinity-categories of this factorization category are the given ones. -/
theorem toPresentable_ofPresentable : (ofPresentable G hG hi).toPresentable = G := by
  refine (commutativeModules.insertion_forget _ _ _ _ _ _ _).trans ?_
  ext Δ x
  exact congrArg (G.app Δ) (pushPairs_app_diagonal x _)

end ComplementaryLemmas
