import Canon.AlgebraicTopology.Quasicategory.TwoCategory.LaxFunctor
import Canon.AlgebraicTopology.Quasicategory.Seq.Sanity

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval SeqSanity
open CategoryTheory.SimplicialObject

namespace LaxFunctorSanity

/-- The (∞,1)-category `X` as an (∞,2)-category: `Seq_n` is the space `X_n`. -/
abbrev innerConst (X : SimplicialObject TopCat.{u}) : BisimplicialSpace.{u} :=
  X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The bisimplicial space with `Seq_n = X` for every `n`. -/
abbrev outerConst (X : SimplicialObject TopCat.{u}) : BisimplicialSpace.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj X

/-- Edges of the walking arrow are determined by their components. -/
lemma walkingArrow_eq_of_mk_eq {e e' : walkingArrow _⦋1⦌}
    (h : ZerothHomotopy.mk e = ZerothHomotopy.mk e') : e = e' :=
  eq_of_joined_discrete (Z := walkingArrow _⦋1⦌) (Quotient.exact h)

/-- The components of constant edges `i → i` of the walking arrow. -/
def constEdges : Set (ZerothHomotopy (walkingArrow _⦋1⦌)) :=
  {q | ∀ e : walkingArrow _⦋1⦌, ZerothHomotopy.mk e = q →
    (e : ComposableArrows (Fin 2) 1).obj 0 = (e : ComposableArrows (Fin 2) 1).obj 1}

/-- The 1-full subcategory of the walking arrow with both objects and only identity edges. -/
def discreteArrow : walkingArrow.OneFullSubcategory where
  obj := Set.univ
  hom := constEdges
  mk_mem_of_isInvertible := by
    rintro f ⟨x, y, a, b, ex, ey, ⟨hxy, -⟩, -⟩ e he
    rw [walkingArrow_eq_of_mk_eq he]
    by_contra hne
    have key : ∀ u v : Fin 2, u ≤ v → u ≠ v → u = 0 ∧ v = 1 := by decide
    obtain ⟨h0, h1⟩ := key _ _ (leOfHom ((f : ComposableArrows (Fin 2) 1).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) hne
    obtain rfl : y = arrowVertex 1 :=
      (congrArg Prod.snd hxy).symm.trans (ComposableArrows.ext₀ h1)
    obtain rfl : x = arrowVertex 0 :=
      (congrArg Prod.fst hxy).symm.trans (ComposableArrows.ext₀ h0)
    induction b with | mk ψ => exact maps_walkingArrow_isEmpty.false ψ
  comp_mem := by
    intro s h2 h0 e he
    rw [walkingArrow_eq_of_mk_eq he]
    have a : (s : ComposableArrows (Fin 2) 2).obj 0 = (s : ComposableArrows (Fin 2) 2).obj 1 :=
      h2 _ rfl
    have b : (s : ComposableArrows (Fin 2) 2).obj 1 = (s : ComposableArrows (Fin 2) 2).obj 2 :=
      h0 _ rfl
    exact a.trans b

end LaxFunctorSanity

open LaxFunctorSanity

namespace CategoryTheory.BisimplicialSpace

/-- The underlying space of `Maps_S(x, y)` (level `0`) is the mapping space
`Maps_{S^{1-Cat}}(x, y)` of the underlying (∞,1)-category. -/
theorem homCategory_zero_eq (S : BisimplicialSpace.{u}) (x y : S.Obj) :
    (S.homCategory x y) _⦋0⦌ = S.oneCategory.maps x y := by
  have hd : ∀ z : S.Obj, S.deg (op ⦋0⦌) z = z := fun z => by
    change (S _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [const_eq_id, op_id, Functor.map_id]
    rfl
  change (S.column (op ⦋0⦌)).maps (S.deg (op ⦋0⦌) x) (S.deg (op ⦋0⦌) y) = _
  rw [hd, hd]

/-- In the discrete category on `Bool`, as an (∞,2)-category, `Maps(true, false)` is empty. -/
theorem homCategory_outerConst_isEmpty :
    IsEmpty (((outerConst discreteBool).homCategory bTrue bFalse) _⦋0⦌) := by
  refine ⟨fun ⟨⟨γ, f, u⟩, h0, h1⟩ => ?_⟩
  have hc : γ 0 = γ 1 :=
    PreconnectedSpace.constant (Y := discreteBool _⦋0⦌ × discreteBool _⦋0⦌) inferInstance
      γ.continuous (x := 0) (y := 1)
  have h := h0.symm.trans (hc.trans h1)
  have e1 : (f : Bool) = true := congrArg (_root_.Prod.fst : Bool × Bool → Bool) h
  have e2 : (f : Bool) = false := congrArg (_root_.Prod.snd : Bool × Bool → Bool) h
  exact Bool.noConfusion (e1.symm.trans e2)

/-- The identity functor of any (∞,2)-category is fully faithful. -/
theorem isFullyFaithful_id (S : BisimplicialSpace.{u}) : IsFullyFaithful (𝟙 S) := by
  intro k
  rw [Functor.map_id, NatTrans.id_app]
  exact SimplicialObject.isFullyFaithful_id _

/-- The functor from the discrete to the indiscrete category on `Bool`, as a functor of
(∞,2)-categories with discrete Hom-categories, is not fully faithful (`Maps(true, false)` is
empty in the source and not in the target), although every `Seq_n` of it is fully faithful. -/
theorem not_isFullyFaithful_innerConst_toChaotic :
    ¬ IsFullyFaithful (Functor.whiskerRight toChaotic (Functor.const SimplexCategoryᵒᵖ)) :=
  fun h => not_isFullyFaithful_toChaotic (h (op ⦋0⦌))

end CategoryTheory.BisimplicialSpace

namespace CategoryTheory.SimplicialObject

/-- With all objects and all morphisms, the 1-full subcategory has every simplex of `X`. -/
theorem OneFullSubcategory.top_toSimplicialObject_surjective (X : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) (a : X.obj n) :
    ∃ b : (⊤ : X.OneFullSubcategory).toSimplicialObject.obj n, b.1 = a :=
  ⟨⟨a, fun _ => trivial, fun _ _ _ => trivial⟩, rfl⟩

/-- In the 1-full subcategory of the walking arrow with both objects and only identities,
every edge is an identity: the edge `0 → 1` is excluded although both its endpoints are
objects. -/
theorem discreteArrow_edge (a : discreteArrow.toSimplicialObject _⦋1⦌) :
    (a.1 : ComposableArrows (Fin 2) 1).obj 0 = (a.1 : ComposableArrows (Fin 2) 1).obj 1 :=
  a.2.2 0 1 (by decide) (walkingArrow.map (mkOfLe 0 1 (by decide)).op a.1) rfl

end CategoryTheory.SimplicialObject

namespace CategoryTheory.BisimplicialSpace

/-- In the full sub-(∞,2)-category of the indiscrete category on `Bool` spanned by `true`, every
1-morphism has both endpoints `true`: the edge `true → false` is excluded. -/
theorem fullSubcategory_innerConst_chaotic_edge
    (a : (((innerConst chaotic).fullSubcategory {ZerothHomotopy.mk vt}).obj (op ⦋1⦌)).obj
      (op ⦋0⦌)) : a.1 = fun _ => true := by
  funext i
  have h : ZerothHomotopy.mk _ = ZerothHomotopy.mk vt := Set.mem_singleton_iff.mp (a.2 i 0)
  exact congrFun (eq_of_joined_discrete (Z := chaotic _⦋0⦌) (Quotient.exact h)) 0

/-- The full sub-(∞,2)-category on no components of objects has no objects. -/
theorem isEmpty_fullSubcategory_empty (S : BisimplicialSpace.{u}) :
    IsEmpty (S.fullSubcategory ∅).Obj :=
  ⟨fun a => a.2 0 0⟩

end CategoryTheory.BisimplicialSpace
