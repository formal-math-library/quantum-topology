import Canon.HigherCat.MoritaObject
import Canon.Lemmas.HigherCat.AlgUpleOrderedMonoid

/-!
# The object of an algebra in an ordered monoid

An idempotent above `1` gives an algebra of the monoidal infinity-category of an ordered monoid.
Among the chains of chains of bimodules its object is the constant chain.

## Main definitions and results

* `InfinityCat.MonoidBar.algSection`: the section of an idempotent above `1`.
* `HigherCat.objMap_bimoduleEmbedding_const`: its object is the constant chain.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- An ordered product of copies of an idempotent above `1` is at most it. -/
theorem segProd_const_le {a : M} (h₁ : 1 ≤ a) (ha : a * a = a) {k : ℕ} (p q : ℕ) :
    segProd (fun _ : Fin k => a) p q ≤ a := by
  unfold segProd
  induction q - p generalizing p with
  | zero => simpa using h₁
  | succ d ih =>
    rw [List.range'_succ, List.map_cons, List.prod_cons]
    refine (mul_le_mul' ?_ (ih (p + 1))).trans ha.le
    split_ifs
    exacts [le_rfl, h₁]

variable (M) in
/-- The algebra given by an idempotent above `1`, as a section. -/
def algSection (a : M) (h₁ : 1 ≤ a) (ha : a * a = a) :
    (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M) where
  obj X := ⟨X, fun _ => a⟩
  map {X Y} f := ⟨f, fun j => segProd_const_le h₁ ha _ _⟩

end InfinityCat.MonoidBar

namespace HigherCat

open InfinityCat InfinityCat.MonoidBar NUpleSimplicialSpace

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The constant chain at an algebra goes to the object of that algebra. -/
theorem objMap_bimoduleEmbedding_const (a : M) (h₁ : 1 ≤ a) (ha : a * a = a) :
    objMap (bimoduleEmbedding M) (show (bimoduleChainSet M).obj (op (zeroIndex 2)) from
        OrderHom.const _ (BimoduleChain.const a h₁ ha _)) =
      algObj (nerveMap (algSection M a h₁ ha)) := by
  refine (discreteVertexMap_app_zero _ _).trans (congrArg (homVertexEquiv _ _) ?_)
  refine Eq.trans (congrArg MonoidalClosed.curry ?_) (const_homVertexEquiv _).symm
  refine OrderedElements.nerve_hom_ext _ (bimodulePairing_comp _) ?_
  rintro ⟨x, v⟩
  apply nerveEquiv.injective
  show OrderedElements.mk _ _ = OrderedElements.mk _ _
  refine congrArg (OrderedElements.mk _) (funext fun j => ?_)
  exact BimoduleChain.const_apply a h₁ ha
    ((places (nerveEquiv x)).monotone (Fin.castSucc_lt_succ).le)

end HigherCat
