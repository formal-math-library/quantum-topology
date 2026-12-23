/-
Sums of diagrams of words in an ordered monoid.
-/
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.Cuts
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.OrderedMonoid

/-!
# Sums and pushforwards of diagrams of words

In the monoidal infinity-category of an ordered monoid two diagrams of active morphisms have a sum,
and the product of a sum is the product of the products of the summands.  A pushforward keeps the
products.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_isSum`
* `ComparisonTheorems.CompositeAlgebra.IsSum.wordProd_eq`
* `ComparisonTheorems.CompositeAlgebra.IsAxisPushforward.wordProd_eq`
-/

namespace ComparisonTheorems.CompositeAlgebra

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.MonoidBar

/-- The inclusions of the two parts of glued ordinals are a cut. -/
theorem isCut_glue (X : WideSubcategory (active.{u} 1) × WideSubcategory (active.{u} 1)) :
    IsCut (ComposableArrows.mk₁ ((glueFront 1).app X))
      (ComposableArrows.mk₁ ((glueBack 1).app X)) :=
  ⟨rfl, fun _ => (Nat.zero_add _).symm, fun _ => rfl, rfl, rfl, rfl⟩

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
  {D K L : SSet.{u}}

/-- The words of two diagrams of active morphisms, written one after the other, are a sum. -/
theorem exists_isSum (F G : L ⟶ (activePart (orderedBarProj M) : SSet.{u})) :
    ∃ H : L ⟶ (activePart (orderedBarProj M) : SSet.{u}),
      IsSum (orderedBarProj M) (F ≫ (activePart _).ι) (G ≫ (activePart _).ι)
        (H ≫ (activePart _).ι) := by
  obtain ⟨H, a, b, ha₀, ha₁, hb₀, hb₁, h⟩ := exists_append F G
  refine ⟨H, a, b, ha₀, ha₁, hb₀, hb₁, fun l => ?_⟩
  obtain ⟨ha, hb, X, hX, hX'⟩ := h l
  exact ⟨ha, hb, (congrArg₂ IsCut hX hX').mpr (isCut_glue X)⟩

/-- The product of the sum of two diagrams over the words is the product of their products. -/
theorem IsSum.wordProd_eq {r : D ⟶ NDelta.{u} 1}
    {t : D ⟶ nerve (OrderedElements (orderedBarFunctor M))} (ht : t ≫ orderedBarProj M = r)
    (hc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge (orderedBarProj M) (t.app _ e))
    {F G H : L ⟶ D} (h : IsSum r F G H) (l : L _⦋0⦌) : wordProd (t.app _ (H.app _ l)) =
      wordProd (t.app _ (F.app _ l)) * wordProd (t.app _ (G.app _ l)) := by
  obtain ⟨a, b, a₀, a₁, b₀, b₁, hab⟩ := h
  obtain ⟨ha, hb, -, -, -, h₀, h₁, h₂⟩ := hab l
  exact wordProd_eq_mul_of_components ht hc a₀ a₁ b₀ b₁ rfl rfl ha hb h₀ h₁ h₂

/-- The product is kept by a pushforward along the only direction. -/
theorem IsAxisPushforward.wordProd_eq {k : Fin 1}
    {F F' : L ⟶ nerve (OrderedElements (orderedBarFunctor M))}
    (h : IsAxisPushforward (orderedBarProj M) k F F') (l : L _⦋0⦌) :
    wordProd (F'.app _ l) = wordProd (F.app _ l) := by
  obtain ⟨G, h₀, h₁, hG, -⟩ := h
  exact wordProd_eq_of_isActivePushforward hG h₀ h₁ l

/-- For every increasing family of elements and every upper bound there is a cone of words with
these products. -/
theorem exists_cone_wordProd {φ : K _⦋0⦌ → M} {m : M} (hφ : ∀ e : K _⦋1⦌, φ (K.δ 1 e) ≤ φ (K.δ 0 e))
    (hm : ∀ k, φ k ≤ m) : ∃ F : cone K ⟶ (activePart (orderedBarProj M) : SSet.{u}),
      (∀ k, wordProd (F.app _ ((coneBase K).app _ k)).1 = φ k) ∧
        wordProd (F.app _ (coneVertex K)).1 = m :=
  (hasActiveValues_orderedBarProj M).exists_cone hφ hm

end ComparisonTheorems.CompositeAlgebra
