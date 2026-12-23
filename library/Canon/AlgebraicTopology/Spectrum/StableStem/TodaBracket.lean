import Canon.CategoryTheory.Triangulated.TodaBracket
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Higher Toda brackets

## Main definitions

* `CategoryTheory.Pretriangulated.higherTodaBracket`: the bracket of a composable sequence of
  maps in a pretriangulated category, by iterated cones.
-/

universe v u

namespace CategoryTheory

open Category Limits

namespace Pretriangulated

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- The *higher Toda bracket* `⟨f₁, …, f_{n+2}⟩ ⊆ (X₀⟦1⟧^[n] ⟶ X_{n+2})` of a composable
sequence `F : X₀ --f₁--> X₁ --f₂--> ⋯ --f_{n+2}--> X_{n+2}` (`f₁` applied first) in a
pretriangulated category. The 2-fold bracket is `{f₁ ≫ f₂}`. For `n + 3` arrows, `t` lies in the
bracket when, for some distinguished triangle `X₁ --f₂--> X₂ --i--> E --p--> X₁⟦1⟧` on `f₂`,
some extension `a : E ⟶ X₃` of `f₃` along `i` (`i ≫ a = f₃`) and some lift `c : X₀⟦1⟧ ⟶ E` of
`f₁⟦1⟧'` along `p` (`c ≫ p = f₁⟦1⟧'`), `t` lies in the bracket `⟨c, a, f₄, …, f_{n+3}⟩` of
`n + 2` arrows. The 3-fold bracket `⟨f₁, f₂, f₃⟩` is `todaBracket f₃ f₂ f₁`, the stable form of
Hatcher's `⟨f, g, h⟩`; the set is empty when no such iterated system of cones exists.

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Section 5, Definition 5.2.
Catalogue: ht-con-higher-toda-bracket. -/
def higherTodaBracket : {n : ℕ} → (F : ComposableArrows C (n + 2)) →
    Set ((shiftFunctor C (1 : ℤ)).obj^[n] F.left ⟶ F.right)
  | 0, F => {F.map' 0 1 ≫ F.map' 1 2}
  | n + 1, F => {t | ∃ (E : C) (i : F.obj' 2 ⟶ E) (p : E ⟶ (F.obj' 1)⟦(1 : ℤ)⟧),
      Triangle.mk (F.map' 1 2) i p ∈ distTriang C ∧
      ∃ (a : E ⟶ F.obj' 3) (c : F.left⟦(1 : ℤ)⟧ ⟶ E), i ≫ a = F.map' 2 3 ∧
        c ≫ p = (F.map' 0 1)⟦(1 : ℤ)⟧' ∧
        t ∈ higherTodaBracket ((F.δ₀.δ₀.δ₀.precomp a).precomp c)}

/-- The 2-fold bracket `⟨f₁, f₂⟩` is the singleton of the composite `f₁ ≫ f₂`.

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Section 5, Definition 5.2.
Catalogue: ht-con-higher-toda-bracket. -/
@[simp]
lemma higherTodaBracket_zero (F : ComposableArrows C 2) :
    higherTodaBracket F = {F.map' 0 1 ≫ F.map' 1 2} :=
  rfl

/-- Membership in a bracket of `n + 3` arrows unfolded: a distinguished triangle `(f₂, i, p)`,
an extension `a` of `f₃` along `i`, a lift `c` of `f₁⟦1⟧'` along `p`, and membership in the
bracket `⟨c, a, f₄, …⟩` of `n + 2` arrows.

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Section 5, Definition 5.2.
Catalogue: ht-con-higher-toda-bracket. -/
@[simp]
lemma mem_higherTodaBracket_succ {n : ℕ} (F : ComposableArrows C (n + 3))
    (t : (shiftFunctor C (1 : ℤ)).obj^[n + 1] F.left ⟶ F.right) :
    t ∈ higherTodaBracket F ↔
      ∃ (E : C) (i : F.obj' 2 ⟶ E) (p : E ⟶ (F.obj' 1)⟦(1 : ℤ)⟧),
        Triangle.mk (F.map' 1 2) i p ∈ distTriang C ∧
        ∃ (a : E ⟶ F.obj' 3) (c : F.left⟦(1 : ℤ)⟧ ⟶ E), i ≫ a = F.map' 2 3 ∧
          c ≫ p = (F.map' 0 1)⟦(1 : ℤ)⟧' ∧
          t ∈ higherTodaBracket ((F.δ₀.δ₀.δ₀.precomp a).precomp c) :=
  Iff.rfl

end Pretriangulated

end CategoryTheory
