import Canon.CategoryTheory.Presentable.DGCategory.Coherence

/-!
# Linear functors up to homotopy

Let `C` act on `M` and on `N`, up to homotopy, and let `F` be a map from `M` to `N` with a
comparison of `F (x m)` with `x (F m)`. The comparison makes `F` linear when it respects the
associativity and the units of the two actions, in the homotopy category of `N`
(`AdditionalLemmas.IsLinear`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace AdditionalLemmas

/-- **Linearity** of a map `F` from `M` to `N`, where `C`, with the product `t` and the unit `u`,
acts by `a` on `M` and by `b` on `N`. The homotopy `η` compares `F (x m)` with `x (F m)`. It agrees
with the associativity homotopies `β` and `γ` of the actions, as the two ways from `F ((x y) m)` to
`x (y (F m))` are equal, and with the homotopies `l` and `k` which remove the unit, as the two ways
from `F (u m)` to `F m` are equal. The rules are equations in the homotopy category of `N`. -/
structure IsLinear {C M N : SSet.{u}} {t : C ⊗ C ⟶ C} {u : C _⦋0⦌} {a : C ⊗ M ⟶ M} {b : C ⊗ N ⟶ N}
    (β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a))
    (l : Homotopy (lift (const u) (𝟙 M) ≫ a) (𝟙 M))
    (γ : Homotopy ((α_ C C N).inv ≫ t ▷ N ≫ b) (C ◁ b ≫ b))
    (k : Homotopy (lift (const u) (𝟙 N) ≫ b) (𝟙 N)) {F : M ⟶ N}
    (η : Homotopy (a ≫ F) (C ◁ F ≫ b)) : Prop where
  associativity (x y : C _⦋0⦌) (m : M _⦋0⦌) :
    edgeClass ((β.component (x, y, m)).map F) ≫
        edgeClass (η.component (x, a.app (op ⦋0⦌) (y, m))) ≫
          mapClass b (.id x) (η.component (y, m)) =
      edgeClass (η.component (t.app (op ⦋0⦌) (x, y), m)) ≫
        edgeClass (γ.component (x, y, F.app (op ⦋0⦌) m))
  unit (m : M _⦋0⦌) :
    edgeClass (η.component ((const u : M ⟶ C).app (op ⦋0⦌) m, m)) ≫
        edgeClass (k.component (F.app (op ⦋0⦌) m)) = edgeClass ((l.component m).map F)

end AdditionalLemmas
