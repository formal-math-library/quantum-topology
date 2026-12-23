import Canon.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Types.Products

namespace CategoryTheory

universe u

/-- The large category `Type u` is filtered: `PUnit` is terminal in it.

Original citation: Riehl, Categorical Homotopy Theory, §8.5.
See more: Stacks Project, Tag 04AX; Sharifi, Homological Algebra, Definition 1.4.43.
Catalogue: ht-def-filtered-category-2. -/
theorem isFiltered_type_large_probe : IsFiltered (Type u) :=
  IsFiltered.of_isTerminal (Type u) Limits.Types.isTerminalPUnit

/-- `Type u` is not a small category: its objects do not form a `u`-small type, so May–Ponto's
standing hypothesis fails for it.

Original citation: May, Ponto, More Concise Algebraic Topology, §2.5.
See more: Perrone, Notes on Category Theory, arXiv:1912.10642, Definition 1.1.20;
Adámek–Herrlich–Strecker, Abstract and Concrete Categories; Shulman, Set theory for category theory,
arXiv:0810.1279.
Catalogue: ht-def-filtered-category-2. -/
theorem not_small_type_large_probe : ¬ Small.{u} (Type u) :=
  not_small_type.{u, u}

end CategoryTheory
