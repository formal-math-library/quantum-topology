import Canon.AlgebraicGeometry.Perfectoid.Space
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.Topology.Category.TopCat.Yoneda
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.QuasiSeparated

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology
universe u v w

namespace CategoryTheory.PresheafOfGroups
variable {C : Type v} [Category.{w} C]

/-- An action `G × F → F` of a presheaf of groups: `G(U)` acts on `F(U)` compatibly with maps.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §9.3, prose.
Catalogue: nt-def-g-torsor-2. -/
structure Action (G : Cᵒᵖ ⥤ GrpCat.{u}) (F : Cᵒᵖ ⥤ Type u) where
  /-- The action `G(U) × F(U) → F(U)`. -/
  smul (U : Cᵒᵖ) : G.obj U → F.obj U → F.obj U
  one_smul (U : Cᵒᵖ) (x : F.obj U) : smul U 1 x = x
  mul_smul (U : Cᵒᵖ) (g h : G.obj U) (x : F.obj U) : smul U (g * h) x = smul U g (smul U h x)
  map_smul {U V : Cᵒᵖ} (φ : U ⟶ V) (g : G.obj U) (x : F.obj U) :
    F.map φ (smul U g x) = smul V (G.map φ g) (F.map φ x)

/-- A `G`-torsor `π : F' → F`: `G` acts on `F'` over `F`, locally `F' ≅ F × G`; equivalently
`G × F' → F' ×_F F'` is bijective and `π` is locally surjective.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §9.3, prose.
Catalogue: nt-def-g-torsor-2. -/
structure Torsor (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{u}) {F' F : Cᵒᵖ ⥤ Type u}
    (π : F' ⟶ F) extends Action G F' where
  π_smul (U : Cᵒᵖ) (g : G.obj U) (x : F'.obj U) : π.app U (smul U g x) = π.app U x
  existsUnique_smul (U : Cᵒᵖ) (x y : F'.obj U) : π.app U x = π.app U y → ∃! g, smul U g x = y
  isLocallySurjective : Presheaf.IsLocallySurjective J π

end CategoryTheory.PresheafOfGroups
