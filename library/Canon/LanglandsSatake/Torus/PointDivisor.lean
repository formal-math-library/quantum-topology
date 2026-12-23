import Canon.LanglandsStatement.TorusDivisor
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The divisor of a point of the Beilinson–Drinfeld Grassmannian of a torus

A point with values in the ground field of the Beilinson–Drinfeld Grassmannian of a torus over a
smooth curve `X` is a torsor on `X × Spec k` trivialised off finitely many points.  As
`X × Spec k` is the curve, it has a divisor with values in the cocharacters.

## Main definitions

* `LanglandsSatake.Torus.IsPointDivisor`: the divisor of such a point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsSatake.Torus

open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

variable (k : Type u) [Field k]

/-- The point of the spectrum of the algebra `k` over `Spec k`. -/
def algebraPoint : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
    ((algSpec (CommRingCat.of k)).rightOp.obj (CommAlgCat.of k k)).unop :=
  Over.homMk (𝟙 (Spec (CommRingCat.of k))) <| by
    change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _
    rw [Category.id_comp, show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) from rfl,
      Spec.map_id]

variable {k} {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {I : Type u} [Finite I]

/-- `D` is **the divisor** of the point `a` with values in `k` of the Beilinson–Drinfeld
Grassmannian of the torus with character lattice `M` over the smooth curve `X`: read on
`X ≅ X × Spec k`, for every character `χ` the divisor `⟨D, χ⟩` is that of the rational section
which the trivialisation of `a` induces in the line bundle attached to `χ`.

See more: standard textbooks
Convention: a divisor is a finitely supported function on the rational points of the curve, its closed points as `k` is algebraically closed. -/
def IsPointDivisor [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
    [IsLocallyNoetherian X.left]
    (a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k))
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) : Prop :=
  IsTorusDivisor ((Point.cls a).pullbackOpen (lift (𝟙 X) (toUnit X ≫ algebraPoint k)) le_rfl) D

end LanglandsSatake.Torus

end
