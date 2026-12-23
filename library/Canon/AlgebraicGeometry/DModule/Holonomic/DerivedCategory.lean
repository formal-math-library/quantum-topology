import Canon.AlgebraicGeometry.DModule.HolomorphicOperators.GoodFiltration
import Canon.AlgebraicGeometry.DModule.Holonomic.Derived
import Canon.AlgebraicGeometry.Perverse.Constructible
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

noncomputable section

open CategoryTheory TopologicalSpace DerivedGeometry
open ClassicalLanglands.DerivedTensor (ringStalk stalkObj)
open scoped ContDiff

universe w u

namespace TopCat.Sheaf

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  (k : Type u) [Field k] [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} k))]

def derivedBoundedCConstructible :
    ObjectProperty (DerivedCategory ((TopCat.of M).Sheaf (ModuleCat.{u} k))) :=
  DerivedCategory.boundedWith fun F => F.IsCConstructible I

end TopCat.Sheaf

namespace SheafOfModules

variable {X : TopCat.{u}} {𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

section BaseChange

variable {𝒮 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

def HolonomicClass.baseChange (H : HolonomicClass 𝒟)
    (φ : 𝒟 ⟶ ((𝟭 (Opens X)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj 𝒮)
    [(pushforward.{u} φ).IsRightAdjoint] : ObjectProperty (SheafOfModules.{u} 𝒮) :=
  fun M => ∃ N : SheafOfModules.{u} 𝒟, H.hol N ∧ Nonempty ((pullback.{u} φ).obj N ≅ M)

def HolonomicClass.derivedBoundedBaseChange (H : HolonomicClass 𝒟)
    (φ : 𝒟 ⟶ ((𝟭 (Opens X)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj 𝒮)
    [(pushforward.{u} φ).IsRightAdjoint] [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒮)] :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} 𝒮)) :=
  DerivedCategory.boundedWith (H.baseChange φ)

end BaseChange

end SheafOfModules

namespace ComplementaryLemmas.Holomorphic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

/-- A left `𝒟_M`-module `A` on a complex manifold `M` of dimension `n` is holonomic if it is
coherent and the groups `Ext^i(A_x, 𝒟_{M,x})` vanish for all `i < n` and `x ∈ M`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, 5.1
Convention: a coherent module is one that is locally of finite presentation, as `𝒟_M` is a coherent sheaf of rings; the vanishing then says that the characteristic variety has dimension at most `n`, which is the source's condition. -/
def IsHolonomic [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I ∞ M] :
    ObjectProperty (SheafOfModules.{0} (operatorSheaf I M)) := fun A =>
  SheafOfModules.isFinitePresentation _ A ∧ ∀ x : TopCat.of M, ∀ i < Module.finrank ℂ E,
    Subsingleton (Abelian.Ext (stalkObj A.val x)
      (ModuleCat.of _ (ringStalk (operatorSheaf I M).obj x)) i)

/-- A left `𝒟_M`-module on a complex manifold `M` is regular holonomic if it is holonomic and its
stalk at each point has a good filtration whose associated graded module is annihilated by all
functions on the cotangent bundle that vanish on the characteristic variety.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, 6.2
Convention: the functions that vanish on the characteristic variety are the radical of the annihilator of the associated graded module, so the condition is that this annihilator is a radical ideal. -/
def IsRegularHolonomic [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I ∞ M] :
    ObjectProperty (SheafOfModules.{0} (operatorSheaf I M)) := fun A =>
  IsHolonomic I M A ∧
    ∀ x : TopCat.of M, HasRegularFiltration (germsOfOrder I M x) (stalkObj A.val x)

/-- The objects of `D^b_rh(𝒟_M)`, for a complex manifold `M`: the bounded complexes of left
`𝒟_M`-modules whose cohomology modules are regular holonomic.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, 6.2 -/
def regularHolonomicComplexes [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I ∞ M]
    [HasDerivedCategory.{w} (SheafOfModules.{0} (operatorSheaf I M))] :
    ObjectProperty (DerivedCategory (SheafOfModules.{0} (operatorSheaf I M))) :=
  DerivedCategory.boundedWith (IsRegularHolonomic I M)

end ComplementaryLemmas.Holomorphic

end
