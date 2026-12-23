import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.Descent
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.Colimit
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Prestacks locally almost of finite type

An animated algebra is `n`-truncated when its homotopy groups above degree `n` vanish; a prestack
is convergent when its points over an algebra are the limit of those over the truncations, and it
is called laft (locally almost of finite type) when convergence holds and filtered colimits of
`n`-truncated algebras are preserved, whatever `n`.

## Main definitions

* `DerivedGeometry.animatedAlgebras.IsTruncated n A`,
  `DerivedGeometry.animatedAlgebras.IsPostnikovTower T`;
* `DerivedGeometry.Prestack.IsConvergent Y`;
* `DerivedGeometry.Prestack.PreservesFilteredColimitsOfTruncated n Y`;
* `DerivedGeometry.Prestack.IsLocallyAlmostOfFiniteType Y`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- An animated algebra is `n`-truncated if its homotopy groups in degrees above `n` vanish.  In
geometric terms its spectrum is `n`-coconnective.

See more: gaitsgory-rozenblyum-vol1 p.138 -/
def IsTruncated (n : ℕ) (A : (animatedAlgebras k) _⦋0⦌) : Prop :=
  ∀ m, n < m → Subsingleton (homotopyGroup m A (0 : Fin 1))

/-- A map `A → B` of animated algebras exhibits `B` as the `n`-truncation of `A`: `B` is
`n`-truncated and the map is bijective on the homotopy groups in degrees up to `n`. -/
def IsTruncationEdge (n : ℕ) (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  IsTruncated n ((animatedAlgebras k).δ 0 e) ∧
    ∀ i ≤ n, Function.Bijective (homotopyGroupMap i e (Fin.zero_le (1 : Fin 2)))

/-- The shape of a tower with a cone over it: `⋆ → ⋯ → 2 → 1 → 0`, as an index simplicial set. -/
abbrev towerShape : SSet.{u + 1} :=
  nerve (AsSmall.{u + 1} (WithInitial ℕᵒᵖ))

/-- The tower without its cone point, as a part of `towerShape`. -/
abbrev towerInclusion : nerve (AsSmall.{u + 1} ℕᵒᵖ) ⟶ towerShape.{u} :=
  nerveMap (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up)

/-- The edge of `towerShape` from the cone point to the stage `n`. -/
def towerEdge (n : ℕ) : towerShape.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ ((AsSmall.up (C := WithInitial ℕᵒᵖ)).map
    (WithInitial.homTo (op n)))

/-- A diagram `A → ⋯ → A₂ → A₁ → A₀` of animated algebras is the Postnikov tower of `A` if each
map `A → Aₙ` exhibits `Aₙ` as the `n`-truncation of `A`. Every animated algebra has such a tower,
functorially, and it is unique up to equivalence (`DerivedGeometry.exists_isPostnikovTower_iff`);
the maps to its stages are the universal maps to truncated algebras
(`DerivedGeometry.isTruncationEdge_iff_isUniversalArrow`).

See more: gaitsgory-rozenblyum-vol1 p.140
Convention: the truncations are not chosen; a truncation is recognised by its homotopy groups, which determine it up to equivalence. -/
def IsPostnikovTower (T : towerShape.{u} ⟶ animatedAlgebras k) : Prop :=
  ∀ n, IsTruncationEdge n (T.app _ (towerEdge n))

/-- The infinity-category of `n`-truncated animated algebras. -/
abbrev truncated (n : ℕ) : (animatedAlgebras k).Subcomplex :=
  InfinityCat.fullSubcomplex (animatedAlgebras k) {A | IsTruncated n A}

end animatedAlgebras

namespace Prestack

open animatedAlgebras

/-- A prestack is *convergent* if its points over an animated algebra are the limit of its points
over the truncations of the algebra. That these spaces of points form a limit of spaces is
`DerivedGeometry.Prestack.isConvergent_iff_isLimitOfDiagram`.

See more: gaitsgory-rozenblyum-vol1 p.140
Convention: a limit of spaces of points is the space of families of points over the tower, and the condition is asked for every choice of the tower. -/
def IsConvergent (Y : Prestack k) : Prop :=
  ∀ T : towerShape.{u} ⟶ animatedAlgebras k, IsPostnikovTower T →
    IsLocalAlong (Over.homMk towerInclusion rfl : Over.mk (towerInclusion ≫ T) ⟶ Over.mk T) Y.obj

/-- The points over the start of a homotopy are among the points over it. -/
theorem range_pointsAtStart_le (Y : Prestack k) {K : SSet.{u + 1}}
    (h : K ⊗ Δ[1] ⟶ animatedAlgebras k) :
    Subcomplex.range ((fibreProduct Y.proj (ι₀ ≫ h)).ι ≫ Y.points ◁ ι₀) ≤
      fibreProduct Y.proj h := by
  rintro d _ ⟨⟨p, hp⟩, rfl⟩
  exact hp

/-- The map from the points of `Y` over the diagram of a cocone to the points over the whole
cocone. -/
def pointsAtStart (Y : Prestack k) {K : SSet.{u + 1}} (h : K ⊗ Δ[1] ⟶ animatedAlgebras k) :
    (fibreProduct Y.proj (ι₀ ≫ h) : SSet.{u + 1}) ⟶ fibreProduct Y.proj h :=
  Subcomplex.lift _ (range_pointsAtStart_le Y h)

/-- The restriction of a prestack to `n`-truncated algebras takes filtered colimits to colimits
of spaces: for a colimit cocone on a filtered diagram, the points over the diagram include in
those over the cocone by a weak homotopy equivalence. Over a field of characteristic zero it does so
exactly when the points over `n`-truncated algebras are the left Kan extension of those over the
algebras of finite type, the condition of the source
(`DerivedGeometry.Prestack.preservesFilteredColimitsOfTruncated_iff_isLeftKanExtendedFromFinite`).

See more: gaitsgory-rozenblyum-vol1 p.142
Convention: the colimit of a functor to spaces is the homotopy type of its left fibration, and the cone point is final in the cocone; filtered diagrams are indexed by small filtered categories, which suffice by cofinality. -/
def PreservesFilteredColimitsOfTruncated (n : ℕ) (Y : Prestack k) : Prop :=
  ∀ (J : Type u) [SmallCategory J] [IsFiltered J]
    (h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated n : SSet.{u + 1}))
    (x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌), InfinityCat.IsColimitCocone h x →
      SSet.IsWeakEquivalence (pointsAtStart Y (h ≫ (truncated n).ι))

/-- Laft prestacks, that is, prestacks *locally almost of finite type*: convergence, together
with preservation of filtered colimits by each restriction to `n`-truncated algebras. Over a field
of characteristic zero this is the definition of the source, convergence and left Kan extension from
the algebras of finite type
(`DerivedGeometry.Prestack.isLocallyAlmostOfFiniteType_iff_isLeftKanExtendedFromFinite`).

See more: gaitsgory-rozenblyum-vol1 p.143
Convention: the restriction to n-truncated algebras is locally of finite type in the form of the source's Corollary 1.6.4. -/
def IsLocallyAlmostOfFiniteType (Y : Prestack k) : Prop :=
  IsConvergent Y ∧ ∀ n, PreservesFilteredColimitsOfTruncated n Y

end Prestack

end DerivedGeometry

end
