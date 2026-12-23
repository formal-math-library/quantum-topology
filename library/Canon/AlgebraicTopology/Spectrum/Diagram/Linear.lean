import Canon.AlgebraicTopology.HomotopyColimit.Pushout
import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor

universe u v u₁ u₂ u₃ u₄

open CategoryTheory unitInterval

namespace ContinuousMap

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄} [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

/-- The comparison map `M(i, f) → Y` of a commutative square `g ∘ i = j ∘ f`: `g` on `X`, `j` on
`B`, and `(a, t) ↦ g (i a)` on the cylinder `A × I`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.7.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
def DoubleMappingCylinder.desc (i : C(A, X)) (f : C(A, B)) (g : C(X, Y)) (j : C(B, Y))
    (h : g.comp i = j.comp f) : C(DoubleMappingCylinder i f, Y) :=
  ⟨Quot.lift (Sum.elim g (Sum.elim (fun p ↦ g (i p.1)) j)) (by
      rintro _ _ (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
      · rfl
      · exact DFunLike.congr_fun h a),
    continuous_quot_lift _ (g.continuous.sumElim
      (((g.continuous.comp i.continuous).comp continuous_fst).sumElim j.continuous))⟩

/-- The comparison map `A → P(g, j)` of a commutative square `g ∘ i = j ∘ f`:
`a ↦ (const (g (i a)), i a, f a)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.7.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
def HomotopyPullback.lift (i : C(A, X)) (f : C(A, B)) (g : C(X, Y)) (j : C(B, Y))
    (h : g.comp i = j.comp f) : C(A, HomotopyPullback g j) :=
  ⟨fun a ↦ ⟨(const I (g (i a)), i a, f a), rfl, DFunLike.congr_fun h a⟩,
    ((const'.continuous.comp (g.comp i).continuous).prodMk
      (i.continuous.prodMk f.continuous)).subtype_mk _⟩

/-- The square `g ∘ i = j ∘ f` is *homotopy cocartesian*: it commutes and the induced map
`M(i, f) → Y` from the homotopy pushout (double mapping cylinder) is a weak homotopy equivalence.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.7.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
def IsHomotopyPushout (i : C(A, X)) (f : C(A, B)) (g : C(X, Y)) (j : C(B, Y)) : Prop :=
  ∃ h : g.comp i = j.comp f, (DoubleMappingCylinder.desc i f g j h).IsWeakHomotopyEquiv

/-- The square `g ∘ i = j ∘ f` is *homotopy cartesian*: it commutes and the induced map
`A → P(g, j)` into the homotopy pullback is a weak homotopy equivalence.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.7.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
def IsHomotopyPullback (i : C(A, X)) (f : C(A, B)) (g : C(X, Y)) (j : C(B, Y)) : Prop :=
  ∃ h : g.comp i = j.comp f, (HomotopyPullback.lift i f g j h).IsWeakHomotopyEquiv

end ContinuousMap

namespace PointedTop

/-- A W-space `E : W → T` is *linear* (1-excisive): for every square `g ∘ i = j ∘ f` of based
maps between objects of `W` that is homotopy cocartesian, the square `E g ∘ E i = E j ∘ E f` is
homotopy cartesian.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.8.
Catalogue: ht-def-linear-functor-excisive-functor-goodwillie-calculus-sense. -/
def ContinuousFunctorOn.IsLinear (E : ContinuousFunctorOn.{u, v} IsFiniteCW) : Prop :=
  ∀ ⦃A X B Y : FiniteCW.{u}⦄ (i : A.obj ⟶ X.obj) (f : A.obj ⟶ B.obj) (g : X.obj ⟶ Y.obj)
    (j : B.obj ⟶ Y.obj), ContinuousMap.IsHomotopyPushout i.1 f.1 g.1 j.1 →
    ContinuousMap.IsHomotopyPullback (E.map (ObjectProperty.homMk i)).1
      (E.map (ObjectProperty.homMk f)).1 (E.map (ObjectProperty.homMk g)).1
      (E.map (ObjectProperty.homMk j)).1

end PointedTop
