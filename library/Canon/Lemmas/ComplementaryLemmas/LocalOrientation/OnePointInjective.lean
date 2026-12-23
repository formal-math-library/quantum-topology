import Canon.Lemmas.Links2.SingularHomology.PairHomotopyEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Borel–Moore classes of a vector space are determined at one point

Let `Y` be a space homeomorphic to a real vector space of finite dimension, and `Y⁺` its one-point
compactification.  Without a point `y` of `Y` the space `Y⁺` is contractible, so that the map from
`H_n(Y⁺, ∞; R)` to the local homology `H_n(Y⁺, Y⁺ ∖ y; R)` is an isomorphism.
-/

universe u

open CategoryTheory TopCat ContinuousMap
open scoped OnePoint

namespace ComplementaryLemmas

/-- The one-point compactification of a vector space is contractible without any of its points. -/
theorem contractibleSpace_onePoint_compl_singleton {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : Y ≃ₜ E)
    (y : OnePoint Y) : ContractibleSpace ({y}ᶜ : Set (OnePoint Y)) := by
  let g : OnePoint Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1 :=
    f.onePointCongr.trans (onePointEquivSphereOfFinrankEq (Fintype.card_fin _).symm)
  let e := stereographic (v := (g y).1) (norm_eq_of_mem_sphere (g y))
  have h (z : OnePoint Y) : z ∈ ({y}ᶜ : Set (OnePoint Y)) ↔ g z ∈ e.source :=
    not_congr g.injective.eq_iff.symm
  exact ((g.subtype h).trans (e.toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _))).contractibleSpace

/-- Two continuous maps to a contractible space are homotopic. -/
theorem homotopic_of_contractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨p, hp⟩ := id_nullhomotopic Y
  exact (hp.comp (.refl f)).trans (hp.comp (.refl g)).symm

/-- **A Borel–Moore class of a vector space is determined at one point.**  If `Y` is homeomorphic to
a real vector space of finite dimension, then `H_n(Y⁺, ∞; R) → H_n(Y⁺, Y⁺ ∖ y; R)` is an isomorphism
for every point `y` of `Y`. -/
theorem isIso_map_pairRestrict_onePoint (R : Type u) [CommRing R] {Y : TopCat.{u}} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : Y ≃ₜ E) (y : Y)
    {B : Set (OnePoint Y)} (hB : B = {(y : OnePoint Y)}ᶜ) (h : {∞} ⊆ B) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map (pairRestrict (of (OnePoint Y)) h)) := by
  subst hB
  have := contractibleSpace_onePoint_compl_singleton f (y : OnePoint Y)
  let l : ({∞} : Set (OnePoint Y)) ≃ₕ ({(y : OnePoint Y)}ᶜ : Set (OnePoint Y)) :=
    ⟨⟨Set.inclusion h, continuous_inclusion h⟩, .const _ ⟨∞, rfl⟩, homotopic_of_contractible _ _,
      homotopic_of_contractible _ _⟩
  exact Published2.PairHomotopy.isIso_relativeSingularHomologyFunctor_map R
    (pairRestrict (of (OnePoint Y)) h) l rfl (.refl _) rfl n

end ComplementaryLemmas
