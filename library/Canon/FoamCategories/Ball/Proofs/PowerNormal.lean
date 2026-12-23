/-
Lemmas only: root normal maps of a degree have the power that the degree fixes.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMaps
import Canon.Lemmas.FloerLinks.RootValue.FlatPowers
import Canon.Lemmas.FloerLinks.RootValue.IsotopyBalanced
import Canon.Lemmas.FloerLinks.RootValue.MovePowers
import Canon.Lemmas.FloerLinks.RootValue.PowerPinning

/-!
# Powers fixed by degrees

For two or more pigments the power of a root normal map follows from its quantum degree, so a map
of a Reidemeister move or of an isotopy has the power of degree zero, and births, deaths and
saddles that of their degree.

## Main results

* `FloerLinks.LocalMaps.isPowerNormal_of_isRootNormal`,
  `FloerLinks.LocalMaps.isPowerNormal_of_isRootBalanced`: from any power.
* `FloerLinks.LocalMaps.isPowerNormal_of_isReidemeisterMap`: moves.
* `FloerLinks.LocalMaps.isPowerNormal_of_isTracingMap`: isotopies of the plane.
* `FloerLinks.LocalMaps.isPowerNormal_of_isFlatMap`: flat pieces of discs.
-/

open GlFoam FoamCat

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' : GlFoam.DrawnDiagram} {d e p : ℤ} {f : GradedChainMap N D D' e}

/-- A root normal map of degree `(1 - N) d` with `d ≠ 0` has the power that `d` fixes. -/
theorem isPowerNormal_of_isRootNormal (hN : 2 ≤ N) (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (he : e = (1 - (N : ℤ)) * d) (hd : d ≠ 0) (hf : TangleMaps.IsRootNormal p f) :
    IsPowerNormal d f :=
  ⟨p, RootValue.two_mul_eq_of_isRootNormal hN hD hD' he hf, hf, fun h => absurd h hd⟩

/-- A balanced map of degree zero has the power that degree zero fixes. -/
theorem isPowerNormal_of_isRootBalanced (hN : 2 ≤ N) (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f : GradedChainMap N D D' e} (he : e = 0) (hf : TangleMaps.IsRootBalanced p f) :
    IsPowerNormal 0 f :=
  ⟨p, RootValue.two_mul_eq_of_isRootNormal hN hD hD' (by rw [he, mul_zero])
    (hf.isRootNormal hD'), hf.isRootNormal hD', fun _ => hf⟩

/-- **The map of a Reidemeister move has the power of degree zero.** -/
theorem isPowerNormal_of_isReidemeisterMap (hN : 2 ≤ N) {U : Set (ℝ × ℝ)}
    {f : GradedChainMap N D D' 0} (h : IsReidemeisterMap U f) : IsPowerNormal 0 f := by
  obtain ⟨q, hq⟩ := RootValue.exists_isRootBalanced_of_isReidemeisterMap h
  obtain ⟨_, _, _, hA, -⟩ := h
  exact isPowerNormal_of_isRootBalanced hN hA.2.2.2.1 hA.2.2.2.2.1 rfl hq

/-- **The map of an isotopy of the plane has the power of degree zero.** -/
theorem isPowerNormal_of_isTracingMap (hN : 2 ≤ N) {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f : GradedChainMap N D D' 0}
    (h : IsTracingMap ψ σ f) : IsPowerNormal 0 f := by
  obtain ⟨q, hq⟩ := RootValue.exists_isRootBalanced_of_isTracingMap h
  exact isPowerNormal_of_isRootBalanced hN h.1 h.2.1 rfl hq

variable {U : Set (ℝ × ℝ)} {T : LocalTerm N} {a : ℕ}

/-- A flat map by discs from a tangle of arcs carries the functional with the power that the
degree fixes. -/
theorem exists_power_carriesFunctional_of_isFlatMap (hN : 2 ≤ N)
    (he : e = (1 - (N : ℤ)) * d) (h : IsFlatMap U T f) (hT : T.IsDiscs False)
    (hs : IsMoveShape D U D.numCrossings a 0) :
    ∃ p, 2 * p = d + (rootLevel D' - rootLevel D) ∧ ∀ b : Fin N,
      Monochrome.CarriesFunctional (Monochrome.monochromeFunctional D b)
        (Monochrome.monochromeFunctional D' b) (f.toFun 0) (TangleMaps.rootFactor p D D' b) := by
  obtain ⟨p, hp⟩ := RootValue.exists_carriesFunctional_of_isFlatMap h hT hs
  obtain ⟨m, hA, -⟩ := h
  exact ⟨p, RootValue.two_mul_eq_of_isRootNormal hN hA.2.2.2.1 hA.2.2.2.2.1 he
    (TangleMaps.isRootNormal_of_carriesFunctional hp), hp⟩

/-- A flat map by discs into a tangle of arcs carries the cycle with the power that the degree
fixes. -/
theorem exists_power_carriesVector_of_isFlatMap (hN : 2 ≤ N)
    (he : e = (1 - (N : ℤ)) * d) (h : IsFlatMap U T f) (hT : T.IsDiscs False)
    (hs : IsMoveShape D' U D'.numCrossings a 0) :
    ∃ p, 2 * p = d + (rootLevel D' - rootLevel D) ∧
      ∀ (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (b : Fin N),
        Monochrome.CarriesVector (Monochrome.monochromeCycle hD b)
          (Monochrome.monochromeCycle hD' b) (f.toFun 0) (TangleMaps.rootFactor p D D' b) := by
  obtain ⟨p, hp⟩ := RootValue.exists_carriesVector_of_isFlatMap h hT hs
  obtain ⟨m, hA, -⟩ := h
  exact ⟨p, RootValue.two_mul_eq_of_isRootNormal hN hA.2.2.2.1 hA.2.2.2.2.1 he
    (TangleMaps.isRootNormal_of_carriesVector hA.2.2.2.2.1 fun hD => hp hD hA.2.2.2.2.1), hp⟩

/-- **A flat map by discs of degree other than zero**, one of whose sides has only arcs inside,
has the power of its degree. -/
theorem isPowerNormal_of_isFlatMap (hN : 2 ≤ N) (hd : d ≠ 0) (he : e = (1 - (N : ℤ)) * d)
    (h : IsFlatMap U T f) (hT : T.IsDiscs False)
    (hs : IsMoveShape D U D.numCrossings a 0 ∨ IsMoveShape D' U D'.numCrossings a 0) :
    IsPowerNormal d f := by
  obtain ⟨m, hA, -⟩ := id h
  rcases hs with hs | hs
  · obtain ⟨p, h2, hp⟩ := exists_power_carriesFunctional_of_isFlatMap hN he h hT hs
    exact ⟨p, h2, TangleMaps.isRootNormal_of_carriesFunctional hp, fun h0 => absurd h0 hd⟩
  · obtain ⟨p, h2, hp⟩ := exists_power_carriesVector_of_isFlatMap hN he h hT hs
    exact ⟨p, h2, TangleMaps.isRootNormal_of_carriesVector hA.2.2.2.2.1
      fun hD => hp hD hA.2.2.2.2.1, fun h0 => absurd h0 hd⟩

end FloerLinks.LocalMaps
