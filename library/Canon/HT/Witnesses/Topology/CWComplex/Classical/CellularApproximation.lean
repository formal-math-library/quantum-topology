import Canon.Topology.CWComplex.Classical.CellularApproximation
import Mathlib.Topology.Instances.RatLemmas

open Set Topology

noncomputable section

namespace HT.Witnesses.Topology.CWComplex.Classical.CellularApproximation

/-- The rationals with the discrete topology, `Γℚ`. -/
def DiscreteRat : Type := ℚ

instance : TopologicalSpace DiscreteRat := ⊥

instance : DiscreteTopology DiscreteRat := ⟨rfl⟩

/-- A rational as a point of `Γℚ`. -/
def toDisc : ℚ → DiscreteRat := id

/-- `Γℚ` is a CW complex: one `0`-cell per rational, no other cells. -/
instance : _root_.Topology.CWSpace DiscreteRat where

/-- `γ : Γℚ → ℚ`, the identity of the underlying set. -/
def ratMap : C(DiscreteRat, ℚ) := ⟨fun q => (q : ℚ), continuous_of_discreteTopology⟩

@[simp]
theorem ratMap_toDisc (x : ℚ) : ratMap (toDisc x) = x := rfl

/-- A map from a preconnected space to `ℚ` is constant. -/
theorem eq_of_preconnected {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : C(Y, ℚ)) (a b : Y) : f a = f b :=
  (isPreconnected_range f.continuous).subsingleton ⟨a, rfl⟩ ⟨b, rfl⟩

/-- A map from a nonempty preconnected space to `ℚ` lifts continuously through `γ`. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [Nonempty Y]
    (f : C(Y, ℚ)) : Continuous (fun y => toDisc (f y)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h : (fun y => toDisc (f y)) = fun _ => toDisc (f y₀) :=
    funext fun y => congrArg toDisc (eq_of_preconnected f y y₀)
  rw [h]
  exact continuous_const

/-- Joined points of `ℚ` are equal. -/
theorem eq_of_joined {x y : ℚ} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  have := eq_of_preconnected p.toContinuousMap 0 1
  simpa using this

/-- `Γℚ → ℚ` is a CW approximation of `ℚ`: the discrete rationals, `γ` the identity of the set.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered construction (pp. 77-78), run
on each path component (a point) of `ℚ`.
Catalogue: ht-con-cw-approximation. -/
def ratCWApproximation : _root_.Topology.CWApproximation ℚ where
  space := DiscreteRat
  map := ratMap
  bijective_zerothHomotopy := ⟨fun q q' h => by
      induction q
      induction q'
      exact congrArg _ (eq_of_joined (Quotient.exact h)),
    fun q => by
      induction q with
      | mk x => exact ⟨ZerothHomotopy.mk (toDisc x), rfl⟩⟩
  bijective_homotopyGroup := fun n z => ⟨fun q q' h => by
      induction q using Quotient.inductionOn with
      | h p =>
      induction q' using Quotient.inductionOn with
      | h p' =>
      obtain ⟨H⟩ := Quotient.exact h
      have hpp : p = p' := GenLoop.ext _ _ fun t => by
        have h0 := H.apply_zero t
        have h1 := H.apply_one t
        have := eq_of_preconnected H.toContinuousMap (0, t) (1, t)
        exact h0.symm.trans (this.trans h1)
      rw [hpp],
    fun q => by
      induction q using Quotient.inductionOn with
      | h p =>
      exact ⟨Quotient.mk _ ⟨⟨fun t => toDisc (p.1 t), continuous_lift p.1⟩,
        fun t ht => p.2 t ht⟩, rfl⟩⟩

end HT.Witnesses.Topology.CWComplex.Classical.CellularApproximation
