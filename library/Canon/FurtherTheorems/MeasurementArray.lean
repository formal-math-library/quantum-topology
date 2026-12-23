/-
Gates made by measurements on an array of anyons.
-/
import Canon.Anyon.MeasurementOnly

/-!
# Gates made by measurements on an array of anyons

Computational anyons of one charge stand in a row, with a maximally entangled pair between each
two neighbours. None of them moves: the gates are made by measuring the charges of pairs of anyons
that stand between one computational anyon and the next.

## Main definitions

* `FurtherTheorems.MeasurementArray.IsArraySimulable`: an operation on the computational anyons of the
  array is carried out by measurements between given neighbours.
* `FurtherTheorems.MeasurementArray.pairedArray`: the array, as a layout.
* `FurtherTheorems.MeasurementArray.exchangeMeasurements`: the measurements between two neighbours.
* `FurtherTheorems.MeasurementArray.IsSimulatedBy`: an operation on the computational anyons of a layout
  is carried out by measurements from a given set.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace FurtherTheorems.MeasurementArray

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The array of stationary anyons: `m + 1` computational anyons of charge `a` in a row, with one
maximally entangled pair between each two neighbours. From a computational anyon to the next the
charges are `a`, `ā`, `a`, `a`, of which the middle two are the pair. -/
def pairedArray {a : C} [ha : Simple a] (p : UnitaryDual a) : ℕ → List (Slot C)
  | 0 => [.anyon ha]
  | m + 1 => .anyon ha :: .pairDualFirst ha p :: pairedArray p m

/-- The computational anyons of the array all have the charge `a`. -/
theorem computationalCharges_pairedArray {a : C} [Simple a] (p : UnitaryDual a) : ∀ m : ℕ,
    computationalCharges (pairedArray p m) = List.ofFn fun _ : Fin (m + 1) => a
  | 0 => rfl
  | m + 1 => by
    rw [List.ofFn_succ, ← computationalCharges_pairedArray p m]
    rfl

/-- The measurements between the computational anyons `i` and `i + 1` of the array. Let `1`, `2`,
`3`, `4` be the four anyons from the one to the other, at the places `3 i`, …, `3 i + 3` of the row.
Measured are the pairs `1 2`, `2 3` and `2 4`, each along the segment from one of the two anyons to
the other, which for `2 4` passes behind `3`. -/
def exchangeMeasurements (N i : ℕ) : Set (PairCurve N) :=
  {γ | ∃ jk ∈ [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i + 1, 3 * i + 3)],
    γ.1 = segmentBraid N jk.1 jk.2 ∧ γ.2.val = jk.1}

variable [BraidedCategory C]

/-- The operation `U` on the computational anyons of the layout `l`, whose charges are `b`, is
carried out by pairwise charge measurements from the set `S`. This is `Anyon.IsMeasurementSimulable`
for a given layout and with the measurements restricted to `S`. -/
def IsSimulatedBy {n : ℕ} {b : Fin n → C} {l : List (Slot C)}
    (hl : computationalCharges l = List.ofFn b) (S : Set (PairCurve (allCharges l).length))
    (U : chargeObj b ⟶ chargeObj b) : Prop :=
  ∃ (P : AdaptiveProtocol (PairCurve (allCharges l).length) (SimpleClass C))
    (θ : List (SimpleClass C) → ℝ),
    (∀ h, ∀ γ ∈ P.next h, γ ∈ S) ∧
    (⨆ ψ : {ψ : TotalState (chargeObj b) // totalNormSq ψ = 1},
      P.expectedSteps totalInner (pairwiseEffect (allCharges l).get)
        (applyTotal (layoutPreparation b l hl) ψ.1)) < ⊤ ∧
    ∀ ψ : TotalState (chargeObj b), totalNormSq ψ = 1 →
      Filter.Tendsto (fun k => P.notHaltedProbability totalInner
          (pairwiseEffect (allCharges l).get) k (applyTotal (layoutPreparation b l hl) ψ))
        Filter.atTop (nhds 0) ∧
      ∀ h : List (SimpleClass C),
        P.HaltsWith totalInner (pairwiseEffect (allCharges l).get) h
          (applyTotal (layoutPreparation b l hl) ψ) →
        P.finalState totalInner (pairwiseEffect (allCharges l).get) h
          (applyTotal (layoutPreparation b l hl) ψ) =
          Complex.exp ((θ h : ℂ) * Complex.I) •
            applyTotal (U ≫ layoutPreparation b l hl) ψ

/-- The operation `U` on `m + 1` computational anyons of charge `a` is carried out **on the array of
stationary anyons** by measurements between neighbours. The computational anyons stand in a row with
one maximally entangled pair, of charges `ā` and `a`, between each two of them. An adaptive protocol
of pairwise charge measurements halts with probability `1` on every unit state `ψ` of the
computational anyons, after a mean number of measurements that is bounded for all `ψ` together. It
leaves them in the state `e^{iθ} U ψ`, with every entangled pair as it was at the start, where the
phase `θ` depends on the recorded outcomes alone.

Every measurement is made between the computational anyons `i` and `i + 1` for some `i` in `S`. If
`1`, `2`, `3`, `4` are the four anyons from the one to the other, it is that of the pair `1 2`, `2 3`
or `2 4`.

Convention: the row is one line, on which the two anyons of a pair are neighbours; `2 4` is measured along the segment that passes behind `3`; as a forced measurement takes at most `d²` attempts on average, the mean number of measurements is bounded. The source's array is the case that `S` is everything; a smaller `S` says more, such as that an exchange needs measurements between its two anyons alone.

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.6 -/
def IsArraySimulable {a : C} [Simple a] (p : UnitaryDual a) (m : ℕ) (S : Set (Fin m))
    (U : chargeObj (fun _ : Fin (m + 1) => a) ⟶ chargeObj (fun _ : Fin (m + 1) => a)) : Prop :=
  IsSimulatedBy (computationalCharges_pairedArray p m)
    {γ | ∃ i ∈ S, γ ∈ exchangeMeasurements _ i} U

end FurtherTheorems.MeasurementArray
