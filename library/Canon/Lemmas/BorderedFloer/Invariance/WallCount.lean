/-
The count of the curves of index zero that appear along a path of structures.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.Curves
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.Invariance.ChangeOfStructure

/-!
# Counting the curves on the walls

For a path of structures split over one neighbourhood of the puncture the wall count over an
interval of moments counts the pairs of a moment and a curve of index zero, up to translation,
whose class is not zero.  Such a curve leads through the pairs that its chords leave occupied, and
without chords its class is a provincial step.  So the change of the structure from one end of the
path to the other is a homotopy equivalence as soon as, for each finite set of sequences, the path
divides into finitely many intervals over which the boundary of the wall count is the change of the
counts.

## Main definitions

* `BorderedFloer.wallCount`: the count.

## Main results

* `BorderedFloer.respectsPairs_wallCount`: the pairs along the curves.
* `BorderedFloer.isProvincialStep_of_wallCount`: the steps of curves without chords.
* `BorderedFloer.isHomotopyEquivalent_of_wallParity`: the equivalence along a path.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- The number mod two of the pairs of a moment in `I` and a curve of index zero and non-zero
class for the structure of that moment, up to translation. -/
def wallCount (γ : ℝ → H.StructureFamily) (I : Set ℝ) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  (({p | p.1 ∈ I ∧ ∃ n, (∃ a ∉ H.alphaSet ∪ H.betaSet, n a ≠ 0) ∧
      H.embeddedIndex x y n ρs = 0 ∧ p.2 ∈ H.imageModuliSpace (γ p.1) x y n ρs} :
    Set (ℝ × Set (Set (H.Surface × ℂ)))).ncard : ZMod 2)

variable {γ : ℝ → H.StructureFamily} {I : Set ℝ} {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- A non-zero wall count has a curve. -/
theorem exists_curve_of_wallCount_ne_zero (hne : wallCount H γ I x y ρs ≠ 0) :
    ∃ τ ∈ I, ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      H.IsEmbeddedCurve (γ τ) x y ρs Pm Pp E u v ∧ H.IsDomain u n ∧
        ∃ a ∉ H.alphaSet ∪ H.betaSet, n a ≠ 0 := by
  obtain ⟨⟨τ, O⟩, hτ, n, hn0, -, C, ⟨X, iT, iC, Pm, Pp, E, u, v, hc, hn, -⟩, -⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h => hne (by rw [wallCount, h, Nat.cast_zero])
  exact ⟨τ, hτ, X, iT, iC, Pm, Pp, E, u, v, n, hc, hn, hn0⟩

variable (hV : V ∈ 𝓝 H.puncture)
  (hγ : ∀ τ ∈ I, (γ τ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hV hγ

/-- **The pairs along the curves on the walls.** -/
theorem respectsPairs_wallCount :
    RespectsPairs Z H.occupied H.occupied (wallCount H γ I) := by
  intro x y ρs hne
  obtain ⟨τ, hτ, X, _, _, Pm, Pp, E, u, v, n, hc, -, -⟩ := exists_curve_of_wallCount_ne_zero hne
  obtain ⟨_, _⟩ := hc.source
  exact CurveOccupancy.occupiedAfter_eq hc hV fun s hs a ha w => ((hγ τ hτ).2 s hs).2 a ha w

/-- **A curve on a wall without chords is a provincial step.** -/
theorem isProvincialStep_of_wallCount (hne : wallCount H γ I x y [] ≠ 0) :
    Boundedness.IsProvincialStep H x y := by
  obtain ⟨τ, hτ, X, _, _, Pm, Pp, E, u, v, n, hc, hn, hn0⟩ :=
    exists_curve_of_wallCount_ne_zero hne
  obtain ⟨_, _⟩ := hc.source
  refine ⟨n, Boundedness.isPositiveDomain_of_isCurve hc (hγ τ hτ) hn, fun a ha => ?_, hn0⟩
  obtain ⟨s, t, hs, ht, rfl, hoff⟩ := EastInfinity.exists_polar ha.1
    fun h => ha.2 (h ▸ Or.inl (Or.inl rfl))
  rw [EastInfinity.domain_eq_chordCount hc hV
    (fun s hs a ha w => ((hγ τ hτ).2 s hs).2 a ha w) hn hs ht (hoff ha.2)]
  simp [EastInfinity.chordCount]

omit hV hγ

variable [Fintype H.Generator]

variable (H) in
/-- Over the interval from `a` to `b` the boundary of the wall count is the change of the counts
at the sequences in `S`. -/
def WallParity (γ : ℝ → H.StructureFamily)
    (S : Set (List (Finset (Fin (4 * k) × Fin (4 * k))))) (a b : ℝ) : Prop :=
  a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ ∀ x z, ∀ ρs ∈ S, (∀ ρ ∈ ρs, ρ.Nonempty) →
    IsChordChain Z (H.occupied x) ρs →
      countBoundary (γ a) (γ b) (wallCount H γ (Ioo a b)) x z ρs =
        H.curveCount (γ b) x z ρs + H.curveCount (γ a) x z ρs

/-- **Invariance along a path of structures.** -/
theorem isHomotopyEquivalent_of_wallParity (hadm : H.IsProvinciallyAdmissible)
    (hV : V ∈ 𝓝 H.puncture)
    (hγ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (γ τ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : ∀ S : Set (List (Finset (Fin (4 * k) × Fin (4 * k)))), S.Finite →
      Relation.ReflTransGen (WallParity H γ S) 0 1)
    {M M' : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule (γ 0) M)
    (hM' : H.IsTypeAModule (γ 1) M') : M.IsHomotopyEquivalent M' := by
  refine isHomotopyEquivalent_of_walls hadm (fun S hS => ?_) hM hM'
  refine (h S hS).lift γ fun a b ⟨ha, hb, hpar⟩ => ⟨wallCount H γ (Ioo a b), ?_, ?_, hpar⟩
  · exact respectsPairs_wallCount hV fun τ hτ =>
      hγ τ ⟨ha.1.trans hτ.1.le, hτ.2.le.trans hb.2⟩
  · exact fun x y => isProvincialStep_of_wallCount hV fun τ hτ =>
      hγ τ ⟨ha.1.trans hτ.1.le, hτ.2.le.trans hb.2⟩

end BorderedFloer
