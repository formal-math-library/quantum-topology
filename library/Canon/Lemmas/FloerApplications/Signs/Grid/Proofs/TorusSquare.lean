/-
Lemmas only: the torus diagram of a grid counts signed rectangles once its broken pairs cancel.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.RectangleCounts
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Proofs.PairCounts
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.Assembly

/-!
# Signed rectangles from signed broken pairs

On the torus diagram of a grid the Maslov grading of states splits the indices of classes, whatever
their multiplicities at the basepoints, so the classes of index two between different states have
no bubbles.  Where their signed broken pairs cancel, the diagram counts signed rectangles.

## Main results

* `FarFloer.Signs.maslov_gridGenerators_sub_eq`: the grading.
* `FarFloer.Signs.hasRectangleCounts_of_square`: the signed rectangles.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Grid
open Grid (EmptyRectB State)
open scoped Manifold ContDiff

namespace FarFloer.Signs

variable {n : ℕ}

/-- The Maslov grading of states has the differences of the classes of the torus diagram. -/
theorem maslov_gridGenerators_sub_eq (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (a b : (torusDiagram G hn).Generator)
    (φ : WhitneyClass (torus (range ∘ (torusDiagram G hn).lower))
      (torus (range ∘ (torusDiagram G hn).upper)) a.1 b.1) (μ : ℤ)
    (nw : Fin (torusDiagram G hn).k → ℤ)
    (hμ : IsMaslovIndex (range ∘ (torusDiagram G hn).lower) (range ∘ (torusDiagram G hn).upper) φ μ)
    (hnw : ∀ i, IsClassMultiplicity (range ∘ (torusDiagram G hn).lower)
      (range ∘ (torusDiagram G hn).upper) ((torusDiagram G hn).w i) φ (nw i)) :
    G.maslov ((gridGenerators n).symm a) - G.maslov ((gridGenerators n).symm b) =
      maslovDifference μ nw := by
  obtain ⟨x, rfl⟩ := (gridGenerators n).surjective a
  obtain ⟨y, rfl⟩ := (gridGenerators n).surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact maslov_sub_eq_of_hasDegreeDifference G hn (fun x y φ μ f hμ hf =>
    (torusDiagram G hn).maslovIndex_eq_measures (gridGenerators n x) (gridGenerators n y) hμ hf)
    ⟨φ, μ, nw, hμ, hnw, rfl⟩

/-- **Signed rectangles from signed broken pairs.**  If on generic paths of the data marked at all
the squares the signed broken pairs over each class of index two between different generators are
finite in number and cancel, the torus diagram counts signed rectangles. -/
theorem hasRectangleCounts_of_square (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (hsq : ∀ A : AnalyticData (torusDiagram G hn), A.HoldsForGenericPath fun J =>
      ∀ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ (torusDiagram G hn).lower))
          (torus (range ∘ (torusDiagram G hn).upper))) (x z : (torusDiagram G hn).Generator)
        (χ : WhitneyClass (torus (range ∘ (torusDiagram G hn).lower))
          (torus (range ∘ (torusDiagram G hn).upper)) x.1 z.1), x ≠ z →
        IsMaslovIndex (range ∘ (torusDiagram G hn).lower) (range ∘ (torusDiagram G hn).upper) χ 2 →
        Finite (MinusDifferential.BrokenPair (torusDiagram G hn) J χ) ∧
          ∑ᶠ b : MinusDifferential.BrokenPair (torusDiagram G hn) J χ,
            o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
              o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0) :
    HasRectangleCounts G hn := by
  obtain ⟨A, hA⟩ := exists_analyticData G hn
  refine ⟨A, fun {P} hP => exists_rectangleCounts G hn A hA ?_ hP⟩
  obtain ⟨U, hUo, hUd, hU⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
    (P := fun b : Bool => if b then
      (fun J => ∀ (o : CoherentOrientation {K | A.IsPath K}
          (torus (range ∘ (torusDiagram G hn).lower)) (torus (range ∘ (torusDiagram G hn).upper)))
        (x y : (torusDiagram G hn).Generator)
        (φ : WhitneyClass (torus (range ∘ (torusDiagram G hn).lower))
          (torus (range ∘ (torusDiagram G hn).upper)) x.1 y.1),
        IsMaslovIndex (range ∘ (torusDiagram G hn).lower) (range ∘ (torusDiagram G hn).upper) φ 1 →
        ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (torusDiagram G hn).d → ℂ) J
          (torus (range ∘ (torusDiagram G hn).lower)) (torus (range ∘ (torusDiagram G hn).upper))
          x.1 y.1 φ,
          o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1)
      else fun J => ∀ (o : CoherentOrientation {K | A.IsPath K}
          (torus (range ∘ (torusDiagram G hn).lower)) (torus (range ∘ (torusDiagram G hn).upper)))
        (x z : (torusDiagram G hn).Generator)
        (χ : WhitneyClass (torus (range ∘ (torusDiagram G hn).lower))
          (torus (range ∘ (torusDiagram G hn).upper)) x.1 z.1), x ≠ z →
        IsMaslovIndex (range ∘ (torusDiagram G hn).lower) (range ∘ (torusDiagram G hn).upper) χ 2 →
        Finite (MinusDifferential.BrokenPair (torusDiagram G hn) J χ) ∧
          ∑ᶠ b : MinusDifferential.BrokenPair (torusDiagram G hn) J χ,
            o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
              o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0)
    fun b => by
      cases b
      · exact hsq A
      · exact holdsForGenericPath_diskSign_eq_one_or A
  refine ⟨U, hUo, hUd, fun J hJ o => ⟨fun x y φ hφ => ?_, fun x z χ hxz hχ => ?_⟩⟩
  · exact hU J hJ true o (gridGenerators n x) (gridGenerators n y) φ hφ
  · obtain ⟨hfin, h0⟩ := hU J hJ false o (gridGenerators n x)
      (gridGenerators n z) χ ((gridGenerators n).injective.ne hxz) hχ
    have h := finsum_classPairs_eq_zero (D := torusDiagram G hn) (x := gridGenerators n x)
      (z := gridGenerators n z) (χ := χ) o J hfin h0
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (finsum_comp_equiv ((Equiv.sigmaCongrLeft (β := fun w =>
      WhitneyClass (torus (range ∘ (torusDiagram G hn).lower))
          (torus (range ∘ (torusDiagram G hn).upper))
          (gridGenerators n x : SymmetricProductSpace AngleTorus n) w.1 ×
        WhitneyClass (torus (range ∘ (torusDiagram G hn).lower))
          (torus (range ∘ (torusDiagram G hn).upper)) w.1
          (gridGenerators n z : SymmetricProductSpace AngleTorus n))
      (gridGenerators n)).subtypeEquiv fun _ => Iff.rfl))
    rfl

end FarFloer.Signs

end
