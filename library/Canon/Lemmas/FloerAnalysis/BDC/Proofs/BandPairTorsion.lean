/-
One grading carries the hat homology of a manifold with a band pair as diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandPairHomology
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandPairDegrees
import Canon.Lemmas.FloerAnalysis.INV.Proofs.SphereHomology

/-!
# The carrier of a manifold with a band pair

Between any two generators of a band pair with one basepoint there is exactly one degree, the
difference of the numbers of bands with the first crossing, so the generators of one degree are
counted by a binomial coefficient.  At generic paths its differential vanishes, and the invariance
under moves keeps relative degrees.  Hence in every admissible diagram of the manifold the hat
complex is equivalent to a carrier without differential with binomial numbers of generators by
degree, the homology of a connected sum of copies of `S² × S¹`.

## Main definitions

* `FloerAnalysis.HasBinomialCarrier`: the carrier.

## Main results

* `FloerAnalysis.BDC.hasDegreeDifference_iff_of_isBandPair`: the grading of a band pair.
* `FloerAnalysis.BDC.hasBinomialCarrier_of_isBandPair`: the carrier in every diagram.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The hat complex of a diagram at a path is equivalent to a complex without differential in
which one integer function gives all degrees and takes the value `j` on `r.choose j`
generators. -/
def HasBinomialCarrier (r : ℕ) (D : PointedDiagram)
    (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (deg : G → G → ℤ → Prop) (gr : G → ℤ),
    AreFilteredHomotopyEquivalent (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) deg
      (fun _ => (0 : ℤ)) (D.hatDifferential J) D.HasDegreeDifference (fun _ => (0 : ℤ)) ∧
    (∀ x y m, deg x y m ↔ m = gr x - gr y) ∧
    ∀ j : ℤ, (Finset.univ.filter fun x => gr x = j).card =
      if 0 ≤ j then r.choose j.toNat else 0

/-- Binomial numbers are symmetric. -/
theorem ite_choose_symm (r : ℕ) (j : ℤ) :
    (if 0 ≤ (r : ℤ) - j then r.choose ((r : ℤ) - j).toNat else 0) =
      if 0 ≤ j then r.choose j.toNat else 0 := by
  rcases lt_or_ge j 0 with h | h
  · rw [if_neg (by omega : ¬0 ≤ j), if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  · rcases lt_or_ge (r : ℤ) j with h' | h'
    · rw [if_neg (by omega : ¬0 ≤ (r : ℤ) - j), if_pos h, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [if_pos (by omega), if_pos h, show ((r : ℤ) - j).toNat = r - j.toNat by omega,
        Nat.choose_symm (by omega)]

/-- Among the choices of one of two in each of `d` places those with `j` first choices are
counted by a binomial number. -/
theorem card_filter_sum_ite_eq (d : ℕ) (j : ℤ) :
    (Finset.univ.filter fun f : Fin d → Bool => (∑ i, if f i then (1 : ℤ) else 0) = j).card =
      if 0 ≤ j then d.choose j.toNat else 0 := by
  have hsum : ∀ f : Fin d → Bool, (∑ i, if f i then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun i => f i = true).card : ℤ) := fun f => by
    rw [Finset.sum_boole]
  simp only [hsum]
  split_ifs with hj
  · rw [show d.choose j.toNat = (Finset.powersetCard j.toNat (Finset.univ : Finset (Fin d))).card by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_nbij' (fun f => Finset.univ.filter fun i => f i = true)
      (fun s i => decide (i ∈ s)) (fun f hf => ?_) (fun s hs => ?_) (fun f _ => ?_) fun s _ => ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      simp [Finset.mem_powersetCard]
      omega
    · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
      simp [hs.2]
      omega
    · funext i
      simp
    · ext i
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ h
    omega

namespace BDC

open Isotopy

variable {D : PointedDiagram}

/-- **The grading of a band pair with one basepoint**: one integer function gives all relative
degrees, and it takes the value `j` as often as `j` of `d` bands can be chosen. -/
theorem hasDegreeDifference_iff_of_isBandPair {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandPair D G) (hk : D.k = 1) [Fintype D.Generator] :
    ∃ gr : D.Generator → ℤ, (∀ x y m, D.HasDegreeDifference x y m ↔ m = gr x - gr y) ∧
      ∀ j, (Finset.univ.filter fun x => gr x = j).card =
        if 0 ≤ j then D.d.choose j.toNat else 0 := by
  obtain ⟨R, hR⟩ := hG.exists_pairRealisation
  let σ := (Equiv.ofBijective _ R.bijective_generator).symm
  refine ⟨fun x => ∑ i, if σ x i then 1 else 0, fun x y m => ?_, fun j => ?_⟩
  swap
  · rw [← card_filter_sum_ite_eq]
    exact Finset.card_equiv σ fun x => by simp
  obtain ⟨x, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  have hσ : ∀ z, σ (R.generator z) = z := fun z =>
    (Equiv.ofBijective _ R.bijective_generator).symm_apply_apply z
  have hdiff : ∑ i, choiceDiff x y i =
      (∑ i, if σ (R.generator x) i then (1 : ℤ) else 0) -
        ∑ i, if σ (R.generator y) i then (1 : ℤ) else 0 := by
    rw [hσ, hσ, ← Finset.sum_sub_distrib]
    rfl
  refine ⟨fun h => (eq_sum_choiceDiff_of_hasDegreeDifference R hk h).trans hdiff, ?_⟩
  rintro rfl
  rw [← hdiff]
  let v : Fin D.d × Bool → ℤ := fun j => if j.2 then choiceDiff x y j.1 else 0
  have hv : ∀ i, pairValue v i = choiceDiff x y i := fun i => by simp [pairValue, v]
  obtain ⟨φ, hφ⟩ := hG.exists_isDomain_spread hR x y hv fun i => Or.inr (by simp [v])
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  have hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ :=
    (hφ.isWFree_iff D.w_notMem).2 fun i =>
      R.table.spread_eq_zero v (mem_range_self i) (mem_connectedComponentIn (D.w_notMem i))
  have := R.index_eq hφ hμ
  rw [Finset.sum_congr rfl fun i _ => hv i] at this
  exact this ▸ PointedDiagram.hasDegreeDifference_of_isWFree hμ hw

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

open CodeCells (CountsPolygons)

/-- **The carrier of a manifold with a band pair**: when a diagram of the manifold with one
basepoint is a band pair of `d` bands, at generic paths of every admissible diagram with one
basepoint the hat complex has a binomial carrier. -/
theorem hasBinomialCarrier_of_isBandPair (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hk : D.k = 1) (hD : D.IsDiagramOf o) {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandPair D G) {D' : PointedDiagram} (hk' : D'.k = 1) (hD' : D'.IsDiagramOf o)
    (hA' : D'.IsAdmissible) (A' : AnalyticData D') :
    A'.HoldsForGenericPath fun J => HasBinomialCarrier D.d D' J := by
  obtain ⟨R, -⟩ := hG.exists_pairRealisation
  have hA := INV.isAdmissible_of_pairRealisation R
  have : Finite D.Generator := Finite.of_equiv _ (Equiv.ofBijective _ R.bijective_generator)
  have := Fintype.ofFinite D.Generator
  obtain ⟨gr, hgr, hcard⟩ := hasDegreeDifference_iff_of_isBandPair hG hk
  have h := hjoin D D' hk hk' hD hD' hA hA'
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨P, P', hP, ⟨U, hU, hUd, hUP⟩, he⟩ :=
    (BP.areEquivalentForAllData_of_joined I (INV.isFiltered_empty h.1)
      (INV.reflTransGen_filteredStep ⟨D, ∅⟩ rfl h.2).2).2 A A'
  obtain ⟨J₀, hJ₀, hJc⟩ := INV.exists_and A.toNearlySymmetricData hP (hcounts D A R.isNiceDiagram)
  have h0 := hG.hatDifferential_eq_zero (CodeCells.indexOneDomainsArePolygons R.isNiceDiagram) hJc
  refine ⟨U, hU, hUd, fun J hJ => ⟨D.Generator, inferInstance, D.HasDegreeDifference, gr, ?_,
    hgr, hcard⟩⟩
  have := (he _ J.1 hJ₀ (hUP J hJ)).1
  rwa [h0] at this

end BDC

end FloerAnalysis

end
