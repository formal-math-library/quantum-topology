/-
The disc counts of a nice diagram at a generic path, from the count at the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Assembly of the disc counts of a nice diagram

A disc of index one that avoids the basepoints of a nice diagram has a polygon as domain, for
every nearly symmetric path.  The classes with one polygon as domain that carry discs for a path
are finitely many, as their multiplicities at the marked points are bounded by the domain.  So if
the orbits of one class change by an even number between regular paths, their union over these
classes is odd for a regular path as soon as it is one orbit at the complex structure, where the
discs are regular.

Regularity of a generic path follows from the index of the linearisation at the discs.  Four
inputs are hypotheses: that index, the count and regularity at the complex structure, the
invariance of the parity, and the shape of a positive domain of index one.

## Main results

* `FloerAnalysis.NICE.odd_ncard_biUnion_iff`: parity of a disjoint union, piece by piece.
* `FloerAnalysis.NICE.odd_ncard_biUnion_discs`: the odd count of the classes with one domain.
* `FloerAnalysis.NICE.holdsForGenericPath_counts`: the statement of `counts_in_nice_diagrams`
  from the four inputs.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis.NICE

/-- The parity of a disjoint union over finitely many pieces depends only on those of the
pieces. -/
theorem odd_ncard_biUnion_iff {ι α : Type*} {T : Set ι} (hT : T.Finite) {F G : ι → Set α}
    (hF : ∀ i ∈ T, (F i).Finite) (hG : ∀ i ∈ T, (G i).Finite) (hFd : T.PairwiseDisjoint F)
    (hGd : T.PairwiseDisjoint G) (h : ∀ i ∈ T, (F i).ncard % 2 = (G i).ncard % 2) :
    Odd (⋃ i ∈ T, F i).ncard ↔ Odd (⋃ i ∈ T, G i).ncard := by
  rw [hT.ncard_biUnion hF hFd, hT.ncard_biUnion hG hGd, finsum_mem_eq_finite_toFinset_sum _ hT,
    finsum_mem_eq_finite_toFinset_sum _ hT, Nat.odd_iff, Nat.odd_iff, Finset.sum_nat_mod,
    Finset.sum_congr rfl fun i hi => h i (hT.mem_toFinset.1 hi), ← Finset.sum_nat_mod]

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **An odd count from one orbit at the complex structure.**  Let the classes with the domain `f`
have one orbit of discs at the complex structure, with regular discs, and let the parity of the
orbits of each of them agree between a path `J`, at which the discs of index one are regular, and
the complex structure.  Then for `J` these classes have an odd number of orbits. -/
theorem odd_ncard_biUnion_discs {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hG : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ,
        TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hmodel : (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 ∧
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
            (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ,
          TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hparity : ∀ J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      A.IsPath J' → ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ,
        TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ,
        TR.IsRegularDisc p J' (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard % 2 =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard % 2) :
    Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard := by
  set J₀ := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)
  have hJ₀ : A.IsPath J₀ := A.isPath_complexStructurePath
  let M : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 →
        Set (Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
    fun K ψ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ
  set Dom := {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
    IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f} with hDom
  have hwoff : ∀ m, D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun m => D.w_notMem m
  -- the classes with this domain avoid the basepoints and have index one
  have hclass : ∀ ψ ∈ Dom, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
      ∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ ν → ν = 1 := fun ψ hψ => by
    obtain ⟨⟨ν, hν, huniq⟩, -, hform⟩ :=
      existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ
    have hν1 : ν = 1 := by
      exact_mod_cast (hform ν f hν hψ).trans
        ((existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 1 f hμ hf).symm
    subst hν1
    exact ⟨((show IsDomain _ _ ψ f from hψ).isWFree_iff hwoff).2
      ((hf.isWFree_iff hwoff).1 hw), hν, huniq⟩
  -- their discs are regular at both paths
  have hpar : ∀ ψ ∈ Dom, (M J ψ).Finite ∧ (M J₀ ψ).Finite ∧
      (M J ψ).ncard % 2 = (M J₀ ψ).ncard % 2 := fun ψ hψ => by
    exact hparity J₀ hJ₀ ψ hψ (hclass ψ hψ).1 (hclass ψ hψ).2.1 (hG ψ (hclass ψ hψ).2.1)
      (hmodel.2 ψ hψ)
  -- finitely many of them carry discs
  obtain ⟨K, ⟨hfin, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ q ∈ A.marked, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun q hq h => disjoint_left.1 hoff hq (by rwa [iUnion_union_distrib])
  obtain ⟨N, hN⟩ := (hfin.image fun q => (f q).toNat).bddAbove
  have hfinite : ∀ L, A.IsPath L → {ψ | ψ ∈ Dom ∧ (M L ψ).Nonempty}.Finite :=
    fun L hL => (finite_bounded_classes A hL x y 1 N).subset fun ψ hψ =>
      ⟨(hclass ψ hψ.1).1, (hclass ψ hψ.1).2.1, hψ.2, fun q hq n hn =>
        ((hψ.1 q (hmarked q hq) n).1 hn).trans_le
          ((Int.self_le_toNat _).trans (Int.ofNat_le.2 (hN (mem_image_of_mem _ hq))))⟩
  set T := {ψ | ψ ∈ Dom ∧ (M J ψ).Nonempty} ∪ {ψ | ψ ∈ Dom ∧ (M J₀ ψ).Nonempty} with hT
  have hTdom : ∀ ψ ∈ T, ψ ∈ Dom := fun ψ h => h.elim And.left And.left
  have hunion : ∀ L, (∀ ψ ∈ Dom, (M L ψ).Nonempty → ψ ∈ T) →
      (⋃ ψ ∈ Dom, M L ψ) = ⋃ ψ ∈ T, M L ψ := fun L hL =>
    Subset.antisymm (iUnion₂_subset fun ψ hψ O hO => mem_biUnion (hL ψ hψ ⟨O, hO⟩) hO)
      (biUnion_subset_biUnion_left hTdom)
  have hdisj : ∀ L, T.PairwiseDisjoint (M L) := fun L ψ _ ψ' _ hne =>
    disjoint_left.2 fun O h h' => hne (eq_of_mem_unparametrizedModuli h h')
  show Odd (⋃ ψ ∈ Dom, M J ψ).ncard
  rw [hunion J fun ψ h h' => Or.inl ⟨h, h'⟩,
    odd_ncard_biUnion_iff ((hfinite J hJ).union (hfinite J₀ hJ₀))
      (fun ψ h => (hpar ψ (hTdom ψ h)).1) (fun ψ h => (hpar ψ (hTdom ψ h)).2.1)
      (hdisj J) (hdisj J₀) (fun ψ h => (hpar ψ (hTdom ψ h)).2.2),
    ← hunion J₀ fun ψ h h' => Or.inr ⟨h, h'⟩]
  exact (show (⋃ ψ ∈ Dom, M J₀ ψ).ncard = 1 from hmodel.1) ▸ odd_one

/-- **The counts in a nice diagram, assembled.**  Let the linearisation at each disc have the
Maslov index as index, so that generic paths are regular, let the orbits at the complex structure
over all classes with one polygon as domain be one, with regular discs, let
the parity of the orbits of a class of index one that avoids the basepoints agree between paths
regular at it, and let a positive domain of index one be a polygon.  Then the discs of index one
avoiding the basepoints are counted by polygons. -/
theorem holdsForGenericPath_counts
    (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : TR.HasDiscIndex A p)
    (hmodel : ∀ (x y : D.Generator) (f : D.Surface → ℤ), (∀ m, f (D.w m) = 0) →
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
      (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 ∧
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
            (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ,
          TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hparity : ∀ J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      A.IsPath J → A.IsPath J' → ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ,
        TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ,
        TR.IsRegularDisc p J' (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard % 2 =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard % 2)
    (hshape : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) → (∀ m, f (D.w m) = 0) →
      ((1 : ℤ) : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 →
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) :
    A.HoldsForGenericPath fun J =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅) := by
  refine TR.holdsForGenericPath_regularDiscs A hp hp' hindex fun J hG x y φ hw hμ => ?_
  have hJ : A.IsPath J.1 := J.2
  refine ⟨fun f hf hpoly => ?_, fun hno => eq_empty_iff_forall_notMem.2 fun u hu => ?_⟩
  swap
  · obtain ⟨f, hf, hpos, hf0, hform⟩ := Cells.exists_domain_of_mem_moduliSpace A hJ hu hw hμ
    exact hno ⟨f, hf, hshape x y φ f hf hpos hf0 hform⟩
  set M : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 →
        Set (Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
    fun K ψ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ
  set Dom := {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
    IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f}
  have hodd : Odd (⋃ ψ ∈ Dom, M J.1 ψ).ncard := by
    refine odd_ncard_biUnion_discs A (p := p) hJ hf hw hμ (fun ψ hψ u hu => ?_)
      (hmodel x y f (fun m => (hw m _).1 ((hf _ (D.w_notMem m) _).2 rfl)) hpoly)
      fun J' hJ' ψ _ => hparity J.1 J' hJ hJ' x y ψ
    obtain ⟨hdisc, hcls⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact hG x y u hdisc (CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ).1.unique hν hψ)
      hdisc.1 hcls)
  refine ⟨fun hgk => ?_, hodd⟩
  rwa [show (⋃ ψ ∈ Dom, M J.1 ψ) = M J.1 φ from Subset.antisymm
    (iUnion₂_subset fun ψ hψ => (D.eq_of_isDomain hgk hψ hf) ▸ subset_rfl)
    (subset_biUnion_of_mem hf)] at hodd

end FloerAnalysis.NICE
