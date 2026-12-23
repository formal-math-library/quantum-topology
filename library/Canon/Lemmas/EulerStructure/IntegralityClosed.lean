/-
The maximal abelian torsion of a closed orientable 3-manifold lies in the second term of the
filtration of `Q(H₁)`.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.GroupRing.Filtration
import Canon.Lemmas.CWComplex.ThreeManifoldDim
import Canon.Lemmas.CWComplex.ThreeManifoldTopMinors
import Canon.Lemmas.EulerStructure.IntegralityCore
import Canon.Lemmas.GroupRing.Independent
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.SingularHomology.Betti
import Canon.Manifold.Orientation

/-!
# Integrality of the maximal abelian torsion of a closed 3-manifold

Let `M` be a compact connected orientable 3-manifold with empty boundary, with a finite CW
structure, an Euler structure `e` and a homology orientation `ω`, and let `q ∈ Q(H)`,
`H = H₁(M)`, be the maximal abelian torsion `τ(M, e, ω)`.

* `Topology.CWComplex.IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_boundary_eq_empty`:
  if `b₁(M) ≥ 1`, then `q ∈ (ℤ[H])₂`.
* `Topology.CWComplex.IsMaximalAbelianTorsion.mem_range_of_boundary_eq_empty`: if `b₁(M) ≥ 2`,
  then `q` lies in the image of `ℤ[H]`.

These are the closed cases of Turaev's Lemma 7.3.1, for a given torsion `q`; they are read off
`Topology.CWComplex.IsMaximalAbelianTorsion.mem_fractionFiltration_two`, the ideal of the
maximal minors of the third boundary matrix of the maximal abelian covering containing the
augmentation ideal when `H₃(M) ≠ 0`.
-/

universe u

open scoped Manifold

open CategoryTheory AlgebraicTopology

namespace Topology.CWComplex

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ((⊤ : ℕ∞) : WithTop ℕ∞) M]

/-- The maximal abelian torsion of a closed connected orientable 3-manifold with `b₁ ≥ 1` lies
in the second term `(ℤ[H])₂` of the filtration of `Q(H)`, `H = H₁(M)`. -/
theorem IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_boundary_eq_empty
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hemp : (𝓡∂ 3).boundary M = ∅)
    [cw : Topology.CWComplex (Set.univ : Set M)]
    [fin : Topology.CWComplex.Finite (Set.univ : Set M)]
    (e : EulerStructure M) (ω : HomologyOrientation M)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
    (hq : IsMaximalAbelianTorsion e ω q) (hb : 1 ≤ bettiNumber 1 M) :
    q ∈ GroupRing.fractionFiltration (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) 2 := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := M)
  have hdim : ∀ n, 3 < n → IsEmpty (cell (Set.univ : Set M) n) := fun n hn =>
    Topology.CWComplex.isEmpty_cell_of_three_lt n hn
  have := hp.1.toMultiplicative.toContinuousConstSMul
  have := hp.2.1
  have : IsManifold (𝓡∂ 3) 1 M :=
    IsManifold.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  have : Group.FG (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    GroupFG.iff_add_fg.2 (homology_one_fg (X := M))
  have hrank : bettiNumber 1 M =
      @Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) _ _ (AddCommGroup.toIntModule _) :=
    (bettiNumber_eq_rank 1 M).trans
      (congrArg (fun inst : Module ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => @Module.rank ℤ _ _ _ inst)
        (Subsingleton.elim _ _))
  rw [hrank] at hb
  obtain ⟨h₀, hh₀⟩ := GroupRing.exists_not_isOfFinOrder_of_rank_pos
    (lt_of_lt_of_le zero_lt_one hb)
  exact IsMaximalAbelianTorsion.mem_fractionFiltration_two hp e ω q hq hdim hh₀
    fun f N ord b hb g =>
      of_sub_one_mem_span_range_det_basisMatrix_top hp.1.toMultiplicative f ord b hb 2
        (Manifold.nontrivial_homology_three_of_isOrientableB hor hemp) g

/-- The maximal abelian torsion of a closed connected orientable 3-manifold with `b₁ ≥ 2` lies
in the image of the group ring `ℤ[H]`, `H = H₁(M)`. -/
theorem IsMaximalAbelianTorsion.mem_range_of_boundary_eq_empty
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hemp : (𝓡∂ 3).boundary M = ∅)
    [cw : Topology.CWComplex (Set.univ : Set M)]
    [fin : Topology.CWComplex.Finite (Set.univ : Set M)]
    (e : EulerStructure M) (ω : HomologyOrientation M)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
    (hq : IsMaximalAbelianTorsion e ω q) (hb : 2 ≤ bettiNumber 1 M) :
    q ∈ (algebraMap (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))
      (FractionRing (MonoidAlgebra ℤ (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))).range := by
  have h2 := IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_boundary_eq_empty hor hemp
    e ω q hq (le_trans (by norm_num) hb)
  have : Group.FG (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    GroupFG.iff_add_fg.2 (homology_one_fg (X := M))
  have hrank : bettiNumber 1 M =
      @Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) _ _ (AddCommGroup.toIntModule _) :=
    (bettiNumber_eq_rank 1 M).trans
      (congrArg (fun inst : Module ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => @Module.rank ℤ _ _ _ inst)
        (Subsingleton.elim _ _))
  rw [hrank] at hb
  obtain ⟨t₁, t₂, hind⟩ := GroupRing.exists_independent_of_two_le_rank hb
  rw [← GroupRing.mem_fractionFiltration_zero_iff,
    ← GroupRing.fractionFiltration_eq_zero_of_independent hind 2]
  exact h2

end Topology.CWComplex
