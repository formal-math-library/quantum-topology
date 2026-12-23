import Canon.Cluster.ToricSeedAlgebra
import Canon.Cluster.ToricSeedUpperBound
import Canon.Lemmas.Cluster.ToricSeedClass
import Canon.Lemmas.Cluster.ToricSeedTorus
import Canon.Lemmas.Cluster.UpperBound

/-!
# The upper bound of a pair of a toric frame and an exchange matrix is invariant under mutation

Berenstein and Zelevinsky's Theorem 5.1 for their quantum seeds, whose exchange matrices have a
skew-symmetrizable principal part: the upper bound does not change under mutation. Each column of
the exchange matrix of a pair gives a quantum seed with one exchangeable index, all with the
toric frame of the pair, and the invariance is read off from the step
`Cluster.QuantumSeed.mem_torus_mutate_of_mem_torus_mutate` for two such seeds.

## Main results

* `Cluster.ToricSeed.Labelling.upperBound_mutate`: the upper bound of the mutation of a pair is
  that of the pair.
* `Cluster.ToricSeed.MutationEquiv.upperBound_eq`: mutation equivalent quantum seeds have the
  same upper bound.
* `Cluster.ToricSeed.clusterAlgebra_le_upperBound`: the quantum cluster algebra of a class lies in
  the upper bound of a seed of the class.
-/

namespace Cluster

namespace ToricSeed

open Skein Matrix

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace Labelling

variable (S : Labelling ω ι)

/-- The seeds with one exchangeable index that the columns of a pair give have the same frame. -/
theorem sameFrame_seedAt (i j : S.ex) : (S.seedAt i).SameFrame (S.seedAt j) := ⟨rfl, rfl⟩

/-- An element lies in the torus of a pair exactly when it lies in the based quantum torus of
the seed with one exchangeable index of any of its columns. -/
theorem mem_frameTorus_iff_mem_torus_seedAt (i : S.ex)
    {x : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω} :
    x ∈ frameTorus S.M ↔ x ∈ (S.seedAt i).torus :=
  S.mem_adjoin_range_M_iff

/-- The seed of the column of `i` of the mutation of a pair at `i` is the mutation of the seed of
that column. -/
theorem seedAt_mutate_eq (i : S.ex) :
    (S.mutate i).seedAt i = (S.seedAt i).mutate (S.idx i) :=
  (S.isMutation_seedAt_mutate i).eq_mutate

/-- An element of the tori of a pair, of its mutation at `i` and of the further mutation of the
latter at `j` lies in the torus of the mutation of the pair at `j`. -/
theorem mem_frameTorus_mutate_of_mem_mutate_mutate {i j : S.ex} (hij : i ≠ j)
    {y : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω} (hy : y ∈ frameTorus S.M)
    (hyi : y ∈ frameTorus (S.mutate i).M) (hyj : y ∈ frameTorus ((S.mutate i).mutate j).M) :
    y ∈ frameTorus (S.mutate j).M := by
  have hij' : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
  rw [(S.mutate j).mem_frameTorus_iff_mem_torus_seedAt j, S.seedAt_mutate_eq j]
  rw [S.mem_frameTorus_iff_mem_torus_seedAt i] at hy
  rw [(S.mutate i).mem_frameTorus_iff_mem_torus_seedAt i, S.seedAt_mutate_eq i] at hyi
  have hyj' : y ∈ (((S.mutate i).seedAt j).mutate ((S.mutate i).idx j)).torus := by
    rw [← (S.mutate i).seedAt_mutate_eq j]
    exact ((S.mutate i).mutate j).mem_frameTorus_iff_mem_torus_seedAt j |>.1 hyj
  have hU : ((S.seedAt i).mutate (S.idx i)).SameFrame ((S.mutate i).seedAt j) := by
    rw [← S.seedAt_mutate_eq i]
    exact (S.mutate i).sameFrame_seedAt i j
  refine (S.seedAt i).mem_torus_mutate_of_mem_torus_mutate (S.sameFrame_seedAt i j) hij' hU
    ?_ (fun l hl => ?_) hy hyi hyj'
  · change -(matrixMutation (fun l : S.ex => (l : ι)) S.B i (i : ι) j) = - -S.B (i : ι) j
    rw [matrixMutation_of_eq _ _ _ _ _ (Or.inl rfl)]
  · change -(matrixMutation (fun l : S.ex => (l : ι)) S.B i l j) =
      -S.B l j + max (-S.B l i) 0 * -S.B (i : ι) j + -S.B l i * max (- -S.B (i : ι) j) 0
    rw [matrixMutation_of_ne (fun l : S.ex => (l : ι)) S.B i l j hl (Ne.symm hij), neg_neg]
    have h1 := max_zero_sub_max_neg_zero (S.B l i)
    have h2 := max_zero_sub_max_neg_zero (S.B (i : ι) j)
    linear_combination (-S.B (i : ι) j) * h1 + S.B l i * h2

/-- The upper bound of the mutation of a pair lies in the upper bound of the pair. -/
theorem upperBound_mutate_le (i : S.ex) : (S.mutate i).upperBound ≤ S.upperBound := by
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Algebra.mem_inf.1 hy
  rw [Algebra.mem_iInf] at hy₂
  have hyS : y ∈ frameTorus S.M := by
    have h1 : y ∈ frameTorus ((S.mutate i).mutate i).M := hy₂ i
    rwa [S.mutate_mutate] at h1
  refine Algebra.mem_inf.2 ⟨hyS, Algebra.mem_iInf.2 fun j => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact hy₁
  · exact S.mem_frameTorus_mutate_of_mem_mutate_mutate hij hyS hy₁ (hy₂ j)

/-- The upper bound does not change under mutation: Theorem 5.1 of Berenstein and Zelevinsky. -/
theorem upperBound_mutate (i : S.ex) : (S.mutate i).upperBound = S.upperBound := by
  refine le_antisymm (S.upperBound_mutate_le i) ?_
  have h := (S.mutate i).upperBound_mutate_le i
  rwa [S.mutate_mutate] at h

/-- A monomial of a pair with non-negative exponents at the exchangeable indices lies in the
upper bound. -/
theorem M_mem_upperBound_of_nonneg {α : ι → ℤ} (hα : ∀ i ∈ S.ex, 0 ≤ α i) :
    S.M α ∈ S.upperBound :=
  Algebra.mem_inf.2 ⟨Algebra.subset_adjoin ⟨α, rfl⟩,
    Algebra.mem_iInf.2 fun k => S.M_mem_adjoin_mutate k α (hα k k.2)⟩

end Labelling

/-- One mutation does not change the upper bound of a quantum seed. -/
theorem IsMutation.upperBound_eq {s s' : ToricSeed ω ι} (h : IsMutation s s') :
    upperBound s' = upperBound s := by
  obtain ⟨S, S', k, rfl, rfl, hval⟩ := h
  rw [Labelling.eq_mutate_of_val_eq hval]
  exact S.upperBound_mutate k

/-- Mutation equivalent quantum seeds have the same upper bound. -/
theorem MutationEquiv.upperBound_eq {s s' : ToricSeed ω ι} (h : MutationEquiv s s') :
    upperBound s' = upperBound s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.upperBound_eq, ih]

/-- The cluster of a quantum seed lies in its upper bound. -/
theorem mem_upperBound_of_mem_cluster {s : ToricSeed ω ι}
    {x : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω} (hx : x ∈ cluster s) :
    x ∈ upperBound s := by
  induction s using Quot.ind with
  | mk S =>
    obtain ⟨j, -, rfl⟩ := hx
    exact S.M_mem_upperBound_of_nonneg fun i _ => by rw [Pi.single_apply]; split_ifs <;> omega

/-- The coefficients of a quantum seed and their inverses lie in its upper bound. -/
theorem mem_upperBound_of_mem_coefficients {s : ToricSeed ω ι}
    {x : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω} (hx : x ∈ coefficients s) :
    x ∈ upperBound s ∧ x⁻¹ ∈ upperBound s := by
  induction s using Quot.ind with
  | mk S =>
    obtain ⟨⟨j, rfl⟩, hj⟩ := hx
    have hjex : j ∉ S.ex := fun h => hj ⟨j, h, rfl⟩
    refine ⟨S.M_mem_upperBound_of_nonneg fun i _ => by rw [Pi.single_apply]; split_ifs <;> omega,
      ?_⟩
    change (S.M (Pi.single j 1))⁻¹ ∈ _
    rw [← S.M_neg]
    refine S.M_mem_upperBound_of_nonneg fun i hi => ?_
    rw [Pi.neg_apply, Pi.single_eq_of_ne (fun h => hjex (by rw [← h]; exact hi)), neg_zero]

/-- The quantum cluster algebra of a mutation class lies in the upper bound of any seed of the
class, in particular in that of the seed naming the class. -/
theorem clusterAlgebra_le_upperBound (s : ToricSeed ω ι) : clusterAlgebra s ≤ upperBound s := by
  refine Algebra.adjoin_le ?_
  rintro x ((⟨u, hu, hx⟩ | hx) | hx)
  · exact hu.upperBound_eq ▸ mem_upperBound_of_mem_cluster hx
  · exact (mem_upperBound_of_mem_coefficients hx).1
  · have h := (mem_upperBound_of_mem_coefficients hx).2
    rwa [inv_inv] at h

/-- The upper bound of a quantum seed lies in the subalgebra of its monomials. -/
theorem upperBound_le_frameTorus (S : Labelling ω ι) : upperBound S.toSeed ≤ frameTorus S.M :=
  inf_le_left

end ToricSeed

end Cluster
