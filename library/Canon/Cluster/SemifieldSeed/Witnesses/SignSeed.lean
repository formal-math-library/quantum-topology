import Canon.Lemmas.Cluster.FiniteType.SeedEvaluation
import Canon.Lemmas.Cluster.FiniteType.SourceOrbit
import Canon.Lemmas.Cluster.TwoFinite
import Canon.StandardForms.ClusterType.SignSkewSymmetric.Sanity

/-!
# Seeds with a sign-skew-symmetric exchange matrix

In *Cluster algebras II* the exchange matrix of a seed is only sign-skew-symmetric, and a seed has
a mutation at `k` only if the mutated matrix is sign-skew-symmetric again. These seeds are defined
here, for the comparison with `Cluster.SemifieldSeed`, whose exchange matrices are
skew-symmetrizable. In a cluster algebra with finitely many cluster variables the product of two
opposite entries of an exchange matrix is at least `-3`.

## Main definitions

* `Cluster.SemifieldSeedTest.SignSeed`: these seeds.
* `Cluster.SemifieldSeedTest.SignSeed.IsMutation`: their mutations.
* `Cluster.SemifieldSeedTest.SignSeed.IsClusterAlgebra`: the sets of seeds of cluster algebras.

## Main results

* `Cluster.SemifieldSeedTest.SignSeed.abs_mul_le_three_of_finite`: the bound for the entries.
-/

namespace Cluster.SemifieldSeedTest

open ClusterAlgebra FiniteType StandardForms.ClusterType

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℤ}

/-- Finiteness of the orbits of the exchanges of positive real tuples passes to the principal
parts of a matrix. -/
theorem finiteRealOrbits_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : FiniteRealOrbits B) {e : κ → ι} (he : Function.Injective e) :
    FiniteRealOrbits (B.submatrix e e) := by
  intro w hw
  refine ((h (Function.extend e w 1) fun i => ?_).image fun z => z ∘ e).subset ?_
  · by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [he.extend_apply]
      exact hw k
    · rw [Function.extend_apply' _ _ _ hi]
      exact zero_lt_one
  rintro _ ⟨q, hq, rfl⟩
  suffices ∃ q', Relation.ReflTransGen RealStep (Function.extend e w 1, B) q' ∧
      q'.1 = Function.extend e q.1 1 ∧ q'.2.submatrix e e = q.2 by
    obtain ⟨q', hq', h1, -⟩ := this
    refine ⟨q'.1, ⟨q', hq', rfl⟩, ?_⟩
    dsimp only
    rw [h1]
    exact funext fun k => he.extend_apply _ _ k
  induction hq with
  | refl => exact ⟨_, Relation.ReflTransGen.refl, rfl, rfl⟩
  | @tail r _ _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨q', hq', h1, h2⟩ := ih
    refine ⟨_, hq'.tail ⟨e k, rfl⟩, ?_, ?_⟩
    · dsimp only
      have hprod : ∀ f : ℤ → ℕ, ∏ i, q'.1 i ^ f (q'.2 i (e k)) = ∏ l, r.1 l ^ f (r.2 l k) :=
        fun f => by
        refine (Fintype.prod_of_injective e he _ _ (fun i hi => ?_) fun l => ?_).symm
        · rw [h1, Function.extend_apply' _ _ _ hi, Pi.one_apply, one_pow]
        · rw [h1, he.extend_apply, ← h2, Matrix.submatrix_apply]
      funext i
      by_cases hi : ∃ l, e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [he.extend_apply]
        rcases eq_or_ne l k with rfl | hl
        · rw [realExchange_self, realExchange_self, hprod, hprod fun b => (-b).toNat, h1,
            he.extend_apply]
        · rw [realExchange_of_ne _ _ (he.ne hl), realExchange_of_ne _ _ hl, h1, he.extend_apply]
      · rw [Function.extend_apply' _ _ _ hi, realExchange_of_ne _ _ fun h => hi ⟨k, h.symm⟩, h1,
          Function.extend_apply' _ _ _ hi]
    · dsimp only
      rw [← h2]
      ext i j
      simp [matrixMutation, he.eq_iff]

/-- In a sign-skew-symmetric matrix with finite orbits of exchanges the product of two opposite
entries is at least `-3`. -/
theorem abs_mul_le_three_of_finiteRealOrbits (hB : IsSignSkewSymmetric B)
    (h : FiniteRealOrbits B) (i j : ι) : |B i j * B j i| ≤ 3 := by
  rcases hB i j with ⟨h0, -⟩ | hneg
  · rw [h0, zero_mul, abs_zero]
    exact zero_le_three
  have hd := hB.apply_self
  have hij : i ≠ j := by
    rintro rfl
    exact absurd hneg (not_lt.2 (mul_self_nonneg _))
  have he : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hsymm : Symmetrizes ![|B j i|, |B i j|] (B.submatrix ![i, j] ![i, j]) := by
    rcases mul_neg_iff.1 hneg with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [abs_of_pos h2, abs_of_neg h3]
      refine ⟨fun a => ?_, fun a b => ?_⟩
      · fin_cases a <;> simp [h2, h3]
      · fin_cases a <;> fin_cases b <;> simp [hd, mul_comm]
    · rw [abs_of_neg h2, abs_of_pos h3]
      refine ⟨fun a => ?_, fun a b => ?_⟩
      · fin_cases a <;> simp [h2, h3]
      · fin_cases a <;> fin_cases b <;> simp [hd, mul_comm]
  have hac : AcyclicOn (B.submatrix ![i, j] ![i, j]) Finset.univ := by
    rcases mul_neg_iff.1 hneg with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine ⟨![0, 1], fun a _ b _ hab => ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all
      omega
    · refine ⟨![1, 0], fun a _ b _ hab => ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all
      omega
  obtain ⟨u, hu, hlt⟩ := dominantOn_of_finiteRealOrbits hsymm (finiteRealOrbits_submatrix h he) hac
  have h2 := hlt 0 (Finset.mem_univ _)
  have h3 := hlt 1 (Finset.mem_univ _)
  simp only [Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hd, Int.cast_zero, abs_zero, zero_mul, zero_add, add_zero] at h2 h3
  have h4 : |(B i j : ℝ)| * |(B j i : ℝ)| < 4 := by
    by_contra h5
    have h6 := mul_lt_mul'' h2 h3 (by have := hu 1; positivity) (by have := hu 0; positivity)
    nlinarith [mul_pos (hu 0) (hu 1)]
  rw [← abs_mul] at h4
  have h5 : |B i j * B j i| < 4 := by exact_mod_cast h4
  omega

end Matrix

variable (P : Type*) [CoefficientSemifield P] (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  (ι : Type*)

/-- A seed as in *Cluster algebras II*: the data of `Cluster.SemifieldSeed` with an exchange
matrix that is only sign-skew-symmetric. -/
@[ext]
structure SignSeed where
  /-- The cluster. -/
  x : ι → F
  /-- The coefficient tuple. -/
  y : ι → P
  /-- The exchange matrix. -/
  B : Matrix ι ι ℤ
  /-- The cluster is algebraically independent over `ℤP`. -/
  algebraicIndependent : AlgebraicIndependent (MonoidAlgebra ℤ P) x
  /-- The cluster and `ℤP` generate `F` as a field. -/
  generates : Subfield.closure
    (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range x) = ⊤
  /-- The exchange matrix is sign-skew-symmetric. -/
  signSkewSymmetric : IsSignSkewSymmetric B

variable {P F ι}

namespace SignSeed

/-- A seed with a skew-symmetrizable exchange matrix as a seed of *Cluster algebras II*. -/
@[simps]
def ofSeed (S : SemifieldSeed P F ι) : SignSeed P F ι :=
  ⟨S.x, S.y, S.B, S.algebraicIndependent, S.generates,
    StandardForms.ClusterTypeSignTest.of_isSkewSymmetrizable S.skewSymmetrizable⟩

variable [Fintype ι] [DecidableEq ι]

/-- The seed `T` results from the seed `S` by mutation at `k`. If the mutated matrix is not
sign-skew-symmetric, there is no such seed `T`. -/
def IsMutation (S : SignSeed P F ι) (k : ι) (T : SignSeed P F ι) : Prop :=
  T.x = Function.update S.x k
      ((SemifieldSeed.coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat +
        ∏ i, S.x i ^ (-S.B i k).toNat) / (SemifieldSeed.coeff (S.y k + 1) * S.x k)) ∧
    (∀ j, T.y j = if j = k then (S.y k)⁻¹
      else S.y j * S.y k ^ max (S.B k j) 0 * (S.y k + 1) ^ (-S.B k j)) ∧
    T.B = matrixMutation id S.B k

/-- The seeds of the set `𝒮` are those of a cluster algebra in the sense of *Cluster algebras II*:
each has mutations in all directions, which belong to `𝒮`, and any two of them are joined by a
sequence of mutations. -/
def IsClusterAlgebra (𝒮 : Set (SignSeed P F ι)) : Prop :=
  (∀ S ∈ 𝒮, ∀ k, ∃ T ∈ 𝒮, S.IsMutation k T) ∧
    ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, Relation.ReflTransGen (fun S T => ∃ k, IsMutation S k T) S T

variable {𝒮 : Set (SignSeed P F ι)} {S : SignSeed P F ι}

/-- The cluster variables of a cluster algebra have as values the entries of the tuples that arise
by the exchanges of a positive real tuple. -/
theorem exists_mem_hasValue (h : IsClusterAlgebra 𝒮) (hS : S ∈ 𝒮) {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) {q : (ι → ℝ) × Matrix ι ι ℤ}
    (hq : Relation.ReflTransGen RealStep (z, S.B) q) :
    ∃ T ∈ 𝒮, T.B = q.2 ∧ (∀ i, 0 < q.1 i) ∧
      ∀ i, HasValue (MvPolynomial.aeval S.x).toRingHom (SemifieldSeed.realPoint (P := P) z) (T.x i)
        (q.1 i) := by
  have hc : ∀ p : P, HasValue (MvPolynomial.aeval S.x).toRingHom
      (SemifieldSeed.realPoint (P := P) z) (SemifieldSeed.coeff p : F) 1 := fun p => by
    simpa [SemifieldSeed.realPoint, SemifieldSeed.coeff] using
      hasValue_map (f := (MvPolynomial.aeval S.x).toRingHom)
        (φ := SemifieldSeed.realPoint (P := P) z) (MvPolynomial.C (MonoidAlgebra.of ℤ P p))
  induction hq with
  | refl =>
    exact ⟨S, hS, rfl, hz, fun i => by
      simpa [SemifieldSeed.realPoint] using hasValue_map (f := (MvPolynomial.aeval S.x).toRingHom)
        (φ := SemifieldSeed.realPoint (P := P) z) (MvPolynomial.X i)⟩
  | @tail r _ _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨T, hT, hTB, hpos, hval⟩ := ih
    obtain ⟨T', hT', hx, -, hB⟩ := h.1 T hT k
    refine ⟨T', hT', hB.trans (by rw [hTB]), realExchange_pos r.2 hpos k, fun i => ?_⟩
    dsimp only
    rw [hx]
    rcases eq_or_ne i k with rfl | hi
    · rw [Function.update_self, realExchange_self, hTB]
      have h := ((hc (T.y i)).mul (hasValue_prod Finset.univ
          (fun j _ => (hval j).pow (r.2 j i).toNat))).add
        (hasValue_prod Finset.univ (fun j _ => (hval j).pow (-r.2 j i).toNat))
      have h' := h.div S.algebraicIndependent ((hc (T.y i + 1)).mul (hval i))
        (by simpa using (hpos i).ne')
      simpa using h'
    · rw [Function.update_of_ne hi, realExchange_of_ne _ _ hi]
      exact hval i

/-- In a cluster algebra with finitely many cluster variables the product of two opposite entries
of an exchange matrix is at least `-3`. -/
theorem abs_mul_le_three_of_finite (h : IsClusterAlgebra 𝒮)
    (hfin : (⋃ S ∈ 𝒮, Set.range S.x).Finite) (hS : S ∈ 𝒮) (i j : ι) :
    |S.B i j * S.B j i| ≤ 3 := by
  refine abs_mul_le_three_of_finiteRealOrbits S.signSkewSymmetric (fun z hz => ?_) i j
  have hf : Function.Injective (MvPolynomial.aeval S.x).toRingHom := S.algebraicIndependent
  have hV := finite_values (φ := SemifieldSeed.realPoint (P := P) z) hf hfin
  refine (Set.Finite.pi' fun _ : ι => hV).subset ?_
  rintro _ ⟨q, hq, rfl⟩ i
  obtain ⟨T, hT, -, -, hval⟩ := exists_mem_hasValue h hS hz hq
  exact ⟨T.x i, Set.mem_biUnion hT ⟨i, rfl⟩, hval i⟩

end SignSeed

end Cluster.SemifieldSeedTest
