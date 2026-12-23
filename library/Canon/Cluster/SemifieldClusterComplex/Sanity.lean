import Canon.Cluster.SemifieldClusterComplex
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Cluster.FiniteType.MakeSource
import Canon.Lemmas.Cluster.FiniteType.SeedEvaluation
import Canon.Lemmas.Cluster.FiniteType.SourceOrbit
import Canon.Lemmas.Cluster.SemifieldSeed.ExchangeNeighbours
import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Canon.Lemmas.Cluster.SemifieldSeed.PentagonExample
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample

/-!
# Tests for the cluster complex and the exchange graph

In rank one with trivial coefficients the cluster variables are `x` and `2 / x`, the cluster
complex is two points, the exchange graph one edge and `1 / x` is outside the cluster algebra. In type A₂ five mutations lead back to
the first seed with its labels exchanged; there are five seeds, their exchange graph is a
five-cycle and the simplices of the cluster complex are subsets of neighbouring variables.
In every rank `n` a cluster has `n` elements, adjacent clusters share `n - 1` of them and the
exchange graph is `n`-regular.
-/

namespace Cluster.SemifieldSeed

noncomputable section

open ClusterAlgebra

section

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S₀ : SemifieldSeed P F ι)

/-- The variables of every seed reached from the initial one lie in the cluster algebra. -/
theorem range_subset_clusterAlgebra {S : SemifieldSeed P F ι} (h : S₀.Reachable S) :
    Set.range S.x ⊆ (S₀.clusterAlgebra : Set F) :=
  fun _ hz => Algebra.subset_adjoin (Set.mem_biUnion h hz)

/-- The cluster algebra is the least subalgebra holding all cluster variables. -/
theorem clusterAlgebra_le {A : Subalgebra (MonoidAlgebra ℤ P) F}
    (hA : ∀ S, S₀.Reachable S → ∀ i, S.x i ∈ A) : S₀.clusterAlgebra ≤ A := by
  refine Algebra.adjoin_le fun z hz => ?_
  obtain ⟨S, hS, i, rfl⟩ := Set.mem_iUnion₂.1 hz
  exact hA S hS i

/-- Renumbered seeds are one vertex of the exchange graph. -/
theorem mk_eq_of_perm {S T : SemifieldSeed P F ι} (hS : S₀.Reachable S) (hT : S₀.Reachable T)
    (σ : Equiv.Perm ι) (hx : T.x = S.x ∘ σ) (hy : T.y = S.y ∘ σ)
    (hB : T.B = S.B.submatrix σ σ) : SeedClass.mk S₀ S hS = SeedClass.mk S₀ T hT :=
  Quot.sound ⟨σ, hx, hy, hB⟩

/-- The cluster of a vertex consists of the variables of any seed giving it. -/
theorem mem_cluster_mk {S : SemifieldSeed P F ι} (hS : S₀.Reachable S)
    (z : {z : F // z ∈ S₀.clusterVariables}) :
    z ∈ (SeedClass.mk S₀ S hS).cluster ↔ z.1 ∈ Set.range S.x :=
  Iff.rfl

/-- A cluster has as many elements as there are labels. -/
theorem ncard_cluster (C : S₀.SeedClass) :
    C.cluster.ncard = Fintype.card ι := by
  induction C using Quot.ind with
  | mk S =>
    obtain ⟨S, hS⟩ := S
    let f : ι → {z : F // z ∈ S₀.clusterVariables} := fun i => ⟨S.x i, Set.mem_biUnion hS ⟨i, rfl⟩⟩
    have hf : Function.Injective f := fun i j h =>
      S.algebraicIndependent.injective (congrArg Subtype.val h)
    rw [show SeedClass.cluster (Quot.mk _ ⟨S, hS⟩) = Set.range f from Set.ext fun z =>
        ⟨fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩⟩,
      Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card]

/-- The clusters of a seed and of its mutation at `k` share all variables but the `k`th. -/
theorem mem_cluster_mutate {S : SemifieldSeed P F ι} (hS : S₀.Reachable S) (k i : ι)
    (hi : i ≠ k) (z : {z : F // z ∈ S₀.clusterVariables}) (hz : z.1 = S.x i) :
    z ∈ (SeedClass.mk S₀ S hS).cluster ∧
      z ∈ (SeedClass.mk S₀ (S.mutate k) (hS.tail ⟨k, rfl⟩)).cluster :=
  ⟨⟨i, hz.symm⟩, ⟨i, by rw [hz]; simp [SemifieldSeed.mutate, hi]⟩⟩

/-- Each cluster spans a simplex. -/
theorem mem_clusterComplex_of_cluster (C : S₀.SeedClass)
    {s : Finset {z : F // z ∈ S₀.clusterVariables}} (hn : s.Nonempty) (hs : ↑s ⊆ C.cluster) :
    s ∈ S₀.clusterComplex := by
  induction C using Quot.ind with
  | mk S => exact ⟨hn, S.1, S.2, fun z hz => hs hz⟩

/-- A seed and its mutation are adjacent once their classes differ. -/
theorem adj_mutate {S : SemifieldSeed P F ι} (hS : S₀.Reachable S) (k : ι)
    (h : SeedClass.mk S₀ S hS ≠ SeedClass.mk S₀ (S.mutate k) (hS.tail ⟨k, rfl⟩)) :
    S₀.exchangeGraph.Adj (SeedClass.mk S₀ S hS)
      (SeedClass.mk S₀ (S.mutate k) (hS.tail ⟨k, rfl⟩)) :=
  ⟨h, Or.inl ⟨S, hS, k, rfl, rfl⟩⟩

/-- The clusters of adjacent seeds share all but one of their elements. -/
theorem ncard_cluster_inter {C D : S₀.SeedClass} (h : S₀.exchangeGraph.Adj C D) :
    (C.cluster ∩ D.cluster).ncard = Fintype.card ι - 1 :=
  SeedClass.ncard_cluster_inter h

/-- The exchange graph is regular of degree the number of labels. -/
theorem ncard_neighborSet (C : S₀.SeedClass) :
    (S₀.exchangeGraph.neighborSet C).ncard = Fintype.card ι :=
  C.ncard_neighborSet

open Classical in
/-- The maximal simplices of the cluster complex are the clusters. -/
theorem maximal_iff {s : Finset {z : F // z ∈ S₀.clusterVariables}} (hs : s ∈ S₀.clusterComplex) :
    (∀ t ∈ S₀.clusterComplex, s ⊆ t → t = s) ↔ ∃ C : S₀.SeedClass, ↑s = C.cluster := by
  let cl : (S : SemifieldSeed P F ι) → S₀.Reachable S →
      Finset {z : F // z ∈ S₀.clusterVariables} := fun S hS =>
    Finset.univ.image fun i => ⟨S.x i, Set.mem_biUnion hS ⟨i, rfl⟩⟩
  have hcl : ∀ S hS z, z ∈ cl S hS ↔ z.1 ∈ Set.range S.x := fun S hS z => by
    simp [cl, Subtype.ext_iff]
  constructor
  · intro hmax
    obtain ⟨hn, S, hS, h⟩ := hs
    have hsub : s ⊆ cl S hS := fun z hz => (hcl S hS z).2 (h z hz)
    refine ⟨SeedClass.mk S₀ S hS, ?_⟩
    rw [← hmax (cl S hS) ⟨hn.mono hsub, S, hS, fun z hz => (hcl S hS z).1 hz⟩ hsub]
    ext z
    exact hcl S hS z
  · rintro ⟨C, hC⟩ t ⟨-, T, hT, ht⟩ hsub
    induction C using Quot.ind with
    | mk S =>
      have hs' : s = cl S.1 S.2 := Finset.ext fun z => (Set.ext_iff.1 hC z).trans (hcl S.1 S.2 z).symm
      have hsT : t ⊆ cl T hT := fun z hz => (hcl T hT z).2 (ht z hz)
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      calc t.card ≤ (cl T hT).card := Finset.card_le_card hsT
        _ ≤ Fintype.card ι := Finset.card_image_le.trans_eq Finset.card_univ
        _ = s.card := by
          rw [hs', Finset.card_image_of_injective _ fun i j h => ?_, Finset.card_univ]
          exact S.1.algebraicIndependent.injective (congrArg Subtype.val h)

end

namespace RankOneExample

attribute [local instance] isDomain

open Classical in
/-- The cluster complex has two vertices and no edge. -/
theorem not_edge : {vx, vx'} ∉ seed.clusterComplex := by
  rintro ⟨-, S, hS, h⟩
  obtain ⟨i, hi⟩ := h vx (by simp)
  obtain ⟨j, hj⟩ := h vx' (by simp)
  rw [Subsingleton.elim i j] at hi
  exact two_div_ne (hj.symm.trans hi)

/-- The two seeds are different vertices, joined by an edge. -/
theorem adj : seed.exchangeGraph.Adj (SeedClass.mk seed seed (.refl _))
    (SeedClass.mk seed (seed.mutate 0) (.single ⟨0, rfl⟩)) := by
  refine adj_mutate seed (.refl _) 0 fun h => ?_
  have : vx' ∈ (SeedClass.mk seed seed (.refl _)).cluster := by
    rw [h]
    exact ⟨0, mutate_x⟩
  obtain ⟨i, hi⟩ := this
  rw [Subsingleton.elim i 0] at hi
  exact two_div_ne hi.symm

/-- The exchange graph has just these two vertices. -/
theorem seedClass_cases (C : seed.SeedClass) : C = SeedClass.mk seed seed (.refl _) ∨
    C = SeedClass.mk seed (seed.mutate 0) (.single ⟨0, rfl⟩) := by
  induction C using Quot.ind with
  | mk S =>
    obtain ⟨S, hS⟩ := S
    rcases reachable_cases hS with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The cluster of the second seed is `2 / x`, which is not in the first. -/
theorem cluster_mutate : vx' ∈ (SeedClass.mk seed (seed.mutate 0) (.single ⟨0, rfl⟩)).cluster :=
  ⟨0, mutate_x⟩

/-- The cluster algebra holds `x` and `2 / x`. -/
theorem mem_clusterAlgebra : seed.x 0 ∈ seed.clusterAlgebra ∧ 2 / seed.x 0 ∈ seed.clusterAlgebra :=
  ⟨Algebra.subset_adjoin (clusterVariables_eq ▸ Or.inl rfl),
    Algebra.subset_adjoin (clusterVariables_eq ▸ Or.inr rfl)⟩

/-- The cluster algebra is smaller than the field: it does not hold `1 / x`. At `x = 2` every
element would take an integer value. -/
theorem inv_notMem_clusterAlgebra : (seed.x 0)⁻¹ ∉ seed.clusterAlgebra := by
  let R := MonoidAlgebra ℤ P
  let e : R ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv P
  let ev : MvPolynomial (Fin 1) R →+* ℤ :=
    e.toRingHom.comp (MvPolynomial.eval fun _ => (2 : R))
  let ι' := algebraMap (MvPolynomial (Fin 1) R) F
  have hx : seed.x 0 = ι' (MvPolynomial.X 0) := rfl
  have he : e 2 = 2 := map_ofNat e 2
  have hev : ev (MvPolynomial.X 0) = 2 := (congrArg e (MvPolynomial.eval_X _)).trans he
  intro hmem
  suffices key : ∀ z ∈ seed.clusterAlgebra, ∃ (n : ℕ) (q : MvPolynomial (Fin 1) R),
      z * seed.x 0 ^ n = ι' q ∧ (2 : ℤ) ^ n ∣ ev q by
    obtain ⟨n, q, hq, hdvd⟩ := key _ hmem
    have h1 : ι' (MvPolynomial.X 0 ^ n) = ι' (q * MvPolynomial.X 0) := by
      rw [map_mul, map_pow, ← hq, ← hx]
      field_simp [x_ne_zero]
    have h2 : (2 : ℤ) ^ n = ev q * 2 := by
      simpa [hev] using congrArg ev (IsFractionRing.injective _ F h1)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_assoc] at h2
    have : c * 2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero n (two_ne_zero (α := ℤ))) (by rw [mul_one]; exact h2.symm)
    omega
  intro z hz
  refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ⟨0, MvPolynomial.C r, ?_, ?_⟩)
    (fun a b _ _ ha hb => ?_) (fun a b _ _ ha hb => ?_) hz
  · rw [clusterVariables_eq] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, MvPolynomial.X 0, by rw [pow_zero, mul_one, hx], one_dvd _⟩
    · refine ⟨1, 2, ?_, (map_ofNat ev 2).symm ▸ dvd_refl _⟩
      rw [pow_one, div_mul_cancel₀ _ x_ne_zero, map_ofNat]
  · rw [pow_zero, mul_one, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 1) R) F]
    rfl
  · exact one_dvd _
  · obtain ⟨m, p, hp, c, hc⟩ := ha
    obtain ⟨n, q, hq, d, hd⟩ := hb
    refine ⟨m + n, p * MvPolynomial.X 0 ^ n + q * MvPolynomial.X 0 ^ m, ?_, c + d, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq, ← hx]; ring
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hev, hc, hd]; ring
  · obtain ⟨m, p, hp, c, hc⟩ := ha
    obtain ⟨n, q, hq, d, hd⟩ := hb
    refine ⟨m + n, p * q, ?_, c * d, ?_⟩
    · rw [map_mul, ← hp, ← hq]; ring
    · rw [map_mul, hc, hd]; ring

end RankOneExample

namespace PentagonSeedExample

attribute [local instance] RankOneExample.isDomain

/-- The first seed and the seed after five mutations are one vertex of the exchange graph. -/
theorem mk_turned : SeedClass.mk seed seed (.refl _) = SeedClass.mk seed turned reachable_turned :=
  mk_eq_of_perm seed (.refl _) reachable_turned (Equiv.swap 0 1) turned_eq.1 turned_eq.2.1 turned_eq.2.2

/-- The cluster of that vertex is the set of the two initial variables. -/
theorem cluster_turned (z : {z : F // z ∈ seed.clusterVariables}) :
    z ∈ (SeedClass.mk seed turned reachable_turned).cluster ↔ z.1 = seed.x 0 ∨ z.1 = seed.x 1 := by
  rw [← mk_turned]
  refine (mem_cluster_mk seed (.refl _) z).trans ?_
  simp [Fin.exists_fin_two, eq_comm]

/-- The simplices are the sets of neighbours among the five variables. -/
theorem mem_clusterComplex_iff (s : Finset {z : F // z ∈ seed.clusterVariables}) :
    s ∈ seed.clusterComplex ↔
      s.Nonempty ∧ ∃ i, ∀ z ∈ s, z.1 = var i ∨ z.1 = var (i + 1) := by
  constructor
  · rintro ⟨hn, S, hS, h⟩
    obtain ⟨i, hi⟩ := exists_isAt hS
    exact ⟨hn, i, fun z hz => by simpa [hi.range_eq] using h z hz⟩
  · rintro ⟨hn, i, h⟩
    obtain ⟨S, hS, hi⟩ := exists_reachable_isAt i
    exact ⟨hn, S, hS, fun z hz => by simpa [hi.range_eq] using h z hz⟩

open Classical in
/-- A variable and the one exchanged for it span no edge. -/
theorem not_edge (z w : {z : F // z ∈ seed.clusterVariables}) (hz : z.1 = var 0) (hw : w.1 = var 2) :
    {z, w} ∉ seed.clusterComplex := by
  rw [mem_clusterComplex_iff]
  rintro ⟨-, i, h⟩
  have h0 := h z (by simp)
  have h2 := h w (by simp)
  rw [hz, var_injective.eq_iff, var_injective.eq_iff] at h0
  rw [hw, var_injective.eq_iff, var_injective.eq_iff] at h2
  exact absurd h2 ((by decide : ∀ i : Fin 5, (0 = i ∨ 0 = i + 1) → ¬ (2 = i ∨ 2 = i + 1)) i h0)

/-- Seeds at the same place of the pentagon are one vertex. -/
theorem mk_eq_of_isAt {S T : SemifieldSeed P F (Fin 2)} (hS : seed.Reachable S)
    (hT : seed.Reachable T) {i : Fin 5} (h : IsAt S i) (h' : IsAt T i) :
    SeedClass.mk seed S hS = SeedClass.mk seed T hT := by
  have same : ∀ e : Equiv.Perm (Fin 2), T.x = S.x ∘ e → T.B = S.B.submatrix e e →
      SeedClass.mk seed S hS = SeedClass.mk seed T hT :=
    fun e h1 h2 => mk_eq_of_perm seed hS hT e h1 (Subsingleton.elim _ _) h2
  rcases h with ⟨hx, hB⟩ | ⟨hx, hB⟩ <;> rcases h' with ⟨hx', hB'⟩ | ⟨hx', hB'⟩
  · exact same 1 (by simp [hx, hx']) (by simp [hB, hB'])
  · refine same (Equiv.swap 0 1) (funext fun j => by fin_cases j <;> simp [hx, hx']) ?_
    rw [hB, hB']
    simp only [seed]
    decide
  · refine same (Equiv.swap 0 1) (funext fun j => by fin_cases j <;> simp [hx, hx']) ?_
    rw [hB, hB']
    simp only [seed]
    decide
  · exact same 1 (by simp [hx, hx']) (by simp [hB, hB'])

/-- The exchange graph is a five-cycle: five vertices, each joined to its two neighbours, the
`i`th of them having the cluster of the variables `i` and `i + 1`. -/
theorem pentagon : ∃ e : Fin 5 ≃ seed.SeedClass,
    (∀ i z, z ∈ (e i).cluster ↔ z.1 = var i ∨ z.1 = var (i + 1)) ∧
      ∀ i j, seed.exchangeGraph.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1 := by
  choose T hT hAt using exists_reachable_isAt
  let f : Fin 5 → seed.SeedClass := fun i => SeedClass.mk seed (T i) (hT i)
  have hc : ∀ i z, z ∈ (f i).cluster ↔ z.1 = var i ∨ z.1 = var (i + 1) := fun i z =>
    (mem_cluster_mk seed (hT i) z).trans (by simp [(hAt i).range_eq])
  have hmk : ∀ {S : SemifieldSeed P F (Fin 2)} (hS : seed.Reachable S) {i}, IsAt S i →
      SeedClass.mk seed S hS = f i := fun hS _ h => mk_eq_of_isAt hS (hT _) h (hAt _)
  have hpair : ∀ i j, f i = f j → var i ∈ Set.range (T j).x ∧ var (i + 1) ∈ Set.range (T j).x :=
    fun i j h => by
      have hv : ∀ k, (T i).x k ∈ Set.range (T j).x := fun k =>
        (mem_cluster_mk seed (hT j) ⟨(T i).x k, Set.mem_biUnion (hT i) ⟨k, rfl⟩⟩).1
          (h ▸ (mem_cluster_mk seed (hT i) _).2 ⟨k, rfl⟩ :
            (⟨(T i).x k, _⟩ : {z : F // z ∈ seed.clusterVariables}) ∈ (f j).cluster)
      have hr : Set.range (T i).x = {var i, var (i + 1)} := (hAt i).range_eq
      obtain ⟨a, ha⟩ := (hr ▸ Or.inl rfl : var i ∈ Set.range (T i).x)
      obtain ⟨b, hb⟩ := (hr ▸ Or.inr rfl : var (i + 1) ∈ Set.range (T i).x)
      exact ⟨ha ▸ hv a, hb ▸ hv b⟩
  have hinj : Function.Injective f := fun i j h => by
    obtain ⟨h1, h2⟩ := hpair i j h
    simp only [(hAt j).range_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      var_injective.eq_iff] at h1 h2
    exact (by decide :
      ∀ i j : Fin 5, (i = j ∨ i = j + 1) → (i + 1 = j ∨ i + 1 = j + 1) → i = j) i j h1 h2
  have hsurj : Function.Surjective f := fun C => by
    induction C using Quot.ind with
    | mk S =>
      obtain ⟨i, hi⟩ := exists_isAt S.2
      exact ⟨i, (hmk S.2 hi).symm⟩
  have hstep : ∀ i, seed.exchangeGraph.Adj (f i) (f (i + 1)) := fun i => by
    obtain ⟨k, hk⟩ := (hAt i).exists_mutate
    have h := hmk ((hT i).tail ⟨k, rfl⟩) hk
    have hne : f i ≠ f (i + 1) := hinj.ne ((by decide : ∀ i : Fin 5, i ≠ i + 1) i)
    exact h ▸ adj_mutate seed (hT i) k (h.symm ▸ hne)
  have hnext : ∀ {i j} (S : SemifieldSeed P F (Fin 2)) (hS : seed.Reachable S) (k : Fin 2),
      f i = SeedClass.mk seed S hS → f j = SeedClass.mk seed (S.mutate k) (hS.tail ⟨k, rfl⟩) →
        j = i + 1 ∨ i = j + 1 := fun {i j} S hS k h1 h2 => by
    obtain ⟨l, hl⟩ := exists_isAt hS
    obtain rfl : i = l := hinj (h1.trans (hmk hS hl))
    refine (hl.mutate k).imp (fun h => hinj (h2.trans (hmk _ h))) fun h => ?_
    rw [hinj (h2.trans (hmk _ h)), add_assoc]
    exact (add_zero i).symm
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hc, fun i j => ⟨?_, ?_⟩⟩
  · rintro ⟨-, ⟨S, hS, k, h1, h2⟩ | ⟨S, hS, k, h1, h2⟩⟩
    · exact hnext S hS k h1 h2
    · exact (hnext S hS k h1 h2).symm
  · rintro (rfl | rfl)
    · exact hstep i
    · exact (hstep j).symm

/-- Two seeds two mutations apart are not joined. -/
theorem not_adj {S T : SemifieldSeed P F (Fin 2)} (hS : seed.Reachable S) (hT : seed.Reachable T)
    (h : IsAt S 0) (h' : IsAt T 2) :
    ¬ seed.exchangeGraph.Adj (SeedClass.mk seed S hS) (SeedClass.mk seed T hT) := by
  obtain ⟨e, hc, he⟩ := pentagon
  have key : ∀ {R : SemifieldSeed P F (Fin 2)} (hR : seed.Reachable R) {i : Fin 5}, IsAt R i →
      SeedClass.mk seed R hR = e i := fun {R} hR i hR' => by
    obtain ⟨j, hj⟩ := e.surjective (SeedClass.mk seed R hR)
    obtain rfl : j = i := by
      have hz : ∀ k, R.x k = var j ∨ R.x k = var (j + 1) := fun k =>
        (hc j ⟨R.x k, Set.mem_biUnion hR ⟨k, rfl⟩⟩).1 (hj ▸ ⟨k, rfl⟩)
      have h0 := hz 0
      have h1 := hz 1
      have hd : ∀ i j : Fin 5, (i = j ∨ i = j + 1) → (i + 1 = j ∨ i + 1 = j + 1) → j = i := by
        decide
      rcases hR' with ⟨hx, -⟩ | ⟨hx, -⟩ <;>
        simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, var_injective.eq_iff] at h0 h1
      · exact hd i j h0 h1
      · exact hd i j h1 h0
    exact hj.symm
  rw [key hS h, key hT h', he]
  decide

end PentagonSeedExample

open ClusterAlgebra

/-- Finitely many cluster variables, finitely many labelled seeds and finitely many seeds up to
renumbering are one condition, for all coefficient semifields and exchange matrices. -/
theorem isFiniteType_tfae_finite_seeds {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ} (S₀ : SemifieldSeed P F (Fin n)) :
    (S₀.IsFiniteType ↔ {T | S₀.Reachable T}.Finite) ∧
      (S₀.IsFiniteType ↔ Finite S₀.SeedClass) := by
  have h₁ : S₀.IsFiniteType → {T | S₀.Reachable T}.Finite := fun hfin => by
    obtain ⟨d, hd, hskew⟩ := S₀.skewSymmetrizable
    have hB : FiniteType.Symmetrizes d S₀.B := ⟨hd, hskew⟩
    have hher := FiniteType.hereditary_of_finiteRealOrbits hB
      (finiteRealOrbits_of_reachable hfin (Reachable.refl S₀))
    obtain ⟨B', hr, -, hdom⟩ := FiniteType.exists_reach_acyclic_dominant hB hher
    obtain ⟨S, hS, rfl⟩ := exists_reachable_B hr
    obtain ⟨ks, hks⟩ := hr.exists_list
    have hC : S.B.cartanCounterpart.IsFiniteTypeCartan :=
      (hks ▸ hB.mutateList ks : FiniteType.Symmetrizes d S.B).isFiniteTypeCartan_of_dominant hdom
    exact (S.finite_setOf_reachable hC).subset fun T hT => hS.symm.trans hT
  refine ⟨⟨h₁, fun h => h.biUnion fun _ _ => Set.finite_range _⟩, fun hfin => ?_, fun h => ?_⟩
  · haveI : Finite {S // S₀.Reachable S} := (h₁ hfin).to_subtype
    exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  · have hc : ∀ C : S₀.SeedClass, C.cluster.Finite := by
      rintro ⟨T⟩
      exact (Set.finite_range T.1.x).preimage Subtype.val_injective.injOn
    refine (Set.finite_iUnion fun C => (hc C).image Subtype.val).subset fun z hz => ?_
    obtain ⟨T, hT, i, rfl⟩ := Set.mem_iUnion₂.1 hz
    exact Set.mem_iUnion.2 ⟨SeedClass.mk S₀ T hT, ⟨T.x i, Set.mem_iUnion₂.2 ⟨T, hT, i, rfl⟩⟩,
      ⟨i, rfl⟩, rfl⟩

end

end Cluster.SemifieldSeed
