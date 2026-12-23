/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.GeneratingSubring
import Canon.Lemmas.Cluster.Bipartite.Irreducible
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The two bipartite seeds generate the same cluster algebra

The quiver of Hernandez and Leclerc with all arrows reversed has the matrix
`-hernandezLeclercMatrix A I₀` and the same cluster variables.  Mutating its seed at all the
vertices of `I₀` gives the seed of the source-mutated quiver, at the cluster in which `x_i` is
replaced by its exchanged variable for `i ∈ I₀`.  So the endomorphism of the field of rational
functions which puts this cluster for the indeterminates carries the cluster variables, the
cluster monomials and the cluster algebra of the source-mutated seed onto those of the first seed.

## Main statements

* `Cluster.labelledReachable_symm`: reachability from the indeterminates is symmetric.
* `Cluster.exists_ringHom_sourceMutatedMatrix`: the endomorphism.
-/

noncomputable section

namespace Cluster

open MvPolynomial SkewSymmetrizableSeed

section General

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- Mutation commutes with a homomorphism of fields. -/
theorem mutationAt_map {F' : Type*} [Field F'] (f : F →+* F') (k : ex) (X : Fin m → F)
    (B : Matrix (Fin m) ex ℤ) :
    mutationAt k (f ∘ X) B = (f ∘ (mutationAt k X B).1, (mutationAt k X B).2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [mutationAt, Function.comp_apply]
  rcases eq_or_ne i (k : Fin m) with rfl | hi
  · simp only [Function.update_self, map_div₀, map_add, map_prod, map_pow]
  · simp only [Function.update_of_ne hi, Function.comp_apply]

/-- Reversing all the arrows commutes with mutation. -/
theorem mutationAt_neg (k : ex) (X : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    mutationAt k X (-B) = ((mutationAt k X B).1, -(mutationAt k X B).2) := by
  refine Prod.ext ?_ ?_
  · simp only [mutationAt, Matrix.neg_apply, neg_neg, add_comm]
  · ext i l
    simp only [mutationAt, Matrix.neg_apply]
    by_cases h : i = (k : Fin m) ∨ l = k
    · rw [matrixMutation_of_eq _ _ _ _ _ h, matrixMutation_of_eq _ _ _ _ _ h, Matrix.neg_apply]
    · rw [not_or] at h
      rw [matrixMutation_of_ne _ _ _ _ _ h.1 h.2, matrixMutation_of_ne _ _ _ _ _ h.1 h.2]
      simp only [Matrix.neg_apply, neg_neg]
      linear_combination B k l * max_zero_sub_max_neg_zero (B i k) -
        B i k * max_zero_sub_max_neg_zero (B k l)

/-- Mutation at a label without loop is an involution where the exchanged element is not zero. -/
theorem mutationAt_mutationAt_eq {X : Fin m → F} {B : Matrix (Fin m) ex ℤ} {k : ex}
    (hk : B k k = 0) (h : (mutationAt k X B).1 k ≠ 0) :
    mutationAt k (mutationAt k X B).1 (mutationAt k X B).2 = (X, B) := by
  refine Prod.ext ?_ (matrixMutation_matrixMutation _ B k)
  simp only [mutationAt, Function.update_self] at h
  have hcol : ∀ i, matrixMutation (fun l : ex => (l : Fin m)) B k i k = -B i k := fun i =>
    matrixMutation_of_eq _ B k i k (Or.inr rfl)
  have hsame : ∀ (y : F) (a : Fin m → ℕ), a k = 0 →
      ∏ i, Function.update X k y i ^ a i = ∏ i, X i ^ a i := fun y a ha => by
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne i (k : Fin m) with rfl | hi
    · rw [ha, pow_zero, pow_zero]
    · rw [Function.update_of_ne hi]
  simp only [mutationAt, Function.update_self, hcol, neg_neg, Function.update_idem]
  rw [hsame _ (fun i => (-B i k).toNat) (by simp [hk]),
    hsame _ (fun i => (B i k).toNat) (by simp [hk]), add_comm, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ fun h0 => h (by rw [h0, zero_div]), Function.update_eq_self]

/-- The pairs reached from the image under a homomorphism are the images. -/
theorem labelledReachable_map_iff {F' : Type*} [Field F'] (f : F →+* F') {X : Fin m → F}
    {B : Matrix (Fin m) ex ℤ} {V : (Fin m → F') × Matrix (Fin m) ex ℤ} :
    LabelledReachable (f ∘ X, B) V ↔
      ∃ U, LabelledReachable (X, B) U ∧ V = (f ∘ U.1, U.2) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_, .refl, rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨U, hU, rfl⟩ := ih
      exact ⟨_, hU.tail ⟨k, rfl⟩, mutationAt_map f k U.1 U.2⟩
  · rintro ⟨U, hU, rfl⟩
    induction hU with
    | refl => exact .refl
    | @tail U W _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      exact ih.tail ⟨k, (mutationAt_map f k U.1 U.2).symm⟩

/-- The pairs reached after reversing all the arrows are those reached, reversed. -/
theorem labelledReachable_neg {X : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    {U : (Fin m → F) × Matrix (Fin m) ex ℤ} (h : LabelledReachable (X, B) U) :
    LabelledReachable (X, -B) (U.1, -U.2) := by
  induction h with
  | refl => exact .refl
  | @tail U W _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    exact ih.tail ⟨k, (mutationAt_neg k U.1 U.2).symm⟩

/-- Reversing all the arrows changes neither the cluster variables nor the cluster monomials. -/
theorem clusterVariables_neg (X : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    clusterVariables (X, -B) = clusterVariables (X, B) ∧
      clusterMonomials (X, -B) = clusterMonomials (X, B) := by
  have key : ∀ (B : Matrix (Fin m) ex ℤ) {U}, LabelledReachable (X, B) U →
      ∃ V, LabelledReachable (X, -B) V ∧ V.1 = U.1 :=
    fun B _ h => ⟨_, labelledReachable_neg h, rfl⟩
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  all_goals
    rintro ⟨U, hU, hz⟩
    obtain ⟨V, hV, hVU⟩ := key _ hU
    try rw [neg_neg] at hV
    exact ⟨V, hV, by rwa [hVU]⟩

/-- Pairs reachable from each other have the same cluster variables and monomials. -/
theorem clusterVariables_eq_of_labelledReachable {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable S T) (h' : LabelledReachable T S) :
    clusterVariables S = clusterVariables T ∧ clusterMonomials S = clusterMonomials T :=
  ⟨Set.ext fun _ => ⟨fun ⟨U, hU, hz⟩ => ⟨U, h'.trans hU, hz⟩,
      fun ⟨U, hU, hz⟩ => ⟨U, h.trans hU, hz⟩⟩,
    Set.ext fun _ => ⟨fun ⟨U, hU, hz⟩ => ⟨U, h'.trans hU, hz⟩,
      fun ⟨U, hU, hz⟩ => ⟨U, h.trans hU, hz⟩⟩⟩

/-- The cluster variables and monomials of an image are the images. -/
theorem clusterVariables_map {F' : Type*} [Field F'] (f : F →+* F') (X : Fin m → F)
    (B : Matrix (Fin m) ex ℤ) :
    clusterVariables (f ∘ X, B) = f '' clusterVariables (X, B) ∧
      clusterMonomials (f ∘ X, B) = f '' clusterMonomials (X, B) := by
  constructor
  · ext z
    constructor
    · rintro ⟨V, hV, i, rfl⟩
      obtain ⟨U, hU, rfl⟩ := (labelledReachable_map_iff f).1 hV
      exact ⟨U.1 i, ⟨U, hU, i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨U, hU, i, rfl⟩, rfl⟩
      exact ⟨_, (labelledReachable_map_iff f).2 ⟨U, hU, rfl⟩, i, rfl⟩
  · ext z
    constructor
    · rintro ⟨V, hV, a, rfl⟩
      obtain ⟨U, hU, rfl⟩ := (labelledReachable_map_iff f).1 hV
      exact ⟨_, ⟨U, hU, a, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨U, hU, a, rfl⟩, rfl⟩
      exact ⟨_, (labelledReachable_map_iff f).2 ⟨U, hU, rfl⟩, a, by simp⟩

end General

variable {n : ℕ}

/-- Reachability from the indeterminates is symmetric. -/
theorem labelledReachable_symm {B : Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (hB : (Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j)).IsSkewSymmetrizable)
    {T : (Fin (n + n) → DoubledField n) × Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (hT : LabelledReachable (indeterminates, B) T) :
    LabelledReachable T (indeterminates, B) := by
  induction hT with
  | refl => exact .refl
  | @tail U V hU hs ih =>
    obtain ⟨k, rfl⟩ := hs
    refine .head ⟨k, ?_⟩ ih
    exact (mutationAt_mutationAt_eq (diag_eq_zero_of_labelledReachable hB hU k)
      ((algebraicIndependent_int_of_labelledReachable hB (hU.tail ⟨k, rfl⟩)).ne_zero _)).symm

variable {A : Matrix (Fin n) (Fin n) ℤ} {I₀ : Finset (Fin n)}

/-- Without multiple edges the principal parts of the two matrices are equal. -/
theorem sourceMutatedMatrix_castAdd (hlaced : ∀ i j, A i j < 0 → A i j = -1) (i : Fin n)
    (k : mutableLabels n) :
    sourceMutatedMatrix A I₀ (Fin.castAdd n i) k =
      hernandezLeclercMatrix A I₀ (Fin.castAdd n i) k := by
  simp only [sourceMutatedMatrix, hernandezLeclercMatrix, Matrix.of_apply, Fin.addCases_left]
  by_cases h : A i (mutableVertex k) < 0
  · simp [h, hlaced _ _ h]
  · simp [h]

variable (A I₀) in
/-- The matrix after mutations at the vertices in `s ⊆ I₀`, starting from the negative
`-hernandezLeclercMatrix A I₀` of the matrix of Hernandez and Leclerc, whose quiver has all the
arrows reversed. -/
def partlyMutatedMatrix (s : Finset (Fin n)) : Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  Matrix.of fun u k => Fin.addCases
    (fun i => if A i (mutableVertex k) < 0 then
      (if i ∈ s ∨ mutableVertex k ∈ s then -1 else 1) * (if i ∈ I₀ then 1 else -1) else 0)
    (fun i => if i = mutableVertex k then
      (if i ∈ s then -1 else if i ∈ I₀ then 1 else -1)
      else if i ∈ s ∧ A i (mutableVertex k) < 0 then 1 else 0) u

variable (A) in
/-- The cluster after mutations at the vertices in `s`. -/
def partlyMutatedCluster (s : Finset (Fin n)) : Fin (n + n) → DoubledField n :=
  Fin.addCases (fun i => if i ∈ s then neighbourVariable A i else indeterminates (Fin.castAdd n i))
    fun i => indeterminates (Fin.natAdd n i)

/-- The exchangeable members of the partly mutated cluster. -/
theorem partlyMutatedCluster_castAdd (s : Finset (Fin n)) (i : Fin n) :
    partlyMutatedCluster A s (Fin.castAdd n i) =
      if i ∈ s then neighbourVariable A i else indeterminates (Fin.castAdd n i) :=
  Fin.addCases_left i

/-- The frozen members of the partly mutated cluster. -/
theorem partlyMutatedCluster_natAdd (s : Finset (Fin n)) (i : Fin n) :
    partlyMutatedCluster A s (Fin.natAdd n i) = indeterminates (Fin.natAdd n i) :=
  Fin.addCases_right i

/-- With no mutation it is the negative of the matrix of Hernandez and Leclerc. -/
theorem partlyMutatedMatrix_empty :
    partlyMutatedMatrix A I₀ ∅ = (-hernandezLeclercMatrix A I₀) := by
  ext u k
  induction u using Fin.addCases <;>
    simp only [partlyMutatedMatrix, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;> simp_all

/-- With all mutations it is the source-mutated matrix. -/
theorem partlyMutatedMatrix_self (hlaced : ∀ i j, A i j < 0 → A i j = -1)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    partlyMutatedMatrix A I₀ I₀ = sourceMutatedMatrix A I₀ := by
  ext u k
  induction u using Fin.addCases with
  | left i =>
    simp only [partlyMutatedMatrix, sourceMutatedMatrix, Matrix.of_apply,
      Fin.addCases_left]
    by_cases h : A i (mutableVertex k) < 0
    · have := hA _ _ h
      have hor : i ∈ I₀ ∨ mutableVertex k ∈ I₀ := by tauto
      simp [h, hor, hlaced _ _ h]
    · simp [h]
  | right i =>
    simp only [partlyMutatedMatrix, sourceMutatedMatrix, Matrix.of_apply,
      Fin.addCases_right]
    by_cases h : A i (mutableVertex k) < 0
    · have := hlaced _ _ h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- A mutation at a further vertex of `I₀`. -/
theorem mutationAt_partlyMutated (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {s : Finset (Fin n)}
    (hs : s ⊆ I₀) {c : Fin n} (hc : c ∈ I₀) (hcs : c ∉ s) :
    mutationAt (mutableEquiv n c) (partlyMutatedCluster A s) (partlyMutatedMatrix A I₀ s) =
      (partlyMutatedCluster A (insert c s), partlyMutatedMatrix A I₀ (insert c s)) := by
  classical
  have hnbr : ∀ i, A i c < 0 → i ∉ I₀ := fun i h hi => (hA i c h).1 hi hc
  have hnot : ∀ i ∈ I₀, ¬ A c i < 0 := fun i hi h => (hA c i h).1 hc hi
  have hnot' : ∀ i ∈ I₀, ¬ A i c < 0 := fun i hi h => hnbr i h hi
  -- the column of the vertex is the one of the first matrix
  have hcolL : ∀ i, partlyMutatedMatrix A I₀ s (Fin.castAdd n i) (mutableEquiv n c) =
      (-hernandezLeclercMatrix A I₀) (Fin.castAdd n i) (mutableEquiv n c) := fun i => by
    simp only [partlyMutatedMatrix, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
      Fin.addCases_left,
      mutableVertex_mutableEquiv]
    by_cases h : A i c < 0
    · have hi : i ∉ s := fun hi => hnbr i h (hs hi)
      simp [h, hi, hcs, hnbr i h]
    · simp [h]
  have hcolR : ∀ i, partlyMutatedMatrix A I₀ s (Fin.natAdd n i) (mutableEquiv n c) =
      if i = c then 1 else 0 := fun i => by
    simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_right,
      mutableVertex_mutableEquiv]
    rcases eq_or_ne i c with rfl | hi
    · simp [hcs, hc]
    · have : ¬ (i ∈ s ∧ A i c < 0) := fun h => hnot' i (hs h.1) h.2
      simp [hi, this]
  have hcol : ∀ u, partlyMutatedMatrix A I₀ s u (mutableEquiv n c) =
      (-hernandezLeclercMatrix A I₀) u (mutableEquiv n c) := fun u => by
    induction u using Fin.addCases with
    | left i => exact hcolL i
    | right i =>
      rw [hcolR]
      simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_right,
        mutableVertex_mutableEquiv]
      split_ifs <;> simp_all
  refine Prod.ext (funext fun u => ?_) ?_
  · have hprod : ∀ δ : ℤ, ∏ v, partlyMutatedCluster A s v ^
        (δ * (-hernandezLeclercMatrix A I₀) v (mutableEquiv n c)).toNat =
          ∏ v, indeterminates v ^ (δ * (-hernandezLeclercMatrix A I₀) v (mutableEquiv n c)).toNat :=
      fun δ => by
        refine Finset.prod_congr rfl fun v _ => ?_
        induction v using Fin.addCases with
        | left i =>
          by_cases hi : i ∈ s
          · simp [hernandezLeclercMatrix, hnot' i (hs hi)]
          · rw [partlyMutatedCluster_castAdd, if_neg hi]
        | right i => rw [partlyMutatedCluster_natAdd]
    have h1 := hprod 1
    have h2 := hprod (-1)
    simp only [one_mul, neg_mul] at h1 h2
    have hself : partlyMutatedCluster A s (Fin.castAdd n c) = indeterminates (Fin.castAdd n c) := by
      rw [partlyMutatedCluster_castAdd, if_neg hcs]
    have hx := congrFun (mutationAt_hernandezLeclercMatrix hA c) (Fin.castAdd n c)
    simp only [SkewSymmetrizableSeed.mutationAt, coe_mutableEquiv, Function.update_self] at hx ⊢
    simp only [hcol, h1, h2, hself, hx]
    rcases eq_or_ne u (Fin.castAdd n c) with rfl | hu
    · simp [partlyMutatedCluster_castAdd]
    · rw [Function.update_of_ne hu]
      induction u using Fin.addCases with
      | left i =>
        have hi : i ≠ c := fun h => hu (by rw [h])
        simp [partlyMutatedCluster_castAdd, hi]
      | right i => rw [partlyMutatedCluster_natAdd, partlyMutatedCluster_natAdd]
  · refine Matrix.ext fun u l => ?_
    obtain ⟨l, rfl⟩ := (mutableEquiv n).surjective l
    simp only [SkewSymmetrizableSeed.mutationAt]
    have hrow : ∀ l, partlyMutatedMatrix A I₀ s (Fin.castAdd n c) (mutableEquiv n l) =
        if A c l < 0 then 1 else 0 := fun l => by
      simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_left,
        mutableVertex_mutableEquiv]
      by_cases h : A c l < 0
      · have hl : l ∉ s := fun hl => hnot l (hs hl) h
        simp [h, hcs, hl, hc]
      · simp [h]
    rcases eq_or_ne l c with rfl | hl
    · rw [matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl)]
      induction u using Fin.addCases with
      | left i =>
        simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_left,
          mutableVertex_mutableEquiv]
        by_cases h : A i l < 0
        · have hi : i ∉ s := fun hi => hnbr i h (hs hi)
          have hil : i ≠ l := fun e => hnbr i h (e ▸ hc)
          simp [h, hi, hcs]
          split_ifs <;> simp
        · simp [h]
      | right i =>
        rw [hcolR]
        simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_right,
          mutableVertex_mutableEquiv]
        rcases eq_or_ne i l with rfl | hi
        · simp
        · have : ¬ (i ∈ s ∧ A i l < 0) := fun h => hnot' i (hs h.1) h.2
          simp [hi, this]
    · by_cases hu : u = Fin.castAdd n c
      · subst hu
        rw [matrixMutation_of_eq _ _ _ _ _ (Or.inl (coe_mutableEquiv c).symm), hrow]
        simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_left,
          mutableVertex_mutableEquiv]
        by_cases h : A c l < 0 <;> simp [h, hc]
      · rw [matrixMutation_of_ne _ _ _ _ _ (by simpa using hu)
          (fun e => hl ((mutableEquiv n).injective e)), coe_mutableEquiv, hrow,
          show max (-(if A c l < 0 then (1 : ℤ) else 0)) 0 = 0 from
            max_eq_right (by split_ifs <;> simp), mul_zero, add_zero]
        induction u using Fin.addCases with
        | left i =>
          have hi : i ≠ c := fun h => hu (by rw [h])
          have hb :
              max ((-hernandezLeclercMatrix A I₀) (Fin.castAdd n i) (mutableEquiv n c)) 0 = 0 := by
            simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_left,
              mutableVertex_mutableEquiv]
            by_cases h : A i c < 0
            · simp [h, hnbr i h]
            · simp [h]
          rw [hcolL, hb, zero_mul, add_zero]
          simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_left,
            mutableVertex_mutableEquiv, Finset.mem_insert, hi, hl, false_or]
          congr
        | right i =>
          rw [hcolR]
          simp only [partlyMutatedMatrix, Matrix.of_apply, Fin.addCases_right,
            mutableVertex_mutableEquiv, Finset.mem_insert]
          rcases eq_or_ne i c with rfl | hi
          · by_cases h : A i l < 0 <;> simp [hl.symm, hcs, h]
          · rw [if_neg hi]
            simp only [max_self, zero_mul, add_zero, hi, false_or]
            congr

/-- The partly mutated seed is reached from the one of Hernandez and Leclerc with all arrows
reversed. -/
theorem labelledReachable_partlyMutated (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (s : Finset (Fin n)) (hs : s ⊆ I₀) :
    LabelledReachable (indeterminates (n := n), (-hernandezLeclercMatrix A I₀))
      (partlyMutatedCluster A s, partlyMutatedMatrix A I₀ s) := by
  induction s using Finset.induction with
  | empty =>
    rw [partlyMutatedMatrix_empty, show partlyMutatedCluster A ∅ = indeterminates from
      funext fun u => by
        induction u using Fin.addCases
        · rw [partlyMutatedCluster_castAdd, if_neg (Finset.notMem_empty _)]
        · rw [partlyMutatedCluster_natAdd]]
    exact .refl
  | insert c s hcs ih =>
    obtain ⟨hc, hs'⟩ := Finset.insert_subset_iff.1 hs
    exact (ih hs').tail ⟨mutableEquiv n c, (mutationAt_partlyMutated hA hs' hc hcs).symm⟩

/-- **Change of seed.**  The endomorphism that puts the exchanged variables for the `x_i`,
`i ∈ I₀`, carries the cluster variables, the cluster monomials and the cluster algebra of the
source-mutated seed onto those of the seed of Hernandez and Leclerc with all arrows reversed, which
are those of the seed itself by `clusterVariables_neg`. -/
theorem exists_ringHom_sourceMutatedMatrix (hsym : ∀ i j, A i j = A j i)
    (hlaced : ∀ i j, A i j < 0 → A i j = -1)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    ∃ σ : DoubledField n →+* DoubledField n,
      (∀ i, σ (indeterminates (Fin.castAdd n i)) =
        if i ∈ I₀ then neighbourVariable A i else indeterminates (Fin.castAdd n i)) ∧
      (∀ i, σ (indeterminates (Fin.natAdd n i)) = indeterminates (Fin.natAdd n i)) ∧
      σ '' clusterVariables (indeterminates, sourceMutatedMatrix A I₀) =
        clusterVariables (indeterminates, (-hernandezLeclercMatrix A I₀)) ∧
      σ '' clusterMonomials (indeterminates, sourceMutatedMatrix A I₀) =
        clusterMonomials (indeterminates, -hernandezLeclercMatrix A I₀) ∧
      (clusterSubring (indeterminates, sourceMutatedMatrix A I₀)).map σ =
        clusterSubring (indeterminates, (-hernandezLeclercMatrix A I₀)) := by
  classical
  have hB : (Matrix.of fun i j => (-hernandezLeclercMatrix A I₀) (Fin.castAdd n i)
      (mutableEquiv n j)).IsSkewSymmetrizable :=
    ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
      simpa using hernandezLeclercMatrix_skew hsym hA i j⟩
  have hreach := labelledReachable_partlyMutated hA I₀ subset_rfl
  rw [partlyMutatedMatrix_self hlaced hA] at hreach
  set y := partlyMutatedCluster A I₀ with hy
  have hinj : Function.Injective (aeval y : MvPolynomial (Fin (n + n)) ℚ →ₐ[ℚ] DoubledField n) :=
    algebraicIndependent_iff_injective_aeval.1
      (isTranscendenceBasis_of_labelledReachable hB hreach).1.1
  let σ : DoubledField n →+* DoubledField n :=
    IsFractionRing.lift (A := MvPolynomial (Fin (n + n)) ℚ)
      (g := (aeval y : MvPolynomial (Fin (n + n)) ℚ →ₐ[ℚ] DoubledField n).toRingHom) hinj
  have hσ : ∀ u, σ (indeterminates u) = y u := fun u =>
    (IsFractionRing.lift_algebraMap _ _).trans (aeval_X y u)
  have hcomp : σ ∘ indeterminates = y := funext hσ
  obtain ⟨hv, hm⟩ := clusterVariables_eq_of_labelledReachable hreach
    (labelledReachable_symm hB hreach)
  obtain ⟨hmv, hmm⟩ := clusterVariables_map σ indeterminates (sourceMutatedMatrix A I₀)
  rw [hcomp] at hmv hmm
  have hvar : σ '' clusterVariables (indeterminates, sourceMutatedMatrix A I₀) =
      clusterVariables (indeterminates, (-hernandezLeclercMatrix A I₀)) := by rw [← hmv, hv]
  refine ⟨σ, fun i => by rw [hσ, hy, partlyMutatedCluster_castAdd],
    fun i => by rw [hσ, hy, partlyMutatedCluster_natAdd], hvar, by rw [← hmm, hm], ?_⟩
  rw [clusterSubring, clusterSubring, RingHom.map_closure, hvar]

end Cluster
