import Canon.Cluster.Scattering.ClusterChamber
import Canon.Cluster.GVector
import Canon.Lemmas.Cluster.RankTwoGVectors
import Canon.Lemmas.Cluster.Scattering.ClusterChamber
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for cluster chambers and tropical points

The chamber of the initial seed is `C⁺`; in type `A₁` the two chambers are the closed half lines,
which cover `M°_ℝ` and meet in the origin; in type `B₂` the multipliers enter; chambers are closed
convex cones.  The tropical points of `X` are the points of weight `0`, with both signs reversed.
-/

namespace Cluster.ClusterChamberSanity

open MvPolynomial Matrix

variable {n : ℕ} {d : Fin n → ℕ+} {ε : Matrix (Fin n) (Fin n) ℤ}
  {hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)}

/-- The chamber of the initial seed is the positive chamber `C⁺` of all the indices. -/
theorem clusterChamber_initial :
    clusterChamber d ε hε (principalInitialSeed ε) Relation.ReflTransGen.refl =
      positiveChamber Finset.univ := by
  rw [show clusterChamber d ε hε (principalInitialSeed ε) Relation.ReflTransGen.refl =
    {x | ∀ a, 0 ≤ x a} from clusterChamber_principalInitialSeed Relation.ReflTransGen.refl]
  simp [positiveChamber]

/-- The initial seed has the exchange matrix `εᵗ` above the identity matrix, and the variables
`x i` and `t j`. -/
theorem principalInitialSeed_apply (i : Fin n) (j : Fin n)
    (h : Fin.castAdd n j ∈ Finset.univ.map (Fin.castAddEmb n)) :
    (principalInitialSeed ε).2 (Fin.castAdd n i) ⟨_, h⟩ = ε j i ∧
      (principalInitialSeed ε).2 (Fin.natAdd n i) ⟨_, h⟩ = (if i = j then 1 else 0) ∧
      (principalInitialSeed ε).1 (Fin.natAdd n i) =
        algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X (Sum.inr i)) := by
  simp only [principalInitialSeed, Matrix.of_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd]
  exact ⟨rfl, if_congr Iff.rfl rfl rfl, trivial⟩

/-- A chamber is a convex cone: it contains `0` and the positive combinations of its points. -/
theorem clusterChamber_cone {S} {hS : SkewSymmetrizableSeed.LabelledReachable
      (principalInitialSeed ε) S} {g : Fin n → Fin n → ℤ}
    (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i)) :
    (0 : Fin n → ℝ) ∈ clusterChamber d ε hε S hS ∧
      (∀ i, (fun a => (dualBasisPoint d (g i) a : ℝ)) ∈ clusterChamber d ε hε S hS) ∧
      ∀ x ∈ clusterChamber d ε hε S hS, ∀ y ∈ clusterChamber d ε hε S hS, ∀ r : ℝ, 0 ≤ r →
        x + r • y ∈ clusterChamber d ε hε S hS := by
  simp only [mem_clusterChamber_iff hg]
  refine ⟨⟨0, fun _ => le_rfl, funext fun a => by simp⟩, fun i => ⟨Pi.single i 1,
    fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*], funext fun a => ?_⟩, ?_⟩
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, one_mul]
  · rintro x ⟨c, hc, rfl⟩ y ⟨c', hc', rfl⟩ r hr
    refine ⟨fun i => c i + r * c' i, fun i => add_nonneg (hc i) (mul_nonneg hr (hc' i)),
      funext fun a => ?_⟩
    simp [Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]

/-- Type `A₁`: the chambers of the two seeds are the two closed half lines, of which the origin
lies in both and which cover `M°_ℝ`. -/
theorem clusterChamber_a1 :
    ∃ hε hS₀ hS₁,
      clusterChamber (1 : Fin 1 → ℕ+) 0 hε (principalInitialSeed 0) hS₀ = {x | 0 ≤ x 0} ∧
      clusterChamber (1 : Fin 1 → ℕ+) 0 hε (SkewSymmetrizableSeed.mutationAt
        ⟨Fin.castAdd 1 0, Finset.mem_map_of_mem (Fin.castAddEmb 1) (Finset.mem_univ 0)⟩
        (principalInitialSeed 0).1 (principalInitialSeed 0).2) hS₁ = {x | x 0 ≤ 0} := by
  refine ⟨fun i j => by simp, Relation.ReflTransGen.refl,
    Relation.ReflTransGen.single ⟨_, rfl⟩, ?_, ?_⟩
  · rw [clusterChamber_initial]
    ext x
    simp [positiveChamber]
  have hD : multiplierLcm (1 : Fin 1 → ℕ+) = 1 := by decide
  ext x
  refine (mem_clusterChamber_iff (g := fun _ => ![-1]) fun i => ?_).trans ?_
  swap
  · refine ⟨?_, fun hx => ⟨fun _ => -x 0, fun _ => neg_nonneg.2 hx, funext fun a => ?_⟩⟩
    · rintro ⟨c, hc, rfl⟩
      simpa [dualBasisPoint, hD] using hc 0
    · simp [dualBasisPoint, hD, Fin.fin_one_eq_zero a]
  · obtain rfl := Fin.fin_one_eq_zero i
    convert isGVector_rankOne_mutated
    simp [SkewSymmetrizableSeed.mutationAt, principalInitialSeed, Fin.prod_univ_two, finSumFinEquiv,
      Fin.addCases]

/-- Type `B₂` with the multipliers `(1, 2)`: the seed mutated at the second label has the
g-vectors `f₁` and `f₁ - f₂`, so that its chamber is spanned by `(2, 0)` and `(2, -1)` in the
coordinates of the walls; `(2, -1)` is in it and `(2, -2)`, the point of `f₁ - 2 f₂`, is not. -/
theorem clusterChamber_b2 :
    ∃ hε hS,
      clusterChamber ![1, 2] !![0, 2; -1, 0] hε (SkewSymmetrizableSeed.mutationAt
        ⟨Fin.castAdd 2 1, Finset.mem_map_of_mem (Fin.castAddEmb 2) (Finset.mem_univ 1)⟩
        (principalInitialSeed !![0, 2; -1, 0]).1 (principalInitialSeed !![0, 2; -1, 0]).2) hS =
          {x | x 1 ≤ 0 ∧ 0 ≤ x 0 + 2 * x 1} ∧
      (![2, -1] : Fin 2 → ℝ) ∈ ({x | x 1 ≤ 0 ∧ 0 ≤ x 0 + 2 * x 1} : Set (Fin 2 → ℝ)) ∧
      (![2, -2] : Fin 2 → ℝ) ∉ ({x | x 1 ≤ 0 ∧ 0 ≤ x 0 + 2 * x 1} : Set (Fin 2 → ℝ)) := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
    Relation.ReflTransGen.single ⟨_, rfl⟩, ?_, by norm_num, by norm_num⟩
  have hD : multiplierLcm (![1, 2] : Fin 2 → ℕ+) = 2 := by decide
  ext x
  refine (mem_clusterChamber_iff (g := ![![1, 0], ![1, -1]]) fun i => ?_).trans ?_
  swap
  · refine ⟨?_, fun hx => ⟨![x 0 / 2 + x 1, -x 1], fun i => ?_, funext fun a => ?_⟩⟩
    · rintro ⟨c, hc, rfl⟩
      simp only [Fin.sum_univ_two, Set.mem_ofPred_eq]
      norm_num [dualBasisPoint, hD]
      exact ⟨hc 1, by linarith [hc 0]⟩
    · fin_cases i <;> simp <;> linarith [hx.1, hx.2]
    · fin_cases a <;> norm_num [Fin.sum_univ_two, dualBasisPoint, hD] <;> ring
  · fin_cases i
    · have h := isGVector_principalInitialSeed (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0
      rw [show (Pi.single 0 1 : Fin 2 → ℤ) = ![1, 0] by funext j; fin_cases j <;> simp] at h
      convert h using 1
      unfold SkewSymmetrizableSeed.mutationAt
      · simp [Function.update_of_ne]
      · rfl
    · show IsGVector _ _ ![1, -1]
      convert isGVector_b2_mutated
      simp [SkewSymmetrizableSeed.mutationAt, principalInitialSeed, Fin.prod_univ_four,
        finSumFinEquiv, Fin.addCases, add_comm]

variable {κ : Type*} [Fintype κ] (s : CoordinateSeed κ) (d : κ → ℕ+)
  (hd : ∀ i, s.d i = (d i : ℕ)) (P : Matrix κ κ ℤ)
  (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)

/-- The factor from the basis `f` to the coordinates of the walls is not zero. -/
theorem multiplierFactor_ne_zero (x : κ ⊕ κ) :
    ((multiplierLcm (Sum.elim d d) / Sum.elim d d x : ℕ) : ℤ) ≠ 0 := by
  refine Int.natCast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => ?_)
    (Finset.dvd_lcm (f := fun i => ((Sum.elim d d : κ ⊕ κ → ℕ+) i : ℕ))
      (Finset.mem_univ x))) ?_).ne'
  · obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 h
    exact (Sum.elim d d i).pos.ne' hi
  · exact (Sum.elim d d x).pos

/-- The tropical points of `X` are exactly the points `(m, n)` of weight `m - p*(n) = 0`, the
point with second component `n` being that of `-n`, and only of it. -/
theorem xTropicalPoint_eq_iff (m n n' : κ → ℤ) :
    xTropicalPoint s d hd P hP n' = dualBasisPoint (Sum.elim d d) (Sum.elim m n) ↔
      n' = -n ∧ m - P *ᵥ n = 0 := by
  have hfac := multiplierFactor_ne_zero d
  constructor
  · intro h
    have hn : n' = -n := funext fun i => by
      have := mul_left_cancel₀ (hfac (Sum.inr i)) (congrFun h (Sum.inr i))
      simp only [Sum.elim_inr, Pi.neg_apply] at this ⊢
      omega
    refine ⟨hn, funext fun i => sub_eq_zero.2 ?_⟩
    have := mul_left_cancel₀ (hfac (Sum.inl i)) (congrFun h (Sum.inl i))
    simpa [hn, Matrix.mulVec_neg] using this.symm
  · rintro ⟨rfl, h⟩
    rw [sub_eq_zero] at h
    rw [xTropicalPoint, h, Matrix.mulVec_neg, neg_neg, neg_neg]

/-- The point is additive in `n`. -/
theorem xTropicalPoint_add (n n' : κ → ℤ) :
    xTropicalPoint s d hd P hP (n + n') =
      xTropicalPoint s d hd P hP n + xTropicalPoint s d hd P hP n' := by
  funext x
  rcases x with x | x <;>
    simp only [xTropicalPoint, dualBasisPoint, Matrix.mulVec_add, Pi.add_apply, Pi.neg_apply,
      Sum.elim_inl, Sum.elim_inr, neg_add, mul_add]

/-- `p*(e j)` is the form `{e j, ·}`: in the coordinates of the walls, those of the `D • e i`, the
point of the basis vector `e j` has first component `-D {e j, e i} = -D ε j i / d i` at `i`
whenever one of the two indices is exchangeable, and second component the negative of `e j`. -/
theorem xTropicalPoint_single [DecidableEq κ] (i j : κ) (h : i ∉ s.frozen ∨ j ∉ s.frozen) :
    (xTropicalPoint s d hd P hP (Pi.single j 1) (Sum.inl i) : ℚ) =
        -(multiplierLcm (Sum.elim d d) * (s.ε j i / (d i : ℕ))) ∧
      (xTropicalPoint s d hd P hP (Pi.single j 1) (Sum.inr i) : ℚ) =
        -(((multiplierLcm (Sum.elim d d) / d i : ℕ) : ℚ) * if i = j then 1 else 0) := by
  have hdvd : (d i : ℕ) ∣ multiplierLcm (Sum.elim d d) :=
    Finset.dvd_lcm (f := fun x => ((Sum.elim d d : κ ⊕ κ → ℕ+) x : ℕ))
      (Finset.mem_univ (Sum.inl i))
  constructor
  · simp only [xTropicalPoint, dualBasisPoint, Sum.elim_inl, Pi.neg_apply, Int.cast_mul,
      Int.cast_neg, Matrix.mulVec_single_one, Matrix.col_apply, hP i j h, Int.cast_natCast,
      Nat.cast_div hdvd (Nat.cast_ne_zero.2 (d i).pos.ne')]
    ring
  · simp only [xTropicalPoint, dualBasisPoint, Sum.elim_inr, Pi.neg_apply, Pi.single_apply]
    split_ifs <;> simp [-Int.natCast_ediv]

/-- With no frozen index `p*` is canonical: two maps of the same data give the same points. -/
theorem xTropicalPoint_canonical (P' : Matrix κ κ ℤ)
    (hP' : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P' i j : ℚ) = s.ε j i)
    (hs : s.frozen = ∅) (n : κ → ℤ) :
    xTropicalPoint s d hd P hP n = xTropicalPoint s d hd P' hP' n := by
  have : P = P' := Matrix.ext fun i j => by
    have h : i ∉ s.frozen ∨ j ∉ s.frozen := by simp [hs]
    exact_mod_cast (hP i j h).trans (hP' i j h).symm
  subst this
  rfl

/-- The form is skew-symmetric, so `⟨p*(n), n⟩ = 0`: the first component of the point of `n` lies
in the hyperplane `n^⊥`. -/
theorem xTropicalPoint_perp (hs : s.frozen = ∅) (n : κ → ℤ) :
    ∑ i, n i * xTropicalPoint s d hd P hP n (Sum.inl i) = 0 := by
  let D := multiplierLcm (Sum.elim d d)
  have hdvd : ∀ i, (d i : ℕ) ∣ D := fun i =>
    Finset.dvd_lcm (f := fun x => ((Sum.elim d d : κ ⊕ κ → ℕ+) x : ℕ))
      (Finset.mem_univ (Sum.inl i))
  let f : κ → κ → ℚ := fun i j => s.ε j i / (d i : ℕ) * (n i * n j)
  have hf : ∀ i j, f i j = -f j i := fun i j => by
    simp only [f, ← hd, s.skew j i]
    ring
  have h0 : ∑ i, ∑ j, f i j = 0 := by
    have h1 : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf j i
    linarith
  have h2 : ((∑ i, n i * xTropicalPoint s d hd P hP n (Sum.inl i) : ℤ) : ℚ) =
      -(D : ℚ) * ∑ i, ∑ j, f i j := by
    push_cast
    simp only [xTropicalPoint, dualBasisPoint, Sum.elim_inl, Pi.neg_apply, Int.cast_mul,
      Int.cast_neg, Int.cast_natCast, Matrix.mulVec, dotProduct, Int.cast_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, f]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_div (hdvd i) (Nat.cast_ne_zero.2 (d i).pos.ne'), hP i j (by simp [hs])]
    ring
  rw [h0, mul_zero] at h2
  exact_mod_cast h2

/-- The fixed data of type `A₂` without frozen indices. -/
def a2Seed : CoordinateSeed (Fin 2) where
  frozen := ∅
  ε := fun i j => ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ)
  d := fun _ => 1
  integral i j _ := ⟨_, rfl⟩
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The fixed data of type `B₂` without frozen indices, with the multipliers `(1, 2)`. -/
def b2Seed : CoordinateSeed (Fin 2) where
  frozen := ∅
  ε := fun i j => ((!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ)
  d := ![1, 2]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by fin_cases i <;> simp
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The data of type `A₂` with the multipliers `1` and the matrix of `p*`: `p*(e₁) = f₂` and
`p*(e₂) = -f₁`, as `{e₁, e₂} = 1`. -/
theorem a2Seed_compatible :
    (∀ i, a2Seed.d i = ((1 : Fin 2 → ℕ+) i : ℕ)) ∧ ∀ i j, i ∉ a2Seed.frozen ∨ j ∉ a2Seed.frozen →
      ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = a2Seed.ε j i :=
  ⟨fun _ => by simp [a2Seed], fun i j _ => by fin_cases i <;> fin_cases j <;> simp [a2Seed]⟩

/-- The data of type `B₂` with the multipliers `(1, 2)` and the matrix of `p*`. -/
theorem b2Seed_compatible :
    (∀ i, b2Seed.d i = ((![1, 2] : Fin 2 → ℕ+) i : ℕ)) ∧
      ∀ i j, i ∉ b2Seed.frozen ∨ j ∉ b2Seed.frozen →
        ((!![0, -1; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = b2Seed.ε j i :=
  ⟨fun i => by fin_cases i <;> simp [b2Seed],
    fun i j _ => by fin_cases i <;> fin_cases j <;> simp [b2Seed]⟩

/-- Type `A₂` without frozen indices: `p*(e₁) = f₂` and `p*(e₂) = -f₁`, so `e₁` becomes
`(0, -1; -1, 0)` and `e₂` becomes `(1, 0; 0, -1)`. -/
theorem xTropicalPoint_a2 :
    xTropicalPoint a2Seed 1 a2Seed_compatible.1 !![0, -1; 1, 0] a2Seed_compatible.2 ![1, 0] =
        Sum.elim ![0, -1] ![-1, 0] ∧
      xTropicalPoint a2Seed 1 a2Seed_compatible.1 !![0, -1; 1, 0] a2Seed_compatible.2 ![0, 1] =
        Sum.elim ![1, 0] ![0, -1] := by
  have hD : multiplierLcm (1 : Fin 2 ⊕ Fin 2 → ℕ+) = 1 := by decide
  constructor <;> funext x <;> rcases x with x | x <;> fin_cases x <;>
    simp [xTropicalPoint, dualBasisPoint, hD]

/-- Type `B₂` with the multipliers `(1, 2)` and `p*(e₁) = 2 f₂`: in the coordinates of the walls
`e₁` becomes `(0, -2; -2, 0)`. -/
theorem xTropicalPoint_b2 :
    xTropicalPoint b2Seed ![1, 2] b2Seed_compatible.1 !![0, -1; 2, 0] b2Seed_compatible.2
        ![1, 0] =
      Sum.elim ![0, -2] ![-2, 0] := by
  have hD : multiplierLcm (Sum.elim ![1, 2] ![1, 2] : Fin 2 ⊕ Fin 2 → ℕ+) = 2 := by decide
  funext x
  rcases x with x | x <;> fin_cases x <;> simp [xTropicalPoint, dualBasisPoint, hD]

/-- The transpose of the matrix of `p*` is no map `p*` of the data of type `B₂`. -/
theorem b2_transpose_not_pStar :
    ¬ ∀ i j, i ∉ b2Seed.frozen ∨ j ∉ b2Seed.frozen →
      ((!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = b2Seed.ε j i := by
  intro h
  have := h 0 1 (by simp [b2Seed])
  norm_num [b2Seed] at this

end Cluster.ClusterChamberSanity
