/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.PolyhedralCone
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.LineSumUnique
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Canon.Lemmas.Cluster.Scattering.NatLineSum
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.Scattering.SingleWall

/-!
# Theta functions with principal coefficients and one exchangeable index

Two cluster diagrams of one seed have the same theta functions at general points.  The seed of
type `A₁` with a frozen index has with principal coefficients the diagram of one wall, whose
theta function of `(-1, 0; 0, 0)` has two terms on the positive side and one on the negative.

## Main statements

* `Cluster.ScatteringDiagram.IsClusterDiagram.multiplierTheta_eq`;
* `Cluster.frozenPairTheta_positive`, `Cluster.frozenPairTheta_negative`.
-/

noncomputable section

open Matrix

namespace Cluster

variable {ι : Type*} [Fintype ι]

/-- A point with coordinates independent over `ℚ` lies on no rational hyperplane. -/
theorem IsGenericOn.of_linearIndependent {Q : ι → ℝ} (hQ : LinearIndependent ℚ Q) :
    IsGenericOn 0 Q :=
  isGenericOn_zero fun c hc h0 => hc (funext fun i => Int.cast_injective (α := ℚ) (by
    have h := Fintype.linearIndependent_iff.1 hQ (fun i => (c i : ℚ))
      (by simpa [intPairing, dotProduct, Rat.smul_def] using h0) i
    simpa using h))

omit [Fintype ι] in
/-- A general point of the interior of the positive chamber has positive coordinates at the
exchangeable indices. -/
theorem pos_of_mem_interior_positiveChamber {ex : Finset ι} {Q : ι → ℝ}
    (hQ : Q ∈ interior (positiveChamber ex)) (hli : LinearIndependent ℚ Q) {i : ι} (hi : i ∈ ex) :
    0 < Q i :=
  lt_of_le_of_ne (interior_subset hQ i hi) fun h => hli.ne_zero i h.symm

/-- The interior of the positive chamber has a general point. -/
theorem exists_mem_interior_positiveChamber (ex : Finset ι) :
    ∃ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q := by
  refine exists_linearIndependent_mem_nhds (y := fun _ => (1 : ℝ)) (interior_mem_nhds.2 ?_)
  exact Filter.mem_of_superset
    (set_pi_mem_nhds (Set.toFinite (Set.univ : Set ι)) fun _ _ => Ici_mem_nhds one_pos)
    fun x hx i _ => hx i trivial

namespace ScatteringDiagram

variable [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [Field k] [CharZero k]
  {𝔇 𝔇' : ScatteringDiagram B k} {d : ι → ℕ+}

/-- Two cluster diagrams of one seed have the same theta functions at every general point. -/
theorem IsClusterDiagram.multiplierTheta_eq (h : 𝔇.IsClusterDiagram d)
    (h' : 𝔇'.IsClusterDiagram d) (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) {m : ι → ℤ} (hm : IsMultiplierExponent d m) (a : ι → ℤ) :
    𝔇.multiplierTheta d Q m a = 𝔇'.multiplierTheta d Q m a := by
  by_cases hm0 : m = 0
  · simp [multiplierTheta, hm0]
  have key : ∀ ν, 𝔇.multiplierTheta d Q m (m + wallExponent B ν) =
      𝔇'.multiplierTheta d Q m (m + wallExponent B ν) := fun ν => by
    rw [multiplierTheta_eq_quantumTheta_rescale h.1 hm,
      multiplierTheta_eq_quantumTheta_rescale h.1 hm, quantumTheta_eq_lineSum hinj hQ hm0,
      quantumTheta_eq_lineSum hinj hQ hm0, ← coeff_lineSeries, ← coeff_lineSeries,
      h.lineSeries_eq h' m hQ]
  by_cases ha : 𝔇.multiplierTheta d Q m a ≠ 0
  · obtain ⟨ν, rfl⟩ := (h.exists_nat_multiplierTheta h.skew Q hm a).2 ha
    exact key ν
  by_cases ha' : 𝔇'.multiplierTheta d Q m a ≠ 0
  · obtain ⟨ν, rfl⟩ := (h'.exists_nat_multiplierTheta h.skew Q hm a).2 ha'
    exact key ν
  rw [not_not.1 ha, not_not.1 ha']

end ScatteringDiagram

/-- The matrix with principal coefficients of the seed of type `A₁` with a frozen index, with
`{e 0, e 1} = 1` and `0` exchangeable. -/
def frozenPairMatrix :
    Matrix (Fin 2 ⊕ Fin 2)
      (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2)) ℤ :=
  principalCoefficientMatrix
    (Matrix.of fun i (j : ({0} : Finset (Fin 2))) => !![0, 1; -1, 0] j.1 i) fun _ => 1

/-- The only exchangeable index. -/
def frozenPairIndex :
    (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2)) :=
  ⟨Sum.inl 0, Finset.mem_map_of_mem _ (Finset.mem_singleton_self 0)⟩

/-- There is no other exchangeable index. -/
theorem eq_frozenPairIndex
    (j : (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2))) :
    j = frozenPairIndex := by
  obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
  exact Subtype.ext (by rw [← hij, Finset.mem_singleton.1 hi]; rfl)

/-- The exponent `(-1, 0; 0, 0)`. -/
def frozenPairExponent : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim ![-1, 0] ![0, 0]

/-- The exponent of the wall is `(0, 1; 1, 0)`. -/
theorem wallExponent_frozenPair (ν :
    (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2)) →₀ ℕ) :
    wallExponent frozenPairMatrix ν = ν frozenPairIndex • Sum.elim ![0, 1] ![1, 0] := by
  funext x
  have hD : multiplierLcm (fun _ : Fin 2 => (1 : ℕ+)) = 1 := by decide
  rw [wallExponent, Matrix.mulVec, dotProduct, Finset.sum_eq_single frozenPairIndex
    (fun j _ hj => absurd (eq_frozenPairIndex j) hj) fun h => absurd (Finset.mem_univ _) h]
  rcases x with x | x <;> fin_cases x <;>
    simp [frozenPairMatrix, frozenPairIndex, principalCoefficientMatrix, hD, mul_comm]

/-- The initial wall. -/
def frozenPairWall : Wall frozenPairMatrix ℚ :=
  initialWall (fun i j => by
    rw [eq_frozenPairIndex i, eq_frozenPairIndex j]
    simp [frozenPairMatrix, frozenPairIndex, principalCoefficientMatrix])
    (principalCoefficientMatrix_mulVec_injective _ _) frozenPairIndex

/-- The normal of the wall is the exchangeable basis vector. -/
theorem frozenPairWall_normal : frozenPairWall.normal = Finsupp.single frozenPairIndex 1 := rfl

/-- The diagram of the initial wall. -/
def frozenPairDiagram : ScatteringDiagram frozenPairMatrix ℚ where
  walls := {frozenPairWall}
  finite_nontrivialAt := fun _ => (Set.finite_singleton _).subset fun _ hW => hW.1

/-- The diagram has no singular point. -/
theorem frozenPairDiagram_singularLocus : frozenPairDiagram.singularLocus = ∅ := by
  have hdim := frozenPairWall.support_dim
  have hfr : intrinsicFrontier ℝ frozenPairWall.support = ∅ := by
    rw [show frozenPairWall.support = {x : Fin 2 ⊕ Fin 2 → ℝ |
        (Int.cast ∘ wallNormal frozenPairWall.normal : Fin 2 ⊕ Fin 2 → ℝ) ⬝ᵥ x = 0 ∧
          ∀ a ∈ (∅ : Finset (Fin 2 ⊕ Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} by
        ext x
        simp [frozenPairWall, initialWall, wallHyperplane, intPairing],
      intrinsicFrontier_polyhedralCone _ ∅ (p := 0) (by simp) (by simp)]
    simp
  ext x
  simp only [ScatteringDiagram.singularLocus, frozenPairDiagram, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, exists_eq_left, hfr, Set.mem_empty_iff_false, false_or,
    Set.inter_self, iff_false]
  rintro ⟨-, h⟩
  rw [Set.inter_self] at h
  omega

/-- The height of the exponent is `-1`. -/
theorem wallHeight_frozenPairExponent :
    wallHeight frozenPairWall.normal frozenPairExponent = -1 :=
  wallHeight_single frozenPairIndex frozenPairExponent

/-- On the positive side the coefficient at `p + j v` is `1` for `j ≤ 1` and `0` otherwise. -/
theorem frozenPairTheta_positive {Q : Fin 2 ⊕ Fin 2 → ℝ} (hQ : 0 < Q (Sum.inl 0)) (j : ℕ) :
    frozenPairDiagram.multiplierTheta (fun _ => 1) Q frozenPairExponent
      (frozenPairExponent + j • Sum.elim ![0, 1] ![1, 0]) = ((1).choose j : ℚ) := by
  have hD : multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 := by decide
  have hv : wallExponent frozenPairMatrix frozenPairWall.normal = Sum.elim ![0, 1] ![1, 0] := by
    rw [wallExponent_frozenPair]
    simp [frozenPairWall, initialWall]
  have hh : dualNormalPairing (fun _ => 1) frozenPairWall.normal frozenPairExponent = -1 := by
    have hc : normalMultiplier (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) frozenPairWall.normal = 1 := by
      refine Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => ?_)
      simp
    simp [dualNormalPairing, hD, hc, wallHeight_frozenPairExponent]
  have hpos : 0 < intPairing (wallNormal frozenPairWall.normal) Q := by
    rw [frozenPairWall_normal, intPairing_wallNormal_single]
    exact hQ
  have hneg : wallHeight frozenPairWall.normal frozenPairExponent < 0 := by
    rw [wallHeight_frozenPairExponent]
    norm_num
  rw [← hv, multiplierTheta_singleWall (𝔇 := frozenPairDiagram) (W := frozenPairWall) rfl rfl rfl
    frozenPairDiagram_singularLocus (fun i j => by simp [hD]) (fun i => by simp [hD]) hneg hpos j,
    hh]
  rfl

/-- On the negative side the only exponent is `p`, in every diagram: the height of the exponents
stays `-1`, so that a path to a point of this side meets no wall. -/
theorem frozenPairTheta_negative (𝔇 : ScatteringDiagram frozenPairMatrix ℚ)
    {Q : Fin 2 ⊕ Fin 2 → ℝ} (hQ : Q (Sum.inl 0) < 0) {a : Fin 2 ⊕ Fin 2 → ℤ}
    (ha : a ≠ frozenPairExponent) :
    𝔇.multiplierTheta (fun _ => 1) Q frozenPairExponent a = 0 := by
  classical
  have h0 : frozenPairExponent ≠ 0 := fun h => by
    simpa [frozenPairExponent] using congrFun h (Sum.inl 0)
  rw [ScatteringDiagram.multiplierTheta, if_neg h0]
  refine finsum_eq_zero_of_forall_eq_zero fun γ => if_neg fun hγ => ?_
  cases hb : γ.bends with
  | nil => exact ha (hγ.symm.trans (by simp [MultiplierBrokenLine.finalExponent, hb]))
  | cons b l =>
    have hm : ∀ c ∈ γ.bends, c.2.2 (Sum.inl 0) = -1 := by
      intro c hc
      refine List.IsChain.cons_induction
        (fun e : ℝ × ℚ × (Fin 2 ⊕ Fin 2 → ℤ) => e.2.2 (Sum.inl 0) = -1) _ γ.bend_rule ?_ rfl c hc
      rintro x y ⟨-, n, -, j, -, hy, -⟩ hx
      rw [hy, wallExponent_frozenPair]
      simp [hx]
    have hrule := γ.bend_rule
    rw [hb] at hrule
    obtain ⟨n, hn, j, hj, -, hc, hc'⟩ := (List.isChain_cons_cons.1 hrule).1.2
    have ht := γ.times_neg b (hb ▸ List.mem_cons_self)
    by_cases hW : ∃ W ∈ 𝔇.walls, brokenPath frozenPairExponent
        ((b :: l).map fun c => (c.1, c.2.2)) Q b.1 ∈ W.support
    · obtain ⟨W, -, hx⟩ := hW
      obtain ⟨S, hS⟩ := W.support_polyhedral
      rw [hS] at hx
      have hx0 := hx.1
      have hsingle : W.normal = Finsupp.single frozenPairIndex 1 := Finsupp.ext fun i => by
        have h1 := W.normal_primitive
        rw [show (Finset.univ : Finset (({0} : Finset (Fin 2)).map
          Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2))) = {frozenPairIndex} from
            Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _,
              fun x _ => eq_frozenPairIndex x⟩, Finset.gcd_singleton, normalize_eq] at h1
        rw [eq_frozenPairIndex i, Finsupp.single_eq_same, h1]
      rw [wallHyperplane, Set.mem_ofPred_eq, hsingle, intPairing_wallNormal_single] at hx0
      have hx1 := hx0
      rw [show ((frozenPairIndex : Fin 2 ⊕ Fin 2)) = Sum.inl 0 from rfl,
        brokenPath_coord _ _ _ _ _ fun e he => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
        exact (hm c (hb ▸ hc)).trans rfl] at hx1
      simp [frozenPairExponent] at hx1
      linarith
    · refine hc' ?_
      rw [hc, finprod_of_forall_not fun W h => hW ⟨W, h.1, h.2.1⟩, PowerSeries.coeff_one,
        if_neg hj.ne', mul_zero]

end Cluster

end
