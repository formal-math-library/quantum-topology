/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Shear
import Canon.Lemmas.Cluster.Scattering.LinePolynomial

/-!
# Coefficients that correspond under a shear

A function of the degrees is extended by zero from the reflected degrees below the bound. Two
functions agree below a layer when each is the extension of the other there. Composites of maps
whose coefficients agree below a layer agree there, and in the layer itself the discrepancies add.

## Main definitions

* `Cluster.offDegree`: the degree off the index of the mutation.
* `Cluster.shearExtend`: the extension by zero of reflected coefficients.
* `Cluster.ShearAgree`, `Cluster.MapShearAgree`: agreement in a set of layers.

## Main statements

* `Cluster.MapShearAgree.crossingComp`;
* `Cluster.coeff_crossingComp_sub_shearExtend`;
* `Cluster.coeff_crossingComp_sub_shearExtend_of_agree`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} {ex : Finset ι}

/-! ### Layers -/

/-- The degree off the index `k`. -/
def offDegree (k : ex) (n : ex →₀ ℕ) : ℕ :=
  (n.erase k).degree

/-- The degree off the index is additive. -/
theorem offDegree_add (k : ex) (a b : ex →₀ ℕ) :
    offDegree k (a + b) = offDegree k a + offDegree k b := by
  rw [offDegree, Finsupp.erase_add, map_add]
  rfl

/-- The degree off the index of a multiple. -/
theorem offDegree_nsmul (k : ex) (j : ℕ) (n : ex →₀ ℕ) :
    offDegree k (j • n) = j * offDegree k n := by
  induction j with
  | zero => simp [offDegree]
  | succ j ih => rw [succ_nsmul, offDegree_add, ih, Nat.succ_mul]

/-- The degree is the coordinate at the index and the degree off it. -/
theorem degree_eq_offDegree_add (k : ex) (n : ex →₀ ℕ) : n.degree = n k + offDegree k n := by
  conv_lhs => rw [← Finsupp.single_add_erase k n, map_add, Finsupp.degree_single]
  rfl

/-- The layer zero consists of the multiples of the unit vector. -/
theorem offDegree_eq_zero_iff {k : ex} {n : ex →₀ ℕ} :
    offDegree k n = 0 ↔ n = Finsupp.single k (n k) := by
  rw [offDegree, Finsupp.degree_eq_zero_iff]
  constructor
  · intro h
    conv_lhs => rw [← Finsupp.single_add_erase k n, h, add_zero]
  · intro h
    rw [h, Finsupp.erase_single]

variable [DecidableEq ι]

/-- The reflection keeps the layers. -/
theorem offDegree_shearDegree (k : ex) (c : ι → ℕ) (s : ℕ) (n : ex →₀ ℕ) :
    offDegree k (shearDegree k c s n) = offDegree k n := by
  rw [offDegree, offDegree]
  congr 1
  ext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [Finsupp.erase_ne h, shearDegree_of_ne h]

omit [DecidableEq ι] in
/-- The bound is at most a multiple of the layer. -/
theorem shearBound_le {k : ex} {c : ι → ℕ} (hck : c k = 0) (n : ex →₀ ℕ) :
    shearBound c n ≤ (∑ i : ex, c i) * offDegree k n := by
  rw [shearBound, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases eq_or_ne i k with rfl | h
  · simp [hck]
  · exact Nat.mul_le_mul_left _ (Finsupp.erase_ne (f := n) h ▸ Finsupp.le_degree i (n.erase k))

/-! ### Extension by zero -/

variable {K : Type*} [CommRing K]

/-- The coefficients reflected below the bound, and zero beyond it. -/
def shearExtend (k : ex) (c : ι → ℕ) (s : ℕ) (g : (ex →₀ ℕ) → K) (ν : ex →₀ ℕ) : K :=
  if ν k ≤ shearBound c ν + s then g (shearDegree k c s ν) else 0

omit [DecidableEq ι] in
/-- The degree zero has the bound zero. -/
theorem shearBound_zero (c : ι → ℕ) : shearBound c (0 : ex →₀ ℕ) = 0 := by
  simp [shearBound]

/-- The reflection of zero without shift. -/
theorem shearDegree_zero (k : ex) (c : ι → ℕ) : shearDegree k c 0 (0 : ex →₀ ℕ) = 0 := by
  ext i
  rcases eq_or_ne i k with rfl | h
  · simp [shearBound_zero]
  · simp [shearDegree_of_ne h]

/-- Without shift the extension keeps the constant coefficient. -/
theorem shearExtend_zero (k : ex) (c : ι → ℕ) (g : (ex →₀ ℕ) → K) :
    shearExtend k c 0 g 0 = g 0 := by
  rw [shearExtend, if_pos (by simp), shearDegree_zero]

omit [DecidableEq ι] in
/-- Without shift the extension vanishes on the positive multiples of the unit vector. -/
theorem shearExtend_layer_zero {k : ex} {c : ι → ℕ} (hck : c k = 0) (g : (ex →₀ ℕ) → K)
    {ν : ex →₀ ℕ} (h0 : offDegree k ν = 0) (hν : ν ≠ 0) : shearExtend k c 0 g ν = 0 := by
  rw [shearExtend, if_neg]
  have hb := shearBound_le hck ν
  rw [h0, mul_zero] at hb
  intro hle
  refine hν ((Finsupp.degree_eq_zero_iff ν).1 ?_)
  rw [degree_eq_offDegree_add k, h0]
  omega

/-- Two functions agree in the layers where `P` holds: each is the extension of the other. -/
def ShearAgree (k : ex) (c : ι → ℕ) (s : ℕ) (P : ℕ → Prop) (g g' : (ex →₀ ℕ) → K) : Prop :=
  ∀ ν, P (offDegree k ν) → g ν = shearExtend k c s g' ν ∧ g' ν = shearExtend k c s g ν

omit [DecidableEq ι] in
/-- Agreement is symmetric. -/
theorem ShearAgree.symm {k : ex} {c : ι → ℕ} {s : ℕ} {P : ℕ → Prop} {g g' : (ex →₀ ℕ) → K}
    (h : ShearAgree k c s P g g') : ShearAgree k c s P g' g :=
  fun ν hν => (h ν hν).symm

omit [DecidableEq ι] in
/-- Agreement is monotone in the layers. -/
theorem ShearAgree.mono {k : ex} {c : ι → ℕ} {s : ℕ} {P P' : ℕ → Prop} {g g' : (ex →₀ ℕ) → K}
    (h : ShearAgree k c s P g g') (hP : ∀ D, P' D → P D) : ShearAgree k c s P' g g' :=
  fun ν hν => h ν (hP _ hν)

omit [DecidableEq ι] in
/-- A function that agrees with another vanishes beyond the bound. -/
theorem ShearAgree.le_bound {k : ex} {c : ι → ℕ} {s : ℕ} {P : ℕ → Prop}
    {g g' : (ex →₀ ℕ) → K} (h : ShearAgree k c s P g g') {ν : ex →₀ ℕ}
    (hν : P (offDegree k ν)) (hne : g ν ≠ 0) : ν k ≤ shearBound c ν + s := by
  by_contra hc
  exact hne ((h ν hν).1.trans (if_neg hc))

/-- The coefficients of two maps of monomials agree in the layers, the second read at the sheared
exponents. -/
def MapShearAgree (k : ex) (c : ι → ℕ) (P : ℕ → Prop)
    (Θ Θ' : (ι → ℤ) → MvPowerSeries ex K) : Prop :=
  ∀ m, ShearAgree k c 0 P (fun ν => MvPowerSeries.coeff ν (Θ m))
    fun ν => MvPowerSeries.coeff ν (Θ' (shearPoint (k : ι) c m))

/-- Agreement of maps is symmetric. -/
theorem MapShearAgree.symm {k : ex} {c : ι → ℕ} {P : ℕ → Prop}
    {Θ Θ' : (ι → ℤ) → MvPowerSeries ex K} (h : MapShearAgree k c P Θ Θ') :
    MapShearAgree k c P Θ' Θ := fun m => by
  simpa using (h (shearPoint (k : ι) c m)).symm

/-- The identities agree. -/
theorem mapShearAgree_one {k : ex} {c : ι → ℕ} (hck : c k = 0) (P : ℕ → Prop) :
    MapShearAgree (K := K) k c P (fun _ => 1) fun _ => 1 := by
  classical
  have key : ∀ ν : ex →₀ ℕ, MvPowerSeries.coeff ν (1 : MvPowerSeries ex K) =
      shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (1 : MvPowerSeries ex K)) ν := by
    intro ν
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [shearExtend_zero]
    rw [MvPowerSeries.coeff_one, if_neg hν, shearExtend]
    split_ifs with h
    · rw [MvPowerSeries.coeff_one, if_neg]
      intro e
      have := congrArg (shearDegree k c 0) e
      rw [shearDegree_shearDegree hck h, shearDegree_zero] at this
      exact hν this
    · rfl
  exact fun m ν _ => ⟨key ν, key ν⟩

/-! ### Composites -/

/-- A sum over the decompositions of a reflected degree is one over those of the degree, if only
reflected decompositions contribute. -/
theorem shearExtend_sum_antidiagonal {k : ex} {c : ι → ℕ} (hck : c k = 0) (s : ℕ)
    (f : (ex →₀ ℕ) → (ex →₀ ℕ) → K) (ν : ex →₀ ℕ)
    (hf : ν k ≤ shearBound c ν + s → ∀ p ∈ antidiagonal (shearDegree k c s ν),
      f p.1 p.2 ≠ 0 → p.1 k ≤ shearBound c p.1 + s ∧ p.2 k ≤ shearBound c p.2) :
    shearExtend k c s (fun μ => ∑ p ∈ antidiagonal μ, f p.1 p.2) ν =
      ∑ p ∈ antidiagonal ν, if p.1 k ≤ shearBound c p.1 + s ∧ p.2 k ≤ shearBound c p.2 then
        f (shearDegree k c s p.1) (shearDegree k c 0 p.2) else 0 := by
  classical
  rw [shearExtend]
  split_ifs with hν
  · rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (s := antidiagonal (shearDegree k c s ν))
      (hf hν)]
    refine Finset.sum_nbij' (fun p => (shearDegree k c s p.1, shearDegree k c 0 p.2))
      (fun p => (shearDegree k c s p.1, shearDegree k c 0 p.2)) ?_ ?_ ?_ ?_ ?_
    all_goals intro p hp
    all_goals obtain ⟨hp, h1, h2⟩ := Finset.mem_filter.1 hp
    all_goals have hsum := shearDegree_add c h1 h2
    · rw [mem_antidiagonal.1 hp, shearDegree_shearDegree hck hν] at hsum
      exact Finset.mem_filter.2 ⟨mem_antidiagonal.2 hsum.symm, shearDegree_le hck _ _,
        by simpa using shearDegree_le hck 0 p.2⟩
    · rw [mem_antidiagonal.1 hp] at hsum
      exact Finset.mem_filter.2 ⟨mem_antidiagonal.2 hsum.symm, shearDegree_le hck _ _,
        by simpa using shearDegree_le hck 0 p.2⟩
    · exact Prod.ext (shearDegree_shearDegree hck h1)
        (shearDegree_shearDegree hck (by simpa using h2))
    · exact Prod.ext (shearDegree_shearDegree hck h1)
        (shearDegree_shearDegree hck (by simpa using h2))
    · rw [shearDegree_shearDegree hck h1, shearDegree_shearDegree hck (by simpa using h2)]
  · refine (Finset.sum_eq_zero fun p hp => if_neg fun h => hν ?_).symm
    rw [← mem_antidiagonal.1 hp, shearBound_add, Finsupp.add_apply]
    omega

variable {B : Matrix ι ex ℤ} {k : ex} {c : ι → ℕ} {s : ℕ} {m m' : ι → ℤ}
  {Y Y' : (ι → ℤ) → MvPowerSeries ex K} {Θ Θ' : (ι → ℤ) → MvPowerSeries ex K}

/-- The discrepancy of a composite is the sum of those of the products of coefficients, if only
reflected decompositions contribute. -/
theorem coeff_crossingComp_sub_shearExtend (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0)
    (hm : m' = shearPoint (k : ι) c m + fun i => (s : ℤ) * B i k) (ν : ex →₀ ℕ)
    (hf : ν k ≤ shearBound c ν + s → ∀ p ∈ antidiagonal (shearDegree k c s ν),
      MvPowerSeries.coeff p.1 (Y' m') ≠ 0 →
      MvPowerSeries.coeff p.2 (Θ' (m' + wallExponent (shearMatrix B k c) p.1)) ≠ 0 →
        p.1 k ≤ shearBound c p.1 + s ∧ p.2 k ≤ shearBound c p.2) :
    MvPowerSeries.coeff ν (crossingComp B Θ Y m) -
      shearExtend k c s
        (fun μ => MvPowerSeries.coeff μ (crossingComp (shearMatrix B k c) Θ' Y' m')) ν =
      ∑ p ∈ antidiagonal ν, (MvPowerSeries.coeff p.1 (Y m) *
          MvPowerSeries.coeff p.2 (Θ (m + wallExponent B p.1)) -
        shearExtend k c s (fun a => MvPowerSeries.coeff a (Y' m')) p.1 *
          shearExtend k c 0 (fun b => MvPowerSeries.coeff b
            (Θ' (shearPoint (k : ι) c (m + wallExponent B p.1)))) p.2) := by
  rw [coeff_crossingComp, show (fun μ => MvPowerSeries.coeff μ
      (crossingComp (shearMatrix B k c) Θ' Y' m')) = fun μ => ∑ p ∈ antidiagonal μ,
        MvPowerSeries.coeff p.1 (Y' m') *
          MvPowerSeries.coeff p.2 (Θ' (m' + wallExponent (shearMatrix B k c) p.1)) from
      funext fun μ => coeff_crossingComp _ _ _ _,
    shearExtend_sum_antidiagonal hck s
      (fun a b => MvPowerSeries.coeff a (Y' m') *
        MvPowerSeries.coeff b (Θ' (m' + wallExponent (shearMatrix B k c) a))) ν
      fun hν p hp hne => hf hν p hp (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [shearExtend, add_zero]
  by_cases h1 : p.1 k ≤ shearBound c p.1 + s
  · rw [if_pos h1, shearPoint_add_wallExponent hB hck hm h1]
    by_cases h2 : p.2 k ≤ shearBound c p.2
    · rw [if_pos ⟨h1, h2⟩, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

omit [DecidableEq ι] in
/-- The layers of the parts of a decomposition. -/
theorem offDegree_add_eq_of_mem [DecidableEq ι] {ν : ex →₀ ℕ} {p : (ex →₀ ℕ) × (ex →₀ ℕ)}
    (hp : p ∈ antidiagonal ν) : offDegree k p.1 + offDegree k p.2 = offDegree k ν := by
  rw [← mem_antidiagonal.1 hp, offDegree_add]

/-- If the maps agree up to a layer and the series below it, the discrepancy of the transported
series in the layer is that of the series. -/
theorem coeff_crossingComp_sub_shearExtend_of_agree (hB : ∀ i j : ex, B i j = -B j i)
    (hck : c k = 0) (hm : m' = shearPoint (k : ι) c m + fun i => (s : ℤ) * B i k) {D : ℕ}
    (hY : ShearAgree k c s (· < D) (fun a => MvPowerSeries.coeff a (Y m))
      fun a => MvPowerSeries.coeff a (Y' m'))
    (hΘ : MapShearAgree k c (· ≤ D) Θ Θ') (hΘ0 : ∀ m, MvPowerSeries.coeff 0 (Θ m) = 1)
    {ν : ex →₀ ℕ} (hν : offDegree k ν = D) :
    MvPowerSeries.coeff ν (crossingComp B Θ Y m) -
      shearExtend k c s
        (fun μ => MvPowerSeries.coeff μ (crossingComp (shearMatrix B k c) Θ' Y' m')) ν =
      MvPowerSeries.coeff ν (Y m) -
        shearExtend k c s (fun a => MvPowerSeries.coeff a (Y' m')) ν := by
  classical
  have hzero : ∀ (m₁ : ι → ℤ) (b : ex →₀ ℕ), offDegree k b = 0 → b ≠ 0 →
      MvPowerSeries.coeff b (Θ' m₁) = 0 := fun m₁ b hb hb0 => by
    have := (hΘ.symm m₁ b (by rw [hb]; exact Nat.zero_le _)).1
    rwa [shearExtend_layer_zero hck _ hb hb0] at this
  rw [coeff_crossingComp_sub_shearExtend hB hck hm ν fun hle p hp h1 h2 => ?_,
    Finset.sum_eq_single (ν, 0)]
  · have h0 : shearExtend k c 0 (fun b => MvPowerSeries.coeff b
        (Θ' (shearPoint (k : ι) c (m + wallExponent B ν)))) 0 = 1 :=
      (hΘ _ 0 (by simp [offDegree])).1.symm.trans (hΘ0 _)
    rw [h0, mul_one, hΘ0, mul_one]
  · intro p hp hne
    have hsum := offDegree_add_eq_of_mem (k := k) hp
    have hb := (hΘ (m + wallExponent B p.1) p.2 (by omega)).1
    dsimp only at hb
    rw [hb]
    rcases Nat.eq_zero_or_pos (offDegree k p.2) with h2 | h2
    · rw [shearExtend_layer_zero hck _ h2 fun e => hne (Prod.ext
        (by simpa [e] using mem_antidiagonal.1 hp) e)]
      ring
    · have ha := (hY p.1 (by omega)).1
      dsimp only at ha
      rw [ha, sub_self]
  · simp
  · have hsum := offDegree_add_eq_of_mem (k := k) hp
    rw [offDegree_shearDegree, hν] at hsum
    have hp2 := ((hΘ.symm _).le_bound (ν := p.2) (by omega) h2)
    refine ⟨?_, by simpa using hp2⟩
    rcases Nat.eq_zero_or_pos (offDegree k p.2) with h0 | h0
    · have e : p.2 = 0 := by
        by_contra hne
        exact h2 (hzero _ _ h0 hne)
      have he := mem_antidiagonal.1 hp
      rw [e, add_zero] at he
      rw [he]
      exact shearDegree_le hck _ _
    · exact hY.symm.le_bound (ν := p.1) (by omega) h1

/-- Maps that agree below a layer compose to maps that agree there, with the discrepancies of the
layer added. -/
theorem MapShearAgree.crossingComp (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0) {D : ℕ}
    (hD : 0 < D) (hY : MapShearAgree k c (· < D) Y Y') (hΘ : MapShearAgree k c (· < D) Θ Θ')
    (hY0 : ∀ m, MvPowerSeries.coeff 0 (Y m) = 1) (hΘ0 : ∀ m, MvPowerSeries.coeff 0 (Θ m) = 1) :
    MapShearAgree k c (· < D) (Cluster.crossingComp B Θ Y)
        (Cluster.crossingComp (shearMatrix B k c) Θ' Y') ∧
      ∀ m (ν : ex →₀ ℕ), offDegree k ν = D →
        MvPowerSeries.coeff ν (Cluster.crossingComp B Θ Y m) -
          shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ
            (Cluster.crossingComp (shearMatrix B k c) Θ' Y' (shearPoint (k : ι) c m))) ν =
        (MvPowerSeries.coeff ν (Y m) - shearExtend k c 0
            (fun μ => MvPowerSeries.coeff μ (Y' (shearPoint (k : ι) c m))) ν) +
          (MvPowerSeries.coeff ν (Θ m) - shearExtend k c 0
            (fun μ => MvPowerSeries.coeff μ (Θ' (shearPoint (k : ι) c m))) ν) := by
  have hz : ∀ m, shearPoint (k : ι) c m =
      shearPoint (k : ι) c m + fun i => ((0 : ℕ) : ℤ) * B i k := fun m => by
    funext i; simp
  have below : ∀ (B : Matrix ι ex ℤ), (∀ i j : ex, B i j = -B j i) →
      ∀ (Y Y' Θ Θ' : (ι → ℤ) → MvPowerSeries ex K),
      MapShearAgree k c (· < D) Y Y' → MapShearAgree k c (· < D) Θ Θ' →
      ∀ m (ν : ex →₀ ℕ), offDegree k ν < D →
        MvPowerSeries.coeff ν (Cluster.crossingComp B Θ Y m) =
          shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ
            (Cluster.crossingComp (shearMatrix B k c) Θ' Y' (shearPoint (k : ι) c m))) ν := by
    intro B hB Y Y' Θ Θ' hY hΘ m ν hν
    rw [← sub_eq_zero, coeff_crossingComp_sub_shearExtend hB hck
      (by funext i; simp : shearPoint (k : ι) c m =
        shearPoint (k : ι) c m + fun i => ((0 : ℕ) : ℤ) * B i k) ν
      fun _ p hp h1 h2 => ?_]
    · refine Finset.sum_eq_zero fun p hp => ?_
      have hsum := offDegree_add_eq_of_mem (k := k) hp
      have ha := (hY m p.1 (by omega)).1
      have hb := (hΘ (m + wallExponent B p.1) p.2 (by omega)).1
      dsimp only at ha hb
      rw [ha, hb, sub_self]
    · have hsum := offDegree_add_eq_of_mem (k := k) hp
      rw [offDegree_shearDegree] at hsum
      exact ⟨(hY m).symm.le_bound (ν := p.1) (by omega) h1,
        by simpa using (hΘ.symm _).le_bound (ν := p.2) (by omega) h2⟩
  refine ⟨fun m ν hν => ⟨below B hB Y Y' Θ Θ' hY hΘ m ν hν, ?_⟩, fun m ν hν => ?_⟩
  · have h := below (shearMatrix B k c) (shearMatrix_skew hB k c) Y' Y Θ' Θ hY.symm hΘ.symm
      (shearPoint (k : ι) c m) ν hν
    rwa [shearMatrix_shearMatrix, shearPoint_shearPoint] at h
  have hlay : ∀ (Z Z' : (ι → ℤ) → MvPowerSeries ex K), MapShearAgree k c (· < D) Z Z' →
      ∀ m₁ (b : ex →₀ ℕ), offDegree k b = 0 → b ≠ 0 → MvPowerSeries.coeff b (Z m₁) = 0 :=
    fun Z Z' hZ m₁ b hb hb0 => by
      have h := (hZ m₁ b (hb ▸ hD)).1
      dsimp only at h
      rw [h, shearExtend_layer_zero hck _ hb hb0]
  rw [coeff_crossingComp_sub_shearExtend hB hck (hz m) ν fun hle p hp h1 h2 => ?_]
  · rw [Finset.sum_eq_add (ν, 0) (0, ν)]
    · have hΘ1 : shearExtend k c 0 (fun b => MvPowerSeries.coeff b
          (Θ' (shearPoint (k : ι) c (m + wallExponent B ν)))) 0 = 1 :=
        (hΘ _ 0 (by simpa [offDegree] using hD)).1.symm.trans (hΘ0 _)
      have hY1 : shearExtend k c 0 (fun b => MvPowerSeries.coeff b
          (Y' (shearPoint (k : ι) c m))) 0 = 1 :=
        (hY m 0 (by simpa [offDegree] using hD)).1.symm.trans (hY0 _)
      simp only [hΘ1, hY1, hΘ0, hY0, mul_one, one_mul, wallExponent_zero, add_zero]
    · intro e
      have : ν = 0 := (Prod.ext_iff.1 e).1
      simp [this, offDegree] at hν
      omega
    · intro p hp hne
      have hsum := offDegree_add_eq_of_mem (k := k) hp
      rcases Nat.eq_zero_or_pos (offDegree k p.1) with ha | ha
      · have h0 : p.1 ≠ 0 := fun e => hne.2 (Prod.ext e (by simpa [e] using mem_antidiagonal.1 hp))
        rw [hlay Y Y' hY m _ ha h0, shearExtend_layer_zero hck _ ha h0]
        ring
      rcases Nat.eq_zero_or_pos (offDegree k p.2) with hb | hb
      · have h0 : p.2 ≠ 0 := fun e => hne.1 (Prod.ext (by simpa [e] using mem_antidiagonal.1 hp) e)
        rw [hlay Θ Θ' hΘ _ _ hb h0, shearExtend_layer_zero hck _ hb h0]
        ring
      have ha := (hY m p.1 (by omega)).1
      have hb := (hΘ (m + wallExponent B p.1) p.2 (by omega)).1
      dsimp only at ha hb
      rw [ha, hb, sub_self]
    · intro h
      exact absurd (mem_antidiagonal.2 (add_zero ν)) h
    · intro h
      exact absurd (mem_antidiagonal.2 (zero_add ν)) h
  · have hsum := offDegree_add_eq_of_mem (k := k) hp
    rw [offDegree_shearDegree, hν] at hsum
    have he := mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos (offDegree k p.1) with ha | ha
    · have h0 : p.1 = 0 := by
        by_contra hne
        exact h1 (hlay Y' Y hY.symm _ _ ha hne)
      rw [h0, zero_add] at he
      refine ⟨by simp [h0], ?_⟩
      rw [he]
      simpa using shearDegree_le (s := 0) hck ν
    rcases Nat.eq_zero_or_pos (offDegree k p.2) with hb | hb
    · have h0 : p.2 = 0 := by
        by_contra hne
        exact h2 (hlay Θ' Θ hΘ.symm _ _ hb hne)
      rw [h0, add_zero] at he
      refine ⟨?_, by simp [h0]⟩
      rw [he]
      exact shearDegree_le hck 0 ν
    exact ⟨(hY m).symm.le_bound (ν := p.1) (by omega) h1,
      by simpa using (hΘ.symm _).le_bound (ν := p.2) (by omega) h2⟩

end Cluster
