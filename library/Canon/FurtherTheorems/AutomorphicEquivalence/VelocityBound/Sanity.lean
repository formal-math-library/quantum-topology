import Canon.Lemmas.FurtherTheorems.AutomorphicEquivalence.FarPairs
import Canon.Lemmas.FurtherTheorems.SpectralFlow.LiebRobinsonBound
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.FurtherTheorems.AutomorphicEquivalence.Sanity
import Canon.FurtherTheorems.AutomorphicEquivalence.VelocityBound
import Mathlib.Topology.Instances.Nat

/-!
# Tests for Lieb–Robinson bounds

* With interactions of single sites alone every velocity will do that is not negative.
* A negative velocity will not do, even without interactions.
* A bound gives the bounds for larger velocities and the source's estimate outside the light cone.
* Interactions of finite norm have a bound, among them that of a chain in which neighbours interact,
  where observables do spread.
* An interaction without a bound: its terms on pairs of qubits do not decay with the distance.
* Interactions that each have a bound, but none in common.
-/

namespace FurtherTheorems.AutomorphicEquivalence.VelocitySanity

open LatticeDynamics hiding volumeHamiltonian
open Filter Quantum.Lattice Quantum.Lattice.TwoSiteResponse Set Topology

section Metric

variable {Γ : Type*} [PseudoMetricSpace Γ] {F : ℝ → ℝ}

/-- The sum over two sets of sites that meet is at least the value at distance zero. -/
theorem le_sum_of_not_disjoint (hF : ∀ r, 0 ≤ r → 0 < F r) (a : ℝ) {X Y : Finset Γ}
    (h : ¬ Disjoint X Y) :
    F 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y) := by
  obtain ⟨z, hzX, hzY⟩ := Finset.not_disjoint_iff.1 h
  have hpos : ∀ x y : Γ, 0 ≤ Real.exp (-a * dist x y) * F (dist x y) := fun x y =>
    (mul_pos (Real.exp_pos _) (hF _ dist_nonneg)).le
  calc F 0 = Real.exp (-a * dist z z) * F (dist z z) := by simp
    _ ≤ ∑ y ∈ Y, Real.exp (-a * dist z y) * F (dist z y) :=
      Finset.single_le_sum (fun y _ => hpos z y) hzY
    _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y))
      (fun x _ => Finset.sum_nonneg fun y _ => hpos x y) hzX

end Metric

variable {Γ : Type*} [DecidableEq Γ] [PseudoMetricSpace Γ] {d : Γ → ℕ} {F : ℝ → ℝ}
  {Φ : ℝ → ∀ X : Finset Γ, VolumeOp d X} {a v : ℝ}

omit [PseudoMetricSpace Γ] in
/-- The dynamics of interactions of single sites leaves an observable on its sites. -/
theorem heisenberg_mem_volumeNet {Ψ : ∀ X : Finset Γ, VolumeOp d X}
    (hΨ : ∀ Z : Finset Γ, Z.card ≠ 1 → Ψ Z = 0) {Λ X : Finset Γ} (hX : X ⊆ Λ) (A : VolumeOp d X)
    (t : ℝ) : heisenberg (volumeHamiltonian Ψ Λ) t (includeOp hX A) ∈ volumeNet d Λ X := by
  have hP := isLocalNet_volumeNet (d := d) Λ
  have hzero : ∀ {Z : Finset Γ} (h : Z ⊆ Λ), Z.card ≠ 1 → includeOp h (Ψ Z) = 0 := fun h hZ => by
    rw [hΨ _ hZ, ← includeHom_apply, map_zero]
  have hin : ∑ Z : Λ.powerset with Z.1 ⊆ X, includeOp (Finset.mem_powerset.1 Z.2) (Ψ Z.1) ∈
      volumeNet d Λ X :=
    sum_mem fun Z hZ => hP.mono (Finset.mem_filter.1 hZ).2 (includeOp_mem_volumeNet _ _)
  have hout : ∀ a ∈ volumeNet d Λ X, Commute
      (∑ Z : Λ.powerset with ¬ Z.1 ⊆ X, includeOp (Finset.mem_powerset.1 Z.2) (Ψ Z.1)) a :=
    fun a ha => Finset.sum_induction _ (Commute · a) (fun _ _ => Commute.add_left)
      (Commute.zero_left a) fun Z hZ => by
        by_cases h : Z.1.card = 1
        · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h
          refine hP.commute ?_ _ (includeOp_mem_volumeNet _ _) a ha
          rw [hz, Finset.disjoint_singleton_left]
          exact fun hzX => (Finset.mem_filter.1 hZ).2 (hz ▸ Finset.singleton_subset_iff.2 hzX)
        · rw [hzero _ h]
          exact Commute.zero_left a
  have hA := includeOp_mem_volumeNet hX A
  rw [volumeHamiltonian, ← Finset.sum_filter_add_sum_filter_not _ fun Z : Λ.powerset => Z.1 ⊆ X,
    heisenberg_add_of_commute (hout _ hin).symm (hout _ hA)]
  exact heisenberg_mem (hP.isClosed X) hin hA t

/-- With interactions of single sites alone nothing spreads: every velocity will do that is not
negative. -/
theorem hasLiebRobinsonBound_of_card_eq_one (hF : ∀ r, 0 ≤ r → 0 < F r)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ Z, IsSelfAdjoint (Φ s Z))
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ Z : Finset Γ, Z.card ≠ 1 → Φ s Z = 0) (hav : 0 ≤ a * v) :
    HasLiebRobinsonBound F Φ a v := by
  have h0 := hF 0 le_rfl
  refine ⟨2 / F 0, fun s hs Λ X Y hX hY A B t => ?_⟩
  have hexp : 1 ≤ Real.exp (a * v * |t|) := Real.one_le_exp (mul_nonneg hav (abs_nonneg t))
  have hsum : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      (mul_pos (Real.exp_pos _) (hF _ dist_nonneg)).le
  set T := heisenberg (volumeHamiltonian (Φ s) Λ) t (includeOp hX A) with hT
  by_cases h : Disjoint X Y
  · rw [(isLocalNet_volumeNet Λ).commute h _ (heisenberg_mem_volumeNet (hΦ s hs) hX A t) _
      (includeOp_mem_volumeNet hY B), sub_self, norm_zero]
    positivity
  · have hTA : ‖T‖ ≤ ‖A‖ :=
      (norm_heisenberg_le (isSelfAdjoint_volumeHamiltonian Λ (hsa s hs)) t _).trans
        (norm_includeOp_le hX A)
    calc ‖T * includeOp hY B - includeOp hY B * T‖ ≤ 2 * ‖T‖ * ‖includeOp hY B‖ :=
          LatticeDynamics.norm_commutator_le _ _
      _ ≤ 2 * ‖A‖ * ‖B‖ := by
          gcongr
          exact norm_includeOp_le hY B
      _ = 2 / F 0 * ‖A‖ * ‖B‖ * 1 * F 0 := by field_simp
      _ ≤ _ := by
          gcongr
          exact le_sum_of_not_disjoint hF a h

/-- No velocity may be negative, even without interactions. -/
theorem hasLiebRobinsonBound_zero_iff (hF : ∀ r, 0 ≤ r → 0 < F r) {x : Γ} (hx : 2 ≤ d x) :
    HasLiebRobinsonBound F (fun _ X => (0 : VolumeOp d X)) a v ↔ 0 ≤ a * v := by
  have h0 := hF 0 le_rfl
  constructor
  · rintro ⟨K, hK⟩
    by_contra! hneg
    set u : ∀ y : ({x} : Finset Γ), Fin (d y) := fun y =>
      ⟨0, by rw [Finset.mem_singleton.1 y.2]; omega⟩
    set w : ∀ y : ({x} : Finset Γ), Fin (d y) := fun y =>
      ⟨1, by rw [Finset.mem_singleton.1 y.2]; omega⟩
    have huw : u ≠ w := fun h => by
      have := congrFun h ⟨x, Finset.mem_singleton_self x⟩
      simp [u, w] at this
    set A := matrixUnit {x} u w
    set B := matrixUnit {x} w u
    have hAB : A * B - B * A ≠ 0 := fun h => by
      have h1 : matrixUnit {x} u u = matrixUnit {x} w w := by
        simpa [A, B, matrixUnit_mul, sub_eq_zero] using h
      have h2 := congrArg (fun T => opMatrix T u u) h1
      simp [opMatrix_matrixUnit, huw.symm] at h2
    have hlim : Tendsto (fun t : ℝ => K * ‖A‖ * ‖B‖ * Real.exp (a * v * t) * F 0) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (a * v * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      simpa using (h1.const_mul (K * ‖A‖ * ‖B‖)).mul_const (F 0)
    refine hAB (norm_le_zero_iff.1 (ge_of_tendsto hlim
      ((eventually_ge_atTop 0).mono fun t ht => ?_)))
    have h := hK 0 (left_mem_Icc.2 zero_le_one) {x} {x} {x} subset_rfl subset_rfl A B t
    rw [heisenberg_of_eq_zero (volumeHamiltonian_zero _), includeOp_of_subset_rfl,
      includeOp_of_subset_rfl] at h
    simpa [abs_of_nonneg ht] using h
  · exact fun h => hasLiebRobinsonBound_of_card_eq_one hF
      (fun _ _ Z => isSelfAdjoint_iff.2 (star_zero (VolumeOp d Z))) (fun _ _ _ _ => rfl) h

/-- A larger velocity will do as well. -/
theorem hasLiebRobinsonBound_mono (h : HasLiebRobinsonBound F Φ a v) (hF : ∀ r, 0 ≤ r → 0 < F r)
    (ha : 0 ≤ a) {w : ℝ} (hw : v ≤ w) : HasLiebRobinsonBound F Φ a w := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K|, fun s hs Λ X Y hX hY A B t => (hK s hs Λ X Y hX hY A B t).trans ?_⟩
  have hsum : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      (mul_pos (Real.exp_pos _) (hF _ dist_nonneg)).le
  gcongr
  exact le_abs_self K

/-- Outside the light cone the commutator is exponentially small. -/
theorem norm_commutator_le_of_le_dist (h : HasLiebRobinsonBound F Φ a v)
    (hF : ∀ r, 0 ≤ r → 0 < F r) (ha : 0 ≤ a) {M : ℝ}
    (hM : ∀ (x : Γ) (S : Finset Γ), ∑ y ∈ S, F (dist x y) ≤ M) :
    ∃ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (Λ X Y : Finset Γ) (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : VolumeOp d X)
      (B : VolumeOp d Y) (t n : ℝ), (∀ x ∈ X, ∀ y ∈ Y, n ≤ dist x y) →
      ‖heisenberg (volumeHamiltonian (Φ s) Λ) t (includeOp hX A) * includeOp hY B -
        includeOp hY B * heisenberg (volumeHamiltonian (Φ s) Λ) t (includeOp hX A)‖ ≤
          K * X.card * ‖A‖ * ‖B‖ * Real.exp (a * (v * |t| - n)) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K| * M, fun s hs Λ X Y hX hY A B t n hn => (hK s hs Λ X Y hX hY A B t).trans ?_⟩
  have hsum : ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y) ≤
      X.card * (Real.exp (-a * n) * M) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    calc ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y)
        ≤ ∑ y ∈ Y, Real.exp (-a * n) * F (dist x y) := Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hn x hx y hy]))
            (hF _ dist_nonneg).le
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hM x Y) (Real.exp_pos _).le
  have hsum0 : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      (mul_pos (Real.exp_pos _) (hF _ dist_nonneg)).le
  calc _ ≤ |K| * ‖A‖ * ‖B‖ * Real.exp (a * v * |t|) * (X.card * (Real.exp (-a * n) * M)) := by
        gcongr
        exact le_abs_self K
    _ = _ := by
        rw [show a * (v * |t| - n) = a * v * |t| + -a * n by ring, Real.exp_add]
        ring

/-- There is no bound if for every `n` one of the interactions couples the qubits `0` and `n`. -/
theorem not_hasLiebRobinsonBound_of_forall_exists {F : ℝ → ℝ} (hF : ∀ r, 0 ≤ r → 0 < F r)
    (hF' : AntitoneOn F (Ici 0)) {Φ : ℝ → ∀ X : Finset ℕ, VolumeOp (Qubits ℕ) X}
    (hΦ : ∀ n ≠ 0, ∃ s ∈ Icc (0 : ℝ) 1,
      volumeHamiltonian (Φ s) {0, n} = volumeHamiltonian farPairs {0, n})
    {a : ℝ} (ha : 0 < a) (v : ℝ) : ¬ HasLiebRobinsonBound F Φ a v := by
  rintro ⟨K, hK⟩
  have hlim : Tendsto (fun n : ℕ => |K| * Real.exp (a * v * Real.pi) * (Real.exp (-a * n) * F 0))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-a * n)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 ha))
    simpa using (h1.mul_const (F 0)).const_mul (|K| * Real.exp (a * v * Real.pi))
  obtain ⟨n, hn, hn0⟩ := ((hlim.eventually_lt_const two_pos).and (eventually_ne_atTop 0)).exists
  refine hn.not_ge ?_
  obtain ⟨s, hs, hΦs⟩ := hΦ n hn0
  have h := hK s hs {0, n} {0} {n}
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self 0 {n}))
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self n)))
    (siteHom 0 signMatrix) (siteHom n signMatrix) Real.pi
  have hA := norm_le_one_of_mem_unitary (siteHom_signMatrix_mem_unitary 0)
  have hB := norm_le_one_of_mem_unitary (siteHom_signMatrix_mem_unitary n)
  have hc : ∀ p q, Commute (atQubit (Finset.mem_insert_self 0 {n}) p)
      (atQubit (Finset.mem_insert_of_mem (b := 0) (Finset.mem_singleton_self n)) q) := fun p q =>
    (isLocalNet_volumeNet {0, n}).commute (Finset.disjoint_singleton.2 hn0.symm) _
      (by simpa [atQubit] using includeOp_mem_volumeNet _ _) _
      (by simpa [atQubit] using includeOp_mem_volumeNet _ _)
  rw [hΦs, volumeHamiltonian_farPairs hn0, ← includeHom_apply, ← includeHom_apply] at h
  refine (two_le_norm_commutator_pair hc).trans (h.trans ?_)
  have hd : dist (0 : ℕ) n = n := by simp [Nat.dist_eq]
  have hFn := (hF n n.cast_nonneg).le
  rw [Finset.sum_singleton, Finset.sum_singleton, hd, abs_of_pos Real.pi_pos]
  have hK1 : K * ‖siteHom (0 : ℕ) signMatrix‖ * ‖siteHom n signMatrix‖ ≤ |K| := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self K)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_of_le_one_right (abs_nonneg K) (mul_le_one₀ hA (norm_nonneg _) hB))
  gcongr
  exact hF' self_mem_Ici (mem_Ici.2 n.cast_nonneg) n.cast_nonneg

/-- An interaction without a Lieb–Robinson bound: its terms on distant pairs do not decay. -/
theorem not_hasLiebRobinsonBound_farPairs {F : ℝ → ℝ} (hF : ∀ r, 0 ≤ r → 0 < F r)
    (hF' : AntitoneOn F (Ici 0)) {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ¬ HasLiebRobinsonBound F (fun _ => farPairs) a v := by
  refine not_hasLiebRobinsonBound_of_forall_exists hF hF' (fun n _ => ?_) ha v
  exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩

/-- For `s = 1 / n` the interaction with a projection on the qubits `0` and `n` alone. -/
noncomputable def movingPair (s : ℝ) (X : Finset ℕ) : VolumeOp (Qubits ℕ) X :=
  if (X.sup id : ℕ) * s = 1 then farPairs X else 0

/-- For `s = 1 / n` its terms in the volume of the qubits `0` and `n` are those of all pairs. -/
theorem movingPair_inv {n : ℕ} (hn : n ≠ 0) {X : Finset ℕ} (hX : X ⊆ {0, n}) :
    movingPair (n : ℝ)⁻¹ X = farPairs X := by
  by_cases h2 : X.card = 2
  · obtain rfl : X = {0, n} :=
      Finset.eq_of_subset_of_card_le hX (by rw [h2, Finset.card_pair hn.symm])
    have hsup : ({0, n} : Finset ℕ).sup id = n := by simp
    rw [movingPair, hsup, if_pos (mul_inv_cancel₀ (by exact_mod_cast hn))]
  · rw [movingPair, farPairs, if_neg h2, ite_self]

/-- The bound is uniform in the parameter: interactions of one pair each have no common bound when
the pairs become distant. -/
theorem not_hasLiebRobinsonBound_movingPair {F : ℝ → ℝ} (hF : ∀ r, 0 ≤ r → 0 < F r)
    (hF' : AntitoneOn F (Ici 0)) {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ¬ HasLiebRobinsonBound F movingPair a v := by
  refine not_hasLiebRobinsonBound_of_forall_exists hF hF' (fun n hn => ⟨(n : ℝ)⁻¹,
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)⟩, ?_⟩)
    ha v
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [movingPair_inv hn (Finset.mem_powerset.1 X.2)]

/-- **Lieb–Robinson.** Every path of interactions of finite norm has a bound. -/
theorem exists_hasLiebRobinsonBound {Γ : Type} [DecidableEq Γ] [PseudoMetricSpace Γ] {d : Γ → ℕ}
    (hd : ∀ x, 1 ≤ d x) {F : ℝ → ℝ} {C : ℝ} (hF : IsDecayFunction Γ F C)
    {Φ : ℝ → ∀ X : Finset Γ, VolumeOp d X} (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hc : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1)) {a : ℝ} (ha : 0 < a)
    (hN : StandardForms.SpectralFlow.interactionNorm (fun r => Real.exp (-a * r) * F r)
      (Icc (0 : ℝ) 1) Φ < ⊤) :
    ∃ v > 0, HasLiebRobinsonBound F Φ a v :=
  have ⟨_, _, _, hι⟩ := exists_isQuasiLocalAlgebra d hd
  SpectralFlow.exists_hasLiebRobinsonBound hι hF hsa hc ha hN

/-- The interaction of every qubit of the half-line with the next one, by a projection. -/
noncomputable def neighbours (X : Finset ℕ) : VolumeOp (Qubits ℕ) X :=
  ∑ n ∈ X, pairTerm n (n + 1) X

/-- The term on two qubits has norm at most one. -/
theorem norm_pairTerm_le (n m : ℕ) (X : Finset ℕ) :
    ‖pairTerm n m X‖ ≤ if {n, m} = X then 1 else 0 := by
  have hP : ∀ j, ‖siteHom (V := ℕ) j plusMatrix‖ ≤ 1 := fun j => IsStarProjection.norm_le _
    ⟨show _ * _ = _ by rw [← map_mul, plus_mul_plus], by
      rw [isSelfAdjoint_iff, ← map_star, isSelfAdjoint_plus.star_eq]⟩
  rw [pairTerm]
  split_ifs with h
  · subst h
    refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) ?_)
    exacts [(norm_includeOp_le _ _).trans (hP _), (norm_includeOp_le _ _).trans (hP _)]
  · exact norm_zero.le

/-- In a chain in which neighbours interact the sign of the qubit `0` reaches the qubit `1`. -/
theorem two_le_norm_commutator_neighbours :
    2 ≤ ‖heisenberg (volumeHamiltonian neighbours {0, 1}) Real.pi
          (atQubit (Finset.mem_insert_self 0 {1}) signMatrix) *
        atQubit (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) signMatrix -
      atQubit (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) signMatrix *
        heisenberg (volumeHamiltonian neighbours {0, 1}) Real.pi
          (atQubit (Finset.mem_insert_self 0 {1}) signMatrix)‖ := by
  have hc : ∀ p q, Commute (atQubit (Finset.mem_insert_self 0 {1}) p)
      (atQubit (Finset.mem_insert_of_mem (b := 0) (Finset.mem_singleton_self 1)) q) := fun p q =>
    (isLocalNet_volumeNet {0, 1}).commute (Finset.disjoint_singleton.2 zero_ne_one) _
      (by simpa [atQubit] using includeOp_mem_volumeNet _ _) _
      (by simpa [atQubit] using includeOp_mem_volumeNet _ _)
  have hH : volumeHamiltonian neighbours {0, 1} =
      atQubit (Finset.mem_insert_self 0 {1}) plusMatrix *
        atQubit (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) plusMatrix := by
    rw [volumeHamiltonian, Finset.sum_eq_single ⟨{0, 1}, Finset.mem_powerset_self _⟩]
    · rw [includeOp_of_subset_rfl, neighbours, Finset.sum_pair zero_ne_one, pairTerm, dif_pos rfl,
        pairTerm, dif_neg (by decide), add_zero]
      simp [atQubit]
    · rintro ⟨X, hX⟩ - hne
      have h0 : neighbours X = 0 := Finset.sum_eq_zero fun n _ => dif_neg fun h => hne (by
        have h1 : n + 1 ∈ ({0, 1} : Finset ℕ) := Finset.mem_powerset.1 hX (h ▸ by simp)
        obtain rfl : n = 0 := by simpa using h1
        exact Subtype.ext h.symm)
      rw [← includeHom_apply, h0, map_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hH]
  exact two_le_norm_commutator_pair hc

/-- Such a chain has a bound. -/
theorem exists_hasLiebRobinsonBound_neighbours {a : ℝ} (ha : 0 < a) :
    ∃ v > 0, HasLiebRobinsonBound (fun r => ((1 + r) ^ 2)⁻¹) (fun _ => neighbours) a v := by
  have hF : IsDecayFunction ℕ (fun r => ((1 + r) ^ 2)⁻¹)
      (2 ^ 2 * ∑' x : Fin 1 → ℤ, ((1 + ‖x‖) ^ 2)⁻¹) := by
    have h := Sanity.isDecayFunction_lattice 1
    let e : ℕ ↪ (Fin 1 → ℤ) := ⟨fun n _ => n, fun m n h => by simpa using congrFun h 0⟩
    have he : ∀ m n, dist (e m) (e n) = dist m n := fun m n => by
      change dist (fun _ : Fin 1 => (m : ℤ)) (fun _ => (n : ℤ)) = _
      rw [dist_pi_const, Int.dist_eq, Nat.dist_eq]
      norm_cast
    obtain ⟨M, hM⟩ := h.exists_sum_le
    refine ⟨h.pos, h.antitoneOn, ⟨M, fun x S => ?_⟩, h.const_pos, fun x y S => ?_⟩
    · simpa [he] using hM (e x) (S.map e)
    · simpa [he] using h.sum_mul_le (e x) (e y) (S.map e)
  have hFa := SpectralFlow.isDecayFunction_exp_mul hF ha.le
  refine exists_hasLiebRobinsonBound (fun _ => one_le_two) hF (fun _ _ X => ?_)
    (fun _ => continuousOn_const) ha (SpectralFlow.interactionNorm_lt_top hFa.pos
      (b := fun X => ∑ n ∈ X, if {n, n + 1} = X then 1 else 0) (fun _ _ X => ?_) (fun X => ?_)
      (K := 2 / (Real.exp (-a * 1) * ((1 + 1) ^ 2)⁻¹)) fun x y T hT => ?_)
  · obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (Qubits ℕ) fun _ => one_le_two
    exact isSelfAdjoint_iff.2 ((star_sum X fun n => pairTerm n (n + 1) X).trans
      (Finset.sum_congr rfl fun n _ =>
        (isSelfAdjoint_pairTerm hι (Nat.succ_ne_self n).symm X).star_eq))
  · exact norm_sum_le_of_le _ fun n _ => norm_pairTerm_le n (n + 1) X
  · exact Finset.sum_nonneg fun n _ => by positivity
  · have hle : ∀ X ∈ T, ∀ n ∈ X, {n, n + 1} = X → n ∈ ({x - 1, x} : Finset ℕ) ∧ dist x y ≤ 1 := by
      rintro X hX n - rfl
      have h := hT _ hX
      simp only [id, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      refine ⟨by omega, ?_⟩
      have h1 : (x : ℝ) ≤ y + 1 := mod_cast (by omega : x ≤ y + 1)
      have h2 : (y : ℝ) ≤ x + 1 := mod_cast (by omega : y ≤ x + 1)
      rw [Nat.dist_eq, abs_sub_le_iff]
      constructor <;> linarith
    rcases le_or_gt (dist x y) 1 with hd | hd
    · calc ∑ X ∈ T, ∑ n ∈ X, (if {n, n + 1} = X then (1 : ℝ) else 0)
          ≤ ∑ X ∈ T, ∑ n ∈ ({x - 1, x} : Finset ℕ), if {n, n + 1} = X then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun X hX => by
              simp only [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => zero_le_one
              have hn := Finset.mem_filter.1 hn
              exact Finset.mem_filter.2 ⟨(hle X hX n hn.1 hn.2).1, hn.2⟩
        _ = ∑ n ∈ ({x - 1, x} : Finset ℕ), ∑ X ∈ T, if {n, n + 1} = X then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ ≤ ∑ n ∈ ({x - 1, x} : Finset ℕ), 1 := Finset.sum_le_sum fun n _ => by
            rw [Finset.sum_ite_eq]
            split_ifs <;> norm_num
        _ ≤ 2 := by
            rw [Finset.sum_const, nsmul_one]
            exact_mod_cast Finset.card_le_two
        _ = 2 / (Real.exp (-a * 1) * ((1 + 1) ^ 2)⁻¹) * (Real.exp (-a * 1) * ((1 + 1) ^ 2)⁻¹) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (hFa.antitoneOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 zero_le_one) hd) (by positivity)
    · refine le_trans (Finset.sum_nonpos fun X hX => Finset.sum_nonpos fun n hn => ?_)
        (by positivity)
      rw [if_neg fun h => hd.not_ge (hle X hX n hn h).2]

end FurtherTheorems.AutomorphicEquivalence.VelocitySanity
