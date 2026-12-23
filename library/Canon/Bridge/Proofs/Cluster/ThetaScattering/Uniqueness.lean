import Canon.Bridge.Proofs.Cluster.ThetaScattering.Incoming

/-!
# The wall functions of a cluster diagram

The wall functions of a scattering series form a consistent family. So their coefficients lie in
the image of the ground ring, and they are those of every quantum scattering diagram of the seed:
both are known far in the direction `p*(n)` on each hyperplane.

## Main statements

* `Cluster.IsScalarCompatible.isConsistentFamily_scatterSeries`;
* `Cluster.IsScalarCompatible.coeff_scatterSeries_mem_range`;
* `Cluster.IsScalarCompatible.map_coeff_wallProductAt`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Canon.QuantumSeed (qUnit IsScatteringSeries)

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- The exponent of a degree lies on its hyperplane. -/
theorem intPairing_wallNormal_wallExponent [DecidableEq ι] (hB : ∀ i j : ex, B i j = -B j i)
    (n : ex →₀ ℕ) : intPairing (wallNormal n) (fun i => (wallExponent B n i : ℝ)) = 0 := by
  rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hB, Int.cast_zero]

omit [Fintype ι] in
/-- Walls with the same support, normal and function are equal. -/
theorem Wall.ext' [Fintype ι] {k : Type*} [CommRing k] {W W' : Wall B k}
    (h₁ : W.support = W'.support) (h₂ : W.normal = W'.normal) (h₃ : W.series = W'.series) :
    W = W' := by
  cases W
  cases W'
  simp_all

/-- An outgoing wall stays behind far in the direction of its exponent. -/
theorem Wall.eventually_notMem_support [DecidableEq ι] {k : Type*} [CommRing k] (W : Wall B k)
    (hW : ¬ W.IsIncoming) (y : ι → ℝ) :
    ∀ᶠ T : ℝ in Filter.atTop,
      y + T • (fun i => (wallExponent B W.normal i : ℝ)) ∉ W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  have hp := intPairing_wallNormal_wallExponent W.skew W.normal
  obtain ⟨a, ha, hlt⟩ : ∃ a ∈ S,
      intPairing a (fun i => (wallExponent B W.normal i : ℝ)) < 0 := by
    by_contra! hc
    refine hW ?_
    rw [Wall.IsIncoming, hS]
    exact ⟨hp, Set.mem_iInter₂.2 hc⟩
  refine (Filter.eventually_gt_atTop (|intPairing a y| /
    -intPairing a (fun i => (wallExponent B W.normal i : ℝ)))).mono fun T hT hmem => ?_
  rw [hS] at hmem
  have h1 : 0 ≤ intPairing a (y + T • fun i => (wallExponent B W.normal i : ℝ)) :=
    Set.mem_iInter₂.1 hmem.2 a ha
  rw [intPairing_add_right, intPairing_smul_right] at h1
  rw [div_lt_iff₀ (neg_pos.2 hlt)] at hT
  linarith [le_abs_self (intPairing a y)]

variable [DecidableEq ι] {k : Type*} [CommRing k]

/-- Far along `p*(n)` on the hyperplane of `n` only the initial walls are left. -/
theorem ScatteringDiagram.exists_wallsAt_subset (𝔇 : ScatteringDiagram B k) {q : kˣ}
    (h𝔇 : 𝔇.IsQuantumClusterDiagram q) (n : ex →₀ ℕ) (y : ι → ℝ) (N : ℕ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ W ∈ 𝔇.wallsAt N (y + T • fun i => (wallExponent B n i : ℝ)),
      W.normal = n → ∃ i : ex, W.IsInitial i := by
  classical
  have hev : ∀ W ∈ (𝔇.finite_nontrivialAt N).toFinset, ∀ᶠ T : ℝ in Filter.atTop,
      W.normal = n → (∀ i : ex, ¬ W.IsInitial i) →
        y + T • (fun i => (wallExponent B n i : ℝ)) ∉ W.support := by
    intro W hW
    by_cases hWn : W.normal = n ∧ ∀ i : ex, ¬ W.IsInitial i
    · refine (W.eventually_notMem_support (h𝔇.2.2 W ((Set.Finite.mem_toFinset _).1 hW).1 hWn.2)
        y).mono fun T hT _ _ => ?_
      rwa [hWn.1] at hT
    · exact Filter.Eventually.of_forall fun T h1 h2 => absurd ⟨h1, h2⟩ hWn
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 ((Finset.eventually_all _).2 hev)
  refine ⟨T₀, fun T hT W hW hWn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ScatteringDiagram.mem_wallsAt.1 hW
  by_contra! hinit
  exact hT₀ T hT W ((Set.Finite.mem_toFinset _).2 ⟨h1, h3⟩) hWn hinit h2

namespace IsScalarCompatible

variable {Λ : Matrix ι ι ℤ} {d : ℤ} {g : (ex →₀ ℕ) → RatFunc ℚ}

/-- The wall functions of a scattering series form a consistent family. -/
theorem isConsistentFamily_scatterSeries (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) :
    IsConsistentFamily B (qUnit ^ d) (scatterSeries B Λ d g) := by
  refine ⟨constantCoeff_scatterSeries hg, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
  have e := h.agreeTo_potential_path hg hγ hts
  have e' := h.agreeTo_potential_path hg hγ' hts'
  rw [← h1, ← h0] at e'
  exact h.agreeTo_of_crossingComp_potential hg (γ 0) (e.symm.trans e') m ν le_rfl

/-- The coefficients of the wall functions of a scattering series lie in every subring. -/
theorem coeff_scatterSeries_mem_range (h : IsScalarCompatible B Λ d)
    (hg : IsScatteringSeries B Λ g) {φ : k →+* RatFunc ℚ} (hφ : Function.Injective φ) {q : kˣ}
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) (j : ℕ) :
    PowerSeries.coeff j (scatterSeries B Λ d g n y) ∈ φ.range := by
  refine IsConsistentFamily.coeff_mem_range (B := B) φ hφ q
    (hq ▸ h.isConsistentFamily_scatterSeries hg.1)
    (fun n => fun i => (wallExponent B n i : ℝ)) (intPairing_wallNormal_wallExponent h.skew)
    (fun n y hn hy j hj => ?_) hn hy j
  by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hunit
    refine ⟨0, fun T _ hgen => ?_⟩
    rw [h.scatterSeries_single hg i hgen.1]
    refine ⟨PowerSeries.coeff j (1 + PowerSeries.X), ?_⟩
    rw [← PowerSeries.coeff_map, map_add, map_one, PowerSeries.map_X]
  · push Not at hunit
    obtain ⟨T₀, hT₀⟩ := h.exists_coeff_scatterSeries_eq_zero hg hn hunit hy.1 hj
    exact ⟨T₀, fun T hT hgen => by rw [hT₀ T hT hgen]; exact zero_mem _⟩

/-- Every quantum scattering diagram of the seed has the wall functions of the scattering
series. -/
theorem map_coeff_wallProductAt (h : IsScalarCompatible B Λ d) (hg : IsScatteringSeries B Λ g)
    {φ : k →+* RatFunc ℚ} {q : kˣ} (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    {𝔇 : ScatteringDiagram B k} (h𝔇 : 𝔇.IsQuantumClusterDiagram q) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) {j N : ℕ}
    (hj : j * n.degree ≤ N) :
    φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
      PowerSeries.coeff j (scatterSeries B Λ d g n y) := by
  classical
  have : Nontrivial k := φ.domain_nontrivial
  rw [← 𝔇.coeff_wallFunctionAt hn hy hj]
  refine IsConsistentFamily.map_coeff_eq φ (𝔇.isConsistentFamily_wallFunctionAt h.skew h𝔇.1)
    (hq ▸ h.isConsistentFamily_scatterSeries hg.1)
    (fun n => fun i => (wallExponent B n i : ℝ)) (intPairing_wallNormal_wallExponent h.skew)
    (fun n y hn hy j hj => ?_) hn hy j
  obtain ⟨T₁, hT₁⟩ := 𝔇.exists_wallsAt_subset h𝔇 n y (j * n.degree)
  by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hunit
    refine ⟨T₁, fun T hT hgen => ?_⟩
    set y' := y + T • fun l => (wallExponent B (Finsupp.single i 1) l : ℝ)
    obtain ⟨W, hW, hW1, hW2, hW3⟩ := h𝔇.2.1 i
    have hset : 𝔇.wallsAt (j * (Finsupp.single i 1).degree) y' = {W} := by
      ext V
      rw [Finset.mem_singleton]
      constructor
      · intro hV
        obtain ⟨hVw, hVy, -⟩ := ScatteringDiagram.mem_wallsAt.1 hV
        have hVn := hgen.normal_eq (gcd_single_one i) V.normal_primitive
          (V.intPairing_eq_zero hVy)
        obtain ⟨l, hl1, hl2, hl3⟩ := hT₁ T hT V hV hVn
        have hli : l = i := ((Finsupp.single_eq_single_iff _ _ _ _).1 (hl1.symm.trans hVn)).elim
          (·.1) (fun hc => absurd hc.1 one_ne_zero)
        rw [hli] at hl1 hl2
        exact Wall.ext' (hl2.trans hW2.symm) (hl1.trans hW1.symm) (hl3.trans hW3.symm)
      · rintro rfl
        refine ScatteringDiagram.mem_wallsAt.2 ⟨hW, ?_, 1, one_pos, ?_, ?_⟩
        · rw [hW2]
          exact hgen.1
        · rw [hW1, one_mul, Finsupp.degree_single, mul_one]
          omega
        · rw [hW3]
          simp
    rw [ScatteringDiagram.wallFunctionAt, PowerSeries.coeff_mk, ScatteringDiagram.wallProductAt,
      hset, Finset.prod_singleton, hW3, h.scatterSeries_single hg i hgen.1,
      ← PowerSeries.coeff_map, map_add, map_one, PowerSeries.map_X]
  · push Not at hunit
    obtain ⟨T₀, hT₀⟩ := h.exists_coeff_scatterSeries_eq_zero hg hn hunit hy.1 hj
    refine ⟨max T₀ T₁, fun T hT hgen => ?_⟩
    rw [hT₀ T (le_trans (le_max_left _ _) hT) hgen, ScatteringDiagram.wallFunctionAt,
      PowerSeries.coeff_mk]
    have hempty : 𝔇.wallsAt (j * n.degree)
        (y + T • fun i => (wallExponent B n i : ℝ)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun V hV => ?_
      obtain ⟨-, hVy, -⟩ := ScatteringDiagram.mem_wallsAt.1 hV
      have hVn := hgen.normal_eq hn V.normal_primitive (V.intPairing_eq_zero hVy)
      obtain ⟨l, hl, -⟩ := hT₁ T (le_trans (le_max_right _ _) hT) V hV hVn
      exact hunit l (hVn ▸ hl)
    rw [ScatteringDiagram.wallProductAt, hempty, Finset.prod_empty, PowerSeries.coeff_one,
      if_neg hj, map_zero]

end IsScalarCompatible

end Cluster
