/-
Cross terms of an observable with the value of a derivation on an interaction.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.FlowOperator
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Invariance

/-!
# Cross terms with the value of a derivation on an interaction

Cross terms with an observable see the other factor only over a compact set, where the value of a
derivation on an interaction is an observable.  So the cross terms of a proper kernel with this
value are the coderivation of the field that the kernel and the value make.

## Main results

* `BVTheory.exists_compact_jetCross_congr`: cross terms see a compact set only.
* `BVTheory.IsValueOnInteraction.seriesCross_eq_coderivation`: the cross terms as a coderivation.
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {a e p : ℤ} {K : Kernel E 2} {m : ℕ}
  (hK : IsSmoothKernel K)
  (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))

include hKp in
omit [IsManifold (𝓡 n) ∞ M] in
/-- The rows of a proper kernel at the points of a compact set have their supports in one. -/
theorem exists_compact_kernelRow {C : Set M} (hC : IsCompact C) :
    ∃ C', IsCompact C' ∧ ∀ z ∈ C, ∀ c, tsupport (kernelRow K z c) ⊆ C' := by
  have h := (hKp 0 C hC).image (continuous_apply 1)
  refine ⟨_, h, fun z hz c => closure_minimal (fun y hy => ⟨![z, y], ⟨subset_tsupport _ fun h0 =>
    hy (funext fun c' => ?_), hz⟩, rfl⟩) h.isClosed⟩
  simp [kernelRow, h0]

include hK hKp in
/-- **Cross terms with an observable see the other factor over a compact set only**, by its values
on test kernels. -/
theorem exists_compact_jetCross_congr {X : Jet E}
    (hX : ∀ l, IsDistribution (X l) ∧ IsCompact (distSupport (X l))) {w : Kernel E m}
    (hw : IsTestKernel w) : ∃ C : Set M, IsCompact C ∧ ∀ q q' : Jet E,
      (∀ l, 0 < l → l ≤ 1 + m → ∀ v : Kernel E l, IsTestKernel v →
        tsupport v ⊆ univ.pi (fun _ => C) → q l v = q' l v) →
      jetCross K q X m w = jetCross K q' X m w := by
  have hv : ∀ (r : antidiagonal m) (π : crossShuffles r.1.1 r.1.2), ∃ C : Set M, IsCompact C ∧
      ∀ q q' : Jet E, (∀ v : Kernel E (1 + r.1.1), IsTestKernel v →
        tsupport v ⊆ univ.pi (fun _ => C) → q (1 + r.1.1) v = q' (1 + r.1.1) v) →
      tensor (q (1 + r.1.1)) (X (1 + r.1.2))
          (crossArray K π.1 (castKernel (Finset.mem_antidiagonal.mp r.2).symm w)) =
        tensor (q' (1 + r.1.1)) (X (1 + r.1.2))
          (crossArray K π.1 (castKernel (Finset.mem_antidiagonal.mp r.2).symm w)) := fun r π => by
    have h := isTestKernel_apply_crossArray hK hKp (hX (1 + r.1.2)).1 (hX (1 + r.1.2)).2 π.2
      (hw.castKernel (Finset.mem_antidiagonal.mp r.2).symm)
    exact ⟨_, isCompact_iUnion_image h.2, fun q q' e => by
      rw [tensor_apply, tensor_apply, e _ h (subset_pi_iUnion_image _)]⟩
  choose C hC h using hv
  refine ⟨⋃ r, ⋃ π, C r π, isCompact_iUnion fun r => isCompact_iUnion (hC r), fun q q' e => ?_⟩
  simp only [jetCross, Finset.sum_apply, castFunctional, crossContract_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  have hr := Finset.mem_antidiagonal.mp r.2
  exact h r ⟨π, hπ⟩ q q' fun v hv hvC => e _ (by omega) (by omega) v hv
    (hvC.trans (pi_mono fun _ _ => (subset_iUnion (C r) ⟨π, hπ⟩).trans
      (subset_iUnion (fun r => ⋃ π, C r π) r)))

variable (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hKP : E.projectKernel K = K)
  (hKs : ∀ π : Equiv.Perm (Fin 2), reindex π K = K)

include hK hKp hKe hKP hKs in
/-- **The coderivation of the field of a proper kernel and an observable** sees the observable over
a compact set only. -/
theorem exists_compact_coderivation_kernelField {X q : Jet E} (hX : IsClassicalObservable univ p X)
    {N : (k : ℕ) → MultiOp E k} (hN : ∀ k, IsInsertion (e + a) (N k))
    (hqN : ∀ k (v : Kernel E k), IsTestKernel v → kernelField K a q k v = N k v) {w : Kernel E m}
    (hw : IsTestKernel w) : ∃ C : Set M, IsCompact C ∧ ∀ B : Jet E, IsClassicalObservable univ a B →
      (∀ l, 0 < l → l ≤ 1 + m → ∀ v : Kernel E l, IsTestKernel v →
        tsupport v ⊆ univ.pi (fun _ => C) → B l v = q l v) →
      coderivation (e + a) (kernelField K a B) X m w = coderivation (e + a) N X m w := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hXc : ∀ l, IsCompact (distSupport (X l)) := fun l =>
    (hX.hasCompactSupportIn l).isCompact_distSupport
  obtain ⟨C₁, hC₁, hsub⟩ := exists_compact_superset ((Finset.range (2 + m)).isCompact_biUnion
    fun l _ => isCompact_iUnion_image (hXc l))
  obtain ⟨C₂, hC₂, hrow⟩ := exists_compact_kernelRow hKp hC₁
  have hC₃ := isCompact_iUnion_image hw.2
  set C₃ := ⋃ i, (fun x : Fin m → M => x i) '' tsupport w
  refine ⟨C₂ ∪ C₃, hC₂.union hC₃, fun B hB hBq => ?_⟩
  rw [coderivation_apply _ _ hw.1, coderivation_apply _ _ hw.1]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_
  obtain ⟨⟨k, b⟩, hr⟩ := r
  obtain rfl : k + b = m := Finset.mem_antidiagonal.mp hr
  simp only [coderivationArray, castKernel_rfl]
  set u := reindex π (degreeTwist (e + a) w)
  have hu : IsSmoothKernel u := (hw.1.degreeTwist _).reindex π
  have huC : ∀ x α, u x α ≠ 0 → ∀ i, x i ∈ C₃ := fun x α h i => by
    have h1 : w (x ∘ π) ≠ 0 := fun h0 => h (by simp [u, reindex, degreeTwist, h0])
    exact mem_iUnion.2 ⟨π.symm i, x ∘ π, subset_tsupport _ h1, by simp⟩
  refine (hX.isDistribution (1 + b)).apply_congr (hXc _)
    ((isInsertion_kernelField hK hKe hKP hKs hB k).isSmoothKernel_applyFirst hu)
    ((hN k).isSmoothKernel_applyFirst hu) fun y hy => ?_
  have hy0 : y (Fin.castAdd b 0) ∈ interior C₁ := hsub (mem_biUnion
    (Finset.mem_range.2 (by omega : 1 + b < 2 + (k + b))) (mem_iUnion.2 ⟨_, y, hy, rfl⟩))
  filter_upwards [(continuous_apply (Fin.castAdd b 0)).continuousAt.eventually
    (isOpen_interior.mem_nhds hy0)] with y' hy'
  funext γ
  rw [applyFirst_eq, applyFirst_eq]
  set v := firstSlice (y' ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) u
  have hvC : tsupport v ⊆ univ.pi fun _ => C₃ := closure_minimal (fun x hx i _ => by
    obtain ⟨α, hα⟩ : ∃ α, v x α ≠ 0 := not_forall.1 fun h0 => hx (funext h0)
    simpa using huC _ _ hα (Fin.castAdd b i)) (isCompact_univ_pi fun _ => hC₃).isClosed
  have hv : IsTestKernel v := ⟨hu.firstSlice _ _,
    (isCompact_univ_pi fun _ => hC₃).of_isClosed_subset (isClosed_tsupport _) hvC⟩
  have hr₀ := hrow _ (interior_subset hy') (γ (Fin.castAdd b 0))
  have hins := isTestKernel_insertField (contMDiff_kernelRow hK (y' (Fin.castAdd b 0))
    (γ (Fin.castAdd b 0))) (hC₂.of_isClosed_subset (isClosed_tsupport _) hr₀) hv
  rw [← hqN k v hv]
  refine congrArg (_ * ·) (hBq (1 + k) (by omega) (by omega) _ hins fun x hx i _ => ?_)
  obtain ⟨h1, h2⟩ := tsupport_insertField_subset _ _ hx
  refine Fin.addCases (fun j => ?_) (fun j => .inr (hvC h2 j trivial)) i
  rw [Subsingleton.elim j 0]
  exact .inl (hr₀ h1)

/-- The value of a derivation on an interaction agrees over a compact set with an observable. -/
theorem IsValueOnInteraction.exists_observable {D : Jet E →ₗ[ℝ] Jet E} {A q : Series E}
    (hq : IsValueOnInteraction D A q) (hD : IsOddDerivation a D) (hA : IsInteraction A) (j m : ℕ)
    {C : Set M} (hC : IsCompact C) : ∃ B : Jet E, IsClassicalObservable univ a B ∧
      ∀ l, 0 < l → l ≤ 1 + m → ∀ v : Kernel E l, IsTestKernel v →
        tsupport v ⊆ univ.pi (fun _ => C) → B l v = q j l v := by
  choose! B hB h using fun l (hl : 0 < l) => hq j l hl C hC
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l
    ((Finset.Icc 1 (1 + m)).isCompact_biUnion fun l hl => hB l (Finset.mem_Icc.1 hl).1)
  refine ⟨D fun l => mulFunctional (χ l) (A j l), by
    simpa using hD.mem 0 _ (isClassicalObservable_of_coeff fun l =>
      hA.mulFunctional_mem j (hχ l) (hχc l) (hχs l)), fun l hl hlm v hv hvC =>
        h l hl χ ⟨hχ, hχc, fun l' x hx => hχ1 l' x (pi_mono (fun _ _ =>
          subset_biUnion_of_mem (u := B) (Finset.mem_Icc.2 ⟨hl, hlm⟩)) hx)⟩ v hv hvC⟩

include hK hKp hKe hKP hKs in
/-- **The cross terms with the value of a derivation on an interaction** are the coderivation of the
field of the kernel and the value, up to a sign. -/
theorem IsValueOnInteraction.seriesCross_eq_coderivation {D : Jet E →ₗ[ℝ] Jet E}
    {A q X : Series E} (hq : IsValueOnInteraction D A q) (hD : IsOddDerivation a D)
    (hA : IsInteraction A) (hq0 : ∀ j, q (j + 1) = 0) (hX : ∀ i, IsClassicalObservable univ p (X i))
    {N : (k : ℕ) → MultiOp E k} (hN : ∀ k, IsInsertion (e + a) (N k))
    (hqN : ∀ k (v : Kernel E k), IsTestKernel v → kernelField K a (q 0) k v = N k v) (i : ℕ)
    {w : Kernel E m} (hw : IsTestKernel w) : seriesCross K q X i m w =
      (-1 : ℝ) ^ (p * a + (e + a) * (p + a + e)) * coderivation (e + a) N (X i) m w := by
  have h0 : seriesCross K q X i m w = jetCross K (q 0) (X i) m w := by
    rw [seriesCross, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (0, i) (Finset.mem_antidiagonal.2 (Nat.zero_add i))]
    rintro ⟨j, k⟩ hjk hne
    rw [Finset.mem_antidiagonal] at hjk
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hne (by
      simp only [h, zero_add] at hjk ⊢
      rw [hjk])
    simp [jetCross, hq0, crossContract_apply, tensor_apply, castFunctional]
  obtain ⟨C, hC, h₁⟩ := exists_compact_jetCross_congr hK hKp (X := X i) (fun l =>
    ⟨(hX i).isDistribution l, ((hX i).hasCompactSupportIn l).isCompact_distSupport⟩) hw
  obtain ⟨C', hC', h₂⟩ := exists_compact_coderivation_kernelField (a := a) hK hKp hKe hKP hKs (hX i)
    hN hqN hw
  obtain ⟨B, hB, hBq⟩ := hq.exists_observable hD hA 0 m (hC.union hC')
  have h₃ := congrFun (congrFun (observableCross_comm hK (hX i) hB) m) w
  rw [observableCross_eq_coderivation hK hKe hKP hKs (hX i) hB, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h₂ B hB fun l hl hlm v hv hvC => hBq l hl hlm v hv
      (hvC.trans (pi_mono fun _ _ => subset_union_right))] at h₃
  rw [h0, h₁ (q 0) B fun l hl hlm v hv hvC => (hBq l hl hlm v hv
    (hvC.trans (pi_mono fun _ _ => subset_union_left))).symm,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_assoc, ← h₃, observableCross, onSmooth_apply _ hw.1]

end BVTheory
