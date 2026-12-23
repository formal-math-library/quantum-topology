/-
The Chevalley–Eilenberg differential of classical observables.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.PolyOperator

/-!
# The Chevalley–Eilenberg differential keeps observables

Composed with a bracket in the first places and a permutation, a coefficient with compact support
is again one, supported over the same compact set of points.  So the Chevalley–Eilenberg
differential takes the observables of degree `d` on an open to those of degree `d + 1` there; it
is linear, and each of its coefficients depends on finitely many.

## Main results

* `BVTheory.LInfinityTheory.ceDifferential_mem`: the differential keeps observables.
* `BVTheory.LInfinityTheory.ceDifferential_add`,
  `BVTheory.LInfinityTheory.ceDifferential_smul`: it is linear.
* `BVTheory.LInfinityTheory.ceDifferential_congr`: its coefficient of degree `m` depends on those
  of degree at most `m + 1`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

/-- Parity commutes with permuting the factors. -/
theorem parity_reindex (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    parity (reindex π s) = reindex π (parity s) := by
  funext x α
  simp only [parity, reindex, wordDegree_comp_perm]
  ring

namespace LInfinityTheory

variable [MeasurableSpace M] (T : LInfinityTheory n M)

/-- The array of one term of the differential: the bracket of `k` arguments in the places that a
permutation puts in front. -/
def ceArray (h : k + l = m) (π : Equiv.Perm (Fin (k + l))) (w : Kernel T.bundle m) :
    Kernel T.bundle (1 + l) :=
  applyFirst (T.bracket k) (reindex π (castKernel h.symm (parity w)))

/-- The differential through its terms. -/
theorem ceDifferential_apply (O : Jet T.bundle) {w : Kernel T.bundle m} (hw : IsSmoothKernel w) :
    T.ceDifferential O m w = ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2,
      O (1 + p.1.2) (T.ceArray (Finset.mem_antidiagonal.mp p.2) π w) :=
  onSmooth_apply _ hw

/-- The differential is additive. -/
theorem ceDifferential_add (A B : Jet T.bundle) :
    T.ceDifferential (A + B) = T.ceDifferential A + T.ceDifferential B :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp [T.ceDifferential_apply _ hw, Finset.sum_add_distrib]
    · simp [ceDifferential, onSmooth_of_not _ hw]

/-- The differential commutes with scalars. -/
theorem ceDifferential_smul (c : ℝ) (A : Jet T.bundle) :
    T.ceDifferential (c • A) = c • T.ceDifferential A :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp [T.ceDifferential_apply _ hw, Finset.mul_sum]
    · simp [ceDifferential, onSmooth_of_not _ hw]

/-- The coefficient of degree `m` of the differential depends on those of degree at most
`m + 1`. -/
theorem ceDifferential_congr {A B : Jet T.bundle} (h : ∀ j ≤ m + 1, A j = B j) :
    T.ceDifferential A m = T.ceDifferential B m :=
  onSmooth_congr fun w _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => by
    have hp := Finset.mem_antidiagonal.mp p.2
    rw [h (1 + p.1.2) (by omega)]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {U : Set M} {d : ℤ}

/-- The array of a term takes smooth families to smooth families. -/
theorem contMDiff_ceArray_family (h : k + l = m) (π : Equiv.Perm (Fin (k + l))) {j : ℕ}
    {σ : EuclideanSpace ℝ (Fin j) → Kernel T.bundle m}
    (hσ : ContMDiff ((𝓡 j).prod (powModel n m)) 𝓘(ℝ, (Fin m → Fin T.bundle.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin j) × (Fin m → M) => σ q.1 q.2) :
    ContMDiff ((𝓡 j).prod (powModel n (1 + l))) 𝓘(ℝ, (Fin (1 + l) → Fin T.bundle.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin j) × (Fin (1 + l) → M) => T.ceArray h π (σ q.1) q.2 := by
  subst h
  exact (T.isPolyDifferentialOperator k).contMDiff_applyFirst_family
    (σ := fun t => reindex π (parity (σ t))) (contMDiff_pi_space.2 fun α => contMDiff_const.mul
      ((contMDiff_const.mul (contMDiff_pi_space.1 hσ (α ∘ π))).comp
        (contMDiff_fst.prodMk ((contMDiff_pow_comp π).comp contMDiff_snd))))

/-- The array of a term is smooth. -/
theorem isSmoothKernel_ceArray (h : k + l = m) (π : Equiv.Perm (Fin (k + l)))
    {w : Kernel T.bundle m} (hw : IsSmoothKernel w) : IsSmoothKernel (T.ceArray h π w) :=
  (T.isPolyDifferentialOperator k).isSmoothKernel_applyFirst ((hw.parity.castKernel _).reindex π)

/-- One term of the differential applied to a coefficient with compact support is one, with
support over the points of the given one. -/
theorem ceTerm_spec {G : Functional T.bundle (1 + l)} (hG : IsDistribution G)
    (hGU : HasCompactSupportIn G U) (h : k + l = m) (π : Equiv.Perm (Fin (k + l))) :
    IsDistribution (onSmooth fun w => G (T.ceArray h π w)) ∧
      HasCompactSupportIn (onSmooth fun w => G (T.ceArray h π w)) U := by
  subst h
  have hGc := hGU.isCompact_distSupport
  obtain ⟨C, hCU, hC, hGC⟩ := hGU
  have hB := T.isPolyDifferentialOperator k
  have hadm : ∀ {w : Kernel T.bundle (k + l)}, IsSmoothKernel w →
      IsAdmissible G (T.ceArray rfl π w) :=
    fun hw => (isAdmissible_iff hGc).2 (T.isSmoothKernel_ceArray rfl π hw)
  have hcont : Continuous fun y : Fin (1 + l) → M => diagFirst k y ∘ π :=
    continuous_pi fun i => (continuous_apply (π i)).comp continuous_diagFirst
  obtain ⟨h1, h2⟩ := isDistribution_of_localised
    (H := onSmooth fun w => G (T.ceArray rfl π w)) (hGc.image hcont)
    (fun s t hs ht => by
      rw [onSmooth_apply _ (hs.add ht), onSmooth_apply _ hs, onSmooth_apply _ ht,
        ← hG.map_add _ _ (hadm hs) (hadm ht)]
      refine congrArg G ?_
      simp only [ceArray]
      rw [← hB.applyFirst_add ((hs.parity.castKernel _).reindex π)
        ((ht.parity.castKernel _).reindex π)]
      refine congrArg (applyFirst _) (funext fun x => funext fun α => ?_)
      simp [reindex, castKernel, parity, mul_add])
    (fun c s hs => by
      rw [onSmooth_apply _ (hs.const_smul c), onSmooth_apply _ hs,
        ← hG.map_smul c _ (hadm hs)]
      refine congrArg G ?_
      simp only [ceArray]
      rw [← hB.applyFirst_smul c ((hs.parity.castKernel _).reindex π)]
      refine congrArg (applyFirst _) (funext fun x => funext fun α => ?_)
      simp [reindex, castKernel, parity, mul_left_comm])
    (fun s hs => onSmooth_of_not _ hs)
    (fun φ hφ h1 s hs => by
      rw [onSmooth_apply _ (hs.mul_fun hφ), onSmooth_apply _ hs]
      refine hG.apply_congr hGc (T.isSmoothKernel_ceArray rfl π (hs.mul_fun hφ))
        (T.isSmoothKernel_ceArray rfl π hs) fun y hy => ?_
      refine hB.applyFirst_congr_nhds (((hs.mul_fun hφ).parity.castKernel _).reindex π)
        ((hs.parity.castKernel _).reindex π) ?_
      have hnear : ∀ᶠ x in 𝓝 (diagFirst k y), φ (x ∘ π) = 1 :=
        ((continuous_pi fun i => continuous_apply (π i)).tendsto _).eventually
          (h1 _ ⟨y, hy, rfl⟩)
      filter_upwards [hnear] with x hx
      funext α
      simp [reindex, castKernel_rfl, parity, hx])
    (fun s hs => by
      rw [onSmooth_apply _ hs.projectKernel, onSmooth_apply _ hs,
        ← hG.apply_projectKernel _ (hadm hs)]
      refine congrArg G ?_
      simp only [ceArray]
      rw [castKernel_rfl, castKernel_rfl, parity_projectKernel, ← projectKernel_reindex,
        hB.projectKernel_applyFirst (T.bracket_projectKernel k) (T.projectField_bracket k)
          (hs.parity.reindex π)])
    fun j σ hσ => by
      have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
        (contMDiff_const.prodMk contMDiff_id)
      simp only [onSmooth_apply _ (hσ' _)]
      exact hG.contDiff_family j _ (T.contMDiff_ceArray_family rfl π hσ)
        fun t₀ => ⟨univ, Filter.univ_mem, _, hGc, fun _ _ => inter_subset_right⟩
  refine ⟨h1, C, hCU, hC, h2.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩ i -
  refine Fin.addCases (motive := fun i => diagFirst k y i ∈ C) (fun j => ?_) (fun j => ?_) (π i)
  · rw [diagFirst, Fin.append_left]
    exact hGC hy _ trivial
  · rw [diagFirst, Fin.append_right]
    exact hGC hy _ trivial

/-- **The Chevalley–Eilenberg differential keeps observables** and has degree one. -/
theorem ceDifferential_mem {O : Jet T.bundle} (hO : IsClassicalObservable U d O) :
    IsClassicalObservable U (d + 1) (T.ceDifferential O) := by
  classical
  refine isClassicalObservable_of_coeff fun m => ?_
  let G : antidiagonal m → Functional T.bundle m := fun p => ∑ π ∈ shuffles p.1.1 p.1.2,
    onSmooth fun w => O (1 + p.1.2) (T.ceArray (Finset.mem_antidiagonal.mp p.2) π w)
  have e : T.ceDifferential O m = ∑ p, G p := by
    funext w
    by_cases hw : IsSmoothKernel w
    · simp [T.ceDifferential_apply O hw, G, onSmooth_apply _ hw, Finset.sum_apply]
    · simp [ceDifferential, G, onSmooth_of_not _ hw, Finset.sum_apply]
  have hG : ∀ p, IsDistribution (G p) ∧ HasCompactSupportIn (G p) U := fun p => by
    have ht := fun π => T.ceTerm_spec (hO.isDistribution (1 + p.1.2))
      (hO.hasCompactSupportIn _) (Finset.mem_antidiagonal.mp p.2) π
    obtain ⟨h1, h2⟩ := exists_isDistribution_sum (shuffles p.1.1 p.1.2) (fun π _ => (ht π).1)
      fun π _ => (ht π).2.isCompact_distSupport
    choose C hCU hC hs using fun π => (ht π).2
    exact ⟨h1, ⋃ π ∈ shuffles p.1.1 p.1.2, C π, iUnion₂_subset fun π _ => hCU π,
      Finset.isCompact_biUnion _ fun π _ => hC π, fun x hx i hi => by
        obtain ⟨π, hπ, hx⟩ := mem_iUnion₂.1 (h2 hx)
        exact mem_biUnion hπ (hs π hx i hi)⟩
  obtain ⟨h1, h2⟩ := exists_isDistribution_sum Finset.univ (fun p _ => (hG p).1)
    fun p _ => (hG p).2.isCompact_distSupport
  rw [← e] at h1 h2
  have hsupp : HasCompactSupportIn (T.ceDifferential O m) U := by
    choose C hCU hC hs using fun p => (hG p).2
    exact ⟨⋃ p, C p, iUnion_subset hCU, isCompact_iUnion hC, fun x hx i hi => by
      obtain ⟨p, -, hx⟩ := mem_iUnion₂.1 (h2 hx)
      exact mem_iUnion.2 ⟨p, hs p hx i hi⟩⟩
  refine ⟨h1, hsupp, fun θ s hs => ?_, fun s hs h0 => ?_⟩
  · rw [T.ceDifferential_apply O (hs.1.reindex θ), T.ceDifferential_apply O hs.1]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
    simp only [ceArray, castKernel_rfl, parity_reindex, reindex_reindex]
    refine sum_shuffles_comp
      (fun π => O (1 + b) (applyFirst (T.bracket a) (reindex π (parity s)))) (fun σ τ ρ => ?_) θ
    have hB := T.isPolyDifferentialOperator a
    rw [← reindex_reindex, hB.applyFirst_reindex (T.bracket_reindex a) σ τ (hs.1.parity.reindex ρ),
      (hO.isSymmetric (1 + b)).apply_reindex (hO.isDistribution _)
        (hO.hasCompactSupportIn _).isCompact_distSupport _
        (hB.isSmoothKernel_applyFirst (hs.1.parity.reindex ρ))]
  · rw [T.ceDifferential_apply O hs.1]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
    refine (hO.isOfDegree _).apply_eq_zero (hO.isDistribution _)
      (hO.hasCompactSupportIn _).isCompact_distSupport (T.isSmoothKernel_ceArray rfl π hs.1)
      fun y γ hγ => applyFirst_eq_zero (T.bracket_eq_zero a) ((hs.1.parity.castKernel _).reindex π)
        (fun x α hα => ?_) y γ hγ
    simp [reindex, castKernel_rfl, parity, h0 (x ∘ π) (α ∘ π) (by rwa [wordDegree_comp_perm])]

end LInfinityTheory

end BVTheory
