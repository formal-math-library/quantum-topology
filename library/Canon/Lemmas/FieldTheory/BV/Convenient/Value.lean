/-
The values of observables on sections over an open set.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.SectionPairing

/-!
# The values of observables

An observable with compact support in an open `U` has a value on every smooth section over a power
of `U`: that of its coefficient on any smooth array equal to the section near the support.  The
values are linear in the observable and separate observables.

## Main results

* `BVTheory.observableValue_eq`: the value through any representative.
* `BVTheory.IsClassicalObservable.eq_zero_of_observableValue`: separation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ} {U : Set M} {d : ℤ}
  {O O' : Jet E}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A compact support in `U` lies in the power of `U`. -/
theorem HasCompactSupportIn.distSupport_subset {F : Functional E k} (h : HasCompactSupportIn F U) :
    distSupport F ⊆ Set.univ.pi fun _ => U := by
  obtain ⟨C, hCU, -, hs⟩ := h
  exact hs.trans (pi_mono fun i _ => hCU)

/-- Near a compact subset of the power of an open `U` a section over that power agrees with a
smooth array. -/
theorem exists_isSmoothKernel_eqOn {s : Kernel E k}
    (hs : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ s (univ.pi fun _ => U))
    (hU : IsOpen U) {K : Set (Fin k → M)} (hK : IsCompact K) (hKU : K ⊆ univ.pi fun _ => U) :
    ∃ t : Kernel E k, IsSmoothKernel t ∧ ∃ W, IsOpen W ∧ K ⊆ W ∧ EqOn t s W := by
  have hU' : IsOpen (univ.pi fun _ : Fin k => U) := isOpen_set_pi finite_univ fun _ _ => hU
  obtain ⟨χ, hχ, -, hχU, h1⟩ := exists_pow_cutoff (n := n) hK hU' hKU
  refine ⟨χ • s, fun x => ?_, interior {x | χ x = 1}, isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.2 (h1 x hx),
    fun x hx => ?_⟩
  · by_cases hx : x ∈ tsupport χ
    · exact (contMDiffAt_pi_space.2 fun α => (hχ x).mul
        (contMDiffAt_pi_space.1 (hs.contMDiffAt (hU'.mem_nhds (hχU hx))) α))
    · refine (contMDiffAt_const (c := (0 : (Fin k → Fin E.size) → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      funext α
      simp [hy]
  · funext α
    have h : χ x = 1 := interior_subset (s := {x | χ x = 1}) hx
    simp [h]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The value of an observable** is that of its coefficient on any smooth array equal to the
section near the support. -/
theorem observableValue_eq (hU : IsOpen U) (a : SectionOver E U)
    (hD : IsDistribution (O a.degree)) (hc : IsCompact (distSupport (O a.degree)))
    (hsupp : distSupport (O a.degree) ⊆ Set.univ.pi fun _ => U) {t : Kernel E a.degree}
    (ht : IsSmoothKernel t) (he : ∀ x ∈ distSupport (O a.degree), t =ᶠ[𝓝 x] a.kernel) :
    observableValue U a O = O a.degree t :=
  observableValue_eq_apply hU a hD (hasCompactSupportIn_iff.2 ⟨hc, hsupp⟩) ht
    (eventually_nhdsSet_iff_forall.2 he)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The value of an observable at a smooth array on all of `M^k`. -/
theorem observableValue_smooth (hU : IsOpen U) (hO : IsClassicalObservable U d O)
    {s : Kernel E k} (hs : IsSmoothKernel s) :
    observableValue U ⟨k, s, hs.contMDiffOn⟩ O = O k s :=
  observableValue_eq hU _ (hO.isDistribution k)
    (hO.hasCompactSupportIn k).isCompact_distSupport
    (hO.hasCompactSupportIn k).distSupport_subset hs fun _ _ => .rfl

/-- For a section and finitely many observables one array gives all values. -/
theorem exists_representative (hU : IsOpen U) (a : SectionOver E U) {K : Set (Fin a.degree → M)}
    (hK : IsCompact K) (hKU : K ⊆ Set.univ.pi fun _ => U) :
    ∃ t : Kernel E a.degree, IsSmoothKernel t ∧ ∀ O : Jet E, IsDistribution (O a.degree) →
      distSupport (O a.degree) ⊆ K → observableValue U a O = O a.degree t := by
  obtain ⟨t, ht, W, hW, hKW, he⟩ := exists_isSmoothKernel_eqOn a.contMDiffOn hU hK hKU
  exact ⟨t, ht, fun O hD hs => observableValue_eq hU a hD
    (hK.of_isClosed_subset (isClosed_distSupport _) hs) (hs.trans hKU) ht fun x hx =>
      he.eventuallyEq_of_mem (hW.mem_nhds (hKW (hs hx)))⟩

/-- The values are additive in the observable. -/
theorem observableValue_add (hU : IsOpen U) (a : SectionOver E U)
    (hO : IsClassicalObservable U d O) (hO' : IsClassicalObservable U d O') :
    observableValue U a (O + O') = observableValue U a O + observableValue U a O' := by
  set k := a.degree
  have h1 := hO.hasCompactSupportIn k
  have h2 := hO'.hasCompactSupportIn k
  obtain ⟨h, hs⟩ := (hO.isDistribution k).add_spec (hO'.isDistribution k)
    h1.isCompact_distSupport h2.isCompact_distSupport
  obtain ⟨t, -, ht⟩ := exists_representative hU a
    (h1.isCompact_distSupport.union h2.isCompact_distSupport)
    (union_subset h1.distSupport_subset h2.distSupport_subset)
  rw [ht O (hO.isDistribution k) subset_union_left,
    ht O' (hO'.isDistribution k) subset_union_right, ht (O + O') h hs]
  rfl

/-- The values commute with scalars. -/
theorem observableValue_smul (hU : IsOpen U) (a : SectionOver E U) (c : ℝ)
    (hO : IsClassicalObservable U d O) :
    observableValue U a (c • O) = c * observableValue U a O := by
  have h1 := hO.hasCompactSupportIn a.degree
  have hmem := (observableTerms E a.degree U d).smul_mem c (hO.coeff a.degree)
  obtain ⟨t, -, ht⟩ := exists_representative hU a
    (h1.isCompact_distSupport.union hmem.2.1.isCompact_distSupport)
    (union_subset h1.distSupport_subset hmem.2.1.distSupport_subset)
  rw [ht O (hO.isDistribution _) subset_union_left, ht (c • O) hmem.1 subset_union_right]
  rfl

/-- **The values separate observables.** -/
theorem IsClassicalObservable.eq_zero_of_observableValue (hU : IsOpen U)
    (hO : IsClassicalObservable U d O) (h : ∀ a : SectionOver E U, observableValue U a O = 0) :
    O = 0 :=
  funext fun k => (hO.isDistribution k).ext_testKernel ((observableTerms E k U d).zero_mem.1)
    (hO.hasCompactSupportIn k).isCompact_distSupport (by simp [distSupport_zero]) fun s hs => by
      rw [← observableValue_smooth hU hO hs.1, h]
      rfl

end BVTheory
