/-
The derivatives of the interactions along flows with convergent kernels converge.
-/
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Differential
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Confinement
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.FieldFamilies
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation

/-!
# The classical part of the flows

Along flows from one interaction with kernels in one proper set whose operators converge on test
fields, the derivatives of the part of order zero in `ħ` in convergent directions converge, cut
off to any compact set.  This is an induction on the polynomial degree: the part of degree `m` is
the initial one plus cross terms of lower parts with weights that depend on the time alone, and
the derivative of cross terms needs no derivative of the kernel.

## Main definitions and results

* `BVTheory.IsConvergentFlowFamily`: the data.
* `BVTheory.exists_weights_interactionPath`: the order zero part through cross terms.
* `BVTheory.IsConvergentFlowFamily.isConvergentFamily_fieldDerivative`: the convergence.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M}

/-! ### The weights -/

/-- **The part of order zero along a flow of interactions**: on test kernels the initial part plus
cross terms of the parts at integer times, with weights that depend on the time and the degree
alone. -/
theorem exists_weights_interactionPath (m : ℕ) :
    ∃ (N : ℕ) (c : ℝ → ℕ → ℕ → ℝ), ∀ (P : Kernel E 2) (γ : ℝ → Series E), IsContractionKernel P →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        γ t 0 m w = γ 0 0 m w + ∑ r ∈ range (N + 1), ∑ r' ∈ range (N + 1),
          c t r r' * jetCross P (γ r 0) (γ r' 0) m w := by
  classical
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  set N := (weightIndices m).sup Ng
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  choose Q hQ _ using fun r r' => exists_primitive (L r * L r')
  refine ⟨N, fun t r r' => (1 / 2 : ℝ) * ((Q r r').eval t - (Q r r').eval 0),
    fun P γ hP hγ hd hm w hw t => ?_⟩
  have hlow : ∀ t : ℝ, ∀ j l, seriesRank (j, l) < seriesRank (0, m) → ∀ s, IsTestKernel s →
      γ t j l s = ∑ r ∈ range (N + 1), (L r).eval t * γ r j l s := fun t j l hb s hs => by
    obtain ⟨R, hR, hRe⟩ := hNg (j, l) P γ hP hγ hd s hs
    simp only [show ∀ t, γ t j l s = R.eval t from hRe]
    refine eval_eq_sum_basis (hR.trans (Finset.le_sup (mem_weightIndices ?_))) t
    rcases seriesRank_lt_iff.1 hb with h | h <;> simp only at h <;> omega
  have hcross : ∀ A B : Series E, seriesCross P A B 0 m w = jetCross P (A 0) (B 0) m w :=
    fun A B => by simp [seriesCross]
  refine eq_of_hasDerivAt_eq (f' := fun t => hbarShift (fun _ => contract P) (γ t) 0 m w +
      (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) 0 m w)
    (g := fun t => γ 0 0 m w + ∑ r ∈ range (N + 1), ∑ r' ∈ range (N + 1),
      (1 / 2 : ℝ) * ((Q r r').eval t - (Q r r').eval 0) * jetCross P (γ r 0) (γ r' 0) m w)
    (hd 0 m hm w hw) (fun t => ?_) (by simp) t
  have e := flowField_eq_sum hP (hγ t) (As := fun r : ℕ => γ r) (fun r _ => hγ r) hm (hlow t) hw
  rw [flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [e]
  refine (HasDerivAt.const_add (γ 0 0 m w) (HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum
    fun r' _ => ((((Q r r').hasDerivAt t).sub_const ((Q r r').eval 0)).const_mul
      (1 / 2 : ℝ)).mul_const (jetCross P (γ r 0) (γ r' 0) m w))).congr_deriv ?_
  have h0 : ∀ a, hbarShift (fun _ => contract P) (γ a) 0 m w = 0 := fun a => rfl
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, hcross, hQ, eval_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

/-! ### Truncation -/

/-- The coefficients of degree less than `m`. -/
def lowJet (m : ℕ) (A : Jet E) : Jet E :=
  fun l => if l < m then A l else 0

/-- Truncation keeps observables. -/
theorem IsClassicalObservable.lowJet {U : Set M} {d : ℤ} {A : Jet E}
    (hA : IsClassicalObservable U d A) (m : ℕ) :
    IsClassicalObservable U d (BVTheory.lowJet m A) :=
  isClassicalObservable_of_coeff fun l => by
    unfold BVTheory.lowJet
    split_ifs
    exacts [hA.coeff l, Submodule.zero_mem _]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Cross terms of jets without terms below degree three see only lower degrees. -/
theorem jetCross_lowJet (P : Kernel E 2) {X Y : Jet E} (hX : ∀ l, IsDistribution (X l))
    (hX0 : ∀ l < 3, X l = 0) (hY0 : ∀ l < 3, Y l = 0) (m : ℕ) :
    jetCross P (lowJet m X) (lowJet m Y) m = jetCross P X Y m := by
  funext w
  simp only [jetCross, Finset.sum_apply, castFunctional]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨k, l⟩, hp⟩ := p
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hp
  show crossContract P (lowJet (k + l) X (1 + k)) (lowJet (k + l) Y (1 + l)) _ =
    crossContract P (X (1 + k)) (Y (1 + l)) _
  by_cases hk : 1 + k < k + l
  · by_cases hl : 1 + l < k + l
    · rw [lowJet, lowJet, if_pos hk, if_pos hl]
    · rw [lowJet, if_pos hk, hX0 (1 + k) (by omega), crossContract_zero_left,
        crossContract_zero_left]
  · have hY : Y (1 + l) = 0 := hY0 _ (by omega)
    rw [lowJet, if_neg hk, crossContract_zero_left, hY, crossContract_zero_right P (hX _)]

/-! ### The convergence -/

variable [MeasurableSpace M] {μ : Measure M}

/-- Flows from one interaction with kernels in one proper set whose operators converge smoothly
on test fields. -/
structure IsConvergentFlowFamily (μ : Measure M) (A : Series E) (S : Set (Fin 2 → M))
    (P : ℕ → Kernel E 2) (γ : ℕ → ℝ → Series E) : Prop where
  /-- The set is proper. -/
  isProper : ∀ (p : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x p ∈ C})
  /-- It holds the supports of the kernels. -/
  tsupport_subset : ∀ j, tsupport (P j) ⊆ S
  /-- The kernels are kernels of flows. -/
  isContractionKernel : ∀ j, IsContractionKernel (P j)
  /-- Their operators converge. -/
  exists_tendsto : ∀ g : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g →
    HasCompactSupport g → ∃ v, TendstoSmoothly (𝓡 n) (fun j => kernelOperator μ (P j) g) v
  /-- The flows start at the interaction. -/
  apply_zero : ∀ j, γ j 0 = A
  /-- They consist of interactions. -/
  isInteraction : ∀ j t, IsInteraction (γ j t)
  /-- They solve the equation of the flow. -/
  hasDerivAt : ∀ j i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
    HasDerivAt (fun t => γ j t i m w) (hbarShift (fun _ => contract (P j)) (γ j t) i m w +
      (1 / 2 : ℝ) * seriesCross (P j) (γ j t) (γ j t) i m w) t

namespace IsConvergentFlowFamily

variable {A : Series E} {S : Set (Fin 2 → M)} {P : ℕ → Kernel E 2} {γ : ℕ → ℝ → Series E}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The rows of the kernels form convergent families of fields. -/
theorem isConvergentFieldFamily_row (h : IsConvergentFlowFamily μ A S P γ) (c' : Fin E.size) :
    IsConvergentFieldFamily μ (0 - E.degree c') fun j z => kernelRow (P j) z c' :=
  isConvergentFieldFamily_kernelRow (fun j => (h.isContractionKernel j).isSmoothKernel)
    (fun j => (h.isContractionKernel j).apply_eq_zero)
    (fun j => (h.isContractionKernel j).projectKernel_eq)
    (fun j => (h.isContractionKernel j).reindex_eq) h.exists_tendsto c'

omit [IsManifold (𝓡 n) ∞ M] in
/-- The confinement of the order zero parts up to a degree, uniformly in the step and the
time. -/
theorem exists_confined [LocallyCompactSpace M] (h : IsConvergentFlowFamily μ A S P γ) (m : ℕ)
    {K : Set M} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ l ≤ m, ∀ j t, IsConfinedOver (distSupport (γ j t 0 l)) K L := by
  have hA : IsInteraction A := h.apply_zero 0 ▸ h.isInteraction 0 0
  choose L hL hconf using fun l : Fin (m + 1) =>
    exists_confined_interaction h.isProper hA.hasProperSupport (0, (l : ℕ)) hK
  exact ⟨⋃ l, L l, isCompact_iUnion hL, fun l hl j t => (hconf ⟨l, by omega⟩ (P j)
    (h.tsupport_subset j) (γ j) (h.apply_zero j) (h.isInteraction j) (h.hasDerivAt j) t).mono
      (subset_iUnion L _)⟩

/-- **The derivatives of the order zero parts in convergent directions converge**, cut off to a
compact set. -/
theorem isConvergentFamily_fieldDerivative [LocallyCompactSpace M]
    (h : IsConvergentFlowFamily μ A S P γ)
    (hδ : ∀ k, ∃ δ, IsFirstDerivative μ (A 0 (1 + k)) δ) {f : ℤ}
    {u : ℕ → M → M → Fin E.size → ℝ} (hu : IsConvergentFieldFamily μ f u) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) (t : ℝ) (k : ℕ) :
    IsConvergentFamily fun j z => fieldDerivative (u j z) (cutJet φ (γ j t 0)) k := by
  induction k using Nat.strong_induction_on generalizing f u φ t with
  | _ k ih =>
  have hA : IsInteraction A := h.apply_zero 0 ▸ h.isInteraction 0 0
  obtain ⟨L, hL, hconf⟩ := h.exists_confined (1 + k + 1) hφc
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) hL
  obtain ⟨N, c, hc⟩ := exists_weights_interactionPath (E := E) (1 + k)
  have hu' := hu.smul hφ
  let X : ℕ → ℕ → Jet E := fun r j => lowJet (1 + k) (cutJet ψ (γ j r 0))
  have hX : ∀ r j, IsClassicalObservable univ 0 (X r j) := fun r j =>
    (isClassicalObservable_cutJet ((h.isInteraction j r).isDistribution 0)
      ((h.isInteraction j r).isSymmetric 0) ((h.isInteraction j r).isOfDegree 0) hψ hψc
      (subset_univ _)).lowJet (1 + k)
  -- the derivatives of the truncations converge
  have hXc : ∀ r (g : ℤ) (v : ℕ → M → M → Fin E.size → ℝ), IsConvergentFieldFamily μ g v → ∀ l,
      IsConvergentFamily fun j z => fieldDerivative (v j z) (X r j) l := by
    intro r g v hv l
    by_cases hl : 1 + l < 1 + k
    · have e : ∀ j z, fieldDerivative (v j z) (X r j) l =
          fieldDerivative (v j z) (cutJet ψ (γ j r 0)) l := fun j z => by
        simp only [fieldDerivative, X, lowJet, if_pos hl]
      simpa only [e] using ih l (by omega) hv hψ hψc (r : ℝ)
    · have e : ∀ j z, fieldDerivative (v j z) (X r j) l = 0 := fun j z => by
        funext s
        by_cases hs : IsSmoothKernel s <;>
          simp [fieldDerivative, X, lowJet, hl, hs, onSmooth]
      simpa only [e] using IsConvergentFamily.zero
  let V : ℕ → ℕ → (k : ℕ) → MultiOp E k := fun r j => kernelField (P j) 0 (X r j)
  have hV : ∀ r j l, IsInsertion 0 (V r j l) := fun r j l => by
    simpa using isInsertion_kernelField (h.isContractionKernel j).isSmoothKernel
      (h.isContractionKernel j).apply_eq_zero (h.isContractionKernel j).projectKernel_eq
      (h.isContractionKernel j).reindex_eq (hX r j) l
  have hVc : ∀ r l c', IsConvergentFamily fun j z => evalFunctional (V r j l) z c' :=
    fun r l c' => by
      simpa [V, evalFunctional_kernelField] using hXc r _ _ (h.isConvergentFieldFamily_row c') l
  -- the right hand side
  let R : ℕ → ℕ → ℕ → M → Functional E k := fun r r' j z => mulFunctional (powerCutoff φ k)
    (coderivation 0 (V r' j) (fieldDerivative (φ • u j z) (X r j)) k +
      coderivation 0 (V r j) (fieldDerivative (φ • u j z) (X r' j)) k)
  have hR : ∀ r r', IsConvergentFamily (R r r') := fun r r' =>
    ((IsConvergentFamily.coderivation (hV r') (hVc r') (fun l => hXc r f _ hu' (1 + l)) k).add
      (IsConvergentFamily.coderivation (hV r) (hVc r) (fun l => hXc r' f _ hu' (1 + l)) k)).cutoff
        hφ hφc
  have hsum := (hu.isConvergentFamily_cutJet (hA.isDistribution 0) (hA.isSymmetric 0)
    (hA.isOfDegree 0) hφ hφc (hδ k)).add
    (IsConvergentFamily.sum (range (N + 1)) fun r _ => IsConvergentFamily.sum (range (N + 1))
      fun r' _ => (hR r r').const_smul (c t r r'))
  obtain ⟨C, H₀, -, -, -, hl⟩ := hsum
  refine isConvergentFamily_of_tendsto hφc (fun j z => ?_) fun v hv =>
    ⟨fun x => H₀ x v, ?_⟩
  · have hobs := (isClassicalObservable_cutJet ((h.isInteraction j t).isDistribution 0)
      ((h.isInteraction j t).isSymmetric 0) ((h.isInteraction j t).isOfDegree 0) hφ hφc
      (subset_refl _)).fieldDerivative (hu.contMDiff_apply j z) (hu.apply_eq_zero j z)
        (hu.projectField_eq j z)
    obtain ⟨C, hC, -, hsupp⟩ := hobs.hasCompactSupportIn k
    exact ⟨hobs.isDistribution k, hsupp.trans (pi_mono fun _ _ => hC)⟩
  convert hl v hv using 3 with j z
  set w : Kernel E (1 + k) := powerCutoff φ (1 + k) • insertField (u j z) v
  have hins := isSmoothKernel_insertField (hu.contMDiff_apply j z) hv
  have hw : IsTestKernel w := hins.isTestKernel_mul_fun (contMDiff_powerCutoff hφ _)
    (isCompact_tsupport_powerCutoff hφc _)
  have hwK : tsupport w ⊆ univ.pi fun _ => tsupport φ :=
    (tsupport_smul_subset_left _ _).trans (tsupport_powerCutoff_subset φ _)
  have hD : ∀ B : Jet E, fieldDerivative (u j z) (cutJet φ B) k v = B (1 + k) w := fun B => by
    rw [fieldDerivative, onSmooth_apply _ hv, cutJet, mulFunctional_apply hins]
  simp only [hD, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc (P j) (γ j) (h.isContractionKernel j) (h.isInteraction j) (h.hasDerivAt j) (by omega) w hw
    t, h.apply_zero j]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ =>
    congrArg (c t r r' * ·) ?_)
  have hi := h.isInteraction j
  have h0 : ∀ (r : ℕ) l, l < 3 → γ j r 0 l = 0 := fun r l hl => (hi r).apply_of_lt l hl
  have hχ1 : ∀ l, ∀ x ∈ univ.pi (fun _ : Fin l => L), powerCutoff ψ l =ᶠ[𝓝 x] 1 :=
    fun l x hx => powerCutoff_eventuallyEq_one fun i => hψ1 _ (hx i trivial)
  rw [← jetCross_mulFunctional_of_confined (h.isContractionKernel j).isSmoothKernel
    (h.isContractionKernel j).isProper
    (fun l => ⟨(hi r).isDistribution 0 l, (hi r).hasProperSupport 0 l⟩)
    (fun l hl => h0 r l (by omega))
    (fun l => ⟨(hi r').isDistribution 0 l, (hi r').hasProperSupport 0 l⟩)
    (fun l hl => h0 r' l (by omega)) (by omega)
    (fun l hl => hconf l hl j r) (fun l hl => hconf l hl j r')
    (contMDiff_powerCutoff hψ) hχ1 (contMDiff_powerCutoff hψ) hχ1 hw hwK]
  have hcut : ∀ (r : ℕ) l, l < 3 → cutJet ψ (γ j r 0) l = 0 := fun r l hl => funext fun s => by
    simp [cutJet, mulFunctional, h0 r l hl]
  rw [show jetCross (P j) (fun l => mulFunctional (powerCutoff ψ l) (γ j r 0 l))
      (fun l => mulFunctional (powerCutoff ψ l) (γ j r' 0 l)) (1 + k) w =
    jetCross (P j) (X r j) (X r' j) (1 + k) w from congrFun (jetCross_lowJet (P j) (fun l =>
      ((isClassicalObservable_cutJet ((hi r).isDistribution 0) ((hi r).isSymmetric 0)
        ((hi r).isOfDegree 0) hψ hψc (subset_univ _)).isDistribution l))
      (hcut r) (hcut r') (1 + k)).symm w]
  have hX' : fieldDerivative (u j z) (cutJet φ (observableCross (P j) (X r j) (X r' j))) k v =
      jetCross (P j) (X r j) (X r' j) (1 + k) w := by
    rw [hD, observableCross, onSmooth_apply _ hw.1]
  rw [← hX', fieldDerivative_cutJet hφ (hu.contMDiff_apply j z),
    fieldDerivative_observableCross (h.isContractionKernel j).isSmoothKernel
      (h.isContractionKernel j).apply_eq_zero (h.isContractionKernel j).projectKernel_eq
      (h.isContractionKernel j).reindex_eq (hu'.contMDiff_apply j z) (hu'.apply_eq_zero j z)
      (hu'.projectField_eq j z) (hX r j) (hX r' j)]
  rfl

end IsConvergentFlowFamily

end BVTheory
