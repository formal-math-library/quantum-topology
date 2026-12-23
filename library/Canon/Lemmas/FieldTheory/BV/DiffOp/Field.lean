/-
Operators on the fields applied in one place of an array, and the derivation of functionals that
they induce.
-/
import Canon.FieldTheory.BV.Functional
import Canon.Lemmas.FieldTheory.BV.DiffOp.Family
import Canon.Lemmas.FieldTheory.BV.Localisation
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Mathlib.Logic.Equiv.Prod

/-!
# Operators applied in one place

A differential operator on the fields applied in one of the places of an array takes smooth
families to smooth families, is local and commutes with the projection to the sections of the
bundle.  So the derivation of functionals that it induces keeps compact supports and, for an
operator of degree one, raises the degree by one.

## Main results

* `BVTheory.IsFieldOperator.contMDiff_applyAt_family`: smooth families.
* `BVTheory.IsFieldOperator.applyAt_congr_nhds`: locality.
* `BVTheory.IsFieldOperator.projectKernel_applyAt`: compatibility with the projection.
* `BVTheory.IsFieldOperator.opDerivation_spec`: the derivation of functionals.
* `BVTheory.IsFieldOperator.isOfDegree_opDerivation`: its degree.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {d : ℤ} {A : FieldOp E}

/-- An array as a map on the `i`-th point and index, the others held fixed. -/
def slotField (i : Fin k) (x : Fin k → M) (α : Fin k → Fin E.size) (s : Kernel E k) :
    M → Fin E.size → ℝ :=
  fun y c => s (update x i y) (update α i c)

/-- An operator in one place, written through the restriction to that place. -/
theorem applyAt_eq (A : FieldOp E) (i : Fin k) (s : Kernel E k) (x : Fin k → M)
    (α : Fin k → Fin E.size) :
    applyAt d A i s x α = (-1 : ℝ) ^ (d * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) *
      A (slotField i x α s) (x i) (α i) := rfl

/-- Updating one place of a point of a power is smooth in the point and the new value. -/
theorem contMDiff_update (i : Fin k) :
    ContMDiff ((powModel n k).prod (𝓡 n)) (powModel n k) ∞
      fun q : (Fin k → M) × M => update q.1 i q.2 :=
  contMDiff_pow_iff.2 fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using contMDiff_snd
    · exact ((contMDiff_pow_apply (n := n) j).comp contMDiff_fst).congr fun q => by simp [hj]

/-- The restriction of a smooth array to one place is smooth. -/
theorem IsSmoothKernel.contMDiff_slotField {s : Kernel E k} (hs : IsSmoothKernel s) (i : Fin k)
    (x : Fin k → M) (α : Fin k → Fin E.size) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (slotField i x α s) :=
  contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hs (update α i c)).comp
    ((contMDiff_update i).comp (contMDiff_const.prodMk contMDiff_id))

/-- The degree of a word is that of its parity, so parity keeps smoothness. -/
theorem IsSmoothKernel.parity {s : Kernel E k} (hs : IsSmoothKernel s) :
    IsSmoothKernel (BVTheory.parity s) :=
  contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hs α)

/-- Parity commutes with products with functions. -/
theorem parity_mul_fun (φ : (Fin k → M) → ℝ) (s : Kernel E k) :
    parity (φ • s) = φ • parity s := by
  funext x α
  simp [parity, mul_left_comm]

/-- A projector entry is zero between indices of different degree, so a product of entries
vanishes unless the degrees agree place by place. -/
theorem degree_eq_of_proj_ne_zero {x : M} {a b : Fin E.size} (h : E.proj x a b ≠ 0) :
    E.degree a = E.degree b :=
  not_not.1 fun hne => h (E.proj_eq_zero x a b hne)

/-- Parity commutes with the projection to the sections of the bundle. -/
theorem parity_projectKernel (s : Kernel E k) :
    parity (E.projectKernel s) = E.projectKernel (parity s) := by
  funext x α
  simp only [parity, FieldBundle.projectKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rcases eq_or_ne (∏ i, E.proj (x i) (α i) (β i)) 0 with h | h
  · simp [h]
  · rw [show E.wordDegree α = E.wordDegree β from Finset.sum_congr rfl fun i hi =>
      degree_eq_of_proj_ne_zero ((Finset.prod_ne_zero_iff.1 h) i hi)]
    ring

namespace IsFieldOperator

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- An operator in one place takes smooth families to smooth families. -/
theorem contMDiff_applyAt_family (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) {m : ℕ}
    {σ : EuclideanSpace ℝ (Fin m) → Kernel E k}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => applyAt d' A i (σ q.1) q.2 := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  refine contMDiff_pi_space.2 fun α => contMDiff_const.mul ?_
  have hΦ : ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M =>
        slotField i q.1.2 α (σ q.1.1) q.2 :=
    contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hσ (update α i c)).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_update i).comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))
  exact contMDiff_pi_space.1 ((hr.contMDiff_apply_family
    (Φ := fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => slotField i p.2 α (σ p.1)) hΦ).comp
      (contMDiff_id.prodMk ((contMDiff_pow_apply i).comp contMDiff_snd))) (α i)

/-- An operator in one place keeps smoothness. -/
theorem isSmoothKernel_applyAt (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) {s : Kernel E k}
    (hs : IsSmoothKernel s) : IsSmoothKernel (applyAt d' A i s) :=
  (hA.contMDiff_applyAt_family d' i (m := 0) (σ := fun _ => s) (hs.comp contMDiff_snd)).comp
    ((contMDiff_const (c := 0)).prodMk contMDiff_id)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator in one place is additive. -/
theorem applyAt_add (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) {s t : Kernel E k}
    (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    applyAt d' A i (s + t) = applyAt d' A i s + applyAt d' A i t := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  funext x α
  have e : slotField i x α (s + t) = slotField i x α s + slotField i x α t := rfl
  simp only [applyAt_eq, Pi.add_apply, e,
    hr.map_add _ _ (hs.contMDiff_slotField i x α) (ht.contMDiff_slotField i x α), mul_add]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator in one place commutes with scalars. -/
theorem applyAt_smul (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) (c : ℝ) {s : Kernel E k}
    (hs : IsSmoothKernel s) : applyAt d' A i (c • s) = c • applyAt d' A i s := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  funext x α
  have e : slotField i x α (c • s) = c • slotField i x α s := rfl
  simp only [applyAt_eq, Pi.smul_apply, e, hr.map_smul _ _ (hs.contMDiff_slotField i x α),
    smul_eq_mul, mul_left_comm]

/-- An operator in one place is local. -/
theorem applyAt_congr_nhds (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) {s t : Kernel E k}
    (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) {x : Fin k → M} (he : s =ᶠ[𝓝 x] t) :
    applyAt d' A i s =ᶠ[𝓝 x] applyAt d' A i t := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  filter_upwards [he.eventuallyEq_nhds] with y hy
  funext α
  have hcont : Continuous fun z : M => update y i z := continuous_const.update i continuous_id
  have hc : Filter.Tendsto (fun z => update y i z) (𝓝 (y i)) (𝓝 y) := by
    simpa using hcont.tendsto (y i)
  rw [applyAt_eq, applyAt_eq, hr.apply_congr_nhds (hs.contMDiff_slotField i y α)
    (ht.contMDiff_slotField i y α) ((hc.eventually hy).mono fun z hz => funext fun c => congrFun hz _)]

end IsFieldOperator

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {i : Fin k}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A linear map of smooth maps that sees only the fields and has values in them commutes, in one
place, with the projection to the sections of the bundle. -/
theorem applyAt_projectKernel {A : FieldOp E}
    (hsum : ∀ (t : Finset ({j // j ≠ i} → Fin E.size))
      (f : ({j // j ≠ i} → Fin E.size) → M → Fin E.size → ℝ),
      (∀ γ ∈ t, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (f γ)) →
        A (∑ γ ∈ t, f γ) = ∑ γ ∈ t, A (f γ))
    (hsmul : ∀ (c : ℝ) u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (c • u) = c • A u)
    (hsees : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (E.projectField u) = A u)
    (hval : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → E.projectField (A u) = A u)
    (d' : ℤ) {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt d' A i (E.projectKernel s) = E.projectKernel (applyAt d' A i s) := by
  funext x α
  let e := (Equiv.funSplitAt i (Fin E.size)).symm
  let C : ({j // j ≠ i} → Fin E.size) → ℝ := fun γ => ∏ j : {j // j ≠ i}, E.proj (x j) (α j) (γ j)
  let B : ({j // j ≠ i} → Fin E.size) → M → Fin E.size → ℝ :=
    fun γ y c => s (update x i y) (e (c, γ))
  have hB : ∀ γ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (B γ) := fun γ =>
    contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hs _).comp
      ((contMDiff_update i).comp (contMDiff_const.prodMk contMDiff_id))
  have hP : ∀ γ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (E.projectField (B γ)) := fun γ =>
    contMDiff_pi_space.2 fun a => by
      simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
      exact contMDiff_finsetSum fun b _ => (E.contMDiff_proj a b).mul (contMDiff_pi_space.1 (hB γ) b)
  have he : ∀ b γ, e (b, γ) i = b := fun b γ => by simp [e]
  have he' : ∀ b γ (j : {j // j ≠ i}), e (b, γ) j = γ j := fun b γ j => by simp [e, j.2]
  have hsplit : ∀ (f : Fin k → ℝ), ∏ j, f j = f i * ∏ j : {j // j ≠ i}, f j := fun f => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm,
      Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp)]
  have hslot : slotField i x α (E.projectKernel s) = ∑ γ, C γ • E.projectField (B γ) := by
    funext y c
    simp only [slotField, FieldBundle.projectKernel, Finset.sum_apply, Pi.smul_apply,
      FieldBundle.projectField, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsplit, he]
    simp [C, B, he', fun j : {j // j ≠ i} => j.2]
    ring
  have hCP : ∀ γ ∈ Finset.univ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞
      (C γ • E.projectField (B γ)) := fun γ _ =>
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := C γ)).smul (hP γ)
  rw [applyAt_eq, hslot, hsum _ _ hCP]
  simp only [Finset.sum_apply, hsmul _ _ (hP _), hsees _ (hB _),
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [show E.projectKernel (applyAt d' A i s) x α = ∑ β : Fin k → Fin E.size,
    (∏ j, E.proj (x j) (α j) (β j)) * applyAt d' A i s x β from rfl,
    ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← hval _ (hB γ)]
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsplit, he, applyAt_eq, he]
  simp only [he']
  rcases eq_or_ne (C γ) 0 with h | h
  · simp [C] at h
    simp [C, h]
  · have hdeg : ∀ j : {j // j ≠ i}, E.degree (α j) = E.degree (γ j) := fun j =>
      degree_eq_of_proj_ne_zero ((Finset.prod_ne_zero_iff.1 h) j (Finset.mem_univ j))
    have hsign : ∑ j ∈ Finset.univ.filter (· < i), E.degree (e (b, γ) j) =
        ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [he' b γ ⟨j, ne_of_lt (Finset.mem_filter.1 hj).2⟩]
        exact (hdeg _).symm
    have hfield : slotField i x (e (b, γ)) s = B γ := funext fun y => funext fun c => by
      simp only [slotField, B]
      congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [he]
      · rw [update_of_ne hj, he' b γ ⟨j, hj⟩, he' c γ ⟨j, hj⟩]
    rw [hsign, hfield]
    simp only [C, Finset.mul_sum]
    ring

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator in one place commutes with the projection to the sections of the bundle. -/
theorem IsFieldOperator.projectKernel_applyAt (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k)
    {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt d' A i (E.projectKernel s) = E.projectKernel (applyAt d' A i s) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  exact applyAt_projectKernel (fun t _ hf => hr.map_sum t hf) hr.map_smul hA.apply_projectField
    hA.projectField_apply d' hs

namespace IsFieldOperator

open scoped Classical in
/-- **The derivation induced by an operator on functionals** keeps functionals with compact
support and does not enlarge the support. -/
theorem opDerivation_spec (hA : IsFieldOperator d A) {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) :
    IsDistribution (fun w => if IsSmoothKernel w then opDerivation A F w else 0) ∧
      distSupport (fun w => if IsSmoothKernel w then opDerivation A F w else 0) ⊆ distSupport F := by
  have hadm : ∀ {w : Kernel E k} (i : Fin k), IsSmoothKernel w →
      IsAdmissible F (applyAt 1 A i (parity w)) := fun i hw =>
    (isAdmissible_iff hFc).2 (hA.isSmoothKernel_applyAt 1 i hw.parity)
  refine isDistribution_of_localised hFc (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · have e : parity (s + t) = parity s + parity t := by
      funext x α; simp [parity, mul_add]
    simp only [if_pos (hs.add ht), if_pos hs, if_pos ht, opDerivation, e,
      hA.applyAt_add 1 _ hs.parity ht.parity, hF.map_add _ _ (hadm _ hs) (hadm _ ht),
      Finset.sum_add_distrib]
  · have e : parity (c • s) = c • parity s := by
      funext x α; simp [parity, mul_left_comm]
    simp only [if_pos (hs.const_smul c), if_pos hs, opDerivation, e,
      hA.applyAt_smul 1 _ c hs.parity, hF.map_smul c _ (hadm _ hs), Finset.mul_sum]
  · simp only [if_pos (hs.mul_fun hφ), if_pos hs, opDerivation, parity_mul_fun]
    exact Finset.sum_congr rfl fun i _ => hF.apply_congr hFc
      (hA.isSmoothKernel_applyAt 1 i (hs.parity.mul_fun hφ))
      (hA.isSmoothKernel_applyAt 1 i hs.parity) fun x hx =>
        hA.applyAt_congr_nhds 1 i (hs.parity.mul_fun hφ) hs.parity
          ((h1 x hx).mono fun y hy => by simp [hy])
  · simp only [if_pos hs.projectKernel, if_pos hs, opDerivation, parity_projectKernel,
      hA.projectKernel_applyAt 1 _ hs.parity, hF.apply_projectKernel _ (hadm _ hs)]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [if_pos (hσ' _), opDerivation]
    refine ContDiff.sum fun i _ => hF.contDiff_family m _
      (hA.contMDiff_applyAt_family 1 i (σ := fun t => parity (σ t))
        (contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hσ α)))
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩

/-- An operator in one place keeps test kernels. -/
theorem isTestKernel_applyAt (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) {s : Kernel E k}
    (hs : IsTestKernel s) : IsTestKernel (applyAt d' A i s) := by
  refine ⟨hA.isSmoothKernel_applyAt d' i hs.1,
    hs.2.of_isClosed_subset (isClosed_tsupport _) fun x hx => by_contra fun hn => ?_⟩
  refine notMem_tsupport_iff_eventuallyEq.2
    ((hA.applyAt_congr_nhds d' i hs.1 isSmoothKernel_zero
      (notMem_tsupport_iff_eventuallyEq.1 hn)).trans (Filter.Eventually.of_forall fun y => ?_)) hx
  simpa using congrFun (hA.applyAt_smul d' i 0 (isSmoothKernel_zero (k := k) (E := E))) y

/-- The derivation induced by an operator of degree one raises the degree by one. -/
theorem isOfDegree_opDerivation {A : FieldOp E} (hA : IsFieldOperator 1 A) {F : Functional E k}
    {p : ℤ} (hF : IsOfDegree F p) : IsOfDegree (opDerivation A F) (p + 1) := by
  intro s hs hz
  refine Finset.sum_eq_zero fun i _ => hF _ (hA.isTestKernel_applyAt 1 i ⟨hs.1.parity, ?_⟩) ?_
  · exact hs.2.mono fun x hx => fun h => hx (funext fun α => by simp [parity, congrFun h α])
  · intro x α hα
    rw [applyAt_eq, hA.apply_eq_zero _ (hs.1.parity.contMDiff_slotField i x α) _ _ ?_, mul_zero]
    intro y c hc
    rw [slotField, parity, hz _ _ ?_, mul_zero]
    have hw : E.wordDegree (update α i c) + 1 = E.wordDegree α := by
      simp only [FieldBundle.wordDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        update_self]
      rw [Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
      omega
    omega

end IsFieldOperator

end BVTheory
