/-
Proper maps of fields in one place of an array, and the functionals composed with them.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap
import Canon.Lemmas.FieldTheory.BV.Fubini

/-!
# Proper maps in one place

A proper map of fields applied in one place of an array keeps smooth families, so a functional
with compact support composed with it is again one.  Maps in different places commute up to the
Koszul sign, by Fubini's theorem for their values at points.

## Main definitions

* `BVTheory.slotMap`: a functional composed with a map in one place.

## Main results

* `BVTheory.IsProperFieldMap.slotMap_spec`: the composite is a functional, with its support.
* `BVTheory.IsProperFieldMap.applyAt_applyAt_self`: two maps in the same place compose.
* `BVTheory.IsProperFieldMap.applyAt_anticomm`: maps of odd degree in two places anticommute.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {A B : FieldOp E}

open scoped Classical in
/-- A functional composed with a map of fields in the `i`-th place, with the sign of an operator
of degree `d` and the value zero on arrays that are not smooth. -/
def slotMap (d : ℤ) (A : FieldOp E) (i : Fin k) (F : Functional E k) : Functional E k :=
  fun w => if IsSmoothKernel w then F (applyAt d A i w) else 0

/-- The value on a smooth array. -/
theorem slotMap_apply (d : ℤ) (A : FieldOp E) (i : Fin k) (F : Functional E k) {w : Kernel E k}
    (hw : IsSmoothKernel w) : slotMap d A i F w = F (applyAt d A i w) :=
  if_pos hw

/-- The degree of a word with one letter changed. -/
theorem wordDegree_update (α : Fin k → Fin E.size) (i : Fin k) (c : Fin E.size) :
    E.wordDegree (update α i c) = E.wordDegree α - E.degree (α i) + E.degree c := by
  simp only [FieldBundle.wordDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  rw [Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- The sum of the degrees before a place, with the letter in another place changed. -/
theorem sum_filter_update (α : Fin k → Fin E.size) {i j : Fin k} (c : Fin E.size) :
    ∑ l ∈ Finset.univ.filter (· < j), E.degree (update α i c l) =
      (∑ l ∈ Finset.univ.filter (· < j), E.degree (α l)) +
        if i < j then E.degree c - E.degree (α i) else 0 := by
  split_ifs with h
  · have hi : i ∈ Finset.univ.filter (· < j) := by simp [h]
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi, update_self,
      Finset.sum_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    ring
  · rw [add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [update_of_ne]
    rintro rfl
    exact h (Finset.mem_filter.1 hl).2

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

namespace IsProperFieldMap

omit [T2Space M] in
/-- A map in one place takes smooth families to smooth families. -/
theorem contMDiff_applyAt_family (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) {m : ℕ}
    {σ : EuclideanSpace ℝ (Fin m) → Kernel E k}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => applyAt d A i (σ q.1) q.2 := by
  refine contMDiff_pi_space.2 fun α => contMDiff_const.mul ?_
  have hΦ : ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M =>
        slotField i q.1.2 α (σ q.1.1) q.2 :=
    contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hσ (update α i c)).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_update i).comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))
  exact contMDiff_pi_space.1 ((hA.contMDiff_pow_family
    (Φ := fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => slotField i p.2 α (σ p.1)) hΦ).comp
      (contMDiff_id.prodMk ((contMDiff_pow_apply i).comp contMDiff_snd))) (α i)

omit [T2Space M] in
/-- A map in one place keeps smoothness. -/
theorem isSmoothKernel_applyAt (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) {s : Kernel E k}
    (hs : IsSmoothKernel s) : IsSmoothKernel (applyAt d A i s) :=
  (hA.contMDiff_applyAt_family d i (m := 0) (σ := fun _ => s) (hs.comp contMDiff_snd)).comp
    ((contMDiff_const (c := 0)).prodMk contMDiff_id)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A map in one place is additive. -/
theorem applyAt_add (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) {s t : Kernel E k}
    (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    applyAt d A i (s + t) = applyAt d A i s + applyAt d A i t := by
  funext x α
  have e : slotField i x α (s + t) = slotField i x α s + slotField i x α t := rfl
  simp only [applyAt_eq, Pi.add_apply, e,
    hA.map_add _ _ (hs.contMDiff_slotField i x α) (ht.contMDiff_slotField i x α), mul_add]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A map in one place commutes with scalars. -/
theorem applyAt_smul (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) (c : ℝ) {s : Kernel E k}
    (hs : IsSmoothKernel s) : applyAt d A i (c • s) = c • applyAt d A i s := by
  funext x α
  have e : slotField i x α (c • s) = c • slotField i x α s := rfl
  simp only [applyAt_eq, Pi.smul_apply, e, hA.map_smul _ _ (hs.contMDiff_slotField i x α),
    smul_eq_mul, mul_left_comm]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A map in one place commutes with the projection to the sections of the bundle. -/
theorem projectKernel_applyAt (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) {s : Kernel E k}
    (hs : IsSmoothKernel s) :
    applyAt d A i (E.projectKernel s) = E.projectKernel (applyAt d A i s) :=
  applyAt_projectKernel (fun t _ hf => hA.map_sum t hf) hA.map_smul hA.apply_projectField
    hA.projectField_apply d hs

/-- A functional composed with a map in one place is a functional, with support over the support
points and a set of inputs of a neighbourhood of them. -/
theorem slotMap_spec (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k) {F : Functional E k}
    (hF : IsDistribution F) {C C₁ C' : Set M} (hC : IsCompact C) (hC' : IsCompact C')
    (hFC : distSupport F ⊆ univ.pi fun _ => C) (h1 : C ⊆ interior C₁)
    (hin : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C', u =ᶠ[𝓝 y] 0) →
      ∀ x ∈ C₁, A u x = 0) :
    IsDistribution (slotMap d A i F) ∧
      distSupport (slotMap d A i F) ⊆ univ.pi fun _ => C ∪ C' := by
  have hFc : IsCompact (distSupport F) :=
    (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport F) hFC
  have hadm : ∀ {w : Kernel E k}, IsSmoothKernel w → IsAdmissible F (applyAt d A i w) := fun hw =>
    (isAdmissible_iff hFc).2 (hA.isSmoothKernel_applyAt d i hw)
  refine isDistribution_of_localised (isCompact_univ_pi fun _ => hC.union hC')
    (fun s t hs ht => ?_) (fun c s hs => ?_) (fun s hs => if_neg hs) (fun φ hφ h1' s hs => ?_)
    (fun s hs => ?_) fun m σ hσ => ?_
  · rw [slotMap_apply _ A i F (hs.add ht), slotMap_apply _ A i F hs, slotMap_apply _ A i F ht,
      ← hF.map_add _ _ (hadm hs) (hadm ht), ← hA.applyAt_add d i hs ht]
  · rw [slotMap_apply _ A i F (hs.const_smul c), slotMap_apply _ A i F hs,
      ← hF.map_smul c _ (hadm hs), ← hA.applyAt_smul d i c hs]
  · rw [slotMap_apply _ A i F (hs.mul_fun hφ), slotMap_apply _ A i F hs]
    refine hF.apply_congr hFc (hA.isSmoothKernel_applyAt d i (hs.mul_fun hφ))
      (hA.isSmoothKernel_applyAt d i hs) fun y hy => ?_
    -- near `y` the inputs lie where `φ` is one
    obtain ⟨O, hO, hKO, hOφ⟩ : ∃ O, IsOpen O ∧ (univ.pi fun _ => C ∪ C') ⊆ O ∧
        ∀ z ∈ O, φ z = 1 := by
      refine ⟨interior {z | φ z = 1}, isOpen_interior, fun z hz => ?_,
        fun z hz => interior_subset (s := {z | φ z = 1}) hz⟩
      exact mem_interior_iff_mem_nhds.2 (h1' z hz)
    have hnear : ∀ᶠ x in 𝓝 y, ∀ z ∈ C', update x i z ∈ O := by
      refine hC'.eventually_forall_of_forall_eventually fun z hz => ?_
      have hmem : update y i z ∈ O := hKO fun j _ => by
        rcases eq_or_ne j i with rfl | hj
        · simp [hz]
        · simp [hj, hFC hy j trivial]
      exact ((continuous_fst.update i continuous_snd).tendsto (y, z)).eventually
        (hO.mem_nhds hmem)
    have hi : ∀ᶠ x in 𝓝 y, x i ∈ interior C₁ :=
      (continuous_apply i).continuousAt.eventually
        (isOpen_interior.mem_nhds (h1 (hFC hy i trivial)))
    filter_upwards [hnear, hi] with x hx hxi
    funext α
    rw [applyAt_eq, applyAt_eq]
    have hu := (hs.mul_fun hφ).contMDiff_slotField i x α
    have hv := hs.contMDiff_slotField i x α
    have h0 := hin _ (hu.sub hv) (fun z hz => ?_) _ (interior_subset hxi)
    · have e := congrFun h0 (α i)
      rw [show (fun y => slotField i x α (φ • s) y - slotField i x α s y) =
        slotField i x α (φ • s) - slotField i x α s from rfl, hA.map_sub hu hv] at e
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at e
      rw [e]
    · have hcont : Continuous fun z' : M => update x i z' := continuous_const.update i continuous_id
      have hev : ∀ᶠ z' in 𝓝 z, update x i z' ∈ O :=
        (hcont.tendsto z).eventually (hO.mem_nhds (hx z hz))
      filter_upwards [hev] with z' hz'
      funext c
      simp [slotField, hOφ _ hz']
  · rw [slotMap_apply _ A i F hs.projectKernel, slotMap_apply _ A i F hs,
      hA.projectKernel_applyAt d i hs]
    exact hF.apply_projectKernel _ (hadm hs)
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [slotMap_apply _ A i F (hσ' _)]
    exact hF.contDiff_family m _ (hA.contMDiff_applyAt_family d i hσ)
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Two maps in the same place compose, the signs adding. -/
theorem applyAt_applyAt_self (hA : IsProperFieldMap A) (hB : IsProperFieldMap B) (d e : ℤ)
    (i : Fin k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt d A i (applyAt e B i s) = applyAt (d + e) (A ∘ B : FieldOp E) i s := by
  funext x α
  have he : slotField i x α (applyAt e B i s) =
      ((-1 : ℝ) ^ (e * ∑ l ∈ Finset.univ.filter (· < i), E.degree (α l))) •
        B (slotField i x α s) := by
    funext y c
    have hfield : slotField i (update x i y) (update α i c) s = slotField i x α s := by
      funext z b
      simp [slotField]
    show applyAt e B i s (update x i y) (update α i c) = _
    rw [applyAt_eq, hfield, sum_filter_update, if_neg (lt_irrefl i), add_zero, update_self,
      update_self]
    rfl
  rw [applyAt_eq, applyAt_eq, he, hA.map_smul _ _ (hB.contMDiff_apply (hs.contMDiff_slotField i x α))]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← add_mul]

/-- **Maps of odd degree in two different places anticommute.** -/
theorem applyAt_anticomm {a b : ℤ} (hA : IsProperFieldMap A) (hA' : IsHomogeneousFieldMap a A)
    (ha : Odd a) (hB : IsProperFieldMap B) (hB' : IsHomogeneousFieldMap b B) (hb : Odd b)
    {i j : Fin k} (hij : i ≠ j) {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt 1 A i (applyAt 1 B j s) = -applyAt 1 B j (applyAt 1 A i s) := by
  funext x α
  set si := ∑ l ∈ Finset.univ.filter (· < i), E.degree (α l)
  set sj := ∑ l ∈ Finset.univ.filter (· < j), E.degree (α l)
  let s' : Kernel E (1 + 1) := fun w γ =>
    s (update (update x i (w (Fin.castAdd 1 0))) j (w (Fin.natAdd 1 0)))
      (update (update α i (γ (Fin.castAdd 1 0))) j (γ (Fin.natAdd 1 0)))
  have hs' : IsSmoothKernel s' := contMDiff_pi_space.2 fun γ =>
    (contMDiff_pi_space.1 hs _).comp ((contMDiff_update j).comp
      (((contMDiff_update i).comp (contMDiff_const.prodMk (contMDiff_pow_apply _))).prodMk
        (contMDiff_pow_apply _)))
  let f : M → Fin E.size → ℝ := fun y c => B (fun z b => s' (Fin.append (fun _ : Fin 1 => y)
    fun _ : Fin 1 => z) (Fin.append (fun _ : Fin 1 => c) fun _ : Fin 1 => b)) (x j) (α j)
  let g : M → Fin E.size → ℝ := fun z b => A (fun y c => s' (Fin.append (fun _ : Fin 1 => y)
    fun _ : Fin 1 => z) (Fin.append (fun _ : Fin 1 => c) fun _ : Fin 1 => b)) (x i) (α i)
  have hfs : ∀ y c, slotField j (update x i y) (update α i c) s = fun z b =>
      s' (Fin.append (fun _ : Fin 1 => y) fun _ : Fin 1 => z)
        (Fin.append (fun _ : Fin 1 => c) fun _ : Fin 1 => b) := fun y c => by
    funext z b
    simp only [slotField, s', Fin.append_left, Fin.append_right]
  have hgs : ∀ z b, slotField i (update x j z) (update α j b) s = fun y c =>
      s' (Fin.append (fun _ : Fin 1 => y) fun _ : Fin 1 => z)
        (Fin.append (fun _ : Fin 1 => c) fun _ : Fin 1 => b) := fun z b => by
    funext y c
    simp only [slotField, s', Fin.append_left, Fin.append_right]
    rw [update_comm hij.symm, update_comm hij.symm]
  have hfsm : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ f := contMDiff_pi_space.2 fun c => by
    have h := contMDiff_pi_space.1 (hB.isSmoothKernel_applyAt 0 j hs) (update α i c)
    refine (h.comp ((contMDiff_update i).comp
      (contMDiff_const (c := x).prodMk contMDiff_id))).congr fun y => ?_
    simp [Function.comp_apply, applyAt_eq, hfs, f, update_of_ne hij.symm]
  have hgsm : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g := contMDiff_pi_space.2 fun b => by
    have h := contMDiff_pi_space.1 (hA.isSmoothKernel_applyAt 0 i hs) (update α j b)
    refine (h.comp ((contMDiff_update j).comp
      (contMDiff_const (c := x).prodMk contMDiff_id))).congr fun y => ?_
    simp [Function.comp_apply, applyAt_eq, hgs, g, update_of_ne hij]
  have hAB : A f (x i) (α i) = B g (x j) (α j) := by
    obtain ⟨hFd, hFc⟩ := hA.evalFieldMap_spec (x := x i) (α i)
    obtain ⟨hGd, hGc⟩ := hB.evalFieldMap_spec (x := x j) (α j)
    have hsG : ∀ y c, IsSmoothKernel (fun z b => s' (Fin.append y z) (Fin.append c b) :
        Kernel E 1) := fun y c => contMDiff_pi_space.2 fun b => (contMDiff_pi_space.1 hs' _).comp
      (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id))
    have hsF : ∀ z b, IsSmoothKernel (fun y c => s' (Fin.append y z) (Fin.append c b) :
        Kernel E 1) := fun z b => contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hs' _).comp
      (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))
    have h := hFd.apply_comm hFc hGd hGc hs'
    simp only [evalFieldMap_apply B (x j) (α j) (hsG _ _),
      evalFieldMap_apply A (x i) (α i) (hsF _ _)] at h
    rw [evalFieldMap_apply, evalFieldMap_apply] at h
    · exact h
    · refine contMDiff_pi_space.2 fun c => ((contMDiff_pi_space.1 hgsm (c 0)).comp
        (contMDiff_pow_apply 0)).congr fun z => ?_
      have e1 : (fun _ : Fin 1 => z 0) = z := funext fun l => by rw [Subsingleton.elim l 0]
      have e2 : (fun _ : Fin 1 => c 0) = c := funext fun l => by rw [Subsingleton.elim l 0]
      simp only [Function.comp_apply, g, e1, e2]
    · refine contMDiff_pi_space.2 fun c => ((contMDiff_pi_space.1 hfsm (c 0)).comp
        (contMDiff_pow_apply 0)).congr fun z => ?_
      have e1 : (fun _ : Fin 1 => z 0) = z := funext fun l => by rw [Subsingleton.elim l 0]
      have e2 : (fun _ : Fin 1 => c 0) = c := funext fun l => by rw [Subsingleton.elim l 0]
      simp only [Function.comp_apply, f, e1, e2]
  have hL : slotField i x α (applyAt 1 B j s) =
      fun y c => (-1 : ℝ) ^ (sj + if i < j then E.degree c - E.degree (α i) else 0) * f y c := by
    funext y c
    show applyAt 1 B j s (update x i y) (update α i c) = _
    rw [applyAt_eq, hfs, sum_filter_update, one_mul, update_of_ne hij.symm, update_of_ne hij.symm]
  have hR : slotField j x α (applyAt 1 A i s) =
      fun z b => (-1 : ℝ) ^ (si + if j < i then E.degree b - E.degree (α j) else 0) * g z b := by
    funext z b
    show applyAt 1 A i s (update x j z) (update α j b) = _
    rw [applyAt_eq, hgs, sum_filter_update, one_mul, update_of_ne hij, update_of_ne hij]
  rw [Pi.neg_apply, Pi.neg_apply, applyAt_eq, applyAt_eq, hL, hR,
    hA'.apply_scale hA hfsm _ ((-1) ^ (sj + if i < j then -a else 0)) _
      (fun c hc => by rw [show E.degree c - E.degree (α i) = -a by omega]),
    hB'.apply_scale hB hgsm _ ((-1) ^ (si + if j < i then -b else 0)) _
      (fun c hc => by rw [show E.degree c - E.degree (α j) = -b by omega]), hAB]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg h.not_gt, add_zero, one_mul, one_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      (ha.neg).neg_one_zpow]
    ring
  · rw [if_neg h.not_gt, if_pos h, add_zero, one_mul, one_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      (hb.neg).neg_one_zpow]
    ring

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Parity and a map of degree `a` in one place commute up to `(-1) ^ a`. -/
theorem parity_applyAt {a : ℤ} (hA : IsProperFieldMap A) (hA' : IsHomogeneousFieldMap a A)
    (d : ℤ) (i : Fin k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    parity (applyAt d A i s) = (-1 : ℝ) ^ a • applyAt d A i (parity s) := by
  funext x α
  have hpar : slotField i x α (parity s) =
      fun y c => (-1 : ℝ) ^ E.wordDegree (update α i c) * slotField i x α s y c := rfl
  have hscale := hA'.apply_scale hA (hs.contMDiff_slotField i x α) _
    ((-1) ^ (E.wordDegree α - a)) (α i)
    (fun c hc => show (-1 : ℝ) ^ E.wordDegree (update α i c) = _ by
      rw [wordDegree_update]; congr 1; omega) (x i)
  show (-1 : ℝ) ^ E.wordDegree α * applyAt d A i s x α =
    (-1 : ℝ) ^ a * applyAt d A i (parity s) x α
  rw [applyAt_eq, applyAt_eq, hpar, hscale, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  field_simp

end IsProperFieldMap

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The projector in one place does nothing to sections of the bundle. -/
theorem applyAt_projectField (i : Fin k) (s : Kernel E k) :
    applyAt 0 (E.projectField : FieldOp E) i (E.projectKernel s) = E.projectKernel s := by
  funext x α
  rw [applyAt_eq, zero_mul, zpow_zero, one_mul]
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, slotField,
    FieldBundle.projectKernel, update_eq_self, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_congr rfl fun c _ => mul_assoc (E.proj (x i) (α i) c) _ (s x β), ← Finset.sum_mul]
  congr 1
  have hsplit : ∀ c, ∏ l, E.proj (x l) (update α i c l) (β l) =
      E.proj (x i) c (β i) * ∏ l ∈ Finset.univ.erase i, E.proj (x l) (α l) (β l) := fun c => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun l hl => by
      rw [update_of_ne (Finset.ne_of_mem_erase hl)])
  simp only [hsplit, ← mul_assoc, ← Finset.sum_mul]
  rw [← Matrix.mul_apply, E.proj_mul_proj,
    Finset.mul_prod_erase _ (fun l => E.proj (x l) (α l) (β l)) (Finset.mem_univ i)]

end BVTheory
