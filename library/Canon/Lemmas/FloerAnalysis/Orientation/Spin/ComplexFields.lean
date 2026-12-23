/-
Complex structures on the strip that vary, and the maps that carry the first to the others.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate

/-!
# Complex structures on the strip

Let complex structures on the strip vary continuously, equal to `i` at the ends and with the real
vectors totally real on the edges.  Then the first of them is carried to the others by invertible
maps that vary continuously, keep real vectors on the edges and are one at the ends.  For
neighbours the map is explicit: on the edges it fixes real vectors, and inside it is the part of an
interpolation that intertwines the two structures.

## Main definitions

* `FloerAnalysis.Orientation.ComplexFields.IsComplexField`: the complex structures.
* `FloerAnalysis.Orientation.ComplexFields.Carries`: the maps between two of them.
* `FloerAnalysis.Orientation.ComplexFields.carrier`: the map between neighbours.

## Main results

* `FloerAnalysis.Orientation.ComplexFields.exists_carries`: the maps along a family.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation.ComplexFields

variable {d : ℕ} {A B C M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A smooth field of complex structures on the strip which is `i` at the ends and for which the
real vectors are a totally real subspace on the edges. -/
structure IsComplexField (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ A strip
  mul_self : ∀ p ∈ strip, A p * A p = -1
  isUnit_edgeMap : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → IsUnit (Gauge.edgeMap (A p))
  endLimit : ∀ σ : ℤˣ, EndLimit A (fun _ => Gauge.mulI d) σ

/-- The field `N` of invertible maps carries the structure `A` to `B`, keeps real vectors on the
edges and is one at the ends. -/
structure Carries (N A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ N strip
  isUnit : ∀ p ∈ strip, IsUnit (N p)
  mul_eq : ∀ p ∈ strip, B p * N p = N p * A p
  mem_realVectors : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d, N p v ∈ realVectors d
  endLimit : ∀ σ : ℤˣ, EndLimit N (fun _ => 1) σ

/-- The identity. -/
theorem Carries.one (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Carries (fun _ => 1) A A :=
  ⟨contDiffOn_const, fun _ _ => isUnit_one, fun p _ => (mul_one (A p)).trans (one_mul _).symm,
    fun _ _ _ _ hv => hv, fun σ => EndLimit.const 1 σ⟩

/-- Composition. -/
theorem Carries.mul (hN : Carries N B C) (hM : Carries M A B) :
    Carries (fun p => N p * M p) A C :=
  ⟨hN.contDiffOn.clm_comp hM.contDiffOn, fun p hp => (hN.isUnit p hp).mul (hM.isUnit p hp),
    fun p hp => by rw [← mul_assoc, hN.mul_eq p hp, mul_assoc, hM.mul_eq p hp, mul_assoc],
    fun p hp he v hv => hN.mem_realVectors p hp he _ (hM.mem_realVectors p hp he v hv),
    fun σ => ((hN.endLimit σ).mul (hM.endLimit σ)).congr_limit fun _ _ => (mul_one _).symm⟩

/-- Inverses. -/
theorem Carries.inverse (hN : Carries N A B) : Carries (fun p => Ring.inverse (N p)) B A := by
  refine ⟨contDiffOn_inverse hN.contDiffOn hN.isUnit, fun p hp => (hN.isUnit p hp).ringInverse,
    fun p hp => ?_, fun p hp he v hv =>
      inverse_mem_realVectors (hN.isUnit p hp) (hN.mem_realVectors p hp he) hv,
    fun σ => ((hN.endLimit σ).inverse fun _ _ => isUnit_one).congr_limit fun _ _ =>
      (Ring.inverse_one _).symm⟩
  calc A p * Ring.inverse (N p) = Ring.inverse (N p) * (N p * A p) * Ring.inverse (N p) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (hN.isUnit p hp), one_mul]
    _ = Ring.inverse (N p) * B p := by
        rw [← hN.mul_eq p hp, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ (hN.isUnit p hp),
          mul_one]

/-- On the edges the real vectors are carried onto themselves. -/
theorem Carries.image_realVectors (hN : Carries N A B) {p : ℝ × ℝ} (hp : p ∈ strip)
    (he : p.1 = 0 ∨ p.1 = 1) : N p '' realVectors d = realVectors d :=
  Subset.antisymm (image_subset_iff.2 (hN.mem_realVectors p hp he)) fun v hv =>
    ⟨Ring.inverse (N p) v, hN.inverse.mem_realVectors p hp he v hv,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hN.isUnit p hp)) v⟩

/-! ### The field near a given structure -/

/-- On an edge the real vectors are fixed and the first structure is carried to the second. -/
def edgeChange (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Gauge.edgeMap B * Ring.inverse (Gauge.edgeMap A)

/-- The changes on the two edges, interpolated. -/
def edgeField (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 - p.1) • edgeChange (A (0, p.2)) (B (0, p.2)) + p.1 • edgeChange (A (1, p.2)) (B (1, p.2))

/-- The part of the interpolated field that carries the first structure to the second. -/
def carrier (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 / 2 : ℝ) • edgeField A B p + (-(1 / 2) : ℝ) • (B p * edgeField A B p * A p)

/-- The change on an edge carries the one structure to the other. -/
theorem mul_edgeChange {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1) (hB : B * B = -1)
    (hu : IsUnit (Gauge.edgeMap A)) : B * edgeChange A B = edgeChange A B * A := by
  have e : ∀ {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, J * J = -1 →
      J * Gauge.edgeMap J = Gauge.edgeMap J * Gauge.mulI d := fun {J} hJ =>
    ContinuousLinearMap.ext fun v =>
      (Gauge.edgeMap_I (fun w => DFunLike.congr_fun hJ w) v).symm
  have e' : Ring.inverse (Gauge.edgeMap A) * A = Gauge.mulI d * Ring.inverse (Gauge.edgeMap A) := by
    calc _ = Ring.inverse (Gauge.edgeMap A) * (A * Gauge.edgeMap A) *
          Ring.inverse (Gauge.edgeMap A) := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
      _ = _ := by rw [e hA, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [edgeChange, ← mul_assoc, e hB, mul_assoc, mul_assoc, e']

/-- It fixes real vectors. -/
theorem edgeChange_apply {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hu : IsUnit (Gauge.edgeMap A))
    {v : Fin d → ℂ} (hv : v ∈ realVectors d) : edgeChange A B v = v := by
  have hv' : ∀ k, (v k).im = 0 := hv
  have e : Ring.inverse (Gauge.edgeMap A) v = v := by
    conv_lhs => rw [← Gauge.edgeMap_of_real A hv']
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) v
  show Gauge.edgeMap B (Ring.inverse (Gauge.edgeMap A) v) = v
  rw [e, Gauge.edgeMap_of_real B hv']

/-- The projected field carries the first structure to the second. -/
theorem mul_carrier {p : ℝ × ℝ} (hA : A p * A p = -1) (hB : B p * B p = -1) :
    B p * carrier A B p = carrier A B p * A p := by
  have hA' : ∀ w, A p (A p w) = -w := fun w => DFunLike.congr_fun hA w
  have hB' : ∀ w, B p (B p w) = -w := fun w => DFunLike.congr_fun hB w
  ext v : 1
  simp [carrier, hA', hB', add_comm]

/-- On the edges it is the change there. -/
theorem carrier_edge (hA : IsComplexField A) (hB : IsComplexField B) {p : ℝ × ℝ} (hp : p ∈ strip)
    (he : p.1 = 0 ∨ p.1 = 1) : carrier A B p = edgeChange (A p) (B p) := by
  have hX : edgeField A B p = edgeChange (A p) (B p) := by
    obtain ⟨s, t⟩ := p
    rcases he with rfl | rfl <;> simp only [edgeField] <;> module
  have hA' : ∀ w, A p (A p w) = -w := fun w => DFunLike.congr_fun (hA.mul_self p hp) w
  rw [carrier, hX, mul_edgeChange (hA.mul_self p hp) (hB.mul_self p hp) (hA.isUnit_edgeMap p hp he)]
  ext v : 1
  simp only [add_apply, smul_apply, mul_apply_eq_comp, hA', map_neg]
  module

/-- For one structure it is the identity. -/
theorem carrier_self (hA : IsComplexField A) {p : ℝ × ℝ} (hp : p ∈ strip) : carrier A A p = 1 := by
  have h : ∀ c, c = 0 ∨ c = 1 → edgeChange (A (c, p.2)) (A (c, p.2)) = 1 := fun c hc =>
    Ring.mul_inverse_cancel _ (hA.isUnit_edgeMap (c, p.2)
      ⟨by rcases hc with rfl | rfl <;> simp, mem_univ _⟩ hc)
  have hX : edgeField A A p = 1 := by
    rw [edgeField, h 0 (Or.inl rfl), h 1 (Or.inr rfl)]
    module
  rw [carrier, hX, mul_one, hA.mul_self p hp]
  module

/-- The map that fixes real vectors and carries `i` to the structure, along an edge. -/
theorem contDiffOn_edgeMap (hA : IsComplexField A) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Gauge.edgeMap (A (c, p.2))) strip :=
  contDiffOn_const.add ((hA.contDiffOn.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨hc, mem_univ _⟩).clm_comp contDiffOn_const)

/-- It tends to one at the ends. -/
theorem endLimit_edgeMap (hA : IsComplexField A) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (σ : ℤˣ) :
    EndLimit (fun p : ℝ × ℝ => Gauge.edgeMap (A (c, p.2))) (fun _ => 1) σ :=
  (((hA.endLimit σ).atEdge hc).comp_contDiff (Φ := Gauge.edgeMap)
    (contDiff_const.add (contDiff_id.clm_comp contDiff_const))).congr_limit
      fun _ _ => Gauge.edgeMap_mulI.symm

/-- The inverse is smooth and tends to one as well. -/
theorem inverse_edgeMap (hA : IsComplexField A) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ring.inverse (Gauge.edgeMap (A (c, p.2)))) strip ∧
      ∀ σ, EndLimit (fun p => Ring.inverse (Gauge.edgeMap (A (c, p.2)))) (fun _ => 1) σ := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  exact ⟨contDiffOn_inverse (contDiffOn_edgeMap hA hcI) fun p _ =>
      hA.isUnit_edgeMap (c, p.2) ⟨hcI, mem_univ _⟩ hc,
    fun σ => ((endLimit_edgeMap hA hcI σ).inverse fun _ _ => isUnit_one).congr_limit
      fun _ _ => (Ring.inverse_one _).symm⟩

/-- The field is smooth. -/
theorem contDiffOn_carrier (hA : IsComplexField A) (hB : IsComplexField B) :
    ContDiffOn ℝ ∞ (carrier A B) strip := by
  have hX : ContDiffOn ℝ ∞ (edgeField A B) strip :=
    ((contDiff_const.sub contDiff_fst).contDiffOn.smul
      ((contDiffOn_edgeMap hB (left_mem_Icc.2 zero_le_one)).clm_comp
        (inverse_edgeMap hA (Or.inl rfl)).1)).add
      (contDiff_fst.contDiffOn.smul ((contDiffOn_edgeMap hB (right_mem_Icc.2 zero_le_one)).clm_comp
        (inverse_edgeMap hA (Or.inr rfl)).1))
  exact (hX.const_smul (1 / 2 : ℝ)).add
    (((hB.contDiffOn.clm_comp hX).clm_comp hA.contDiffOn).const_smul (-(1 / 2) : ℝ))

/-- At the ends it tends to one. -/
theorem endLimit_carrier (hA : IsComplexField A) (hB : IsComplexField B) (σ : ℤˣ) :
    EndLimit (carrier A B) (fun _ => 1) σ := by
  have hs : ∀ {w : ℝ → ℝ} {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {l}, ContDiff ℝ ∞ w →
      EndLimit f l σ → EndLimit (fun p => w p.1 • f p) (fun s => w s • l s) σ := fun hw hf =>
    ((EndLimit.of_fst hw.contDiffOn σ).prodMk hf).comp_contDiff
      (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.1 • a.2)
      (contDiff_fst.smul contDiff_snd)
  have hX : EndLimit (edgeField A B) (fun _ => 1) σ :=
    ((hs (w := fun s => 1 - s) (contDiff_const.sub contDiff_id)
      ((endLimit_edgeMap hB (left_mem_Icc.2 zero_le_one) σ).mul
        ((inverse_edgeMap hA (Or.inl rfl)).2 σ))).add (hs (w := fun s => s) contDiff_id
      ((endLimit_edgeMap hB (right_mem_Icc.2 zero_le_one) σ).mul
        ((inverse_edgeMap hA (Or.inr rfl)).2 σ)))).congr_limit fun s _ => by
          simp only [mul_one]
          module
  refine (hX.combination (((hB.endLimit σ).mul hX).mul (hA.endLimit σ)) _ _).congr_limit
    fun _ _ => ?_
  have e : Gauge.mulI d * Gauge.mulI d = -1 := by
    ext v k
    simp [← mul_assoc]
  dsimp only
  rw [mul_one, e]
  module

/-- A smooth field with limits at the ends is bounded. -/
theorem exists_bound_of_endLimits {l : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hN : ContDiffOn ℝ ∞ N strip) (h : ∀ σ, EndLimit N (l σ) σ) :
    ∃ c, ∀ p ∈ strip, ‖N p‖ ≤ c := by
  obtain ⟨c, hc⟩ := (hasBoundedDeriv_of_endLimits hN (h 1) (h (-1))).2 0
  exact ⟨c, fun p hp => by simpa using hc p hp⟩

/-! ### Families -/

/-- The family of fields varies continuously, uniformly on the strip, and its members are
bounded. -/
def IsBoundedFamily (S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (K : Set ℝ) : Prop :=
  IsSupContinuous S K ∧ ∀ τ ∈ K, ∃ c, ∀ p ∈ strip, ‖S τ p‖ ≤ c

section Families

variable {S T : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set ℝ}

/-- Products of such families. -/
theorem IsBoundedFamily.mul (hS : IsBoundedFamily S K) (hT : IsBoundedFamily T K) :
    IsBoundedFamily (fun τ p => S τ p * T τ p) K := by
  refine ⟨hS.1.mul hT.1 hS.2 hT.2, fun τ hτ => ?_⟩
  obtain ⟨c, hc⟩ := hS.2 τ hτ
  obtain ⟨c', hc'⟩ := hT.2 τ hτ
  exact ⟨|c| * c', fun p hp => (norm_mul_le _ _).trans
    (mul_le_mul ((hc p hp).trans (le_abs_self c)) (hc' p hp) (norm_nonneg _) (abs_nonneg c))⟩

/-- Combinations with coefficients that depend on `s`. -/
theorem IsBoundedFamily.combination (hS : IsBoundedFamily S K) (hT : IsBoundedFamily T K)
    {u v : ℝ → ℝ} (hu : ∀ s ∈ Icc (0 : ℝ) 1, |u s| ≤ 1) (hv : ∀ s ∈ Icc (0 : ℝ) 1, |v s| ≤ 1) :
    IsBoundedFamily (fun τ p => u p.1 • S τ p + v p.1 • T τ p) K := by
  have key : ∀ {p : ℝ × ℝ} {a b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, p ∈ strip →
      ‖u p.1 • a + v p.1 • b‖ ≤ ‖a‖ + ‖b‖ := fun {p a b} hp => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu _ hp.1)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hv _ hp.1)
  refine ⟨fun τ₀ hτ₀ ε hε => ?_, fun τ hτ => ?_⟩
  · filter_upwards [hS.1 τ₀ hτ₀ (ε / 2) (half_pos hε), hT.1 τ₀ hτ₀ (ε / 2) (half_pos hε)]
      with τ h h' p hp
    rw [show u p.1 • S τ p + v p.1 • T τ p - (u p.1 • S τ₀ p + v p.1 • T τ₀ p) =
      u p.1 • (S τ p - S τ₀ p) + v p.1 • (T τ p - T τ₀ p) by module]
    exact (key hp).trans ((add_le_add (h p hp) (h' p hp)).trans_eq (add_halves ε))
  · obtain ⟨c, hc⟩ := hS.2 τ hτ
    obtain ⟨c', hc'⟩ := hT.2 τ hτ
    exact ⟨c + c', fun p hp => (key hp).trans (add_le_add (hc p hp) (hc' p hp))⟩

/-- A bounded field as a constant family. -/
theorem isBoundedFamily_const {c : ℝ} (hN : ∀ p ∈ strip, ‖N p‖ ≤ c) :
    IsBoundedFamily (fun _ => N) K :=
  ⟨isSupContinuous_const N, fun _ _ => ⟨c, hN⟩⟩

/-- The values on an edge. -/
theorem IsBoundedFamily.atEdge (hS : IsBoundedFamily S K) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsBoundedFamily (fun τ p => S τ (c, p.2)) K :=
  ⟨fun τ₀ hτ₀ ε hε => (hS.1 τ₀ hτ₀ ε hε).mono fun _ h p _ => h (c, p.2) ⟨hc, mem_univ _⟩,
    fun τ hτ => (hS.2 τ hτ).imp fun _ h p _ => h (c, p.2) ⟨hc, mem_univ _⟩⟩

end Families

variable {J : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set ℝ} {τ₀ : ℝ}

/-- A family of complex structures is one of bounded fields. -/
theorem isBoundedFamily_of_isComplexField (hJ : ∀ τ ∈ K, IsComplexField (J τ))
    (hc : IsSupContinuous J K) : IsBoundedFamily J K :=
  ⟨hc, fun τ hτ => exists_bound_of_endLimits (hJ τ hτ).contDiffOn (hJ τ hτ).endLimit⟩

/-- The field to a structure depends continuously on it, uniformly on the strip. -/
theorem isBoundedFamily_carrier (hJ : IsBoundedFamily J K) (hA : IsComplexField A) :
    IsBoundedFamily (fun τ => carrier A (J τ)) K := by
  have hE : ∀ c, c = 0 ∨ c = 1 →
      IsBoundedFamily (fun τ (p : ℝ × ℝ) => edgeChange (A (c, p.2)) (J τ (c, p.2))) K := by
    intro c hcc
    have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hcc with rfl | rfl <;> simp
    obtain ⟨hs, hl⟩ := inverse_edgeMap hA hcc
    obtain ⟨C, hC⟩ := exists_bound_of_endLimits hs hl
    have h := (isBoundedFamily_const (N := fun _ => Gauge.realPart d) (K := K)
      fun _ _ => le_rfl).combination ((hJ.atEdge hcI).mul (isBoundedFamily_const
        (N := fun _ => Gauge.imagPart d) fun _ _ => le_rfl)) (u := fun _ => 1) (v := fun _ => 1)
        (fun _ _ => by simp) fun _ _ => by simp
    simp only [one_smul] at h
    exact h.mul (isBoundedFamily_const hC)
  have hX : IsBoundedFamily (fun τ => edgeField A (J τ)) K :=
    (hE 0 (Or.inl rfl)).combination (hE 1 (Or.inr rfl)) (u := fun s => 1 - s) (v := fun s => s)
      (fun s hs => abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      fun s hs => abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨c, hc⟩ := exists_bound_of_endLimits hA.contDiffOn hA.endLimit
  exact hX.combination ((hJ.mul hX).mul (isBoundedFamily_const hc)) (u := fun _ => 1 / 2)
    (v := fun _ => -(1 / 2)) (fun _ _ => by norm_num [abs_of_pos])
    fun _ _ => by norm_num [abs_of_pos]

/-- **Near a structure** of a family the field carries it to the others. -/
theorem eventually_carries (hJ : ∀ τ ∈ K, IsComplexField (J τ)) (hc : IsSupContinuous J K)
    (hτ₀ : τ₀ ∈ K) : ∀ᶠ τ in 𝓝[K] τ₀, Carries (carrier (J τ₀) (J τ)) (J τ₀) (J τ) := by
  have h₀ := hJ τ₀ hτ₀
  filter_upwards [(isBoundedFamily_carrier (isBoundedFamily_of_isComplexField hJ hc) h₀).1 τ₀ hτ₀
    (1 / 2) (by norm_num), self_mem_nhdsWithin] with τ hτ hτK
  refine ⟨contDiffOn_carrier h₀ (hJ τ hτK), fun p hp => ?_,
    fun p hp => mul_carrier (h₀.mul_self p hp) ((hJ τ hτK).mul_self p hp),
    fun p hp he v hv => ?_, endLimit_carrier h₀ (hJ τ hτK)⟩
  · have h := hτ p hp
    rw [carrier_self h₀ hp, norm_sub_rev] at h
    simpa using (Units.oneSub (1 - carrier (J τ₀) (J τ) p) (h.trans_lt (by norm_num))).isUnit
  · rwa [carrier_edge h₀ (hJ τ hτK) hp he, edgeChange_apply (h₀.isUnit_edgeMap p hp he) hv]

/-- **Maps along a family.** The first structure of a continuous family is carried to the others by
maps that vary continuously and are the identity at the start. -/
theorem exists_carries (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, IsComplexField (J τ))
    (hc : IsSupContinuous J (Icc 0 1)) :
    ∃ N : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsSupContinuous N (Icc 0 1) ∧
      (N 0 = fun _ => 1) ∧ ∀ τ ∈ Icc (0 : ℝ) 1, Carries (N τ) (J 0) (J τ) := by
  have hU : ∀ i : Icc (0 : ℝ) 1, ∃ U : Set ℝ, IsOpen U ∧ (i : ℝ) ∈ U ∧
      ∀ τ ∈ U ∩ Icc 0 1, Carries (carrier (J i) (J τ)) (J i) (J τ) := fun i =>
    mem_nhdsWithin.1 (eventually_carries hJ hc i.2)
  choose U hUo hiU hUs using hU
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one (α := ℝ)) (c := fun i => Subtype.val ⁻¹' U i)
    (fun i => (hUo i).preimage continuous_subtype_val) fun i _ => mem_iUnion.2 ⟨i, hiU i⟩
  suffices h : ∀ n, ∃ N : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsSupContinuous N (Icc 0 (t n : ℝ)) ∧ (N 0 = fun _ => 1) ∧
        ∀ τ ∈ Icc (0 : ℝ) (t n), Carries (N τ) (J 0) (J τ) by
    have := h m
    rwa [hm m le_rfl] at this
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ => 1, isSupContinuous_const _, rfl, fun τ hτ => ?_⟩
    rw [ht0] at hτ
    rw [le_antisymm hτ.2 hτ.1]
    exact Carries.one _
  | succ n ih =>
    obtain ⟨N, hN, hN0, hNJ⟩ := ih
    obtain ⟨i, hi⟩ := ht n
    have hab : (t n : ℝ) ≤ t (n + 1) := htm n.le_succ
    have ha : (t n : ℝ) ∈ Icc (0 : ℝ) 1 := (t n).2
    have hb : (t (n + 1) : ℝ) ≤ 1 := (t (n + 1)).2.2
    have hcar : ∀ τ ∈ Icc (t n : ℝ) (t (n + 1)), Carries (carrier (J i) (J τ)) (J i) (J τ) :=
      fun τ hτ => hUs i τ ⟨hi (a := ⟨τ, ha.1.trans hτ.1, hτ.2.trans hb⟩) hτ, ha.1.trans hτ.1,
        hτ.2.trans hb⟩
    have hT := hcar _ (left_mem_Icc.2 hab)
    have hNa := hNJ _ (right_mem_Icc.2 ha.1)
    set W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
      Ring.inverse (carrier (J i) (J (t n)) p) * N (t n) p
    have hW : Carries W (J 0) (J i) := hT.inverse.mul hNa
    obtain ⟨C, hC⟩ := exists_bound_of_endLimits hW.contDiffOn hW.endLimit
    classical
    refine ⟨fun τ p => if τ ≤ t n then N τ p else carrier (J i) (J τ) p * W p, ?_, ?_, ?_⟩
    · rw [← Icc_union_Icc_eq_Icc ha.1 hab]
      refine IsSupContinuous.union isClosed_Icc isClosed_Icc
        (hN.congr fun τ hτ p _ => if_pos hτ.2) ?_
      have hsub : Icc (t n : ℝ) (t (n + 1)) ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb
      refine ((isBoundedFamily_carrier (isBoundedFamily_of_isComplexField (fun τ hτ =>
        hJ τ (hsub hτ)) (hc.comp continuousOn_id hsub)) (hJ i i.2)).mul
          (isBoundedFamily_const hC)).1.congr fun τ hτ p hp => ?_
      by_cases h : τ ≤ t n
      · obtain rfl := le_antisymm h hτ.1
        simp only [le_refl, if_true, W]
        rw [← mul_assoc, Ring.mul_inverse_cancel _ (hT.isUnit p hp), one_mul]
      · exact if_neg h
    · funext p
      simp [ha.1, hN0]
    · intro τ hτ
      by_cases h : τ ≤ t n
      · simpa only [if_pos h] using hNJ τ ⟨hτ.1, h⟩
      · simpa only [if_neg h] using (hcar τ ⟨(lt_of_not_ge h).le, hτ.2⟩).mul hW

end FloerAnalysis.Orientation.ComplexFields
