import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulRegular
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration

/-!
# Koszul complexes with dual derivations

Let `x₁, …, xₘ` generate an ideal `I` of a Noetherian `ℚ`-algebra `R` and let `δ₁, …, δₘ` be
derivations with `δᵢ xⱼ = δᵢⱼ` modulo `I`, which extend to a finite module with Koszul operators
`cᵢ`, `wᵢ`. Then `H = ∑ wᵢ δᵢ` satisfies `d H + H d = s + q` on the part of degree `q` in `Iˢ`,
modulo `Iˢ⁺¹`, so cycles of positive degree are boundaries modulo every power of `I`. As `I` kills
homology, the Artin–Rees lemma makes them boundaries.

## Main results

* `DerivedGeometry.KoszulOperators.exists_d_eq_of_dual`: such cycles are boundaries.
-/

namespace DerivedGeometry.KoszulOperators

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] {m : ℕ} {x : Fin m → R}

section Euler

variable (δ : Fin m → Derivation ℤ R R)

/-- The derivation `∑ xᵢ δᵢ` obeys the Leibniz rule. -/
theorem sum_mul_dual_leibniz (a b : R) :
    ∑ i, x i * δ i (a * b) = a * (∑ i, x i * δ i b) + (∑ i, x i * δ i a) * b := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(δ i).leibniz]
  simp only [smul_eq_mul]
  ring

/-- The derivation `∑ xᵢ δᵢ` is the identity on the ideal of the `xᵢ`, modulo its square. -/
theorem sum_mul_dual_sub_mem
    (hδ : ∀ i j, δ i (x j) - (if i = j then 1 else 0) ∈ Ideal.span (Set.range x)) {p : R}
    (hp : p ∈ Ideal.span (Set.range x)) :
    (∑ i, x i * δ i p) - p ∈ Ideal.span (Set.range x) * Ideal.span (Set.range x) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    have h : (∑ i, x i * δ i (x j)) - x j =
        ∑ i, x i * (δ i (x j) - if i = j then 1 else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [h]
    exact sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (hδ i j)
  | zero => simp
  | add p q _ _ ihp ihq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    exact add_mem ihp ihq
  | smul a p hp ih =>
    have hsum : (∑ i, x i * δ i a) ∈ Ideal.span (Set.range x) :=
      sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [smul_eq_mul, sum_mul_dual_leibniz, add_sub_right_comm, ← mul_sub]
    exact add_mem (Ideal.mul_mem_left _ a ih) (Ideal.mul_mem_mul hsum hp)

/-- The derivation `∑ xᵢ δᵢ` is multiplication by `s` on `Iˢ`, modulo `Iˢ⁺¹`. -/
theorem sum_mul_dual_sub_mem_pow
    (hδ : ∀ i j, δ i (x j) - (if i = j then 1 else 0) ∈ Ideal.span (Set.range x)) (s : ℕ)
    {r : R} (hr : r ∈ Ideal.span (Set.range x) ^ s) :
    (∑ i, x i * δ i r) - (s : R) * r ∈ Ideal.span (Set.range x) ^ (s + 1) := by
  induction s generalizing r with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_one]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  | succ s ih =>
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) fun a b iha ihb => ?_
    · have h : (∑ i, x i * δ i (a * b)) - ((s + 1 : ℕ) : R) * (a * b) =
          a * ((∑ i, x i * δ i b) - b) + ((∑ i, x i * δ i a) - (s : R) * a) * b := by
        rw [sum_mul_dual_leibniz, Nat.cast_succ]
        ring
      rw [h]
      refine add_mem ?_ ?_
      · have h' := Ideal.mul_mem_mul ha (sum_mul_dual_sub_mem δ hδ hb)
        rwa [← mul_assoc, ← pow_succ, ← pow_succ] at h'
      · have h' := Ideal.mul_mem_mul (ih ha) hb
        rwa [← pow_succ] at h'
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm]
      exact add_mem iha ihb

end Euler

variable [Algebra ℚ R] [IsNoetherianRing R] [Module.Finite R E]

/-- **Koszul complexes with dual derivations.** A cycle of positive degree is a boundary. -/
theorem exists_d_eq_of_dual (K : KoszulOperators E m (1 : R))
    (δ : Fin m → Derivation ℤ R R)
    (hδ : ∀ i j, δ i (x j) - (if i = j then 1 else 0) ∈ Ideal.span (Set.range x))
    (θ : Fin m → E →+ E) (hθ : ∀ i r v, θ i (r • v) = δ i r • v + r • θ i v)
    (hθc : ∀ i j v, θ i (K.c j v) = K.c j (θ i v))
    (deg : ℕ → Submodule R E) (hdθ : ∀ i q v, v ∈ deg q → θ i v ∈ deg q)
    (hdw : ∀ i q v, v ∈ deg q → K.w i v ∈ deg (q + 1))
    (hdd : ∀ q v, v ∈ deg (q + 1) → K.d x m v ∈ deg q)
    (heuler : ∀ q v, v ∈ deg q → ∑ i, K.w i (K.c i v) = (q : R) • v)
    {q : ℕ} (hq : 1 ≤ q) {z : E} (hz : z ∈ deg q) (hdz : K.d x m z = 0) :
    ∃ v ∈ deg (q + 1), K.d x m v = z := by
  set Z : Submodule R E := LinearMap.ker (K.d x m) ⊓ deg q
  set Bd : Submodule R E := (deg (q + 1)).map (K.d x m)
  have hdx : ∀ v, K.d x m v = ∑ i, x i • K.c i v := fun v => by
    rw [d_apply]
    simp
  have hBd : ∀ v ∈ deg (q + 1), K.d x m v ∈ Z := fun v hv =>
    ⟨K.d_d x m v, hdd q v hv⟩
  have step : ∀ s, ∀ v ∈ Z, v ∈ Ideal.span (Set.range x) ^ s • (⊤ : Submodule R E) →
      ∃ b ∈ Bd, v - b ∈ Ideal.span (Set.range x) ^ (s + 1) • (⊤ : Submodule R E) := by
    intro s v hv hvs
    have hG : ∀ u ∈ Ideal.span (Set.range x) ^ s • (⊤ : Submodule R E),
        (∑ i, x i • θ i u) - (s : R) • u ∈
          Ideal.span (Set.range x) ^ (s + 1) • (⊤ : Submodule R E) := by
      intro u hu
      induction hu using Submodule.smul_induction_on' with
      | smul r hr y _ =>
        have h : (∑ i, x i • θ i (r • y)) - (s : R) • r • y =
            ((∑ i, x i * δ i r) - (s : R) * r) • y + r • ∑ i, x i • θ i y := by
          simp only [hθ, smul_add, Finset.sum_add_distrib, sub_smul, Finset.sum_smul, smul_smul,
            Finset.smul_sum, mul_comm r (x _)]
          abel
        rw [h]
        refine add_mem (Submodule.smul_mem_smul (sum_mul_dual_sub_mem_pow δ hδ s hr) trivial) ?_
        rw [Finset.smul_sum]
        refine sum_mem fun i _ => ?_
        rw [smul_smul, pow_succ]
        exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr (Ideal.subset_span ⟨i, rfl⟩)) trivial
      | add u u' _ _ ih ih' =>
        simp only [map_add, smul_add, Finset.sum_add_distrib]
        rw [add_sub_add_comm]
        exact add_mem ih ih'
    have hwc : ∀ i j, K.w i (K.c j v) ∈
        Ideal.span (Set.range x) ^ s • (⊤ : Submodule R E) := fun i j =>
      Submodule.smul_top_le_comap_smul_top (Ideal.span (Set.range x) ^ s) (K.w i * K.c j) hvs
    set h := ∑ i, K.w i (θ i v) with hh_def
    have hh : h ∈ deg (q + 1) := sum_mem fun i _ => hdw i q _ (hdθ i q v hv.2)
    have hdh : K.d x m h = (∑ i, x i • θ i v) + ∑ i, ∑ j, δ i (x j) • K.w i (K.c j v) := by
      rw [hh_def, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h₁ := K.d_w_of_lt x (m := m) i.2 (θ i v)
      have h₂ : θ i (K.d x m v) = (∑ j, δ i (x j) • K.c j v) + K.d x m (θ i v) := by
        simp only [hdx, map_sum, hθ, hθc, Finset.sum_add_distrib]
      rw [LinearMap.mem_ker.1 hv.1, map_zero] at h₂
      rw [mul_one, eq_neg_of_add_eq_zero_right h₂.symm, map_neg, map_sum] at h₁
      rw [← h₁, add_assoc]
      simp only [map_smul, neg_add_cancel, add_zero]
    have hcong : K.d x m h - ((s + q : ℕ) : R) • v ∈
        Ideal.span (Set.range x) ^ (s + 1) • (⊤ : Submodule R E) := by
      have he : K.d x m h - ((s + q : ℕ) : R) • v = ((∑ i, x i • θ i v) - (s : R) • v) +
          ∑ i, ∑ j, (δ i (x j) - if i = j then 1 else 0) • K.w i (K.c j v) := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [hdh, heuler q v hv.2, Nat.cast_add, add_smul]
        abel
      rw [he]
      refine add_mem (hG v hvs) (sum_mem fun i _ => sum_mem fun j _ => ?_)
      rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul (hδ i j) (hwc i j)
    obtain ⟨c, hc⟩ : IsUnit ((s + q : ℕ) : R) := by
      rw [← map_natCast (algebraMap ℚ R)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))).map _
    refine ⟨(↑c⁻¹ : R) • K.d x m h, Submodule.smul_mem _ _ ⟨h, hh, rfl⟩, ?_⟩
    have he : v - (↑c⁻¹ : R) • K.d x m h =
        -((↑c⁻¹ : R) • (K.d x m h - ((s + q : ℕ) : R) • v)) := by
      rw [smul_sub, ← hc, smul_smul, Units.inv_mul, one_smul, neg_sub]
    rw [he]
    exact neg_mem (Submodule.smul_mem _ _ hcong)
  have all : ∀ s, ∃ b ∈ Bd, z - b ∈ Ideal.span (Set.range x) ^ s • (⊤ : Submodule R E) ⊓ Z := by
    intro s
    induction s with
    | zero => exact ⟨0, zero_mem _, by simpa [Z] using And.intro hdz hz⟩
    | succ s ih =>
      obtain ⟨b, hb, hs, hbZ⟩ := ih
      obtain ⟨b', hb', hs'⟩ := step s _ hbZ hs
      refine ⟨b + b', add_mem hb hb', ?_, ?_⟩
      · rwa [← sub_sub]
      · obtain ⟨u, hu, rfl⟩ := hb'
        rw [← sub_sub]
        exact sub_mem hbZ (hBd u hu)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span (Set.range x)) Z
  obtain ⟨b, hb, hmem⟩ := all (n + 1)
  rw [hn (n + 1) n.le_succ, Nat.add_sub_cancel_left, pow_one] at hmem
  have hI : Ideal.span (Set.range x) • Z ≤ Bd := by
    rw [Submodule.smul_le]
    intro r hr u hu
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨j, rfl⟩ := hr
      have h₁ := K.d_w_of_lt x (m := m) j.2 u
      rw [LinearMap.mem_ker.1 hu.1, map_zero, add_zero, mul_one] at h₁
      exact ⟨K.w j u, hdw j q u hu.2, h₁⟩
    | zero => rw [zero_smul]; exact zero_mem _
    | add r r' _ _ ih ih' => rw [add_smul]; exact add_mem ih ih'
    | smul a r _ ih => rw [smul_assoc]; exact Submodule.smul_mem _ a ih
  have hzB := add_mem (hI (Submodule.smul_mono le_rfl inf_le_right hmem)) hb
  rw [sub_add_cancel] at hzB
  exact hzB

end DerivedGeometry.KoszulOperators
