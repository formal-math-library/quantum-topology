import Canon.Lemmas.ComparisonTheorems.QuantumAffine.TopPair
import Canon.Lemmas.QuantumAffine.LoopExistence.SeedExists
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors

/-!
# The brackets of modes of opposite degrees

Let `p` map an algebra `A` to one that receives the quantum loop algebra.  If `A` has a pair of top
vectors over those of the modes of degree `1` and `-1`, each in a subalgebra on which `p` is
injective, then the preimages of these modes in the two subalgebras have the brackets of the
quantum affine algebra with a central element `c`.

## Main statements

* `ComparisonTheorems.TopPair.mixed_brackets`.
-/

open Module QuantumGroup QuantumAffine QuantumGroup.QuantumAffine

namespace ComparisonTheorems

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {A A₀ : Type*} [Ring A] [Algebra ℂ A] [Ring A₀] [Algebra ℂ A₀]
  {p : A →ₐ[ℂ] A₀} {k : I → Aˣ}

section Injective

variable {k₀ : I → A₀ˣ} (hpk : ∀ i, Units.map (p : A →* A₀) (k i) = k₀ i) {P : Subalgebra ℂ A}
  (hinj : ∀ y ∈ P, p y = 0 → y = 0)
include hpk hinj

/-- The weight of an element of a subalgebra on which `p` is injective. -/
theorem mem_adWeight_of_map [Fintype I] {C : CartanDatum I} {v : I → ℂˣ}
    (hk : ∀ i, (k i : A) ∈ P) {μ : I → ℤ} {y : A} (hy : y ∈ P)
    (h : p y ∈ adWeight C v k₀ μ) : y ∈ adWeight C v k μ := by
  refine mem_adWeight.2 fun i => sub_eq_zero.1 (hinj _ (sub_mem (mul_mem (hk i) hy)
    (P.smul_mem (mul_mem hy (hk i)) _)) ?_)
  have hi : p (k i : A) = k₀ i := congrArg Units.val (hpk i)
  rw [map_sub, map_smul, map_mul, map_mul, hi, mem_adWeight.1 h i, sub_self]

/-- An element of such a subalgebra is raised from `Z` if its image is raised from that of `Z`. -/
theorem mem_span_foldr_of_map {e : I → A} {e₀ : I → A₀} (hpe : ∀ i, p (e i) = e₀ i)
    (he : ∀ i, e i ∈ P) (hk' : ∀ i, ((k i)⁻¹ : Aˣ).val ∈ P) {Z : A} (hZ : Z ∈ P) {y : A}
    (hy : y ∈ P) (h : ∀ S : Submodule ℂ A₀, (∀ i, ∀ z ∈ S, adRaise (e₀ i) (k₀ i) z ∈ S) →
      p Z ∈ S → p y ∈ S) :
    y ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (e i) (k i)) Z) := by
  set S := Submodule.span ℂ (Set.range fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z)
  have hSP : S ≤ Subalgebra.toSubmodule P := Submodule.span_le.2 <| by
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact hZ
    | cons i w ih =>
      change adRaise (e i) (k i) _ ∈ P
      rw [adRaise_apply]
      exact mul_mem (sub_mem (mul_mem (he i) ih) (mul_mem ih (he i))) (hk' i)
  have hS : ∀ i, ∀ z ∈ S.map p.toLinearMap, adRaise (e₀ i) (k₀ i) z ∈ S.map p.toLinearMap := by
    intro i z hz
    refine (?_ : (S.map p.toLinearMap).map (adRaise (e₀ i) (k₀ i)) ≤ S.map p.toLinearMap)
      (Submodule.mem_map_of_mem hz)
    rw [← Submodule.map_comp, Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨i :: w, rfl⟩, ?_⟩
    simp [adRaise_apply, hpe, ← hpk, ← map_inv]
  obtain ⟨z, hz, hzy⟩ := h _ hS (Submodule.mem_map_of_mem (Submodule.subset_span ⟨[], rfl⟩))
  rwa [← sub_eq_zero.1 (hinj _ (sub_mem (hSP hz) hy) (by rw [map_sub, sub_eq_zero]; exact hzy))]

end Injective

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {π : QuantumAffine C q →ₐ[ℂ] A₀} {e f : I → A} {c κ : Aˣ} {Z B : A}
  (h : TopPair C (qPow C q) k e f c κ C.highestRoot Z B) (hπ : π (cHalf C q 1) = 1)
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
  (hpe : ∀ i, p (e i) = π (x C q 1 i 0)) (hpf : ∀ i, p (f i) = π (x C q (-1) i 0))
  (hpk : ∀ i, Units.map (p : A →* A₀) (k i) = kImage π i) (hpc : p c = 1)
  (hpZ : p Z = π (eZero C q l j * kTheta C q l j 1))
  (hpB : p B = π (kTheta C q l j (-1) * fZero C q l j))
  (hne : ∀ i, ((k i : A) - ((k i)⁻¹ : Aˣ)) * ((c : A) - (c⁻¹ : Aˣ)) ≠ 0)
  {P N : Subalgebra ℂ A} (hP : ∀ y ∈ P, p y = 0 → y = 0) (hN : ∀ y ∈ N, p y = 0 → y = 0)
  (hZP : Z ∈ P) (hBN : B ∈ N) (he : ∀ i, e i ∈ P ⊓ N) (hf : ∀ i, f i ∈ P ⊓ N)
  (hk : ∀ i, (k i : A) ∈ P ⊓ N) (hk' : ∀ i, ((k i)⁻¹ : Aˣ).val ∈ P ⊓ N) (hκ : (κ : A) ∈ P ⊓ N)
  (hκ' : ((κ⁻¹ : Aˣ) : A) ∈ P ⊓ N)
  {X H Y G : I → A} (hX : ∀ i, X i ∈ P ∧ p (X i) = π (x C q (-1) i 1))
  (hH : ∀ i, H i ∈ P ∧ p (H i) = π (QuantumAffine.h C q i ⟨1, one_ne_zero⟩))
  (hY : ∀ i, Y i ∈ N ∧ p (Y i) = π (x C q 1 i (-1)))
  (hG : ∀ i, G i ∈ N ∧ p (G i) = π (QuantumAffine.h C q i ⟨-1, by decide⟩))
include h hπ hC hind hq hpath hpe hpf hpk hpc hpZ hpB hne hP hN hZP hBN he hf hk hk' hκ hκ' hX hH
  hY hG

/-- **The brackets of modes of opposite degrees.** -/
theorem TopPair.mixed_brackets :
    (∀ a i, (c : A) * ⁅H a, Y i⁆ = qInt (qPow C q a) (C.cartan a i) • e i) ∧
    (∀ a i, ((c⁻¹ : Aˣ) : A) * ⁅G a, X i⁆ = -(qInt (qPow C q a) (C.cartan a i) • f i)) ∧
    ∀ i, ⁅Y i, X i⁆ = ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (((c⁻¹ : Aˣ) : A) * k i - c * ((k i)⁻¹ : Aˣ)) := by
  obtain ⟨hZtop, -, -⟩ := top_lowering hπ hC hind hq hpath
  obtain ⟨hBtop, -, -⟩ := top_raising hπ hC hind hq hpath
  have hS : ∀ y ∈ P ⊓ N, p y = 0 → y = 0 := fun y hy => hP y hy.1
  have hpk' : ∀ i, Units.map (p : A →* A₀) (k i)⁻¹ = (kImage π i)⁻¹ := fun i => by
    rw [map_inv, hpk]
  -- the modes of degree one are raised from `Z`
  have hXS : ∀ i, X i ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (e i) (k i)) Z) := fun i =>
    mem_span_foldr_of_map hpk hP hpe (fun i => (he i).1) (fun i => (hk' i).1) hZP (hX i).1
      fun S hS hZS => by
        rw [(hX i).2]
        exact exists_preimage_lowering hπ hq hC hind hpath hS (by rwa [← hZtop, ← hpZ]) i
  have hYS : ∀ i, Y i ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (f i) (k i)⁻¹) B) := fun i =>
    mem_span_foldr_of_map hpk' hN hpf (fun i => (hf i).2) (fun i => by simpa using (hk i).2) hBN
      (hY i).1 fun S hS hBS => by
        rw [(hY i).2]
        exact exists_preimage_raising hπ hq hC hind hpath hS (by rwa [← hBtop, ← hpB]) i
  have hXw : ∀ i, X i ∈ adWeight C (qPow C q) k (-Pi.single i 1) := fun i =>
    mem_adWeight_of_map hpk hP (fun i => (hk i).1) (hX i).1 (by
      rw [(hX i).2]; simpa using map_x_mem_adWeight π (-1) i 1)
  have hYw : ∀ i, Y i ∈ adWeight C (qPow C q) k (Pi.single i 1) := fun i =>
    mem_adWeight_of_map hpk hN (fun i => (hk i).2) (hY i).1 (by
      rw [(hY i).2]; simpa using map_x_mem_adWeight π 1 i (-1))
  have hHX : ∀ i, H i = adRaise (e i) (k i) (X i) := fun i => sub_eq_zero.1 (hP _ (sub_mem (hH i).1
    (by rw [adRaise_apply]; exact mul_mem (sub_mem (mul_mem (he i).1 (hX i).1)
      (mul_mem (hX i).1 (he i).1)) (hk' i).1)) (by
        rw [map_sub, (hH i).2, adRaise_apply, map_mul, map_sub, map_mul, map_mul, hpe, (hX i).2,
          ← adRaise_lowering hπ hq, adRaise_apply, ← hpk, ← map_inv]
        exact sub_self _))
  have hGY : ∀ i, -G i = adRaise (f i) (k i)⁻¹ (Y i) := fun i => sub_eq_zero.1 (hN _ (sub_mem
    (neg_mem (hG i).1) (by
      rw [adRaise_apply, inv_inv]
      exact mul_mem (sub_mem (mul_mem (hf i).2 (hY i).1) (mul_mem (hY i).1 (hf i).2)) (hk i).2)) (by
        rw [map_sub, map_neg, (hG i).2, adRaise_apply, map_mul, map_sub, map_mul, map_mul, hpf,
          (hY i).2, ← adRaise_raising hπ hq, adRaise_apply, ← hpk, inv_inv, inv_inv]
        exact sub_self _))
  have hHS : ∀ i, H i ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (e i) (k i)) Z) := fun i =>
    hHX i ▸ adRaise_mem_span_foldr i (hXS i)
  have hGS : ∀ i, G i ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (f i) (k i)⁻¹) B) := fun i => by
    rw [← neg_neg (G i), hGY]
    exact neg_mem (adRaise_mem_span_foldr (k := fun i => (k i)⁻¹) i (hYS i))
  have hHw : ∀ i, H i ∈ adWeight C (qPow C q) k 0 := fun i => by
    simpa [hHX i] using h.triples.adRaise_mem i (hXw i)
  have hGw : ∀ i, G i ∈ adWeight C (qPow C q) k 0 := fun i =>
    mem_adWeight_of_map hpk hN (fun i => (hk i).2) (hG i).1 (mem_adWeight.2 fun a => by
      rw [(hG i).2, C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
        ← map_mul, ← map_mul, k_mul_h_comm])
  -- a bracket without the factor `c` is read off from its image
  have hread : ∀ {y w : A}, (c : A) * y ∈ P ⊓ N → w ∈ P ⊓ N → p y = p w → (c : A) * y = w :=
    fun hy hw hyw => sub_eq_zero.1 (hS _ (sub_mem hy hw) (by
      rw [map_sub, map_mul, hpc, one_mul, hyw, sub_self]))
  have hpos : ∀ i : I, ¬ (0 + Pi.single i 1 : I → ℤ) ≤ 0 := fun i hi => by simpa using hi i
  have hHY : ∀ a i, (c : A) * ⁅H a, Y i⁆ = qInt (qPow C q a) (C.cartan a i) • e i := fun a i => by
    refine hread (h.mul_lie_mem hq (fun i => he i) (fun i => hf i) (fun i => hk i)
      (fun i => hk' i) hκ hC (hHS a) (hHw a) (hYS i) (hYw i) (hpos i))
      (Subalgebra.smul_mem _ (he i) _) ?_
    rw [Ring.lie_def, map_sub, map_mul, map_mul, (hH a).2, (hY i).2, map_h_commutator_x hπ,
      map_smul, hpe]
    simp
  have hpc' : p ((c⁻¹ : Aˣ) : A) = 1 := by
    have h1 := congrArg p (Units.inv_mul c)
    rwa [map_mul, hpc, mul_one, map_one] at h1
  have hGX : ∀ a i, ((c⁻¹ : Aˣ) : A) * ⁅G a, X i⁆ =
      -(qInt (qPow C q a) (C.cartan a i) • f i) := fun a i => by
    refine sub_eq_zero.1 (hS _ (sub_mem (h.mirror.mul_lie_mem hq (fun i => hf i) (fun i => he i)
      (fun i => hk' i) (fun i => by simpa using hk i) hκ' hC (hGS a)
      (mem_adWeight_inv (μ := 0) (by simpa using hGw a)) (by simpa using hXS i)
      (mem_adWeight_inv (hXw i)) (hpos i)) (neg_mem (Subalgebra.smul_mem _ (hf i) _))) ?_)
    rw [map_sub, map_mul, hpc', one_mul, Ring.lie_def, map_sub, map_mul, map_mul, (hG a).2,
      (hX i).2, map_h_commutator_x hπ, map_neg, map_smul, hpf]
    simp [qInt_neg, inv_neg]
  refine ⟨hHY, hGX, fun i => ?_⟩
  set s := qInt (qPow C q i) (C.cartan i i) with hs
  have hs0 : s ≠ 0 := _root_.QuantumAffine.qInt_ne_zero (hq i) (by rw [C.cartan_diag]; norm_num)
  have hkH : Commute (k i : A) (H i) := by
    simpa [C.toWeight_zero, Commute, SemiconjBy] using mem_adWeight.1 (hHw i) i
  have hkG : Commute (k i : A) (G i) := by
    simpa [C.toWeight_zero, Commute, SemiconjBy] using mem_adWeight.1 (hGw i) i
  set b := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ with hb
  have hE : ⁅e i, f i⁆ = b • ((k i : A) - ((k i)⁻¹ : Aˣ)) := by
    rw [Ring.lie_def, h.triples.comm, if_pos rfl]
  have hlie : ∀ {u a b : A}, Commute u a → ⁅a, u * b⁆ = u * ⁅a, b⁆ := fun {u a b} hu => by
    rw [Ring.lie_def, ← mul_assoc, ← hu.eq, mul_assoc, mul_assoc u b a, ← mul_sub, Ring.lie_def]
  have hc : ∀ a, Commute ((c⁻¹ : Aˣ) : A) a := fun a => (h.central a).units_inv_left
  -- the brackets within the two halves
  have h1 : s • X i = -⁅H i, f i⁆ := by
    refine sub_eq_zero.1 (hP _ (sub_mem (P.smul_mem (hX i).1 _) (neg_mem (by
      rw [Ring.lie_def]
      exact sub_mem (mul_mem (hH i).1 (hf i).1) (mul_mem (hf i).1 (hH i).1)))) ?_)
    rw [map_sub, map_neg, map_smul, Ring.lie_def, map_sub, map_mul, map_mul, (hX i).2, (hH i).2,
      hpf, map_h_commutator_x hπ]
    simp [hs]
  have h2 : s • Y i = ⁅G i, e i⁆ := by
    refine sub_eq_zero.1 (hN _ (sub_mem (N.smul_mem (hY i).1 _) (by
      rw [Ring.lie_def]
      exact sub_mem (mul_mem (hG i).1 (he i).2) (mul_mem (he i).2 (hG i).1))) ?_)
    rw [map_sub, map_smul, Ring.lie_def, map_sub, map_mul, map_mul, (hY i).2, (hG i).2, hpe,
      map_h_commutator_x hπ]
    simp [hs, qInt_neg, inv_neg]
  have h3 : ⁅Y i, f i⁆ = ((k i)⁻¹ : Aˣ) * G i := by
    have h0 : (f i * Y i - Y i * f i) * (k i : A) = -G i := by
      rw [hGY, adRaise_apply, inv_inv]
    rw [← lie_skew, Ring.lie_def, ← Units.mul_inv_cancel_right (f i * Y i - Y i * f i) (k i), h0,
      neg_mul, neg_neg, hkG.units_inv_left.eq]
  have h4 : ⁅e i, X i⁆ = k i * H i := by
    rw [hkH.eq, hHX, adRaise_apply, Units.inv_mul_cancel_right, Ring.lie_def]
  -- the bracket of the two Cartan modes
  obtain ⟨t, ht⟩ := h.exists_lie_sub_mem hq (fun i => he i) (fun i => hf i) (fun i => hk i)
    (fun i => hk' i) hκ hC (hHS i) (hHw i) (hGS i) (hGw i) rfl rfl
  have hQ : ⁅H i, G i⁆ = t • ((c : A) - (c⁻¹ : Aˣ)) := by
    have h0 : (c : A) * (⁅H i, G i⁆ - t • (c : A)) = -(t • 1) := by
      refine hread ht (neg_mem (Subalgebra.smul_mem _ (one_mem _) _)) ?_
      rw [map_sub, Ring.lie_def, map_sub, map_mul, map_mul, (hH i).2, (hG i).2, map_smul, hpc,
        map_neg, map_smul, map_one, (commute_map_h hπ i i _ _).eq, sub_self, zero_sub]
    have h5 := congrArg (((c⁻¹ : Aˣ) : A) * ·) h0
    simp only [Units.inv_mul_cancel_left, mul_neg, mul_smul_comm, mul_one] at h5
    rw [smul_sub, sub_eq_add_neg, ← h5, add_sub_cancel]
  have hA : s • ⁅Y i, X i⁆ = s • (((c⁻¹ : Aˣ) : A) * ⁅e i, f i⁆) - ((k i)⁻¹ : Aˣ) * ⁅H i, G i⁆ := by
    have h5 : ⁅H i, Y i⁆ = ((c⁻¹ : Aˣ) : A) * (s • e i) := by
      rw [← hHY, Units.inv_mul_cancel_left]
    rw [← lie_smul, h1, lie_neg, leibniz_lie, h3, hlie hkH.units_inv_left, ← lie_skew (Y i), h5,
      neg_lie, ← lie_skew, hlie (hc _), lie_smul, ← lie_skew (f i)]
    simp only [mul_neg, smul_neg, mul_smul_comm]
    abel
  have hB : s • ⁅Y i, X i⁆ = s • ((c : A) * ⁅e i, f i⁆) - (k i : A) * ⁅H i, G i⁆ := by
    have h5 : ⁅G i, X i⁆ = (c : A) * -(s • f i) := by
      rw [← hGX, Units.mul_inv_cancel_left]
    rw [← smul_lie, h2, lie_lie, h4, hlie hkG, h5, hlie (h.central _), lie_neg, lie_smul,
      ← lie_skew (G i)]
    simp only [mul_neg, mul_smul_comm]
    abel
  have hts : t = s * b := by
    have h5 : (t - s * b) • (((k i : A) - ((k i)⁻¹ : Aˣ)) * ((c : A) - (c⁻¹ : Aˣ))) = 0 := by
      rw [hA, hQ, hE, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, (hc _).eq,
        (h.central _).eq] at hB
      simp only [sub_mul, mul_sub, smul_sub, sub_smul, smul_smul] at hB ⊢
      linear_combination (norm := module) hB
    exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right (hne i))
  refine smul_right_injective A hs0 ?_
  beta_reduce
  rw [hA, hQ, hE, hts, mul_smul_comm, mul_smul_comm, (h.central _).eq]
  simp only [sub_mul, mul_sub, smul_sub, smul_smul, (hc _).eq]
  module

end ComparisonTheorems
