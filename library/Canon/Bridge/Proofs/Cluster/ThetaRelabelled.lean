/-
Theta functions of relabelled seeds.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Relabelled
import Canon.Other.Proofs.QuantumGroup.Cluster.ThetaFunction

/-!
# Theta functions in relabelled seeds

A bijection of indices that carries the matrices of a seed to those of another carries the
products and logarithms of series, the factorisations, the scattering series and the theta series.
An algebra map of the skew fields that carries the variables carries the theta functions.

## Main results

* `Canon.QuantumSeed.HaveRelabelledMatrices.isThetaFunction`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed.HaveRelabelledMatrices

open Matrix Finset

variable {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
  {ex : Finset ι} {ex' : Finset ι'}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {k' : Type*} [CommRing k'] {v' : k'ˣ} {F' : Type*} [DivisionRing F'] [Algebra k' F']
  {e : ι ≃ ι'} {S : QuantumSeed v F ex} {S' : QuantumSeed v' F' ex'}
  (h : HaveRelabelledMatrices e S S')
include h

/-- Degrees add up as before. -/
lemma degreeEquiv_add (n n' : ex →₀ ℕ) :
    h.degreeEquiv (n + n') = h.degreeEquiv n + h.degreeEquiv n' := by
  ext; simp [degreeEquiv_apply]

/-- The unit series is relabelled. -/
lemma seriesOne_degreeEquiv (n : ex →₀ ℕ) :
    (seriesOne (h.degreeEquiv n) : RatFunc ℚ) = seriesOne n := by
  have hz : h.degreeEquiv n = 0 ↔ n = 0 :=
    ⟨fun H => h.degreeEquiv.injective (H.trans h.degreeEquiv_zero.symm),
      fun H => by rw [H, h.degreeEquiv_zero]⟩
  simp [seriesOne, hz]

/-- Products of series are relabelled. -/
lemma seriesMul_comp (f g : (ex' →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    seriesMul S'.B S'.Λ f g (h.degreeEquiv n) =
      seriesMul S.B S.Λ (f ∘ h.degreeEquiv) (g ∘ h.degreeEquiv) n := by
  classical
  symm
  refine Finset.sum_bij (fun p _ => (h.degreeEquiv p.1, h.degreeEquiv p.2)) (fun p hp => ?_)
    (fun p _ p' _ he => ?_) (fun r hr => ?_) fun p _ => ?_
  · simp only [mem_antidiagonal] at hp ⊢
    rw [← h.degreeEquiv_add, hp]
  · exact Prod.ext (h.degreeEquiv.injective (congrArg Prod.fst he))
      (h.degreeEquiv.injective (congrArg Prod.snd he))
  · refine ⟨(h.degreeEquiv.symm r.1, h.degreeEquiv.symm r.2), ?_, by simp⟩
    simp only [mem_antidiagonal] at hr ⊢
    exact h.degreeEquiv.injective (by simp [h.degreeEquiv_add, hr])
  · simp [h.seriesExponent_eq, h.seriesPairing_eq]

/-- Powers of series are relabelled. -/
lemma seriesPow_comp (f : (ex' →₀ ℕ) → RatFunc ℚ) (j : ℕ) (n : ex →₀ ℕ) :
    seriesPow S'.B S'.Λ f j (h.degreeEquiv n) = seriesPow S.B S.Λ (f ∘ h.degreeEquiv) j n := by
  induction j generalizing n with
  | zero => exact h.seriesOne_degreeEquiv n
  | succ j ih =>
    rw [seriesPow, h.seriesMul_comp]
    exact congrArg (seriesMul S.B S.Λ · _ n) (funext ih)

/-- Logarithms of series are relabelled. -/
lemma seriesLog_comp (f : (ex' →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    seriesLog S'.B S'.Λ f (h.degreeEquiv n) = seriesLog S.B S.Λ (f ∘ h.degreeEquiv) n := by
  have hsum : (∑ j, h.degreeEquiv n j) = ∑ j, n j :=
    ((e.subtypeEquiv fun j => (h.mem_iff j).symm).symm.sum_comp (fun j => n j))
  have hone : (f - seriesOne) ∘ h.degreeEquiv = f ∘ h.degreeEquiv - seriesOne := by
    funext m
    simp [h.seriesOne_degreeEquiv]
  simp only [seriesLog, hsum, h.seriesPow_comp, hone]

/-- The logarithm of the incoming walls is relabelled. -/
lemma incomingLog_degreeEquiv (n : ex →₀ ℕ) :
    incomingLog S'.B S'.Λ (h.degreeEquiv n) = incomingLog S.B S.Λ n := by
  classical
  symm
  refine Fintype.sum_equiv (e.subtypeEquiv fun j => (h.mem_iff j).symm) _ _ fun j => ?_
  set j' := (e.subtypeEquiv fun j => (h.mem_iff j).symm) j
  have hn : h.degreeEquiv n j' = n j := by simp [j', degreeEquiv_apply]
  have hcond : h.degreeEquiv n = Finsupp.single j' (n j) ↔ n = Finsupp.single j (n j) := by
    have hs : h.degreeEquiv (Finsupp.single j (n j)) = Finsupp.single j' (n j) := by
      ext l
      simp [j', degreeEquiv_apply, Finsupp.single_apply, Subtype.ext_iff, Equiv.eq_symm_apply]
    rw [← hs, h.degreeEquiv.apply_eq_iff_eq]
  have hd : (S'.Λ * S'.B) j' j' = (S.Λ * S.B) j j := by
    simp only [Matrix.mul_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact congrArg₂ (· * ·) (h.compatibilityMatrix_eq j l)
      (h.exchangeMatrix_eq l j ((h.mem_iff _).2 j.2))
  simp only [hn, hcond, hd]
  congr 1

/-- Factorisations are relabelled. -/
lemma isFactorizationAt {x : ι → ℤ} {g a b c : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsFactorizationAt S.B S.Λ x g a b c) :
    IsFactorizationAt S'.B S'.Λ (x ∘ e.symm) (g ∘ h.degreeEquiv.symm) (a ∘ h.degreeEquiv.symm)
      (b ∘ h.degreeEquiv.symm) (c ∘ h.degreeEquiv.symm) := by
  have h0 : h.degreeEquiv.symm 0 = 0 := by rw [Equiv.symm_apply_eq, h.degreeEquiv_zero]
  have hne : ∀ n, n ≠ 0 → h.degreeEquiv.symm n ≠ 0 := fun n hn H =>
    hn (h.degreeEquiv.symm.injective (H.trans h0.symm))
  have hp : ∀ n, seriesPairing S'.B S'.Λ n (x ∘ e.symm) =
      seriesPairing S.B S.Λ (h.degreeEquiv.symm n) x := fun n => by
    conv_lhs => rw [← h.degreeEquiv.apply_symm_apply n, h.seriesPairing_eq]
  refine ⟨by simp [h0, hf.left_zero], by simp [h0, hf.middle_zero], by simp [h0, hf.right_zero],
    fun n hn hn' => ?_, fun n hn hn' => ?_, fun n hn hn' => ?_, funext fun n => ?_⟩
  · rw [hp]; exact hf.left_neg _ (hne n hn) hn'
  · rw [hp]; exact hf.middle_eq _ (hne n hn) hn'
  · rw [hp]; exact hf.right_pos _ (hne n hn) hn'
  · obtain ⟨n, rfl⟩ := h.degreeEquiv.surjective n
    have hab : seriesMul S'.B S'.Λ (a ∘ h.degreeEquiv.symm) (b ∘ h.degreeEquiv.symm) ∘
        h.degreeEquiv = seriesMul S.B S.Λ a b := by
      funext m
      simp [h.seriesMul_comp, Function.comp_assoc]
    rw [h.seriesMul_comp, hab, Function.comp_apply, Equiv.symm_apply_apply, hf.eq_mul]
    simp [Function.comp_assoc]

/-- Scattering series are relabelled. -/
lemma isScatteringSeries {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsScatteringSeries S.B S.Λ g) :
    IsScatteringSeries S'.B S'.Λ (g ∘ h.degreeEquiv.symm) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [Function.comp_apply, ← h.degreeEquiv_zero, Equiv.symm_apply_apply]
    exact hg.1
  obtain ⟨n, rfl⟩ := h.degreeEquiv.surjective n
  obtain ⟨a, b, c, hf, hlog⟩ := hg.2 n fun h0 => hn (by rw [h0, h.degreeEquiv_zero])
  refine ⟨_, _, _, (by rw [h.seriesExponent_eq]; exact h.isFactorizationAt hf), ?_⟩
  rw [h.seriesLog_comp, h.incomingLog_degreeEquiv, ← hlog]
  simp [Function.comp_assoc]

/-- Theta series are relabelled. -/
lemma isThetaSeries {m : ι → ℤ} {P : (ex →₀ ℕ) → RatFunc ℚ} (hP : IsThetaSeries S.B S.Λ m P) :
    IsThetaSeries S'.B S'.Λ (m ∘ e.symm) (P ∘ h.degreeEquiv.symm) := by
  obtain ⟨g, hg, hu⟩ := hP
  refine ⟨_, h.isScatteringSeries hg, fun n => ?_⟩
  obtain ⟨n, rfl⟩ := h.degreeEquiv.surjective n
  obtain ⟨a, b, c, u, hf, heq, hone⟩ := hu n
  refine ⟨_, _, _, u ∘ h.degreeEquiv.symm, (by
    rw [h.seriesExponent_eq]; exact h.isFactorizationAt hf), funext fun l => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := h.degreeEquiv.surjective l
    have ht : seriesTwist S'.B S'.Λ (m ∘ e.symm) (a ∘ h.degreeEquiv.symm) ∘ h.degreeEquiv =
        seriesTwist S.B S.Λ m a := by
      funext i
      simp [seriesTwist, h.seriesPairing_eq]
    rw [h.seriesMul_comp, h.seriesMul_comp, ht]
    simpa [Function.comp_assoc] using congrFun heq l
  · rw [h.seriesOne_degreeEquiv, Function.comp_apply, Equiv.symm_apply_apply]
    exact hone

omit h in
/-- An algebra map that carries the variables carries the monomials. -/
theorem map_M {F' : Type*} [DivisionRing F'] [Algebra k F'] {S' : QuantumSeed v F' ex'}
    (h : HaveRelabelledMatrices e S S') (g : F →ₐ[k] F')
    (hM : ∀ j, S'.M (Pi.single (e j) 1) = g (S.M (Pi.single j 1))) (α : ι → ℤ) :
    g (S.M α) = S'.M (α ∘ e.symm) := by
  have add : ∀ a b, g (S.M a) = S'.M (a ∘ e.symm) → g (S.M b) = S'.M (b ∘ e.symm) →
      g (S.M (a + b)) = S'.M ((a + b) ∘ e.symm) := fun a b ha hb => by
    rw [show (a + b) ∘ e.symm = a ∘ e.symm + b ∘ e.symm from rfl, M_add, M_add, h.pairing_eq,
      map_smul, map_mul, ha, hb]
  rw [pi_eq_sum_univ' α]
  refine Finset.sum_induction _ (fun a => g (S.M a) = S'.M (a ∘ e.symm)) add ?_ fun j _ => ?_
  · rw [show (0 : ι → ℤ) ∘ e.symm = 0 from rfl, M_zero, M_zero, map_one]
  · show g (S.M (α j • Pi.single j 1)) = S'.M _
    rw [show (α j • Pi.single j 1) ∘ e.symm = α j • ((Pi.single j 1 : ι → ℤ) ∘ e.symm) from rfl,
      single_comp_symm, M_zsmul, M_zsmul, hM, map_zpow₀]

omit h in
/-- An algebra map that carries the variables carries the theta functions. -/
theorem isThetaFunction {F' : Type*} [DivisionRing F'] [Algebra k F'] {S' : QuantumSeed v F' ex'}
    (h : HaveRelabelledMatrices e S S') (g : F →ₐ[k] F')
    (hM : ∀ j, S'.M (Pi.single (e j) 1) = g (S.M (Pi.single j 1))) {m : ι → ℤ} {θ : F}
    (hθ : S.IsThetaFunction m θ) : S'.IsThetaFunction (m ∘ e.symm) (g θ) := by
  classical
  obtain ⟨s, P, hs, hP, rfl⟩ := hθ
  refine ⟨s.map h.degreeEquiv.toEmbedding, P ∘ h.degreeEquiv.symm, fun n hn => hs _ fun hn' =>
    hn (Finset.mem_map.2 ⟨_, hn', Equiv.apply_symm_apply _ _⟩), h.isThetaSeries hP, ?_⟩
  rw [Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Equiv.toEmbedding_apply, Function.comp_apply, Equiv.symm_apply_apply,
    h.seriesExponent_eq, map_smul, map_mul, h.map_M g hM]

end Canon.QuantumSeed.HaveRelabelledMatrices

end
