/-
A differential with exact associated graded has a filtered contraction of degree one.
-/
import Canon.Lemmas.FloerAnalysis.HS.EntryProjection
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Filtered contractions

For a complex on finitely many generators with integer levels whose associated graded is exact,
a contraction of the associated graded, corrected by a geometric series, contracts the complex
without raising levels; its entries of degree one then do the same.

## Main results

* `FloerAnalysis.HS.exists_contraction`: an exact differential on a vector space is contractible.
* `FloerAnalysis.HS.exists_filtered_contraction`: the filtered contraction of degree one.
-/

noncomputable section

namespace FloerAnalysis.HS

/-- An endomorphism whose kernel lies in its range has a homotopy from the identity to zero, if
it squares to zero. -/
theorem exists_contraction {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (D : V →ₗ[𝕜] V) (hsq : D ∘ₗ D = 0) (hex : LinearMap.ker D ≤ LinearMap.range D) :
    ∃ K : V →ₗ[𝕜] V, D ∘ₗ K + K ∘ₗ D = LinearMap.id := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    D.range_rangeRestrict
  have hDs : ∀ w : LinearMap.range D, D (s w) = w := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hs w)
  have hD2 : ∀ v, D (D v) = 0 := fun v => LinearMap.congr_fun hsq v
  let p : V →ₗ[𝕜] V := LinearMap.id - s ∘ₗ D.rangeRestrict
  have hp : ∀ v, p v ∈ LinearMap.range D := fun v => hex <| by
    simp [p, hDs]
  refine ⟨s ∘ₗ p.codRestrict (LinearMap.range D) hp, LinearMap.ext fun v => ?_⟩
  have h1 : p (D v) = D v := by
    have h0 : D.rangeRestrict (D v) = 0 := Subtype.ext (hD2 v)
    simp [p, h0]
  have h2 : s (p.codRestrict (LinearMap.range D) hp (D v)) = s (D.rangeRestrict v) :=
    congrArg s (Subtype.ext h1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hDs, h2]
  simp [p]

/-- In a ring, the geometric series of `1 - (D k + k D)` corrects `k` to a contraction for `D`,
when `D` squares to zero and that element is nilpotent. -/
theorem contraction_mul_geomSum {A : Type*} [Ring A] (D k : A) (hDD : D * D = 0) (M : ℕ)
    (hM : (1 - (D * k + k * D)) ^ M = 0) :
    D * (k * ∑ i ∈ Finset.range M, (1 - (D * k + k * D)) ^ i) +
      k * (∑ i ∈ Finset.range M, (1 - (D * k + k * D)) ^ i) * D = 1 := by
  have e1 : D * (D * k) = 0 := by rw [← mul_assoc, hDD, zero_mul]
  have e2 : k * D * D = 0 := by rw [mul_assoc, hDD, mul_zero]
  have hcomm : Commute D (1 - (D * k + k * D)) := by
    refine (Commute.one_right D).sub_right ?_
    rw [commute_iff_eq, mul_add, add_mul, e1, e2, zero_add, add_zero, mul_assoc]
  have hS : Commute D (∑ i ∈ Finset.range M, (1 - (D * k + k * D)) ^ i) :=
    Commute.sum_right _ _ _ fun i _ => hcomm.pow_right i
  rw [mul_assoc k _ D, ← hS.eq, ← mul_assoc, ← mul_assoc, ← add_mul]
  have h := mul_neg_geom_sum (1 - (D * k + k * D)) M
  rwa [sub_sub_cancel, hM, sub_zero] at h

variable {H : Type*} {L : H → ℤ}

/-- A map lowers levels by at least `a` when its entries that are not zero do. -/
def LowersBy (L : H → ℤ) (a : ℤ) (F : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)) : Prop :=
  ∀ x, ∀ y ∈ (F (Finsupp.single x 1)).support, L y + a ≤ L x

/-- The shifts of two maps add in their composite. -/
theorem LowersBy.comp {a b : ℤ} {F K : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    (hK : LowersBy L b K) (hF : LowersBy L a F) : LowersBy L (a + b) (K ∘ₗ F) := by
  intro x z hz
  obtain ⟨y, hy, hyz⟩ := exists_of_mem_support_comp hz
  have := hF x y hy
  have := hK y z hyz
  omega

/-- A sum of maps lowers as little as they do. -/
theorem LowersBy.add {a : ℤ} {F K : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    (hF : LowersBy L a F) (hK : LowersBy L a K) : LowersBy L a (F + K) := fun x y hy =>
  (mem_support_add hy).elim (hF x y) (hK x y)

/-- Powers of a lowering map lower more. -/
theorem LowersBy.pow {a : ℤ} {F : Module.End (ZMod 2) (H →₀ ZMod 2)} (hF : LowersBy L a F) :
    ∀ n : ℕ, LowersBy L (n * a) (F ^ n)
  | 0 => fun x y hy => by
    classical
    rw [pow_zero, Module.End.one_apply, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hy
    simp [hy]
  | n + 1 => by
    rw [pow_succ', show ((n + 1 : ℕ) : ℤ) * a = n * a + a by push_cast; ring]
    exact hF.comp (LowersBy.pow hF n)

open scoped Classical in
/-- **Filtered contraction.**  A complex with finitely many generators whose associated graded is
exact has a contraction that does not raise levels and raises the degree by one. -/
theorem exists_filtered_contraction [Finite H] {D : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    {deg : H → H → ℤ → Prop} (hD : IsRelativelyGradedComplex D deg L)
    (hex : LinearMap.ker (sameLevel L L D) ≤ LinearMap.range (sameLevel L L D)) :
    ∃ K : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2), D ∘ₗ K + K ∘ₗ D = LinearMap.id ∧
      ∀ x, ∀ y ∈ (K (Finsupp.single x 1)).support, deg y x 1 ∧ L y ≤ L x := by
  have := Fintype.ofFinite H
  have hlev := hD.level_le_of_mem_support
  have hsq : sameLevel L L D ∘ₗ sameLevel L L D = 0 := by
    rw [← sameLevel_comp hlev hlev, hD.d_comp_d]
    exact projEntries_eq_self fun x y h => absurd rfl h
  obtain ⟨k, hk⟩ := exists_contraction _ hsq hex
  set k0 := sameLevel L L k
  have hk0 : LowersBy L 0 k0 := fun x y hy => by
    rw [add_zero]
    exact (of_projEntries_ne_zero (Finsupp.mem_support_iff.1 hy)).1.le
  have hD0 : ∀ x, ∀ y ∈ (sameLevel L L D (Finsupp.single x 1)).support, L y = L x :=
    fun x y hy => (of_projEntries_ne_zero (Finsupp.mem_support_iff.1 hy)).1
  have hDlow : LowersBy L 0 D := fun x y hy => by simpa using hlev x y hy
  have hgr : sameLevel L L (D ∘ₗ k0 + k0 ∘ₗ D) = LinearMap.id := by
    rw [sameLevel, projEntries_add]
    show sameLevel L L (D ∘ₗ k0) + sameLevel L L (k0 ∘ₗ D) = _
    rw [sameLevel_comp (fun x y hy => by simpa using hk0 x y hy) hlev,
      sameLevel_comp hlev (fun x y hy => by simpa using hk0 x y hy),
      show sameLevel L L k0 = k0 from projEntries_eq_self fun x y h => (of_projEntries_ne_zero h).1]
    have h1 : sameLevel L L (sameLevel L L D ∘ₗ k) = sameLevel L L D ∘ₗ k0 :=
      projEntries_comp_right (fun y z h x => by
        show L z = L x ↔ L y = L x
        rw [(of_projEntries_ne_zero h).1]) k
    have h2 : sameLevel L L (k ∘ₗ sameLevel L L D) = k0 ∘ₗ sameLevel L L D :=
      projEntries_comp_left (fun x y h z => by
        show L z = L x ↔ L z = L y
        rw [(of_projEntries_ne_zero h).1]) k
    rw [← h1, ← h2, sameLevel, sameLevel, sameLevel, ← projEntries_add, hk]
    exact sameLevel_id L
  set N : Module.End (ZMod 2) (H →₀ ZMod 2) := LinearMap.id - (D ∘ₗ k0 + k0 ∘ₗ D)
  have hN : LowersBy L 1 N := fun x y hy => by
    have hz : sameLevel L L N = 0 := by
      rw [sameLevel, projEntries_sub]
      show sameLevel L L LinearMap.id - sameLevel L L (D ∘ₗ k0 + k0 ∘ₗ D) = 0
      rw [sameLevel_id, hgr]
      exact sub_self (LinearMap.id : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2))
    have hne : L y ≠ L x := fun e => Finsupp.mem_support_iff.1 hy <| by
      have h0 := DFunLike.congr_fun (LinearMap.congr_fun hz (Finsupp.single x 1)) y
      rwa [projEntries_apply, if_pos e] at h0
    have hle : LowersBy L 0 N := by
      have hid : LowersBy L 0 (LinearMap.id : (H →₀ ZMod 2) →ₗ[ZMod 2] _) := fun u v hv => by
        rw [LinearMap.id_apply, Finsupp.support_single _ one_ne_zero,
          Finset.mem_singleton] at hv
        simp [hv]
      have hsum : LowersBy L 0 (D ∘ₗ k0 + k0 ∘ₗ D) := by
        refine LowersBy.add ?_ ?_
        · simpa using hDlow.comp hk0
        · simpa using hk0.comp hDlow
      have : N = LinearMap.id + (D ∘ₗ k0 + k0 ∘ₗ D) := by
        refine Counts.ext_entries fun u v => ?_
        simp only [N, LinearMap.sub_apply, LinearMap.add_apply, Finsupp.sub_apply,
          Finsupp.add_apply, CharTwo.sub_eq_add]
      exact this ▸ hid.add hsum
    have := hle x y hy
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x y, L x < L y + M := by
    refine ⟨(Finset.univ.sup fun p : H × H => (L p.1 - L p.2).toNat) + 1, fun x y => ?_⟩
    have := Finset.le_sup (f := fun p : H × H => (L p.1 - L p.2).toNat) (Finset.mem_univ (x, y))
    dsimp only at this
    omega
  have hNM : N ^ M = 0 := by
    refine Counts.ext_entries fun x y => ?_
    by_contra h
    have := LowersBy.pow hN M x y (Finsupp.mem_support_iff.2 (by simpa using h))
    have := hM x y
    omega
  set Sm : Module.End (ZMod 2) (H →₀ ZMod 2) := ∑ i ∈ Finset.range M, N ^ i
  have hSlow : LowersBy L 0 Sm := fun x y hy => by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.range M, (N ^ i) (Finsupp.single x 1) y ≠ 0 := by
      refine Finset.exists_ne_zero_of_sum_ne_zero ?_
      simpa [Sm, LinearMap.sum_apply] using Finsupp.mem_support_iff.1 hy
    have := LowersBy.pow hN i x y (Finsupp.mem_support_iff.2 hi)
    omega
  set K : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2) := k0 ∘ₗ Sm
  have hK' : D ∘ₗ K + K ∘ₗ D = LinearMap.id :=
    contraction_mul_geomSum (A := Module.End (ZMod 2) (H →₀ ZMod 2)) D k0 hD.d_comp_d M hNM
  refine ⟨projEntries (fun x y => deg y x 1) K, ?_, fun x y hy => ?_⟩
  · have hl : projEntries (fun x z => deg z x 0) (K ∘ₗ D) =
        projEntries (fun y z => deg z y 1) K ∘ₗ D :=
      projEntries_comp_left (fun x y h z => by
        have hxy := hD.deg_of_mem_support x y (Finsupp.mem_support_iff.2 h)
        refine ⟨fun hzx => by simpa using hD.deg_add z x y 0 1 hzx hxy, fun hzy => ?_⟩
        simpa using hD.deg_add z y x 1 (-1) hzy (hD.deg_symm x y 1 hxy)) K
    have hr : projEntries (fun x z => deg z x 0) (D ∘ₗ K) =
        D ∘ₗ projEntries (fun x y => deg y x 1) K :=
      projEntries_comp_right (fun y z h x => by
        have hyz := hD.deg_of_mem_support y z (Finsupp.mem_support_iff.2 h)
        refine ⟨fun hzx => by simpa using hD.deg_add y z x 1 0 hyz hzx, fun hyx => ?_⟩
        simpa using hD.deg_add z y x (-1) 1 (hD.deg_symm y z 1 hyz) hyx) K
    rw [← hl, ← hr, ← projEntries_add, hK']
    refine projEntries_eq_self fun x y h => ?_
    rw [LinearMap.id_apply] at h
    obtain rfl : y = x := by_contra fun hne => h (Finsupp.single_eq_of_ne hne)
    exact hD.deg_self y
  · obtain ⟨h1, h2⟩ := of_projEntries_ne_zero (Finsupp.mem_support_iff.1 hy)
    refine ⟨h1, ?_⟩
    have := (hk0.comp hSlow) x y (Finsupp.mem_support_iff.2 h2)
    omega

end FloerAnalysis.HS
