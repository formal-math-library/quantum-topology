/-
Coderivations of two families of insertions: their composite.
-/
import Canon.Lemmas.FieldTheory.BV.BracketCalculus
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation
import Canon.Lemmas.FieldTheory.BV.Insertion.Separate

/-!
# The commutator of two coderivations of insertions

With sums over all permutations the composite of the coderivations of two families splits by the
place where the value of the inner insertion goes: into the arguments of the outer one, which
gives the coderivation of the composite family, or beside them, which gives two insertions in
separate places.  The latter cancel in the graded commutator, so this is again a coderivation.

## Main definitions

* `BVTheory.compositeFamily`: the family of one insertion after another in its arguments.

## Main results

* `BVTheory.double_term`: the split.
* `BVTheory.coderivation_commutator`: the commutator.
-/

open scoped Manifold ContDiff Topology Nat
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

/-- The family of an operator of `P` after one of `Q` in its arguments, summed over shuffles. -/
def compositeFamily (P Q : (k : ℕ) → MultiOp E k) (q : ℕ) : MultiOp E q :=
  fun s => ∑ p : antidiagonal q, ∑ π ∈ shuffles p.1.1 p.1.2, P (1 + p.1.2)
    (applyFirst (Q p.1.1) (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s)))

/-- The sum over all permutations of an operator of `P` after one of `Q` in its arguments. -/
def nestedSum (P Q : (k : ℕ) → MultiOp E k) (O : Jet E) (k a b : ℕ) (w : Kernel E m) : ℝ :=
  if h : k + a + b = m then
    ∑ π : Equiv.Perm (Fin (k + a + b)),
      O (1 + b) (applyFirst (fun s => P (1 + a) (applyFirst (Q k) s))
        (reindex π (castKernel h.symm w)))
  else 0

/-- The sum over all permutations of two operators in separate places. -/
def separateSum (P Q : (k : ℕ) → MultiOp E k) (O : Jet E) (k a c : ℕ) (w : Kernel E m) : ℝ :=
  if h : k + a + c = m then
    ∑ π : Equiv.Perm (Fin (k + a + c)),
      O (1 + (1 + c)) (separateArray (Q k) (P a) (reindex π (castKernel h.symm w)))
  else 0

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {U : Set M} {d e f : ℤ}
  {P Q : (k : ℕ) → MultiOp E k} (hP : ∀ k, IsInsertion e (P k)) (hQ : ∀ k, IsInsertion f (Q k))
include hP hQ

/-- **The composite split by the place of the inner insertion.** -/
theorem double_term {O : Jet E} (hO : IsClassicalObservable U d O) {a b : ℕ}
    (hk : k + l = m) (hab : a + b = 1 + l) {w : Kernel E m} (hw : IsSmoothKernel w) :
    ∑ π : Equiv.Perm (Fin (k + l)),
        coderivationSum P O a b (applyFirst (Q k) (reindex π (castKernel hk.symm w))) =
      (l ! : ℝ) * ((a : ℝ) * nestedSum P Q O k (a - 1) b w +
        (b : ℝ) * separateSum P Q O k a (b - 1) w) := by
  subst hk
  simp only [coderivationSum, dif_pos hab, castKernel_rfl]
  rw [Finset.sum_comm]
  set p₀ : Fin (a + b) := Fin.cast hab.symm (Fin.castAdd l 0)
  let J : Equiv.Perm (Fin (a + b)) → ℝ := fun ρ => ∑ π : Equiv.Perm (Fin (k + l)),
    O (1 + b) (applyFirst (P a)
      (reindex ρ (castKernel hab.symm (applyFirst (Q k) (reindex π w)))))
  have hBk := hQ k
  have hsm : ∀ π, IsSmoothKernel (castKernel hab.symm (applyFirst (Q k) (reindex π w))) :=
    fun π => (hBk.isSmoothKernel_applyFirst (hw.reindex π)).castKernel _
  -- invariance under the permutations of the other places of the inner insertion
  have hR : ∀ ρ τ, J (ρ * (finCongr hab.symm).permCongr (blockPerm 1 τ)) = J ρ := fun ρ τ => by
    simp only [J]
    rw [← sum_perm_mul_left (blockPerm 1 τ) fun π => O (1 + b) (applyFirst (P a)
      (reindex ρ (castKernel hab.symm (applyFirst (Q k) (reindex π w)))))]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← reindex_reindex ρ, reindex_castKernel hab.symm (blockPerm 1 τ),
      ← hBk.applyFirst_reindex 1 τ (hw.reindex π), reindex_reindex]
  -- and of the two blocks of the outer one
  have hL : ∀ σ τ ρ, J (blockPerm σ τ * ρ) = J ρ := fun σ τ ρ =>
    Finset.sum_congr rfl fun π _ => by
      rw [← reindex_reindex, hO.apply_applyFirst_blockPerm hP σ τ ((hsm π).reindex ρ)]
  have hfix : ∀ θ : Equiv.Perm (Fin (a + b)), θ p₀ = p₀ →
      ∃ τ, θ = (finCongr hab.symm).permCongr (blockPerm 1 τ) := by
    intro θ hθ
    obtain ⟨τ, hτ⟩ := exists_blockPerm_of_apply_eq_self
      (θ := (finCongr hab).permCongr θ) (by
        show Fin.cast hab (θ p₀) = _
        rw [hθ]
        rfl)
    exact ⟨τ, by rw [← hτ]; ext i; simp [Equiv.permCongr_apply]⟩
  have hclass : ∀ ρ, J ρ = if (ρ p₀ : ℕ) < a then nestedSum P Q O k (a - 1) b w
      else separateSum P Q O k a (b - 1) w := by
    intro ρ
    split_ifs with hj
    · obtain ⟨a, rfl⟩ : ∃ a', a = 1 + a' := ⟨a - 1, by omega⟩
      obtain rfl : l = a + b := by omega
      rw [show 1 + a - 1 = a by omega]
      have hρ : ρ p₀ = Fin.castAdd b ⟨ρ p₀, hj⟩ := rfl
      obtain ⟨τ, hτ⟩ := hfix (blockPerm (Equiv.swap ⟨ρ p₀, hj⟩ (Fin.castAdd a 0)) 1 * ρ) (by
        rw [Equiv.Perm.mul_apply]
        refine (congrArg _ hρ).trans ?_
        rw [blockPerm_castAdd, Equiv.swap_apply_left]
        rfl)
      rw [← hL (Equiv.swap ⟨ρ p₀, hj⟩ (Fin.castAdd a 0)) 1 ρ, hτ, ← one_mul
        ((finCongr hab.symm).permCongr (blockPerm 1 τ)), hR, nestedSum,
        dif_pos (show k + a + b = k + (a + b) by omega)]
      simp only [J, reindex_one]
      rw [sum_perm_cast (Nat.add_assoc k a b)]
      refine Finset.sum_congr rfl fun π _ => congrArg (O (1 + b)) ?_
      rw [← applyFirst_applyFirst, ← reindex_castKernel (Nat.add_assoc k a b)]
      rfl
    · obtain ⟨c, rfl⟩ : ∃ c, b = 1 + c := ⟨b - 1, by
        have := (ρ p₀).2
        omega⟩
      obtain rfl : l = a + c := by omega
      rw [show 1 + c - 1 = c by omega]
      have hlt : (ρ p₀ : ℕ) - a < 1 + c := by
        have := (ρ p₀).2
        omega
      set g := blockPerm (1 : Equiv.Perm (Fin a))
        (Equiv.swap (⟨(ρ p₀ : ℕ) - a, hlt⟩ : Fin (1 + c)) (Fin.castAdd c 0))
      obtain ⟨τ, hτ⟩ := hfix ((frontFlip a c)⁻¹ * (g * ρ)) (by
        have e : g (ρ p₀) = frontFlip a c p₀ := by
          rw [show ρ p₀ = Fin.natAdd a ⟨(ρ p₀ : ℕ) - a, hlt⟩ from
            Fin.ext (by simp only [Fin.val_natAdd]; omega), blockPerm_natAdd,
            Equiv.swap_apply_left]
          exact (frontFlip_apply_zero a c).symm
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e]
        simp)
      rw [inv_mul_eq_iff_eq_mul] at hτ
      rw [← hL 1 _ ρ, hτ, hR, separateSum,
        dif_pos (show k + a + c = k + (a + c) by omega)]
      simp only [J]
      rw [sum_perm_cast (Nat.add_assoc k a c)]
      refine Finset.sum_congr rfl fun π _ => congrArg (O (1 + (1 + c))) ?_
      rw [separateArray, ← reindex_castKernel (Nat.add_assoc k a c)]
      rfl
  have h := sum_perm_apply_side (rfl : a + b = a + b) p₀ (nestedSum P Q O k (a - 1) b w)
    (separateSum P Q O k a (b - 1) w)
  rw [← Finset.sum_congr rfl fun ρ _ => hclass ρ] at h
  refine mul_left_cancel₀ (show ((a + b : ℕ) : ℝ) ≠ 0 from Nat.cast_ne_zero.2 (by omega)) ?_
  rw [h, hab, Nat.add_comm 1 l, Nat.factorial_succ, Nat.cast_mul]
  ring

/-- **Two insertions in separate places are exchanged** at the sign of their degrees. -/
theorem separateSum_swap {O : Jet E} (hO : IsClassicalObservable U d O) (k a c : ℕ)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    separateSum Q P O a k c w = (-1 : ℝ) ^ (f * e) * separateSum P Q O k a c w := by
  by_cases h : k + a + c = m
  swap
  · rw [separateSum, dif_neg (by omega), separateSum, dif_neg h, mul_zero]
  subst h
  rw [separateSum, dif_pos (show a + k + c = k + a + c by omega), separateSum, dif_pos rfl,
    sum_perm_cast (show k + a + c = a + k + c by omega)]
  rw [Finset.mul_sum]
  simp only [castKernel_rfl, reindex_castKernel (show k + a + c = a + k + c by omega)]
  rw [← sum_perm_mul_left (1 : Equiv.Perm (Fin (k + a + c)))]
  have hd := hO.isDistribution (1 + (1 + c))
  have hcp := (hO.hasCompactSupportIn (1 + (1 + c))).isCompact_distSupport
  let g : Equiv.Perm (Fin (a + k + c)) := blockPerm (flipPerm k a) 1
  have hg : ∀ π : Equiv.Perm (Fin (k + a + c)),
      reindex g (castKernel (show k + a + c = a + k + c by omega) (reindex π w)) =
        castKernel (show k + a + c = a + k + c by omega)
          (reindex ((finCongr (show a + k + c = k + a + c by omega)).permCongr g * π) w) :=
    fun π => by
      rw [← reindex_reindex,
        ← reindex_castKernel (show k + a + c = a + k + c by omega)
          ((finCongr (show a + k + c = k + a + c by omega)).permCongr g) (reindex π w)]
      congr 1
  rw [← sum_perm_mul_left ((finCongr (show a + k + c = k + a + c by omega)).permCongr g)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [one_mul, ← hg, (hQ k).separateArray_flip (hP a) (hw.reindex π)]
  have hX := (hQ k).isSmoothKernel_separateArray (hP a) (hw.reindex π)
  rw [hd.map_smul _ _ ((isAdmissible_iff hcp).2 (hX.reindex _)),
    (hO.isSymmetric (1 + (1 + c))).apply_reindex hd hcp _ hX]

omit hP hQ in
/-- Twists pass two insertions in a row. -/
theorem coderivationSum_degreeTwist (hP : ∀ k, IsInsertion e (P k))
    (hQ : ∀ k, IsInsertion f (Q k)) {O : Jet E} (hO : IsClassicalObservable U d O)
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w) (π : Equiv.Perm (Fin (k + l))) (a b : ℕ) :
    coderivationSum P O a b (degreeTwist e (applyFirst (Q k) (reindex π (degreeTwist f w)))) =
      (-1 : ℝ) ^ (e * f) *
        coderivationSum P O a b (applyFirst (Q k) (reindex π (degreeTwist (e + f) w))) := by
  rw [(hQ k).degreeTwist_applyFirst e ((hw.degreeTwist f).reindex π), degreeTwist_reindex,
    degreeTwist_degreeTwist]
  unfold coderivationSum
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hX : IsSmoothKernel (castKernel h.symm
        (applyFirst (Q k) (reindex π (degreeTwist (e + f) w)))) :=
      ((hQ k).isSmoothKernel_applyFirst ((hw.degreeTwist _).reindex π)).castKernel _
    rw [show reindex ρ (castKernel h.symm ((-1 : ℝ) ^ (e * f) •
        applyFirst (Q k) (reindex π (degreeTwist (e + f) w)))) = (-1 : ℝ) ^ (e * f) •
          reindex ρ (castKernel h.symm (applyFirst (Q k) (reindex π (degreeTwist (e + f) w)))) from
        funext fun x => funext fun α => by simp [reindex, castKernel, mul_left_comm],
      (hP a).applyFirst_smul _ (hX.reindex ρ)]
    exact (hO.isDistribution _).map_smul _ _
      ((isAdmissible_iff (hO.hasCompactSupportIn _).isCompact_distSupport).2
        ((hP a).isSmoothKernel_applyFirst (hX.reindex ρ)))
  · simp

/-- **The composite of two coderivations**, split by the place of the inner insertion. -/
theorem coderivation_coderivation
    (hPU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    {O : Jet E} (hO : IsClassicalObservable U d O) {w : Kernel E m} (hw : IsSmoothKernel w) :
    coderivation f Q (coderivation e P O) m w = (-1 : ℝ) ^ (e * f) *
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1,
        ((q.1 ! * q.2 ! * p.2 ! : ℕ) : ℝ)⁻¹ *
          (nestedSum P Q O q.1 q.2 p.2 (degreeTwist (e + f) w) +
            separateSum P Q O q.1 q.2 p.2 (degreeTwist (e + f) w)) := by
  set W := degreeTwist (e + f) w with hW
  have hWs : IsSmoothKernel W := hw.degreeTwist _
  rw [coderivation_eq_sum_perm hQ (coderivation_mem hP hPU hO) hw, ← sum_antidiagonal_regroup m
    fun i j o => ((i ! * j ! * o ! : ℕ) : ℝ)⁻¹ *
      (nestedSum P Q O i j o W + separateSum P Q O i j o W), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨k, l⟩ := p
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hp
  simp only [coderivationSum, dif_pos, castKernel_rfl]
  rw [Finset.sum_congr rfl fun π _ => coderivation_eq_sum_perm hP hO
      ((hQ k).isSmoothKernel_applyFirst ((hw.degreeTwist f).reindex π)), Finset.sum_comm]
  simp only [coderivationSum_degreeTwist hP hQ hO hw, ← hW, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun q hq => show _ = ((q.1 ! * q.2 ! : ℕ) : ℝ)⁻¹ *
      ((-1 : ℝ) ^ (e * f) * ((l ! : ℝ) * ((q.1 : ℝ) * nestedSum P Q O k (q.1 - 1) q.2 W +
        (q.2 : ℝ) * separateSum P Q O k q.1 (q.2 - 1) W))) by
    rw [← double_term hP hQ hO rfl (Finset.mem_antidiagonal.mp hq) hWs, castKernel_rfl]]
  rw [Finset.mul_sum, show 1 + l = l + 1 from Nat.add_comm 1 l]
  have hl : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
  have hsplit : ∀ q : ℕ × ℕ, ((k ! * l ! : ℕ) : ℝ)⁻¹ * (((q.1 ! * q.2 ! : ℕ) : ℝ)⁻¹ *
      ((-1 : ℝ) ^ (e * f) * ((l ! : ℝ) * ((q.1 : ℝ) * nestedSum P Q O k (q.1 - 1) q.2 W +
        (q.2 : ℝ) * separateSum P Q O k q.1 (q.2 - 1) W)))) =
      (-1 : ℝ) ^ (e * f) *
          (((k ! * q.1 ! * q.2 ! : ℕ) : ℝ)⁻¹ * (q.1 : ℝ) * nestedSum P Q O k (q.1 - 1) q.2 W) +
        (-1 : ℝ) ^ (e * f) *
          (((k ! * q.1 ! * q.2 ! : ℕ) : ℝ)⁻¹ * (q.2 : ℝ) *
            separateSum P Q O k q.1 (q.2 - 1) W) := fun q => by
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun q _ => hsplit q, Finset.sum_add_distrib]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The composite family in the first places of a smooth array is a smooth array. -/
theorem isSmoothKernel_applyFirst_compositeFamily {q b : ℕ} {v : Kernel E (q + b)}
    (hv : IsSmoothKernel v) : IsSmoothKernel (applyFirst (compositeFamily P Q q) v) := by
  have e : applyFirst (compositeFamily P Q q) v = ∑ p : antidiagonal q,
      ∑ π ∈ shuffles p.1.1 p.1.2, applyFirst (fun s => P (1 + p.1.2) (applyFirst (Q p.1.1)
        (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s)))) v := by
    funext y γ
    simp only [compositeFamily, Finset.sum_apply, applyFirst_eq]
  rw [e]
  refine isSmoothKernel_sum _ fun p _ => isSmoothKernel_sum _ fun π _ => ?_
  obtain ⟨⟨k, a⟩, hp⟩ := p
  obtain rfl : k + a = q := Finset.mem_antidiagonal.mp hp
  simp only [castKernel_rfl]
  rw [applyFirst_comp_reindex π fun s => P (1 + a) (applyFirst (Q k) s), ← applyFirst_applyFirst]
  exact (hP (1 + a)).isSmoothKernel_applyFirst
    (((hQ k).isSmoothKernel_applyFirst ((hv.reindex _).castKernel _)).castKernel _)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The sum over all permutations of a term of the composite family.** -/
theorem coderivationSum_compositeFamily {O : Jet E} (hO : IsClassicalObservable U d O) {q b : ℕ}
    (hqb : q + b = m) {w : Kernel E m} (hw : IsSmoothKernel w) :
    ((q ! * b ! : ℕ) : ℝ)⁻¹ * coderivationSum (compositeFamily P Q) O q b w =
      ∑ p ∈ antidiagonal q, ((p.1 ! * p.2 ! * b ! : ℕ) : ℝ)⁻¹ * nestedSum P Q O p.1 p.2 b w := by
  classical
  subst hqb
  have hc := (hO.hasCompactSupportIn (1 + b)).isCompact_distSupport
  have hd := hO.isDistribution (1 + b)
  have key : ∀ p : antidiagonal q,
      (∑ θ : Equiv.Perm (Fin (q + b)), O (1 + b) (applyFirst (fun s => ∑ π ∈ shuffles p.1.1 p.1.2,
        P (1 + p.1.2) (applyFirst (Q p.1.1) (reindex π
          (castKernel (Finset.mem_antidiagonal.mp p.2).symm s)))) (reindex θ w))) =
      ((shuffles p.1.1 p.1.2).card : ℝ) * nestedSum P Q O p.1.1 p.1.2 b w ∧
      ∀ θ, IsSmoothKernel (applyFirst (fun s => ∑ π ∈ shuffles p.1.1 p.1.2, P (1 + p.1.2)
        (applyFirst (Q p.1.1) (reindex π
          (castKernel (Finset.mem_antidiagonal.mp p.2).symm s)))) (reindex θ w)) := by
    rintro ⟨⟨k, a⟩, hp⟩
    obtain rfl : k + a = q := Finset.mem_antidiagonal.mp hp
    simp only [castKernel_rfl]
    let C : MultiOp E (k + a) := fun s => P (1 + a) (applyFirst (Q k) s)
    have hsum : ∀ v : Kernel E (k + a + b),
        applyFirst (fun s => ∑ π ∈ shuffles k a, P (1 + a) (applyFirst (Q k) (reindex π s))) v =
          ∑ π ∈ shuffles k a, applyFirst C (reindex (blockPerm π 1) v) := fun v => by
      funext y γ
      simp only [← applyFirst_comp_reindex _ C, Finset.sum_apply, applyFirst_eq, C]
    have hC : ∀ {v : Kernel E (k + a + b)}, IsSmoothKernel v →
        IsSmoothKernel (applyFirst C v) := fun hv => by
      show IsSmoothKernel (applyFirst (fun s => P (1 + a) (applyFirst (Q k) s)) _)
      rw [← applyFirst_applyFirst]
      exact (hP (1 + a)).isSmoothKernel_applyFirst
        (((hQ k).isSmoothKernel_applyFirst (hv.castKernel _)).castKernel _)
    refine ⟨?_, fun θ => by
      rw [hsum]
      exact isSmoothKernel_sum _ fun π _ => hC ((hw.reindex θ).reindex _)⟩
    calc ∑ θ : Equiv.Perm (Fin (k + a + b)), O (1 + b) (applyFirst (fun s => ∑ π ∈ shuffles k a,
          P (1 + a) (applyFirst (Q k) (reindex π s))) (reindex θ w))
        = ∑ θ : Equiv.Perm (Fin (k + a + b)), ∑ π ∈ shuffles k a,
            O (1 + b) (applyFirst C (reindex (blockPerm π 1 * θ) w)) :=
          Finset.sum_congr rfl fun θ _ => by
            rw [hsum, hd.map_sum hc _ fun π _ => hC ((hw.reindex θ).reindex _)]
            simp only [reindex_reindex]
      _ = ∑ π ∈ shuffles k a, nestedSum P Q O k a b w := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [sum_perm_mul_left (blockPerm π 1) fun θ => O (1 + b) (applyFirst C (reindex θ w)),
            nestedSum, dif_pos rfl]
          rfl
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS : coderivationSum (compositeFamily P Q) O q b w =
      ∑ p ∈ antidiagonal q, ((shuffles p.1 p.2).card : ℝ) * nestedSum P Q O p.1 p.2 b w := by
    rw [coderivationSum, dif_pos rfl, ← Finset.sum_coe_sort (antidiagonal q),
      ← Finset.sum_congr rfl fun p _ => (key p).1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← hd.map_sum hc _ fun p _ => (key p).2 θ, castKernel_rfl]
    refine congrArg (O (1 + b)) ?_
    funext y γ
    simp only [compositeFamily, Finset.sum_apply, applyFirst_eq]
  rw [hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨x, y⟩ := p
  obtain rfl : x + y = q := Finset.mem_antidiagonal.mp hp
  have h := sum_perm_eq_smul_sum_shuffles (k := x) (l := y) (fun _ => (1 : ℕ)) fun _ _ _ => rfl
  have h' : (x + y) ! = x ! * y ! * (shuffles x y).card := by
    simpa [Fintype.card_perm] using h
  have hc0 : ((shuffles x y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 =>
    Nat.factorial_ne_zero (x + y) (by rw [h', h0, Nat.mul_zero])
  rw [h']
  push_cast
  field_simp

/-- **The graded commutator of two coderivations** is the coderivation of any insertions equal to
the commutator of the composite families on smooth arrays. -/
theorem coderivation_commutator
    (hPU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    (hQU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (Q k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    {R : (k : ℕ) → MultiOp E k} (hR : ∀ k, IsInsertion (e + f) (R k))
    (h : ∀ q v, IsSmoothKernel v →
      R q v = (-1 : ℝ) ^ (e * f) • compositeFamily P Q q v - compositeFamily Q P q v)
    {O : Jet E} (hO : IsClassicalObservable U d O) :
    coderivation f Q (coderivation e P O) - (-1 : ℝ) ^ (e * f) •
      coderivation e P (coderivation f Q O) = coderivation (e + f) R O := by
  funext m w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  rw [coderivation_coderivation hP hQ hPU hO hw, coderivation_coderivation hQ hP hQU hO hw,
    coderivation_eq_sum_perm hR hO hw, add_comm f e, mul_comm f e, ← mul_assoc,
    neg_one_zpow_mul_self, one_mul]
  set W := degreeTwist (e + f) w
  have hWs : IsSmoothKernel W := hw.degreeTwist _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨q, b⟩ := p
  obtain rfl : q + b = m := Finset.mem_antidiagonal.mp hp
  have hR' : coderivationSum R O q b W = (-1 : ℝ) ^ (e * f) *
      coderivationSum (compositeFamily P Q) O q b W -
        coderivationSum (compositeFamily Q P) O q b W := by
    simp only [coderivationSum, dif_pos, castKernel_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hd := hO.isDistribution (1 + b)
    have hc := (hO.hasCompactSupportIn (1 + b)).isCompact_distSupport
    have h1 := isSmoothKernel_applyFirst_compositeFamily hP hQ (hWs.reindex π)
    have h2 := isSmoothKernel_applyFirst_compositeFamily hQ hP (hWs.reindex π)
    rw [show applyFirst (R q) (reindex π W) = (-1 : ℝ) ^ (e * f) •
        applyFirst (compositeFamily P Q q) (reindex π W) +
          (-1 : ℝ) • applyFirst (compositeFamily Q P q) (reindex π W) from
      funext fun y => funext fun γ => by
        simp only [applyFirst_eq, h q _ ((hWs.reindex π).firstSlice _ _), Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg],
      hd.map_add _ _ ((isAdmissible_iff hc).2 (h1.const_smul _))
        ((isAdmissible_iff hc).2 (h2.const_smul _)),
      hd.map_smul _ _ ((isAdmissible_iff hc).2 h1), hd.map_smul _ _ ((isAdmissible_iff hc).2 h2)]
    ring
  rw [hR', mul_sub, mul_left_comm, coderivationSum_compositeFamily hP hQ hO rfl hWs,
    coderivationSum_compositeFamily hQ hP hO rfl hWs]
  have hsw := Finset.Nat.sum_antidiagonal_swap (n := q) (f := fun r =>
    ((r.1 ! * r.2 ! * b ! : ℕ) : ℝ)⁻¹ * separateSum Q P O r.1 r.2 b W)
  simp only [Prod.fst_swap, Prod.snd_swap] at hsw
  simp only [mul_add, Finset.sum_add_distrib]
  have hS : ∑ r ∈ antidiagonal q, ((r.1 ! * r.2 ! * b ! : ℕ) : ℝ)⁻¹ *
      separateSum Q P O r.1 r.2 b W = (-1 : ℝ) ^ (e * f) *
        ∑ r ∈ antidiagonal q, ((r.1 ! * r.2 ! * b ! : ℕ) : ℝ)⁻¹ *
          separateSum P Q O r.1 r.2 b W := by
    rw [← hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [separateSum_swap hP hQ hO r.1 r.2 b hWs, mul_comm f e, Nat.mul_comm (r.2 !) (r.1 !)]
    ring
  rw [hS]
  ring

end BVTheory
