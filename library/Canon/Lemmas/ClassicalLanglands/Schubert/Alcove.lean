/-
Maximal roots and the induction principle for alcoves of an affine Weyl group.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Saturation
import Mathlib.Tactic.LinearCombination

/-!
# Walls of the fundamental alcove

For a based root pairing over `ℤ`, the affine functions are `x ↦ root' i x + H n`, for a fixed
scale `H`.  The fundamental alcove is bounded by the simple roots and by the maximal roots at
height `H`; the reflections in these walls bring every point off the hyperplanes into it.

## Main results

* `RootPairing.Base.exists_isMaximalRoot_ge`: some maximal root dominates a given root.
* `RootPairing.Base.pairing_le_one`: a maximal coroot pairs to `0` or `1` with the other positive
  roots.
* `RootPairing.Base.alcove_induction`: induction over the points off the hyperplanes, from the
  fundamental alcove by reflections in its walls.
-/

open Module (IsReflexive)

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The sums of simple roots. -/
def rootCone : AddSubmonoid M := b.flip.corootCone

/-- A root is maximal when no other root exceeds it by a sum of simple roots. -/
def IsMaximalRoot (θ : ι) : Prop := ∀ k, P.root k - P.root θ ∈ b.rootCone → k = θ

/-- A coweight off all the hyperplanes where a root takes a multiple of `H`. -/
def IsAlcovePoint (_b : P.Base) (H : ℤ) (z : N) : Prop := ∀ i n, H * n + P.root' i z ≠ 0

variable [Finite ι] [P.IsReduced]

/-- The root of a positive index is a sum of simple roots. -/
theorem root_mem_rootCone {i : ι} (h : b.IsPos i) : P.root i ∈ b.rootCone := by
  have : IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : IsAddTorsionFree M := .of_isTorsionFree ℤ M
  have : IsAddTorsionFree N := .of_isTorsionFree ℤ N
  exact b.flip.coroot_mem_corootCone_of_isPos (b.flip_isPos h)

omit [Finite ι] [P.IsReduced] in
/-- A sum of simple roots pairs non-negatively with a dominant coweight. -/
theorem toLinearMap_nonneg {x : N} (hx : b.IsDominantCoweight x) {v : M} (hv : v ∈ b.rootCone) :
    0 ≤ P.toLinearMap v x := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v h => obtain ⟨j, hj, rfl⟩ := h; exact hx j hj
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_nonneg hu hv

omit [Finite ι] [P.IsReduced] in
/-- The sum of the positive coroots separates the sums of simple roots from zero. -/
theorem eq_zero_of_pairing_eq_zero {v : M} (hv : v ∈ b.rootCone) {r : N}
    (hr : ∀ j ∈ b.support, 0 < P.root' j r) (h : P.toLinearMap v r = 0) : v = 0 := by
  obtain ⟨c, hc⟩ := b.flip.mem_corootCone_iff.1 hv
  have h' : ∑ i : b.support, (c i : ℤ) * P.root' i r = 0 := by
    rw [← h, ← hc, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, LinearMap.smul_apply]
    exact (nsmul_eq_mul _ _).symm
  rw [← hc]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Int.natCast_nonneg (c i)) (hr i.1 i.2).le).1 h' i (Finset.mem_univ _)
  have : c i = 0 := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (hr i.1 i.2).ne'
  simp [this]

/-- Some maximal root exceeds a given root by a sum of simple roots. -/
theorem exists_isMaximalRoot_ge (m : ι) :
    ∃ θ, b.IsMaximalRoot θ ∧ P.root θ - P.root m ∈ b.rootCone := by
  classical
  have := Fintype.ofFinite ι
  set r : N := ∑ᶠ k ∈ {k | b.IsPos k}, P.coroot k with hr
  let S := Finset.univ.filter fun k => P.root k - P.root m ∈ b.rootCone
  obtain ⟨θ, hθ, hmax⟩ := S.exists_max_image (fun k => P.root' k r) ⟨m, by simp [S, zero_mem]⟩
  have hθ' := (Finset.mem_filter.1 hθ).2
  refine ⟨θ, fun k hk => ?_, hθ'⟩
  have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    simpa using add_mem hk hθ'⟩
  have hle : P.root' k r ≤ P.root' θ r := hmax k hkS
  have hdom : b.IsDominantCoweight r := fun j hj => by
    rw [hr, b.root'_finsum_coroot_isPos hj]; norm_num
  have h0 := b.toLinearMap_nonneg hdom hk
  have heq : P.toLinearMap (P.root k - P.root θ) r = 0 := by
    rw [map_sub, LinearMap.sub_apply] at h0 ⊢
    change P.root' k r - P.root' θ r = 0
    change 0 ≤ P.root' k r - P.root' θ r at h0
    omega
  exact P.root.injective (sub_eq_zero.1 (b.eq_zero_of_pairing_eq_zero hk
    (fun j hj => by rw [hr, b.root'_finsum_coroot_isPos hj]; norm_num) heq))

/-- A maximal root is positive. -/
theorem IsMaximalRoot.isPos {θ : ι} (h : b.IsMaximalRoot θ) : b.IsPos θ := by
  let := P.indexNeg
  refine (IsPos.or_neg b θ).resolve_right fun hn => ?_
  have hmem := add_mem (b.root_mem_rootCone hn) (b.root_mem_rootCone hn)
  rw [indexNeg_neg] at hmem hn
  have hθ : P.root (P.reflectionPerm θ θ) - P.root θ ∈ b.rootCone := by
    simpa [sub_eq_add_neg] using hmem
  exact (IsPos.neg_iff_not b θ).1 hn (by rwa [h _ hθ] at hn)

/-- The coroot of a maximal root is dominant. -/
theorem IsMaximalRoot.isDominant_coroot {θ : ι} (h : b.IsMaximalRoot θ) :
    b.IsDominantCoweight (P.coroot θ) := by
  intro j hj
  by_contra hneg
  rw [root'_coroot_eq_pairing, not_le] at hneg
  have hneg' : P.pairingIn ℤ j θ < 0 := by
    have := P.algebraMap_pairingIn ℤ j θ
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    omega
  have hne : P.root j ≠ -P.root θ := by
    intro he
    rw [root_eq_neg_iff] at he
    let := P.indexNeg
    exact (IsPos.neg_iff_not b θ).1 (by rw [indexNeg_neg, ← he]; exact b.isPos_of_mem_support hj)
      h.isPos
  obtain ⟨k, hk⟩ := P.root_add_root_mem_of_pairingIn_neg hneg' hne
  have hkθ : k = θ := h k (by
    rw [hk, add_sub_cancel_right]; exact b.root_mem_rootCone (b.isPos_of_mem_support hj))
  rw [hkθ] at hk
  exact P.ne_zero j (left_eq_add.1 (hk.trans (add_comm _ _)))

/-- A maximal coroot pairs to `0` or `1` with every other positive root. -/
theorem pairing_le_one {θ β : ι} (h : b.IsMaximalRoot θ) (hβ : b.IsPos β) (hne : β ≠ θ) :
    0 ≤ P.pairing β θ ∧ P.pairing β θ ≤ 1 := by
  refine ⟨by simpa using b.root'_nonneg_of_isPos h.isDominant_coroot hβ, ?_⟩
  by_contra h2
  have : IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : IsAddTorsionFree M := .of_isTorsionFree ℤ M
  have hli : LinearIndependent ℤ ![P.root θ, P.root β] := by
    refine IsReduced.linearIndependent P hne.symm fun he => ?_
    rw [root_eq_neg_iff] at he
    let := P.indexNeg
    exact (IsPos.neg_iff_not b β).1 (by rw [indexNeg_neg, ← he]; exact h.isPos) hβ
  have hbot : 2 ≤ P.chainBotCoeff θ β := by
    have := chainBotCoeff_sub_chainTopCoeff hli
    have := P.algebraMap_pairingIn ℤ β θ
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    omega
  obtain ⟨k, hk⟩ := (root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).2
    (show 1 ≤ P.chainBotCoeff θ β by omega)
  obtain ⟨l, hl⟩ := (root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).2 hbot
  rw [one_nsmul] at hk
  let := P.indexNeg
  rcases IsPos.or_neg b k with hp | hn
  · refine hne (h β ?_)
    rw [← hk]
    exact b.root_mem_rootCone hp
  · have hl' : P.root (-l) - P.root θ = P.root (-k) := by
      have e : ∀ u, P.root (-u) = -P.root u := fun u => by
        rw [indexNeg_neg, root_reflectionPerm, reflection_apply_self]
      rw [e, e, hk, hl]
      abel
    have hlθ : -l = θ := h _ (by rw [hl']; exact b.root_mem_rootCone hn)
    rw [hlθ, sub_self] at hl'
    exact P.ne_zero _ hl'.symm

/-- Induction from the fundamental alcove by reflections in its walls: a property of points off
the hyperplanes `root' i x ∈ ℤH` that holds on the fundamental alcove, and at a point whenever it
holds at its image under the reflection in a wall separating it from the alcove, holds
everywhere. -/
theorem alcove_induction {H : ℤ} {p : N → Prop} {r : N}
    (hr : ∀ i, b.IsPos i → 0 < P.root' i r ∧ P.root' i r < H)
    (base : ∀ z, (∀ i, b.IsPos i → 0 < P.root' i z ∧ P.root' i z < H) → p z)
    (simple : ∀ z, b.IsAlcovePoint H z → ∀ j ∈ b.support, P.root' j z < 0 →
      p (z - P.root' j z • P.coroot j) → p z)
    (highest : ∀ z, b.IsAlcovePoint H z → ∀ θ, b.IsMaximalRoot θ → H < P.root' θ z →
      p (z - (P.root' θ z - H) • P.coroot θ) → p z)
    {z : N} (hz : b.IsAlcovePoint H z) : p z := by
  classical
  have := Fintype.ofFinite ι
  -- the squared distance to `r` in the form `∑ (root' i)²`
  let Q : N → ℤ := fun x => ∑ i, (P.root' i (x - r)) ^ 2
  have perm : ∀ j i x, P.root' (P.reflectionPerm j i) x = P.root' i (P.coreflection j x) :=
    fun j i x => LinearMap.congr_fun (P.flip.coroot'_reflectionPerm (i := j) (j := i)) x
  have drop : ∀ j (c : ℤ) x, (c < 0 ∧ P.root' j (x - r) < c) ∨
      (0 < c ∧ c < P.root' j (x - r)) → Q (x - c • P.coroot j) < Q x := by
    intro j c x hc
    set y := x - r
    have h1 : ∀ i, P.root' i (x - c • P.coroot j - r) = P.root' i y - c * P.pairing i j := by
      intro i
      rw [show x - c • P.coroot j - r = y - c • P.coroot j by simp [y]; abel, map_sub, map_smul,
        root'_coroot_eq_pairing, smul_eq_mul]
    have h2 : ∀ y, ∑ i, P.root' i y * P.pairing i j * 2 =
        P.root' j y * ∑ i, P.pairing i j ^ 2 := by
      intro y
      have hsum : ∑ i, (P.root' i y * P.pairing i j -
          P.root' j y * P.pairing i j ^ 2) * -1 = ∑ i, P.root' i y * P.pairing i j := by
        refine Fintype.sum_equiv (P.reflectionPerm j) _ _ fun i => ?_
        have hp : P.pairing (P.reflectionPerm j i) j = -P.pairing i j := by
          rw [← root'_coroot_eq_pairing, perm, coreflection_apply_self, map_neg,
            root'_coroot_eq_pairing]
        rw [perm, coreflection_apply, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul, hp]
        ring
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
      rw [← Finset.sum_mul]
      linear_combination -hsum
    have hQ : Q (x - c • P.coroot j) = Q x -
        c * (P.root' j y - c) * ∑ i, P.pairing i j ^ 2 := by
      have e1 : Q (x - c • P.coroot j) = Q x - c * (∑ i, P.root' i y * P.pairing i j * 2) +
          c ^ 2 * ∑ i, P.pairing i j ^ 2 := by
        simp only [Q, h1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, h2 y]
      ring
    have hpos : 0 < ∑ i, P.pairing i j ^ 2 :=
      lt_of_lt_of_le (by simp) (Finset.single_le_sum (fun i _ => sq_nonneg (P.pairing i j))
        (Finset.mem_univ j))
    have hc' : 0 < c * (P.root' j y - c) := by
      rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact mul_pos_of_neg_of_neg h (by omega)
      · exact mul_pos h (by omega)
    rw [hQ]
    linarith [mul_pos hc' hpos]
  have shift : ∀ (j : ι) (c : ℤ) (z : N), b.IsAlcovePoint H z →
      (∃ n, c = P.root' j z - H * n) → b.IsAlcovePoint H (z - c • P.coroot j) := by
    rintro j c z hz ⟨n, rfl⟩ i m he
    refine hz (P.reflectionPerm j i) (m + n * P.pairing i j) ?_
    rw [perm, coreflection_apply, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul]
    rw [map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul] at he
    linear_combination he
  have hQ : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  induction hn : (Q z).toNat using Nat.strongRecOn generalizing z with
  | ind m ih =>
    have step : ∀ (j : ι) (c : ℤ), (c < 0 ∧ P.root' j (z - r) < c) ∨
        (0 < c ∧ c < P.root' j (z - r)) → (∃ n, c = P.root' j z - H * n) →
        p (z - c • P.coroot j) := by
      intro j c hc hcn
      refine ih _ ?_ (shift j c z hz hcn) rfl
      have := drop j c z hc
      have := hQ (z - c • P.coroot j)
      omega
    by_cases h1 : ∃ j ∈ b.support, P.root' j z < 0
    · obtain ⟨j, hj, hjz⟩ := h1
      refine simple z hz j hj hjz (step j _ (Or.inl ⟨hjz, ?_⟩) ⟨0, by ring⟩)
      have := (hr j (b.isPos_of_mem_support hj)).1
      rw [map_sub]; omega
    by_cases h2 : ∃ θ, b.IsMaximalRoot θ ∧ H < P.root' θ z
    · obtain ⟨θ, hθ, hθz⟩ := h2
      refine highest z hz θ hθ hθz (step θ _ (Or.inr ⟨by omega, ?_⟩) ⟨1, by ring⟩)
      have := (hr θ hθ.isPos).2
      rw [map_sub]; omega
    push Not at h1 h2
    have hdom : b.IsDominantCoweight z := h1
    refine base z fun i hi => ⟨lt_of_le_of_ne (b.root'_nonneg_of_isPos hdom hi)
      fun he => hz i 0 (by rw [mul_zero, zero_add, he]), ?_⟩
    obtain ⟨θ, hθ, hθi⟩ := b.exists_isMaximalRoot_ge i
    have h3 := b.toLinearMap_nonneg hdom hθi
    rw [map_sub, LinearMap.sub_apply] at h3
    change 0 ≤ P.root' θ z - P.root' i z at h3
    have h4 := h2 θ hθ
    refine lt_of_le_of_ne (by omega) fun he => hz i (-1) ?_
    rw [he]; ring

end RootPairing.Base
