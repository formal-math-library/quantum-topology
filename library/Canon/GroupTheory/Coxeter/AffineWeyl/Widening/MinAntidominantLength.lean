import Canon.GroupTheory.Coxeter.AffineWeyl
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

namespace AffineWeyl.Widening.MinAntidominantLength

open RootPairing

/-- The multiplication pairing `ℤ × ℤ → ℤ` is perfect.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
instance mulPerfPair : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩

/-- The roots `±1` of `A₁` in `ℤ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
def rootZ : Fin 2 ↪ ℤ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- The coroots `±2` of `A₁` in `ℤ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
def corootZ : Fin 2 ↪ ℤ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- The values of `rootZ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
@[simp] theorem rootZ_apply (i : Fin 2) : rootZ i = ![1, -1] i := rfl

/-- The values of `corootZ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
@[simp] theorem corootZ_apply (i : Fin 2) : corootZ i = ![2, -2] i := rfl

/-- The root pairing `A₁` over the ring `ℤ`, on `M = N = ℤ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
def pZ : RootPairing (Fin 2) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := rootZ
  coroot := corootZ
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- The base `{α}` of `A₁` over `ℤ`, `α = 1`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
def bZ : pZ.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pZ]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pZ]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pZ]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pZ]⟩)

/-- The source's assumption fails: the scalar ring `ℤ` is not a field (the source's is `ℂ`).
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem scalars_not_isField : ¬ IsField ℤ := Int.not_isField

/-- `s_α(x) = -x` in `A₁` over `ℤ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem pZ_reflection (x : ℤ) : pZ.reflection 0 x = -x := by
  rw [RootPairing.reflection_apply]
  show x - (x * 2) • (1 : ℤ) = -x
  rw [smul_eq_mul]
  ring

/-- `α = 1` is positive for `bZ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem bZ_isPos_zero : bZ.IsPos 0 := Base.isPos_of_mem_support (Finset.mem_singleton_self 0)

/-- `-α = -1` is not positive for `bZ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem bZ_not_isPos_one : ¬ bZ.IsPos 1 := by
  have h : pZ.root 1 = ∑ j ∈ bZ.support, (fun _ ↦ (-1 : ℤ)) j • pZ.root j := by
    show (-1 : ℤ) = ∑ j ∈ ({0} : Finset (Fin 2)), (-1 : ℤ) • rootZ j
    simp
  show ¬ 0 < bZ.height 1
  rw [Base.height_eq_sum h]
  show ¬ (0 : ℤ) < ∑ j ∈ ({0} : Finset (Fin 2)), (-1 : ℤ)
  simp

/-- `-1` is antidominant for `bZ` (`α̌(-1) = -2`).
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem isAntidominant_neg_one : bZ.IsAntidominant (-1 : ℤ) := by
  intro i hi n
  fin_cases i
  · show (-1 : ℤ) * 2 ≠ ((n + 1 : ℕ) : ℤ)
    omega
  · exact absurd hi bZ_not_isPos_one

/-- `1` is not antidominant for `bZ` (`α̌(1) = 2`).
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem not_isAntidominant_one : ¬ bZ.IsAntidominant (1 : ℤ) := fun h ↦
  h 0 bZ_isPos_zero 1 (by show (1 : ℤ) * 2 = ((1 + 1 : ℕ) : ℤ); norm_num)

/-- `α` is an integral simple root for `λ = 1`: `Π_1 ∋ α`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem zero_mem_integralSimpleRoots : (0 : Fin 2) ∈ bZ.integralSimpleRoots (1 : ℤ) := by
  have hpos : ∀ j, j ∈ bZ.integralPosRoots (1 : ℤ) → j = 0 := by
    intro j hj
    fin_cases j
    · rfl
    · exact absurd hj.1 bZ_not_isPos_one
  refine ⟨⟨bZ_isPos_zero, 2, by show (1 : ℤ) * 2 = ((2 : ℤ) : ℤ); norm_num⟩, ?_⟩
  intro j hj k hk
  rw [hpos j hj, hpos k hk]
  show (1 : ℤ) ≠ 1 + 1
  norm_num

/-- `sInf S = 0` in `ℕ∞` forces `0 ∈ S`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem zero_mem_of_sInf_eq_zero {S : Set ℕ∞} (h : sInf S = 0) : 0 ∈ S := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sInf_empty] at h
    simp at h
  · exact h ▸ csInf_mem hS

/-- For `bZ` (`A₁` over `ℤ`): a word of length `0` in `S_λ` is the identity; `ℓ_λ(w) = 0` forces
`w = 1`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem eq_one_of_integralLength_eq_zero {l : ℤ} {w : pZ.weylGroup}
    (h : bZ.integralLength l w = 0) : w = 1 := by
  obtain ⟨L, -, hL, hlen⟩ := zero_mem_of_sInf_eq_zero h
  rw [Nat.cast_eq_zero, List.length_eq_zero_iff] at hlen
  subst hlen
  simpa using hL.symm

/-- `ℓ_1(s_α) = 1` over `ℤ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem integralLength_ofIdx_one : bZ.integralLength (1 : ℤ) (weylGroup.ofIdx pZ 0) = 1 := by
  refine le_antisymm (sInf_le ⟨[0], by simpa using zero_mem_integralSimpleRoots, by simp,
    by simp⟩) ?_
  rw [Order.one_le_iff_ne_zero]
  intro h
  have h2 := congrArg (fun w : pZ.weylGroup ↦ (w : pZ.Aut) • (1 : ℤ))
    (eq_one_of_integralLength_eq_zero h)
  change pZ.reflection 0 1 = 1 at h2
  rw [pZ_reflection] at h2
  norm_num at h2

/-- The declaration evaluated over the ring `ℤ`: `n(1) = 1` for `A₁`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
theorem minAntidominantLength_one : bZ.minAntidominantLength (1 : ℤ) = 1 := by
  refine le_antisymm
    (sInf_le ⟨weylGroup.ofIdx pZ 0, ?_, ?_, integralLength_ofIdx_one⟩) ?_
  · change pZ.reflection 0 1 - 1 ∈ pZ.rootSpan ℤ
    rw [pZ_reflection, show (-1 : ℤ) - 1 = (-2 : ℤ) • pZ.root 0 by
      show _ = (-2 : ℤ) • (1 : ℤ); norm_num]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · change bZ.IsAntidominant (pZ.reflection 0 1)
    rw [pZ_reflection]
    exact isAntidominant_neg_one
  · rw [Order.one_le_iff_ne_zero]
    intro h
    obtain ⟨w, -, hw, hlen⟩ := zero_mem_of_sInf_eq_zero h
    have hw1 := eq_one_of_integralLength_eq_zero hlen
    subst hw1
    exact not_isAntidominant_one (by simpa using hw)

end AffineWeyl.Widening.MinAntidominantLength
