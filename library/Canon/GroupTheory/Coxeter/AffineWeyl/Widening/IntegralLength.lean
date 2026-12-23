import Canon.GroupTheory.Coxeter.AffineWeyl

noncomputable section

namespace AffineWeyl.Widening.IntegralLength

open RootPairing

/-- The multiplication pairing `ℚ × ℚ → ℚ` is perfect.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
instance mulPerfPair : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩

/-- The roots `±1` of `A₁` in `ℚ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def rootA1 : Fin 2 ↪ ℚ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- The coroots `±2` of `A₁` in `ℚ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def corootA1 : Fin 2 ↪ ℚ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- The values of `rootA1`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
@[simp] theorem rootA1_apply (i : Fin 2) : rootA1 i = ![1, -1] i := rfl

/-- The values of `corootA1`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
@[simp] theorem corootA1_apply (i : Fin 2) : corootA1 i = ![2, -2] i := rfl

/-- The root pairing `A₁` on `h* = h = ℚ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def pA1 : RootPairing (Fin 2) ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := rootA1
  coroot := corootA1
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- The base `{α}` of `A₁`, `α = 1`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def bA1 : pA1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pA1]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pA1]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pA1]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pA1]⟩)

/-- `s_α(x) = -x` in `A₁`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
theorem pA1_reflection (x : ℚ) : pA1.reflection 0 x = -x := by
  rw [RootPairing.reflection_apply]
  show x - (x * 2) • (1 : ℚ) = -x
  rw [smul_eq_mul]
  ring

/-- The root lattice `Q(Σ)` of `A₁` lies in `ℤ ⊆ ℚ`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
theorem exists_int_of_mem_rootSpan {x : ℚ} (hx : x ∈ pA1.rootSpan ℤ) : ∃ n : ℤ, x = n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · exact ⟨1, by simp [pA1]⟩
    · exact ⟨-1, by simp [pA1]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := hz
    exact ⟨a + c, by push_cast; ring⟩
  | smul n y _ hy =>
    obtain ⟨a, rfl⟩ := hy
    exact ⟨n * a, by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- The source's assumption fails: `s_α ∉ W_{1/4}`, since `s_α(1/4) − 1/4 = −1/2 ∉ Q(Σ)`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
theorem ofIdx_not_mem_integralWeylGroup :
    weylGroup.ofIdx pA1 0 ∉ pA1.integralWeylGroup (1 / 4 : ℚ) := by
  intro h
  change pA1.reflection 0 (1 / 4) - 1 / 4 ∈ pA1.rootSpan ℤ at h
  rw [pA1_reflection] at h
  obtain ⟨n, hn⟩ := exists_int_of_mem_rootSpan h
  have h2 : ((2 * n : ℤ) : ℚ) = -1 := by push_cast; linarith
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- No root of `A₁` is integral for `λ = 1/4` (`α̌(λ) = ±1/2`): `Σ_{1/4} = ∅`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).

Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
theorem not_mem_integralRoots (i : Fin 2) : i ∉ pA1.integralRoots (1 / 4 : ℚ) := by
  rintro ⟨n, hn⟩
  fin_cases i
  · change (1 / 4 : ℚ) * 2 = n at hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · change (1 / 4 : ℚ) * (-2) = n at hn
    have h2 : ((2 * n : ℤ) : ℚ) = -1 := by push_cast; linarith
    have h3 : 2 * n = -1 := by exact_mod_cast h2
    omega

/-- The declaration evaluated outside `W_λ`: `ℓ_{1/4}(s_α) = ⊤` (no word in `S_{1/4} = ∅` is `s_α`).
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
theorem integralLength_ofIdx_quarter :
    bA1.integralLength (1 / 4 : ℚ) (weylGroup.ofIdx pA1 0) = ⊤ := by
  rw [RootPairing.Base.integralLength, sInf_eq_top]
  rintro n ⟨L, hL, hprod, -⟩
  have hnil : L = [] := by
    rcases L with _ | ⟨i, L⟩
    · rfl
    · exact absurd (hL i List.mem_cons_self).1.2 (not_mem_integralRoots i)
  subst hnil
  have h2 := congrArg (fun w : pA1.weylGroup ↦ (w : pA1.Aut) • (1 : ℚ)) hprod
  change (1 : ℚ) = pA1.reflection 0 1 at h2
  rw [pA1_reflection] at h2
  norm_num at h2

/-- The source's assumption holds at `λ = 1/2` (`α̌(λ) = 1 ∈ ℤ`): `s_α ∈ W_λ`. `ℓ_λ` is not
evaluated here.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
theorem ofIdx_mem_integralWeylGroup_half :
    weylGroup.ofIdx pA1 0 ∈ pA1.integralWeylGroup (1 / 2 : ℚ) := by
  change pA1.reflection 0 (1 / 2) - 1 / 2 ∈ pA1.rootSpan ℤ
  rw [pA1_reflection, show (-(1 / 2) : ℚ) - 1 / 2 = pA1.root 1 by
    show _ = (-1 : ℚ); norm_num]
  exact Submodule.subset_span ⟨1, rfl⟩

end AffineWeyl.Widening.IntegralLength
