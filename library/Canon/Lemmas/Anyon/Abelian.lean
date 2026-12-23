/-
Labels of quantum dimension one of unitary F-symbols are the Abelian particles.
-/
import Canon.Lemmas.Anyon.Unitary

/-!
# Labels of quantum dimension one

For unitary F-symbols that satisfy the pentagon equation and the duality axiom, a label `b` has
quantum dimension `1` exactly when it fuses with its antiparticle to the vacuum only; every
other label has quantum dimension greater than `1`.

If `d_b = 1`, the amplitude `F b b̄ b b 1 1` has absolute value `1`, so the other entries of its
row vanish. The pentagon equation for `b, b̄, b, x` then shows that the row of the vacuum of the
F-move of `b, b̄, u` is supported on the label `x`, for every `x` with which `b` fuses to `u`;
as the row is a unit vector, there is only one such `x`. Since `b` fuses with every label to
some label, counting shows that it fuses with every label to exactly one label.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- If an entry of a row of a unitary F-move has absolute value `1`, the other entries of the
row vanish. -/
theorem eq_zero_of_norm_eq_one_of_unitary (hU : Unitary N F) {a b c u e f₀ f : M} (h1 : N a b e)
    (h2 : N e c u) (h3 : N a f₀ u) (h4 : N b c f₀) (hn : ‖F a b c u e f₀‖ = 1) (h5 : N a f u)
    (h6 : N b c f) (hf : f ≠ f₀) : F a b c u e f = 0 := by
  classical
  have h := sum_norm_sq_row_of_unitary hU h1 h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₀), if_pos ⟨h3, h4⟩, hn, one_pow,
    add_eq_left] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => by split_ifs <;> positivity).1 h f
    (Finset.mem_erase.2 ⟨hf, Finset.mem_univ f⟩)
  rw [if_pos ⟨h5, h6⟩] at h0
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- Some entry of each row of a unitary F-move does not vanish. -/
theorem exists_ne_zero_of_unitary (hU : Unitary N F) {a b c u e : M} (h1 : N a b e)
    (h2 : N e c u) : ∃ f, N a f u ∧ N b c f ∧ F a b c u e f ≠ 0 := by
  by_contra hcon
  have h := sum_norm_sq_row_of_unitary hU h1 h2
  rw [Finset.sum_eq_zero] at h
  · exact zero_ne_one h
  · intro f _
    split_ifs with hf
    · have : F a b c u e f = 0 := by
        by_contra h0
        exact hcon ⟨f, hf.1, hf.2, h0⟩
      rw [this, norm_zero]
      norm_num
    · rfl

/-- For unitary F-symbols satisfying the duality axiom, every two labels fuse to some label. -/
theorem exists_fusion_of_unitary (hU : Unitary N F) (hD : Duality N F one dual) (b x : M) :
    ∃ u, N b x u := by
  obtain ⟨-, hba, -, -, -⟩ := hD.2 b
  obtain ⟨f, -, hf, -⟩ := exists_ne_zero_of_unitary hU hba (hD.2 x).2.2.2.1
  exact ⟨f, hf⟩

/-- A label of quantum dimension `1` cannot fuse with two different labels to the same label. -/
theorem fusion_injective_of_quantumDim_eq_one (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {b : M} (hb : quantumDim N F one dual b = 1) {x x' u : M}
    (hx : N b x u) (hx' : N b x' u) : x = x' := by
  classical
  have h1 := hD.1
  obtain ⟨hab, hba, hb1, h1b, -⟩ := hD.2 b
  have h1u : N one u u := (hD.2 u).2.2.2.1
  rw [quantumDim_eq hP hU hD, inv_eq_one] at hb
  -- the entries `F b b̄ u u 1 s` vanish for `s ≠ y`, for every `y` with `N b y u`
  have key : ∀ y, N b y u → ∀ s, N b s u → N (dual b) u s → s ≠ y →
      F b (dual b) u u one s = 0 := by
    intro y hy s hs1 hs2 hsy
    have hpent := hP b (dual b) b y u one b s u hab h1b hy hs1 hs2 hy
    rw [if_pos h1u, Finset.sum_eq_zero] at hpent
    · have hne : F one b y u b u ≠ 0 := by
        obtain ⟨f, hf1, -, hf⟩ := exists_ne_zero_of_unitary hU h1b hy
        rwa [← h1 f u hf1] at hf
      exact (mul_eq_zero.1 hpent).resolve_right hne
    · intro r _
      split_ifs with hr
      · by_cases hr1 : r = one
        · rw [hr1] at hr
          exact absurd (h1 y s hr.2.2) hsy
        · rw [eq_zero_of_norm_eq_one_of_unitary hU hab h1b hb1 hba hb hr.2.1 hr.1 hr1, mul_zero]
      · rfl
  obtain ⟨s, hs1, hs2, hs⟩ := exists_ne_zero_of_unitary hU hab h1u
  by_contra hxx
  by_cases hsx : s = x
  · exact hs (key x' hx' s hs1 hs2 fun h => hxx (hsx.symm.trans h))
  · exact hs (key x hx s hs1 hs2 hsx)

/-- A label of quantum dimension `1` fuses with every label to a single label. -/
theorem fusion_unique_of_quantumDim_eq_one (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {b : M} (hb : quantumDim N F one dual b = 1) {x u u' : M}
    (hu : N b x u) (hu' : N b x u') : u = u' := by
  classical
  choose g hg using exists_fusion_of_unitary hU hD b
  have hinj : Function.Injective g := fun y y' h =>
    fusion_injective_of_quantumDim_eq_one hP hU hD hb (hg y) (h ▸ hg y')
  have hsurj : Function.Surjective g := Finite.injective_iff_surjective.1 hinj
  have huniq : ∀ v, N b x v → v = g x := by
    intro v hv
    obtain ⟨y, rfl⟩ := hsurj v
    rw [fusion_injective_of_quantumDim_eq_one hP hU hD hb hv (hg y)]
  rw [huniq u hu, huniq u' hu']

/-- The quantum dimension of a label is `1` exactly when the label fuses with its antiparticle
to the vacuum only. -/
theorem quantumDim_eq_one_iff (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) (a : M) :
    quantumDim N F one dual a = 1 ↔ ∀ e, N a (dual a) e → e = one :=
  ⟨fun h _ he => fusion_unique_of_quantumDim_eq_one hP hU hD h he (hD.2 a).1,
    quantumDim_eq_one_of_abelian hP hU hD⟩

/-- A label that fuses with its antiparticle to a label other than the vacuum has quantum
dimension greater than `1`. -/
theorem one_lt_quantumDim (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {a e : M} (he : N a (dual a) e) (hne : e ≠ one) : 1 < quantumDim N F one dual a :=
  lt_of_le_of_ne (one_le_quantumDim hP hU hD a) fun h =>
    hne ((quantumDim_eq_one_iff hP hU hD a).1 h.symm e he)

end Anyon
