import Canon.Lemmas.ComparisonTheorems.BasicClassical.PslTwoRoots
import Canon.Lemmas.ComparisonTheorems.BasicClassical.ProjectiveRoots

/-!
# Recognition of `psl(2|2)` by its roots

The odd root spaces of `psl(2|2)` are planes.  In a simple metrized Lie superalgebra with the roots
of `psl(2|2)` the odd part is the sum of two submodules of the even part on which the form vanishes.
Each of them contains a line of every odd root space, and these lines, together with the root
spaces of the even roots, behave like the lines of the matrix units of size `2 + 2`.

## Main definitions and results

* `ComparisonTheorems.BasicClassical.IsIsotropicModule`: subspaces that are stable under the brackets with
  the even root vectors and on which the form vanishes.
* `ComparisonTheorems.BasicClassical.HasPslTwoRoots.isPsl_two`: a simple metrized Lie superalgebra whose
  roots are those of `psl(2|2)` is isomorphic to `psl(2|2)`.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB Module Set

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}
  {c c' : Dual K H}

/-- A plane is spanned by two of its vectors that are not proportional. -/
theorem le_span_sup_span {N : Submodule K L} (hN : finrank K N = 2) {y w : L} (hy : y ∈ N)
    (hw : w ∈ N) (hy0 : y ≠ 0) (hwy : w ∉ K ∙ y) : N ≤ (K ∙ y) ⊔ (K ∙ w) := by
  have hfin : Module.Finite K N := Module.finite_of_finrank_eq_succ hN
  have h1 : (K ∙ y) ⊔ (K ∙ w) ≤ N := sup_le (by simpa using hy) (by simpa using hw)
  have h2 : K ∙ y < (K ∙ y) ⊔ (K ∙ w) := lt_of_le_of_ne le_sup_left fun h2 ↦
    hwy (h2 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h3 := Submodule.finrank_lt_finrank_of_lt h2
  rw [finrank_span_singleton hy0] at h3
  exact (Submodule.eq_of_le_of_finrank_le h1 (hN ▸ h3)).ge

/-- The linear form `p c + q c'` for a pair `(p, q)` of integers. -/
def latticePoint (c c' : Dual K H) : ℤ × ℤ →+ Dual K H :=
  (zmultiplesHom _ c).coprod (zmultiplesHom _ c')

/-- The value of `latticePoint`, with coefficients in the field. -/
theorem latticePoint_apply (c c' : Dual K H) (p : ℤ × ℤ) :
    latticePoint c c' p = (p.1 : K) • c + (p.2 : K) • c' := by
  rw [latticePoint, AddMonoidHom.coprod_apply, zmultiplesHom_apply, zmultiplesHom_apply,
    ← Int.cast_smul_eq_zsmul K p.1, ← Int.cast_smul_eq_zsmul K p.2]

namespace HasPslTwoRoots

/-- The pairing of two combinations of `c` and `c'`. -/
theorem weightForm_smul_add_smul [FiniteDimensional K L] (P : HasPslTwoRoots g B H c c')
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (s t s' t' : K) :
    weightForm B H (s • c + t • c') (s' • c + t' • c') =
      (s * s' - t * t') * weightForm B H c c := by
  simp only [← hH.weightBilin_apply h, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [hH.weightBilin_apply h, P.form_eq_zero, P.form_self_eq_neg, hH.weightForm_comm h c' c]
  ring

/-- The linear forms `c` and `c'` are linearly independent. -/
theorem eq_and_eq [FiniteDimensional K L] (P : HasPslTwoRoots g B H c c')
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {s t s' t' : K}
    (hst : s • c + t • c' = s' • c + t' • c') : s = s' ∧ t = t' := by
  have h1 := fun p q ↦ P.weightForm_smul_add_smul hH h s t p q
  rw [hst] at h1
  simp only [P.weightForm_smul_add_smul hH h] at h1
  have h2 := mul_right_cancel₀ P.form_self_ne_zero (h1 1 0)
  have h3 := mul_right_cancel₀ P.form_self_ne_zero (h1 0 1)
  exact ⟨by linear_combination -h2, by linear_combination h3⟩

/-- The weights `p c + q c'` satisfy `p² + q² = 0`, `2` or `4`. -/
theorem sq_add_sq [CharZero K] [FiniteDimensional K L] (P : HasPslTwoRoots g B H c c')
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {p : ℤ × ℤ}
    (hp : g.weightSpace H (latticePoint c c' p) ≠ ⊥) :
    p.1 ^ 2 + p.2 ^ 2 ∈ ({0, 2, 4} : Finset ℤ) := by
  have key : ∀ s t : K, latticePoint c c' p = s • c + t • c' →
      ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : K) = s ^ 2 + t ^ 2 := fun s t hst ↦ by
    rw [latticePoint_apply] at hst
    obtain ⟨h1, h2⟩ := P.eq_and_eq hH h hst
    push_cast
    rw [h1, h2]
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : latticePoint c c' p = 0
  · left
    have h1 := key 0 0 (by rw [h0]; module)
    exact_mod_cast h1.trans (by ring : _ = (0 : K))
  rcases hH.mem_rootSet_union_iff.2 ⟨h0, hp⟩ with h1 | h1
  · right; right
    obtain ⟨s, hs, h2 | h2⟩ := (P.mem_even_iff _).1 h1
    · have h3 := key (2 * s) 0 (by rw [h2]; module)
      exact_mod_cast h3.trans (by linear_combination 4 * hs.mul_self : _ = (4 : K))
    · have h3 := key 0 (2 * s) (by rw [h2]; module)
      exact_mod_cast h3.trans (by linear_combination 4 * hs.mul_self : _ = (4 : K))
  · right; left
    obtain ⟨s, t, hs, ht, h2⟩ := (P.mem_odd_iff _).1 h1
    have h3 := key s t h2
    exact_mod_cast h3.trans (by linear_combination hs.mul_self + ht.mul_self : _ = (2 : K))

/-- A vector of weight `p c + q c'` vanishes unless `p² + q² = 0`, `2` or `4`. -/
theorem eq_zero_of_mem [CharZero K] [FiniteDimensional K L] (P : HasPslTwoRoots g B H c c')
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {p : ℤ × ℤ} {x : L}
    (hx : x ∈ g.weightSpace H (latticePoint c c' p))
    (hp : p.1 ^ 2 + p.2 ^ 2 ∉ ({0, 2, 4} : Finset ℤ)) : x = 0 := by
  by_contra hx0
  exact hp (P.sq_add_sq hH h ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩))

/-- The even roots as points of the lattice. -/
theorem mem_even_iff_latticePoint (P : HasPslTwoRoots g B H c c') (v : Dual K H) :
    v ∈ g.rootSet H 0 ↔ ∃ p ∈ ({(2, 0), (-2, 0), (0, 2), (0, -2)} : Finset (ℤ × ℤ)),
      v = latticePoint c c' p := by
  rw [P.mem_even_iff]
  simp only [latticePoint_apply, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, rfl | rfl, rfl | rfl⟩
    · exact ⟨_, Or.inl rfl, by push_cast; module⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by push_cast; module⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by push_cast; module⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by push_cast; module⟩
  · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨1, Or.inl rfl, Or.inl (by push_cast; module)⟩
    · exact ⟨-1, Or.inr rfl, Or.inl (by push_cast; module)⟩
    · exact ⟨1, Or.inl rfl, Or.inr (by push_cast; module)⟩
    · exact ⟨-1, Or.inr rfl, Or.inr (by push_cast; module)⟩

/-- The odd roots as points of the lattice. -/
theorem mem_odd_iff_latticePoint (P : HasPslTwoRoots g B H c c') (v : Dual K H) :
    v ∈ g.rootSet H 1 ↔ ∃ p ∈ ({(1, 1), (-1, 1), (1, -1), (-1, -1)} : Finset (ℤ × ℤ)),
      v = latticePoint c c' p := by
  rw [P.mem_odd_iff]
  simp only [latticePoint_apply, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, t, rfl | rfl, rfl | rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, by push_cast; module⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by push_cast; module⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by push_cast; module⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by push_cast; module⟩
  · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by push_cast; module⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by push_cast; module⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by push_cast; module⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by push_cast; module⟩

end HasPslTwoRoots

/-- A subspace `U` is an **isotropic submodule** if it is stable under the brackets with the even
root vectors and the form vanishes on it. -/
structure IsIsotropicModule (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (H U : Submodule K L) : Prop where
  bracket_mem : ∀ e ∈ g.rootSet H 0, ∀ x ∈ g.weightSpace H e, ∀ y ∈ U, g.bracket x y ∈ U
  form_eq_zero : ∀ x ∈ U, ∀ y ∈ U, B x y = 0

/-- The odd root vectors in an isotropic submodule commute. -/
theorem IsIsotropicModule.bracket_eq_zero {U : Submodule K L} (I : IsIsotropicModule g B H U)
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {a b : Dual K H} {x y : L}
    (hx : x ∈ U ⊓ g.weightSpace H a) (hx1 : x ∈ g.part 1) (hy : y ∈ U ⊓ g.weightSpace H b)
    (hy1 : y ∈ g.part 1) : g.bracket x y = 0 := by
  by_contra hxy
  obtain ⟨z, hz, hz0, hxyz⟩ := hH.exists_form_ne_zero_of_mem_part h
    (g.bracket_mem_weightSpace hH.le_part_zero hx.2 hy.2) (g.bracket_mem 1 1 x y hx1 hy1) hxy
  rw [h.invariant, ← neg_eq_iff_eq_neg.2 (g.bracket_eq_neg_of_mem_part_zero hz0 y)] at hxyz
  refine hxyz (I.form_eq_zero x hx.1 _ (U.neg_mem ?_))
  by_cases hab : -(a + b) = 0
  · rw [hab, hH.weightSpace_zero] at hz
    rw [hy.2 ⟨z, hz⟩]
    exact U.smul_mem _ hy.1
  · refine I.bracket_mem _ ⟨hab, (Submodule.ne_bot_iff _).2 ⟨z, ⟨hz, hz0⟩, fun h0 ↦ hxyz ?_⟩⟩ z hz y
      hy.1
    rw [h0, map_zero, LinearMap.zero_apply, neg_zero, map_zero]

namespace HasPslTwoRoots

variable [CharZero K] [FiniteDimensional K L]

/-- Every vector of weight `c + c'` lies in an isotropic submodule. -/
theorem exists_isIsotropicModule (P : HasPslTwoRoots g B H c c') (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) {u : L}
    (hu : u ∈ g.weightSpace H (latticePoint c c' (1, 1))) :
    ∃ U : Submodule K L, IsIsotropicModule g B H U ∧ u ∈ U := by
  obtain ⟨W, hW⟩ : ∃ W : ℤ × ℤ → Submodule K L,
      ∀ p, W p = g.weightSpace H (latticePoint c c' p) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset (ℤ × ℤ), R = {(2, 0), (-2, 0), (0, 2), (0, -2)} := ⟨_, rfl⟩
  rw [← hW] at hu
  have hbr : ∀ {p q : ℤ × ℤ} {x y : L}, x ∈ W p → y ∈ W q → g.bracket x y ∈ W (p + q) :=
    fun {p q x y} hx hy ↦ by
      rw [hW] at hx hy ⊢
      rw [map_add]
      exact g.bracket_mem_weightSpace hH.le_part_zero hx hy
  have h0 : ∀ {p : ℤ × ℤ} {x : L}, x ∈ W p → p.1 ^ 2 + p.2 ^ 2 ∉ ({0, 2, 4} : Finset ℤ) → x = 0 :=
    fun hx hp ↦ P.eq_zero_of_mem hH h (hW _ ▸ hx) hp
  have hroot : ∀ p ∈ R, latticePoint c c' p ∈ g.rootSet H 0 := fun p hp ↦
    (P.mem_even_iff_latticePoint _).2 ⟨p, hR ▸ hp, rfl⟩
  have hpart : ∀ p ∈ R, W p ≤ g.part 0 := fun p hp ↦ by
    rw [hW]
    exact hH.weightSpace_le_part_zero h hz (hroot p hp).1 (hroot p hp).2
  have hline : ∀ p ∈ R, ∃ f ∈ W p, ∀ x ∈ W p, ∃ t : K, x = t • f := fun p hp ↦ by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hroot p hp).2
    rw [hW]
    exact ⟨f, hf.1, fun x hx ↦ exists_eq_smul_of_weightForm_self_ne_zero hH h hz
      (hH.weightForm_self_ne_zero h hz (hroot p hp).1 (hroot p hp).2) hf.1 hf0 hx⟩
  have hcartan : ∀ {p : ℤ × ℤ} {x y : L}, x ∈ W 0 → y ∈ W p → ∃ t : K, g.bracket x y = t • y := by
    intro p x y hx hy
    rw [hW, map_zero, hH.weightSpace_zero] at hx
    rw [hW] at hy
    exact ⟨_, hy ⟨x, hx⟩⟩
  obtain ⟨f, hf, hfl⟩ := hline (-2, 0) (by rw [hR]; decide)
  obtain ⟨f', hf', hfl'⟩ := hline (0, -2) (by rw [hR]; decide)
  have hf0 := hpart (-2, 0) (by rw [hR]; decide) hf
  have hf0' := hpart (0, -2) (by rw [hR]; decide) hf'
  have hfu := hbr hf hu
  have hfu' := hbr hf' hu
  have hffu := hbr hf' hfu
  have hcomm : g.bracket f (g.bracket f' u) = g.bracket f' (g.bracket f u) := by
    rw [g.bracket_bracket_of_mem_part_zero hf0, h0 (hbr hf hf') (by decide), map_zero,
      LinearMap.zero_apply, zero_add]
  obtain ⟨U, hU⟩ : ∃ U, U = Submodule.span K
      {u, g.bracket f u, g.bracket f' u, g.bracket f' (g.bracket f u)} := ⟨_, rfl⟩
  have hU1 : u ∈ U := hU ▸ Submodule.subset_span (by simp)
  have hU2 : g.bracket f u ∈ U := hU ▸ Submodule.subset_span (by simp)
  have hU3 : g.bracket f' u ∈ U := hU ▸ Submodule.subset_span (by simp)
  have hU4 : g.bracket f' (g.bracket f u) ∈ U := hU ▸ Submodule.subset_span (by simp)
  have hspan : ∀ N : Submodule K L, u ∈ N → g.bracket f u ∈ N → g.bracket f' u ∈ N →
      g.bracket f' (g.bracket f u) ∈ N → U ≤ N := fun N h1 h2 h3 h4 ↦ by
    rw [hU, Submodule.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [h1, h2, h3, h4]
  refine ⟨U, ⟨fun e he x hx ↦ ?_, fun x hx y hy ↦ ?_⟩, hU1⟩
  · obtain ⟨p, hp, rfl⟩ := (P.mem_even_iff_latticePoint e).1 he
    have hx0 := hpart p (hR ▸ hp) (by rwa [hW])
    have hder := g.bracket_bracket_of_mem_part_zero hx0
    rw [← hW] at hx
    have hzero : ∀ {q : ℤ × ℤ} {y : L}, y ∈ W q →
        (p + q).1 ^ 2 + (p + q).2 ^ 2 ∉ ({0, 2, 4} : Finset ℤ) → g.bracket x y ∈ U :=
      fun hy hq ↦ by
        rw [h0 (hbr hx hy) hq]
        exact U.zero_mem
    change U ≤ U.comap (g.bracket x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · obtain ⟨t, ht⟩ := hcartan (hbr hx hf) hu
      have h1 : g.bracket x (g.bracket f u) = t • u := by
        rw [hder, h0 (hbr hx hu) (by decide), map_zero, add_zero, ht]
      refine hspan _ (hzero hu (by decide)) ?_ (hzero hfu' (by decide)) ?_
      · rw [Submodule.mem_comap, h1]
        exact U.smul_mem _ hU1
      · rw [Submodule.mem_comap, hder, h1, h0 (hbr hx hf') (by decide), map_zero,
          LinearMap.zero_apply, zero_add, map_smul]
        exact U.smul_mem _ hU3
    · obtain ⟨t, rfl⟩ := hfl x hx
      refine hspan _ ?_ (hzero hfu (by decide)) ?_ (hzero hffu (by decide))
      · rw [Submodule.mem_comap, map_smul, LinearMap.smul_apply]
        exact U.smul_mem _ hU2
      · rw [Submodule.mem_comap, map_smul, LinearMap.smul_apply, hcomm]
        exact U.smul_mem _ hU4
    · obtain ⟨t, ht⟩ := hcartan (hbr hx hf') hu
      obtain ⟨t', ht'⟩ := hcartan (hbr hx hf') hfu
      refine hspan _ (hzero hu (by decide)) (hzero hfu (by decide)) ?_ ?_
      · rw [Submodule.mem_comap, hder, h0 (hbr hx hu) (by decide), map_zero, add_zero, ht]
        exact U.smul_mem _ hU1
      · rw [Submodule.mem_comap, hder, h0 (hbr hx hfu) (by decide), map_zero, add_zero, ht']
        exact U.smul_mem _ hU2
    · obtain ⟨t, rfl⟩ := hfl' x hx
      refine hspan _ ?_ ?_ (hzero hfu' (by decide)) (hzero hffu (by decide))
      · rw [Submodule.mem_comap, map_smul, LinearMap.smul_apply]
        exact U.smul_mem _ hU3
      · rw [Submodule.mem_comap, map_smul, LinearMap.smul_apply]
        exact U.smul_mem _ hU4
  · have hform : ∀ {p q : ℤ × ℤ} {x y : L}, x ∈ W p → y ∈ W q → p + q ≠ 0 → B x y = 0 :=
      fun {p q x y} hx hy hpq ↦ by
        rw [hW] at hx hy
        refine h.form_eq_zero_of_mem_weightSpace hH.le_part_zero (fun h1 ↦ hpq ?_) hx hy
        rw [← map_add, latticePoint_apply] at h1
        obtain ⟨h2, h3⟩ := P.eq_and_eq hH h (h1.trans (by module : _ = (0 : K) • c + (0 : K) • c'))
        exact Prod.ext (Int.cast_eq_zero.1 h2) (Int.cast_eq_zero.1 h3)
    have hinv : ∀ {k : L}, k ∈ g.part 0 → ∀ y z : L, B (g.bracket k y) z = -B y (g.bracket k z) :=
      fun hk y z ↦ by
        rw [g.bracket_eq_neg_of_mem_part_zero hk, map_neg, LinearMap.neg_apply, h.invariant]
    have hu1 : u ∈ g.part 1 := weightSpace_le_part_of_mem_rootSet hH h hz
      ((P.mem_odd_iff_latticePoint _).2 ⟨(1, 1), by decide, rfl⟩) (hW _ ▸ hu)
    have hψ : B u (g.bracket f' (g.bracket f u)) = 0 := by
      have h1 := h.supersymmetric 1 1 (g.bracket f u) (g.bracket f' u)
        (g.bracket_mem 0 1 _ _ hf0 hu1) (g.bracket_mem 0 1 _ _ hf0' hu1)
      rw [hinv hf0, hinv hf0', hcomm, ZMod.val_one, mul_one, pow_one] at h1
      linear_combination -h1 / 2
    have hψ' : B (g.bracket f u) (g.bracket f' u) = 0 := by rw [hinv hf0, hcomm, hψ, neg_zero]
    have hψ'' : B (g.bracket f' u) (g.bracket f u) = 0 := by rw [hinv hf0', hψ, neg_zero]
    refine hspan (LinearMap.ker (B.flip y)) ?_ ?_ ?_ ?_ hx
    · refine hspan (LinearMap.ker (B u)) ?_ ?_ ?_ hψ hy
      exacts [hform hu hu (by decide), hform hu hfu (by decide), hform hu hfu' (by decide)]
    · refine hspan (LinearMap.ker (B (g.bracket f u))) ?_ ?_ hψ' ?_ hy
      exacts [hform hfu hu (by decide), hform hfu hfu (by decide), hform hfu hffu (by decide)]
    · refine hspan (LinearMap.ker (B (g.bracket f' u))) ?_ hψ'' ?_ ?_ hy
      exacts [hform hfu' hu (by decide), hform hfu' hfu' (by decide), hform hfu' hffu (by decide)]
    · refine hspan (LinearMap.ker (B (g.bracket f' (g.bracket f u)))) ?_ ?_ ?_ ?_ hy
      · change B _ u = 0
        rw [hinv hf0', hψ', neg_zero]
      exacts [hform hffu hfu (by decide), hform hffu hfu' (by decide), hform hffu hffu (by decide)]

/-- If a subspace that is stable under the brackets with the even root vectors contains a root
vector of one odd root, then it contains root vectors of all odd roots. -/
theorem inf_weightSpace_ne_bot (P : HasPslTwoRoots g B H c c') (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) {U : Submodule K L}
    (hU : ∀ e ∈ g.rootSet H 0, ∀ x ∈ g.weightSpace H e, ∀ y ∈ U, g.bracket x y ∈ U)
    {v w : Dual K H} (hv : v ∈ g.rootSet H 1) (hw : w ∈ g.rootSet H 1)
    (hvU : U ⊓ g.weightSpace H v ≠ ⊥) : U ⊓ g.weightSpace H w ≠ ⊥ := by
  have step : ∀ a b s t : K, a • c + b • c' ∈ g.rootSet H 0 → 2 * (a * s - b * t) = b * b - a * a →
      U ⊓ g.weightSpace H (s • c + t • c') ≠ ⊥ →
      U ⊓ g.weightSpace H ((s + a) • c + (t + b) • c') ≠ ⊥ := fun a b s t he hst hbU ↦ by
    have hee := hH.weightForm_self_ne_zero h hz he.1 he.2
    obtain ⟨x, hx, hx0⟩ := exists_bracket_ne_zero hH h hz he (b := s • c + t • c') (by
      rw [apply_coroot, div_eq_iff hee, P.weightForm_smul_add_smul hH h,
        P.weightForm_smul_add_smul hH h]
      linear_combination weightForm B H c c * hst)
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbU
    rw [show (s + a) • c + (t + b) • c' = (a • c + b • c') + (s • c + t • c') by module]
    exact (Submodule.ne_bot_iff _).2 ⟨_, ⟨hU _ he x hx y hy.1,
      g.bracket_mem_weightSpace hH.le_part_zero hx hy.2⟩, hx0 y hy.2 hy0⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (P.mem_odd_iff _).1 hv
  obtain ⟨s', t', hs', ht', rfl⟩ := (P.mem_odd_iff _).1 hw
  have hneg : ∀ x y : K, IsSign x → IsSign y → y ≠ x → x = -y := by
    rintro x y (rfl | rfl) (rfl | rfl) hxy
    exacts [absurd rfl hxy, (neg_neg 1).symm, rfl, absurd rfl hxy]
  -- change the two signs one after the other
  have h1 : U ⊓ g.weightSpace H (s' • c + t • c') ≠ ⊥ := by
    by_cases hss : s' = s
    · rwa [hss]
    rw [hneg s s' hs hs' hss] at hvU
    have h2 := step (2 * s') 0 (-s') t ((P.mem_even_iff _).2 ⟨s', hs', Or.inl (by module)⟩)
      (by ring) hvU
    rwa [add_zero, show -s' + 2 * s' = s' by ring] at h2
  by_cases htt : t' = t
  · rwa [htt]
  rw [hneg t t' ht ht' htt] at h1
  have h2 := step 0 (2 * t') s' (-t') ((P.mem_even_iff _).2 ⟨t', ht', Or.inr (by module)⟩)
    (by ring) h1
  rwa [add_zero, show -t' + 2 * t' = t' by ring] at h2

omit [CharZero K] [FiniteDimensional K L] in
/-- The root spaces of an isotropic submodule that contains root vectors of the odd roots are
lines. -/
theorem inf_weightSpace_le_span (P : HasPslTwoRoots g B H c c') (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {U : Submodule K L} (hU : ∀ x ∈ U, ∀ y ∈ U, B x y = 0) {v : Dual K H}
    (hv : v ∈ g.rootSet H 1) (hvU : U ⊓ g.weightSpace H (-v) ≠ ⊥) {y : L}
    (hy : y ∈ U ⊓ g.weightSpace H v) (hy0 : y ≠ 0) : U ⊓ g.weightSpace H v ≤ K ∙ y := by
  intro w hw
  by_contra hwy
  have hspan : g.weightSpace H v ≤ U :=
    (le_span_sup_span (P.finrank_eq_two v hv) hy.2 hw.2 hy0 hwy).trans
      (sup_le (by simpa using hy.1) (by simpa using hw.1))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvU
  obtain ⟨z, hz, hxz⟩ := hH.exists_form_ne_zero h hx.2 hx0
  rw [neg_neg] at hz
  exact hxz (hU x hx.1 z (hspan hz))

/-- The odd root spaces are the sums of those of two isotropic submodules. -/
theorem exists_isIsotropicModule_pair (P : HasPslTwoRoots g B H c c') (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) :
    ∃ U V : Submodule K L, IsIsotropicModule g B H U ∧ IsIsotropicModule g B H V ∧
      ∀ v ∈ g.rootSet H 1, U ⊓ g.weightSpace H v ≠ ⊥ ∧ V ⊓ g.weightSpace H v ≠ ⊥ ∧
        g.weightSpace H v ≤ (U ⊓ g.weightSpace H v) ⊔ (V ⊓ g.weightSpace H v) := by
  have ha : latticePoint c c' (1, 1) ∈ g.rootSet H 1 :=
    (P.mem_odd_iff_latticePoint _).2 ⟨_, by decide, rfl⟩
  obtain ⟨u, hu, hu0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_ne_bot_of_mem_rootSet ha)
  obtain ⟨w, hw, hwu⟩ : ∃ w ∈ g.weightSpace H (latticePoint c c' (1, 1)), w ∉ K ∙ u := by
    by_contra! hcon
    have h1 := Submodule.finrank_mono (SetLike.le_def.2 fun w ↦ hcon w)
    rw [P.finrank_eq_two _ ha, finrank_span_singleton hu0] at h1
    omega
  obtain ⟨U, IU, huU⟩ := P.exists_isIsotropicModule hH h hz hu
  obtain ⟨V, IV, hwV⟩ := P.exists_isIsotropicModule hH h hz hw
  have hU : ∀ v ∈ g.rootSet H 1, U ⊓ g.weightSpace H v ≠ ⊥ := fun v hv ↦
    P.inf_weightSpace_ne_bot hH h hz IU.bracket_mem ha hv
      ((Submodule.ne_bot_iff _).2 ⟨u, ⟨huU, hu⟩, hu0⟩)
  have hV : ∀ v ∈ g.rootSet H 1, V ⊓ g.weightSpace H v ≠ ⊥ := fun v hv ↦
    P.inf_weightSpace_ne_bot hH h hz IV.bracket_mem ha hv
      ((Submodule.ne_bot_iff _).2 ⟨w, ⟨hwV, hw⟩, fun h0 ↦ hwu (h0 ▸ Submodule.zero_mem _)⟩)
  refine ⟨U, V, IU, IV, fun v hv ↦ ⟨hU v hv, hV v hv, ?_⟩⟩
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hU v hv)
  obtain ⟨z, hz', hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV v hv)
  refine (le_span_sup_span (P.finrank_eq_two v hv) hy.2 hz'.2 hy0 fun hzy ↦ ?_).trans
    (sup_le_sup (by simpa using hy) (by simpa using hz'))
  -- otherwise the two submodules have a common root vector of the weight `c + c'`
  have h1 : U ⊓ V ⊓ g.weightSpace H (latticePoint c c' (1, 1)) ≠ ⊥ :=
    P.inf_weightSpace_ne_bot hH h hz (U := U ⊓ V) (fun e he x hx y hy ↦
      ⟨IU.bracket_mem e he x hx y hy.1, IV.bracket_mem e he x hx y hy.2⟩) hv ha
      ((Submodule.ne_bot_iff _).2 ⟨z, ⟨⟨?_, hz'.1⟩, hz'.2⟩, hz0⟩)
  · obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    have h2 := P.inf_weightSpace_le_span hH h IU.form_eq_zero ha (hU _ (hH.neg_mem_rootSet h ha))
      ⟨hk.1.1, hk.2⟩ hk0 ⟨huU, hu⟩
    have h3 := P.inf_weightSpace_le_span hH h IV.form_eq_zero ha (hV _ (hH.neg_mem_rootSet h ha))
      ⟨hk.1.2, hk.2⟩ hk0 ⟨hwV, hw⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h2
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h3
    have hs0 : s ≠ 0 := fun h0 ↦ hu0 (by rw [h0, zero_smul])
    exact hwu (Submodule.mem_span_singleton.2 ⟨t / s, by rw [smul_smul, div_mul_cancel₀ _ hs0]⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 hy.1 hzy

/-- **Recognition of `psl(2|2)` by its roots.** -/
theorem isPsl_two (P : HasPslTwoRoots g B H c c') (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hs : g.IsSimple) : g.IsPsl 2 := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x ↦ eq_zero_of_bracket_eq_zero hs
  obtain ⟨U, V, IU, IV, hUV⟩ := P.exists_isIsotropicModule_pair hH h hz
  let w : Fin 2 ⊕ Fin 2 → ℤ × ℤ := Sum.elim ![(1, 0), (-1, 0)] ![(0, 1), (0, -1)]
  let ε : Fin 2 → Dual K H := fun i ↦ latticePoint c c' (w (Sum.inl i))
  let δ : Fin 2 → Dual K H := fun i ↦ latticePoint c c' (w (Sum.inr i))
  have hw : ∀ i j, Sum.elim ε δ i - Sum.elim ε δ j = latticePoint c c' (w i - w j) := by
    rintro (i | i) (j | j) <;> exact (map_sub _ _ _).symm
  have hform : ∀ i j k l, weightForm B H (ε i - δ j) (ε k - δ l) =
      (2 * weightForm B H c c) * ((if i = k then 1 else 0) - (if j = l then 1 else 0)) := by
    intro i j k l
    have h1 : ∀ i j k l : Fin 2, (w (.inl i) - w (.inr j)).1 * (w (.inl k) - w (.inr l)).1 -
        (w (.inl i) - w (.inr j)).2 * (w (.inl k) - w (.inr l)).2 =
        2 * ((if i = k then 1 else 0) - (if j = l then 1 else 0)) := by decide
    have h2 := congrArg (Int.cast : ℤ → K) (h1 i j k l)
    push_cast at h2
    rw [← map_sub, ← map_sub, latticePoint_apply, latticePoint_apply,
      P.weightForm_smul_add_smul hH h]
    linear_combination weightForm B H c c * h2
  let p := blockParity (Fin 2) (Fin 2)
  have hroot : ∀ i j, i ≠ j → Sum.elim ε δ i - Sum.elim ε δ j ∈ g.rootSet H (p i + p j) := by
    intro i j hij
    have h1 : ∀ i j, i ≠ j →
        (p i + p j = 0 ∧ w i - w j ∈ ({(2, 0), (-2, 0), (0, 2), (0, -2)} : Finset (ℤ × ℤ))) ∨
        (p i + p j = 1 ∧ w i - w j ∈ ({(1, 1), (-1, 1), (1, -1), (-1, -1)} : Finset (ℤ × ℤ))) := by
      decide
    rcases h1 i j hij with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2]
      exact (P.mem_even_iff_latticePoint _).2 ⟨_, h3, hw i j⟩
    · rw [h2]
      exact (P.mem_odd_iff_latticePoint _).2 ⟨_, h3, hw i j⟩
  let T : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Submodule K L :=
    Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ ⊤) fun _ ↦ U) fun _ ↦ Sum.elim (fun _ ↦ V) fun _ ↦ ⊤
  have hIU : ∀ U, IsIsotropicModule g B H U → ∀ e ∈ g.rootSet H 0, ∀ x ∈ U,
      ∀ y ∈ g.weightSpace H e, g.bracket x y ∈ U := fun U IU e he x hx y hy ↦ by
    rw [← neg_eq_iff_eq_neg.2 (g.bracket_eq_neg_of_mem_part_zero
      (weightSpace_le_part_of_mem_rootSet hH h hz he hy) x)]
    exact U.neg_mem (IU.bracket_mem e he y hy x hx)
  have hpair : ∀ v ∈ g.rootSet H 1, ∃ x ∈ U ⊓ g.weightSpace H v,
      ∃ y ∈ V ⊓ g.weightSpace H (-v), B x y ≠ 0 := by
    intro v hv
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hUV v hv).1
    obtain ⟨y, hy, hxy⟩ := hH.exists_form_ne_zero h hx.2 hx0
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      Submodule.mem_sup.1 ((hUV _ (hH.neg_mem_rootSet h hv)).2.2 hy)
    rw [map_add, IU.form_eq_zero x hx.1 y₁ hy₁.1, zero_add] at hxy
    exact ⟨x, hx, y₂, hy₂, hxy⟩
  have R : IsRootLines g B H p (Sum.elim ε δ) (2 * weightForm B H c c) fun i j ↦
      T i j ⊓ g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j) := by
    refine ⟨mul_ne_zero two_ne_zero P.form_self_ne_zero, weightForm_sub_sub hH h hform,
      fun i j _ ↦ inf_le_right, fun i j hij ↦
        inf_le_right.trans (weightSpace_le_part_of_mem_rootSet hH h hz (hroot i j hij)), ?_, ?_, ?_⟩
    · intro i j l hij hjl _ u hu v hv
      refine ⟨?_, ?_⟩
      · have h1 := hroot i j hij
        have h2 := hroot j l hjl
        rcases i with i | i <;> rcases j with j | j <;> rcases l with l | l
        exacts [trivial, IU.bracket_mem _ h1 u hu.2 v hv.1, trivial, hIU U IU _ h2 u hu.1 v hv.2,
          hIU V IV _ h2 u hu.1 v hv.2, trivial, IV.bracket_mem _ h1 u hu.2 v hv.1, trivial]
      · rw [← sub_add_sub_cancel _ (Sum.elim ε δ j)]
        exact g.bracket_mem_weightSpace hH.le_part_zero hu.2 hv.2
    · intro i j l m hij hlm hjl him u hu v hv
      have h1 : ∀ i j l m, i ≠ j → l ≠ m → j ≠ l → i ≠ m →
          (w i - w j + (w l - w m)).1 ^ 2 + (w i - w j + (w l - w m)).2 ^ 2 ∉
            ({0, 2, 4} : Finset ℤ) ∨ (i.isLeft && j.isRight && l.isLeft && m.isRight ||
              i.isRight && j.isLeft && l.isRight && m.isLeft) := by
        decide
      have hu1 := weightSpace_le_part_of_mem_rootSet hH h hz (hroot i j hij) hu.2
      have hv1 := weightSpace_le_part_of_mem_rootSet hH h hz (hroot l m hlm) hv.2
      have h2 := h1 i j l m hij hlm hjl him
      simp only [Bool.or_eq_true, Bool.and_eq_true, Sum.isLeft_iff, Sum.isRight_iff] at h2
      rcases h2 with h2 | ⟨⟨⟨⟨i, rfl⟩, j, rfl⟩, l, rfl⟩, m, rfl⟩ |
        ⟨⟨⟨⟨i, rfl⟩, j, rfl⟩, l, rfl⟩, m, rfl⟩
      · refine P.eq_zero_of_mem hH h ?_ h2
        rw [map_add, ← hw, ← hw]
        exact g.bracket_mem_weightSpace hH.le_part_zero hu.2 hv.2
      · exact IU.bracket_eq_zero hH h hu hu1 hv hv1
      · exact IV.bracket_eq_zero hH h hu hu1 hv hv1
    · intro i j hij
      have h1 := hroot i j hij
      have h2 := neg_sub (Sum.elim ε δ i) (Sum.elim ε δ j)
      have heven : ∃ x ∈ g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j),
          ∃ y ∈ g.weightSpace H (Sum.elim ε δ j - Sum.elim ε δ i), B x y ≠ 0 := by
        obtain ⟨x, hx, hx0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_ne_bot_of_mem_rootSet h1)
        obtain ⟨y, hy, hxy⟩ := hH.exists_form_ne_zero h hx hx0
        exact ⟨x, hx, y, h2 ▸ hy, hxy⟩
      rcases i with i | i <;> rcases j with j | j
      · obtain ⟨x, hx, y, hy, hxy⟩ := heven
        exact ⟨x, ⟨trivial, hx⟩, y, ⟨trivial, hy⟩, hxy⟩
      · rw [← h2]
        exact hpair _ h1
      · obtain ⟨x, hx, y, hy, hxy⟩ := hpair _ (hroot _ _ (Ne.symm hij))
        rw [neg_sub] at hy
        exact ⟨y, hy, x, hx, fun h0 ↦ hxy (h.form_eq_zero_symm
          (weightSpace_le_part_of_mem_rootSet hH h hz (hroot _ _ (Ne.symm hij)) hx.2) h0)⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := heven
        exact ⟨x, ⟨trivial, hx⟩, y, ⟨trivial, hy⟩, hxy⟩
  refine R.isPsl hs hH h le_rfl (fun i j hij u hu hu0 ↦ ?_) (eq_top_iff.2 ?_)
  · have h1 := hroot i j hij
    have heven : Sum.elim ε δ i - Sum.elim ε δ j ∈ g.rootSet H 0 →
        g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j) ≤ K ∙ u := fun h2 v hv ↦ by
      obtain ⟨t, rfl⟩ := exists_eq_smul_of_weightForm_self_ne_zero hH h hz
        (hH.weightForm_self_ne_zero h hz h2.1 h2.2) hu.2 hu0 hv
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    rcases i with i | i <;> rcases j with j | j
    · exact inf_le_right.trans (heven h1)
    · exact P.inf_weightSpace_le_span hH h IU.form_eq_zero h1
        (hUV _ (hH.neg_mem_rootSet h h1)).1 hu hu0
    · exact P.inf_weightSpace_le_span hH h IV.form_eq_zero h1
        (hUV _ (hH.neg_mem_rootSet h h1)).2.1 hu hu0
    · exact inf_le_right.trans (heven h1)
  · rw [← hH.iSup_weightSpace]
    have hle : ∀ i j : Fin 2 ⊕ Fin 2, i ≠ j → ∀ v, v = latticePoint c c' (w i - w j) →
        T i j ⊓ g.weightSpace H v ≤ H ⊔ ⨆ i, ⨆ j, ⨆ (_ : i ≠ j),
          T i j ⊓ g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j) := fun i j hij v hv ↦ by
      rw [hv, ← hw]
      exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl)))
    refine iSup_le fun a ↦ ?_
    by_cases ha : a = 0
    · rw [ha, hH.weightSpace_zero]
      exact le_sup_left
    by_cases ha' : g.weightSpace H a = ⊥
    · rw [ha']
      exact bot_le
    rcases hH.mem_rootSet_union_iff.2 ⟨ha, ha'⟩ with h1 | h1
    · obtain ⟨q, hq, h2⟩ := (P.mem_even_iff_latticePoint a).1 h1
      have h3 : ∀ q ∈ ({(2, 0), (-2, 0), (0, 2), (0, -2)} : Finset (ℤ × ℤ)),
          (∃ i j, i ≠ j ∧ q = w (.inl i) - w (.inl j)) ∨
            ∃ i j, i ≠ j ∧ q = w (.inr i) - w (.inr j) := by decide
      rcases h3 q hq with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
      · exact (le_inf le_top le_rfl).trans (hle _ _ (fun h4 ↦ hij (Sum.inl_injective h4)) a h2)
      · exact (le_inf le_top le_rfl).trans (hle _ _ (fun h4 ↦ hij (Sum.inr_injective h4)) a h2)
    · obtain ⟨q, hq, h2⟩ := (P.mem_odd_iff_latticePoint a).1 h1
      have h3 : ∀ q ∈ ({(1, 1), (-1, 1), (1, -1), (-1, -1)} : Finset (ℤ × ℤ)),
          (∃ i j, q = w (.inl i) - w (.inr j)) ∧ ∃ i j, q = w (.inr i) - w (.inl j) := by decide
      obtain ⟨⟨i, j, h4⟩, i', j', h5⟩ := h3 q hq
      refine (hUV a h1).2.2.trans (sup_le ?_ ?_)
      · exact hle (.inl i) (.inr j) Sum.inl_ne_inr a (h4 ▸ h2)
      · exact hle (.inr i') (.inl j') Sum.inr_ne_inl a (h5 ▸ h2)

end HasPslTwoRoots

end ComparisonTheorems.BasicClassical
