/-
Recognition of the projective special linear Lie superalgebras by root lines.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.RootLines
import Canon.Lemmas.ComparisonTheorems.BasicClassical.TrivialCentre

/-!
# Recognition of `psl(n|n)` by root lines

A simple metrized Lie superalgebra with a Cartan subspace whose root spaces are made of lines that
behave like the lines of the matrix units of size `n + n` is isomorphic to `psl(n|n)`: the matrix
units in these lines give a homomorphism from the matrices of supertrace zero, its image is an
ideal and its kernel consists of the scalar matrices.

## Main statements

* `ComparisonTheorems.BasicClassical.IsRootLines.isPsl`
-/

open Matrix LieSuperalgebraB LieSuper

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

namespace IsRootLines

variable {I : Type*} [DecidableEq I] {ε : I → ZMod 2} {e : I → Module.Dual K H} {c : K}
  {ℓ : I → I → Submodule K L}

/-- The weights `e i` are different when there are at least three of them. -/
theorem sub_ne_zero (R : IsRootLines g B H ε e c ℓ) (hI : ∀ i j : I, ∃ l, l ≠ i ∧ l ≠ j) {i j : I}
    (hij : i ≠ j) : e i - e j ≠ 0 := by
  intro h0
  obtain ⟨l, hli, hlj⟩ := hI i j
  have h1 := R.weightForm_sub i l i j
  rw [h0, weightForm_zero_right] at h1
  have h2 : sign K (ε i) ≠ 0 := fun h2 => by
    have h3 := sign_mul_self K (ε i)
    rw [h2, mul_zero] at h3
    exact zero_ne_one h3
  refine mul_ne_zero R.ne_zero h2 ?_
  rw [h1]
  simp [signedDiag, Ne.symm hli, Ne.symm hlj, Ne.symm hij]

/-- Vectors of two lines that are not opposite are orthogonal. -/
theorem form_eq_zero [FiniteDimensional K L] (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (R : IsRootLines g B H ε e c ℓ) (hI : ∀ i j : I, ∃ l, l ≠ i ∧ l ≠ j) {i j l m : I}
    (hij : i ≠ j) (hlm : l ≠ m) (hne : ¬(l = i ∧ m = j)) {u v : L} (hu : u ∈ ℓ l m)
    (hv : v ∈ ℓ j i) : B u v = 0 := by
  by_cases h0 : (e l - e m) + (e j - e i) = 0
  swap
  · exact h.form_eq_zero_of_mem_weightSpace hH.le_part_zero h0 (R.le_weightSpace l m hlm hu)
      (R.le_weightSpace j i (Ne.symm hij) hv)
  have hmj : m ≠ j := by
    rintro rfl
    refine R.sub_ne_zero hI (i := l) (j := i) (fun hli => hne ⟨hli, rfl⟩) ?_
    rw [← h0]
    abel
  have hli : l ≠ i := by
    rintro rfl
    refine R.sub_ne_zero hI (Ne.symm hmj) ?_
    rw [← h0]
    abel
  have h1 := hH.bracket_eq_form_smul_coweight h (R.le_weightSpace l m hlm hu)
    (by rw [neg_eq_of_add_eq_zero_right h0]; exact R.le_weightSpace j i (Ne.symm hij) hv)
  rw [R.bracket_eq_zero l m j i hlm (Ne.symm hij) hmj hli _ hu _ hv, eq_comm, smul_eq_zero] at h1
  refine h1.resolve_right fun h2 => R.sub_ne_zero hI hlm ?_
  exact (hH.coweight_eq_zero_iff h).1 (Subtype.ext h2)

variable [Fintype I]

/-- **The homomorphism given by root lines.**  A simple metrized Lie superalgebra with a Cartan
subspace `H` whose root spaces are spanned by lines that behave like those of the matrix units is
the quotient of the matrices of supertrace zero by the scalar matrices among them. -/
theorem exists_linearMap [FiniteDimensional K L] (hs : g.IsSimple) (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (R : IsRootLines g B H ε e c ℓ) (hI : ∀ i j : I, ∃ l, l ≠ i ∧ l ≠ j)
    {o : I} (ho : ε o = 0) (hline : ∀ i j, i ≠ j → ∀ u ∈ ℓ i j, u ≠ 0 → ℓ i j ≤ K ∙ u)
    (htop : H ⊔ ⨆ i, ⨆ j, ⨆ (_ : i ≠ j), ℓ i j = ⊤) :
    ∃ φ : Matrix I I K →ₗ[K] L,
      (∀ (i : ZMod 2) (X : Matrix I I K), X ∈ parityPart ε i → φ X ∈ g.part i) ∧
      (∀ X ∈ LinearMap.ker (Matrix.supertrace (R := K) ε),
        ∀ Y ∈ LinearMap.ker (Matrix.supertrace (R := K) ε),
          φ (superCommutator (parityPart (R := K) ε) X Y) = g.bracket (φ X) (φ Y)) ∧
      (∀ x : L, ∃ X ∈ LinearMap.ker (Matrix.supertrace (R := K) ε), φ X = x) ∧
      ∀ X ∈ LinearMap.ker (Matrix.supertrace (R := K) ε), φ X = 0 ↔ X ∈ K ∙ (1 : Matrix I I K) := by
  obtain ⟨E, k, M, hE, hform, hk⟩ := R.exists_isMatrixUnits hH h ho
  have hbr := fun X hX Y hY => M.toLinearMap_superCommutator (X := X) (Y := Y) hX hY
  set φ : Matrix I I K →ₗ[K] L := IsMatrixUnits.toLinearMap ε E k with hφ
  have hE0 : ∀ i j, i ≠ j → E i j ≠ 0 := fun i j hij h0 => hform i j hij (by
    rw [h0, map_zero, LinearMap.zero_apply])
  have hφE : ∀ i j, i ≠ j → φ (single i j (1 : K)) = E i j := fun i j hij =>
    IsMatrixUnits.toLinearMap_single hij
  -- the image is an ideal
  have hsurj : (LinearMap.ker (Matrix.supertrace (R := K) ε)).map φ = ⊤ := by
    have hEJ : ∀ i j, i ≠ j → E i j ∈ (LinearMap.ker (Matrix.supertrace (R := K) ε)).map φ :=
      fun i j hij => ⟨single i j 1, single_mem_ker_supertrace ε hij, hφE i j hij⟩
    refine (hs.2 _ ⟨?_, fun x y hy => ?_⟩).resolve_left fun h0 => ?_
    · rintro _ ⟨Y, hY, rfl⟩
      obtain ⟨Y₀, hY₀, Y₁, hY₁, rfl⟩ := Submodule.mem_sup.1 (ker_supertrace_graded ε hY)
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨Y₀, hY₀.1, rfl⟩, M.toLinearMap_mem_part hY₀.2⟩
        ⟨⟨Y₁, hY₁.1, rfl⟩, M.toLinearMap_mem_part hY₁.2⟩
    · have hx : x ∈ H ⊔ (LinearMap.ker (Matrix.supertrace (R := K) ε)).map φ := by
        refine (sup_le_sup_left (iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_) H)
          (htop ▸ Submodule.mem_top : x ∈ H ⊔ ⨆ i, ⨆ j, ⨆ (_ : i ≠ j), ℓ i j)
        exact (hline i j hij _ (hE i j hij) (hE0 i j hij)).trans
          ((Submodule.span_singleton_le_iff_mem _ _).2 (hEJ i j hij))
      obtain ⟨x₀, hx₀, x₁, ⟨X, hX, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, LinearMap.add_apply]
      obtain ⟨Y, hY, rfl⟩ := hy
      refine Submodule.add_mem _ ?_ ⟨_, ker_supertrace_closed ε X hX Y hY, hbr X hX Y hY⟩
      have h1 : Y ∈ ((LinearMap.ker (Matrix.supertrace (R := K) ε)).map φ).comap
          ((g.bracket x₀).comp φ) := by
        refine mem_of_single_mem_of_supertrace ε (fun i j hij => ?_) (fun a b => ?_) hY
        · rw [Submodule.mem_comap, LinearMap.comp_apply, hφE i j hij,
            R.le_weightSpace i j hij (hE i j hij) ⟨x₀, hx₀⟩]
          exact Submodule.smul_mem _ _ (hEJ i j hij)
        · rw [← diagonal_signedDiag, Submodule.mem_comap, LinearMap.comp_apply, hφ,
            IsMatrixUnits.toLinearMap_diagonal,
            hH.bracket_eq_zero x₀ hx₀ _ (H.sub_mem (hk a) (hk b))]
          exact Submodule.zero_mem _
      exact h1
    · obtain ⟨i, hi, -⟩ := hI o o
      exact hE0 i o hi ((Submodule.mem_bot K).1 (h0 ▸ hEJ i o hi))
  refine ⟨φ, fun i X hX => M.toLinearMap_mem_part hX, hbr, fun x => ?_, fun X hX => ⟨fun hX0 => ?_,
    fun hX1 => ?_⟩⟩
  · obtain ⟨X, hX, hXx⟩ := (hsurj ▸ Submodule.mem_top :
      x ∈ (LinearMap.ker (Matrix.supertrace (R := K) ε)).map φ)
    exact ⟨X, hX, hXx⟩
  · -- the entries off the diagonal vanish
    have hcoef : ∀ i j, i ≠ j → ∀ X, B (φ X) (E j i) = X i j * B (E i j) (E j i) := by
      intro i j hij X
      have h1 : (B.flip (E j i)).comp φ = B (E i j) (E j i) • Matrix.entryLinearMap K K i j := by
        refine Matrix.ext_linearMap K fun l m => LinearMap.ext_ring ?_
        change B (φ (single l m 1)) (E j i) = B (E i j) (E j i) * single l m (1 : K) i j
        by_cases hlm : l = m
        · subst hlm
          have h2 : φ (single l l (1 : K)) ∈ g.weightSpace H 0 := by
            rw [hH.weightSpace_zero, hφ, IsMatrixUnits.toLinearMap, Matrix.liftLinear_single,
              LinearMap.toSpanSingleton_apply, one_smul, if_pos rfl]
            exact H.smul_mem _ (hk l)
          rw [single_apply, if_neg fun h => hij (h.1.symm.trans h.2), mul_zero]
          refine h.form_eq_zero_of_mem_weightSpace hH.le_part_zero ?_ h2
            (R.le_weightSpace j i (Ne.symm hij) (hE j i (Ne.symm hij)))
          rw [zero_add]
          exact R.sub_ne_zero hI (Ne.symm hij)
        · rw [hφE l m hlm, single_apply]
          split_ifs with h2
          · rw [h2.1, h2.2, mul_one]
          · rw [mul_zero]
            exact R.form_eq_zero hH h hI hij hlm h2 (hE l m hlm) (hE j i (Ne.symm hij))
      have h2 := LinearMap.congr_fun h1 X
      rwa [LinearMap.smul_apply, smul_eq_mul, mul_comm] at h2
    have hoff : ∀ i j, i ≠ j → X i j = 0 := fun i j hij => by
      have h1 := hcoef i j hij X
      rw [hX0, map_zero, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h1
      exact h1.resolve_right (hform i j hij)
    have hXd : X = diagonal fun i => X i i := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ hij, hoff i j hij]
    have hdiag : ∀ i, X i i = X o o := by
      intro i
      by_cases hi : i = o
      · rw [hi]
      have h1 := hbr X hX _ (single_mem_ker_supertrace ε hi)
      rw [hX0, map_zero, LinearMap.zero_apply, hXd, superCommutator_diagonal_single, map_smul,
        hφE i o hi, smul_eq_zero] at h1
      exact sub_eq_zero.1 (h1.resolve_right (hE0 i o hi))
    refine Submodule.mem_span_singleton.2 ⟨X o o, ?_⟩
    rw [hXd, smul_one_eq_diagonal]
    congr 1
    funext i
    rw [diagonal_apply_eq, hdiag i]
  · refine eq_zero_of_bracket_eq_zero hs (LinearMap.ext fun y => ?_)
    obtain ⟨Y, hY, rfl⟩ := (hsurj ▸ Submodule.mem_top :
      y ∈ (LinearMap.ker (Matrix.supertrace (R := K) ε)).map φ)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hX1
    rw [← hbr _ hX Y hY, map_smul, LinearMap.smul_apply, (mem_superCenter_iff _).1
      (mem_superCenter_of_mem_zero (one_mem_parityPart ε) fun u => by rw [mul_one, one_mul]) Y,
      smul_zero, map_zero, LinearMap.zero_apply]

/-- Among `n + n` indices, `n ≥ 2`, there is one that differs from two given ones. -/
theorem exists_ne_ne {n : ℕ} (hn : 2 ≤ n) (i j : Fin n ⊕ Fin n) : ∃ l, l ≠ i ∧ l ≠ j := by
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j} : Finset (Fin n ⊕ Fin n)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin n ⊕ Fin n)).card ≤ 2 :=
      (Finset.card_le_card fun l _ => hcon l).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl⟩

omit [DecidableEq I] [Fintype I] in
/-- **Recognition of `psl(n|n)` by root lines.**  A simple metrized Lie superalgebra with a Cartan
subspace `H` whose root spaces are spanned by lines that behave like those of the matrix units of
size `n + n`, `n ≥ 2`, is isomorphic to `psl(n|n)`. -/
theorem isPsl [FiniteDimensional K L] (hs : g.IsSimple) (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {n : ℕ} (hn : 2 ≤ n) {e : Fin n ⊕ Fin n → Module.Dual K H}
    {ℓ : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Submodule K L}
    (R : IsRootLines g B H (blockParity (Fin n) (Fin n)) e c ℓ)
    (hline : ∀ i j, i ≠ j → ∀ u ∈ ℓ i j, u ≠ 0 → ℓ i j ≤ K ∙ u)
    (htop : H ⊔ ⨆ i, ⨆ j, ⨆ (_ : i ≠ j), ℓ i j = ⊤) : g.IsPsl n := by
  obtain ⟨φ, hp, hb, hsurj, hker⟩ := R.exists_linearMap hs hH h (exists_ne_ne hn)
    (o := Sum.inl ⟨0, by omega⟩) rfl hline htop
  refine ⟨ker_supertrace_closed _, ker_supertrace_graded _,
    φ.comp (LinearMap.ker (Matrix.supertrace (R := K) (blockParity (Fin n) (Fin n)))).subtype,
    fun x => ?_, fun X => hker X X.2, fun i X hX => hp i X hX, fun X Y Z hZ => ?_⟩
  · obtain ⟨X, hX, hXx⟩ := hsurj x
    exact ⟨⟨X, hX⟩, hXx⟩
  · change φ Z = _
    rw [hZ]
    exact hb X X.2 Y Y.2

end IsRootLines

end ComparisonTheorems.BasicClassical
