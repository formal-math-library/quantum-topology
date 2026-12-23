/-
Gradings on the homology of a based differential module whose differential preserves the degree
modulo four and which carries a degree-shifting involution of its basis.
-/
import Canon.Lemmas.Filtration.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Two-step filtrations from a basis involution

Let `M` be a vector space with a finite basis `b`, a degree `q : ι → ℤ` on the basis and an
endomorphism `d` that preserves the degree modulo four. Suppose an involution `τ` of the basis
shifts the degree by two (up or down) and the linear map it induces commutes with `d`. If the
homology `ker d / im d` has dimension two, then for the filtration induced on it by the degree
filtration the least and greatest gradings differ by exactly two, they are attained on a basis
of the homology, and each is congruent modulo four to the degree of a basis vector.

This is the linear algebra behind `s_max = s_min + 2` for the Lee homology of a knot.
-/

namespace FilteredComplex

open Module

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
  (b : Basis ι k M) (q : ι → ℤ)

/-- The projection onto the span of the basis vectors whose degree has residue `r` modulo four. -/
noncomputable def residueProj (r : ZMod 4) : M →ₗ[k] M :=
  b.constr k fun i => if ((q i : ℤ) : ZMod 4) = r then b i else 0

/-- The linear map that permutes the basis by `τ`. -/
noncomputable def basisPerm (τ : ι → ι) : M →ₗ[k] M :=
  b.constr k fun i => b (τ i)

theorem residueProj_basis (r : ZMod 4) (i : ι) :
    residueProj b q r (b i) = if ((q i : ℤ) : ZMod 4) = r then b i else 0 := by
  simp [residueProj, Basis.constr_basis]

theorem basisPerm_basis (τ : ι → ι) (i : ι) : basisPerm b τ (b i) = b (τ i) := by
  simp [basisPerm, Basis.constr_basis]

/-- On the span of the basis vectors of residue `s`, the projection of residue `r` is the identity
if `r = s` and zero otherwise. -/
theorem residueProj_of_mem_span (r s : ZMod 4) {x : M}
    (hx : x ∈ Submodule.span k (b '' {j | ((q j : ℤ) : ZMod 4) = s})) :
    residueProj b q r x = if s = r then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    rw [residueProj_basis]
    have hj' : ((q j : ℤ) : ZMod 4) = s := hj
    rw [hj']
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, hy, hz]
    split_ifs <;> simp
  | smul c y _ hy =>
    rw [map_smul, hy]
    split_ifs <;> simp

/-- The residue projections commute with an endomorphism that preserves the degree modulo four. -/
theorem residueProj_comm (d : M →ₗ[k] M)
    (hd : ∀ i, d (b i) ∈ Submodule.span k (b '' {j | ((q j : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4)}))
    (r : ZMod 4) : residueProj b q r ∘ₗ d = d ∘ₗ residueProj b q r := by
  refine b.ext fun i => ?_
  simp only [LinearMap.comp_apply]
  rw [residueProj_of_mem_span b q r _ (hd i), residueProj_basis]
  split_ifs <;> simp

/-- The residue projections add up to the identity. -/
theorem sum_residueProj : ∑ r : ZMod 4, residueProj b q r = LinearMap.id := by
  refine b.ext fun i => ?_
  simp only [LinearMap.sum_apply, residueProj_basis, LinearMap.id_apply]
  rw [Finset.sum_ite_eq]
  simp

/-- The residue projections are orthogonal idempotents. -/
theorem residueProj_comp (r s : ZMod 4) :
    residueProj b q r ∘ₗ residueProj b q s = if r = s then residueProj b q r else 0 := by
  refine b.ext fun i => ?_
  simp only [LinearMap.comp_apply, residueProj_basis]
  by_cases hs : ((q i : ℤ) : ZMod 4) = s
  · rw [if_pos hs, residueProj_basis]
    by_cases hr : r = s
    · subst hr
      simp [residueProj_basis, hs]
    · have : ¬ ((q i : ℤ) : ZMod 4) = r := fun h => hr (h.symm.trans hs)
      simp [hr, this]
  · rw [if_neg hs, map_zero]
    by_cases hr : r = s
    · subst hr
      simp [residueProj_basis, hs]
    · simp [hr]

/-- The permutation map of an involution is an involution. -/
theorem basisPerm_comp_self {τ : ι → ι} (hτ : Function.Involutive τ) :
    basisPerm b τ ∘ₗ basisPerm b τ = LinearMap.id := by
  refine b.ext fun i => ?_
  simp [basisPerm_basis, hτ i]

/-- A permutation that shifts degrees by two intertwines the residue projections of `r` and
`r + 2`. -/
theorem basisPerm_comp_residueProj {τ : ι → ι}
    (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2) (r : ZMod 4) :
    basisPerm b τ ∘ₗ residueProj b q r = residueProj b q (r + 2) ∘ₗ basisPerm b τ := by
  refine b.ext fun i => ?_
  simp only [LinearMap.comp_apply, residueProj_basis, basisPerm_basis]
  have h2 : ((q (τ i) : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4) + 2 := by
    rcases hτq i with h | h
    · rw [h]; push_cast; ring
    · rw [h]; push_cast
      have : (-2 : ZMod 4) = 2 := by decide
      rw [sub_eq_add_neg, this]
  rw [h2]
  by_cases hr : ((q i : ℤ) : ZMod 4) = r
  · simp [hr, basisPerm_basis]
  · have : ¬ ((q i : ℤ) : ZMod 4) + 2 = r + 2 := fun h => hr (add_right_cancel h)
    simp [hr, this]

/-- A permutation that shifts degrees by two carries the `n`-th term of the degree filtration
into the `(n - 2)`-nd. -/
theorem basisPerm_mem_degreeFiltration {τ : ι → ι}
    (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2) {n : ℤ} {x : M}
    (hx : x ∈ degreeFiltration b q n) : basisPerm b τ x ∈ degreeFiltration b q (n - 2) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    rw [basisPerm_basis]
    refine basis_mem_degreeFiltration b q ?_
    have hj' : n ≤ q j := hj
    rcases hτq j with h | h <;> omega
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- The projection of residue `r` carries the `n`-th term of the degree filtration into the
`m`-th, as soon as every integer at least `n` of residue `r` is at least `m`. -/
theorem residueProj_mem_degreeFiltration (r : ZMod 4) {n m : ℤ}
    (hm : ∀ t : ℤ, n ≤ t → (t : ZMod 4) = r → m ≤ t) {x : M}
    (hx : x ∈ degreeFiltration b q n) : residueProj b q r x ∈ degreeFiltration b q m := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    rw [residueProj_basis]
    split_ifs with h
    · exact basis_mem_degreeFiltration b q (hm _ hj h)
    · exact Submodule.zero_mem _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

section Homology

variable (d : M →ₗ[k] M)
  (hd : ∀ i, d (b i) ∈ Submodule.span k (b '' {j | ((q j : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4)}))
  (τ : ι → ι) (hτd : basisPerm b τ ∘ₗ d = d ∘ₗ basisPerm b τ)

/-- The residue projection induced on homology. -/
noncomputable def residueProjH (r : ZMod 4) :
    (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →ₗ[k]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  homologyMap d d (residueProj b q r) (residueProj_comm b q d hd r)

/-- The basis permutation induced on homology. -/
noncomputable def basisPermH :
    (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →ₗ[k]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  homologyMap d d (basisPerm b τ) hτd

theorem sum_residueProjH
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    ∑ r : ZMod 4, residueProjH b q d hd r x = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [residueProjH, homologyMap_mk]
  have hz : z = ∑ r : ZMod 4, (⟨residueProj b q r z,
      map_mem_ker (residueProj_comm b q d hd r) z⟩ : LinearMap.ker d) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only
    rw [← LinearMap.sum_apply, sum_residueProj]
    rfl
  conv_rhs => rw [hz]
  exact (map_sum ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ _ _).symm

theorem residueProjH_residueProjH (r s : ZMod 4)
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    residueProjH b q d hd r (residueProjH b q d hd s x) =
      if r = s then residueProjH b q d hd r x else 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [residueProjH, homologyMap_mk]
  have h := LinearMap.congr_fun (residueProj_comp b q r s) z
  simp only [LinearMap.comp_apply] at h
  split_ifs with hrs
  · congr 1
    apply Subtype.ext
    simp only
    rw [h, if_pos hrs]
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h0 : (⟨residueProj b q r (residueProj b q s z), map_mem_ker
        (residueProj_comm b q d hd r) ⟨_, map_mem_ker (residueProj_comm b q d hd s) z⟩⟩ :
        LinearMap.ker d) = 0 := by
      apply Subtype.ext
      simp only
      rw [h, if_neg hrs]
      rfl
    rw [h0]
    exact Submodule.zero_mem _

theorem basisPermH_basisPermH (hτ : Function.Involutive τ)
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    basisPermH b d τ hτd (basisPermH b d τ hτd x) = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [basisPermH, homologyMap_mk]
  congr 1
  apply Subtype.ext
  simp only
  have h := LinearMap.congr_fun (basisPerm_comp_self b hτ) z
  simpa using h

theorem basisPermH_residueProjH (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2) (r : ZMod 4)
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    basisPermH b d τ hτd (residueProjH b q d hd r x) =
      residueProjH b q d hd (r + 2) (basisPermH b d τ hτd x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [basisPermH, residueProjH, homologyMap_mk]
  congr 1
  apply Subtype.ext
  simp only
  have h := LinearMap.congr_fun (basisPerm_comp_residueProj b q hτq r) z
  simpa using h

theorem basisPermH_mem (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2) {n : ℤ}
    {x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)}
    (hx : x ∈ inducedFiltration d (degreeFiltration b q) n) :
    basisPermH b d τ hτd x ∈ inducedFiltration d (degreeFiltration b q) (n - 2) :=
  homologyMap_mem_inducedFiltration hτd
    (fun _ hy => basisPerm_mem_degreeFiltration b q hτq hy) hx

theorem residueProjH_mem (r : ZMod 4) {n m : ℤ}
    (hm : ∀ t : ℤ, n ≤ t → (t : ZMod 4) = r → m ≤ t)
    {x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)}
    (hx : x ∈ inducedFiltration d (degreeFiltration b q) n) :
    residueProjH b q d hd r x ∈ inducedFiltration d (degreeFiltration b q) m :=
  homologyMap_mem_inducedFiltration (residueProj_comm b q d hd r)
    (fun _ hy => residueProj_mem_degreeFiltration b q r hm hy) hx

/-- If a residue projection does not kill a homology class, some basis vector has that residue. -/
theorem exists_residue_of_residueProjH_ne_zero (r : ZMod 4)
    {x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)}
    (hx : residueProjH b q d hd r x ≠ 0) : ∃ i, ((q i : ℤ) : ZMod 4) = r := by
  by_contra hno
  push Not at hno
  apply hx
  have h0 : residueProj b q r = 0 := by
    refine b.ext fun i => ?_
    rw [residueProj_basis, if_neg (hno i)]
    rfl
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [residueProjH, homologyMap_mk]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have hz : (⟨residueProj b q r z, map_mem_ker (residueProj_comm b q d hd r) z⟩ :
      LinearMap.ker d) = 0 := by
    apply Subtype.ext
    simp only
    rw [h0]
    rfl
  rw [hz]
  exact Submodule.zero_mem _

end Homology

section Main

variable [Finite ι] (d : M →ₗ[k] M)

/-- **Two-step filtration.** Let `d` be an endomorphism of a vector space with a finite basis `b`
and a degree `q` on the basis, such that `d` preserves the degree modulo four. Let `τ` be an
involution of the basis that shifts the degree by two, up or down, and whose linear extension
commutes with `d`. If the homology `ker d / im d` has dimension two, then it has a basis `x, y`
such that, for the filtration induced by the degree filtration, `x` has grading `a` and `y` has
grading `a + 2`, where `a` is the least and `a + 2` the greatest grading of a nonzero class;
moreover `a` and `a + 2` are congruent modulo four to degrees of basis vectors. -/
theorem grading_of_involution
    (hd : ∀ i, d (b i) ∈ Submodule.span k (b '' {j | ((q j : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4)}))
    (τ : ι → ι) (hτ : Function.Involutive τ) (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2)
    (hτd : basisPerm b τ ∘ₗ d = d ∘ₗ basisPerm b τ)
    (hrank : Module.finrank k
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2) :
    ∃ (x y : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (a : ℤ)
      (i j : ι), LinearIndependent k ![x, y] ∧
      HasGrading (inducedFiltration d (degreeFiltration b q)) x a ∧
      HasGrading (inducedFiltration d (degreeFiltration b q)) y (a + 2) ∧
      IsLeast {n | ∃ z, z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration b q)) z n} a ∧
      IsGreatest {n | ∃ z, z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration b q)) z n}
        (a + 2) ∧
      ((a : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4) ∧
      ((a + 2 : ℤ) : ZMod 4) = ((q j : ℤ) : ZMod 4) := by
  classical
  have hanti : Antitone (inducedFiltration d (degreeFiltration b q)) :=
    inducedFiltration_antitone d _ (degreeFiltration_antitone b q)
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_degreeFiltration_bounds b q
  have hStop : inducedFiltration d (degreeFiltration b q) lo = ⊤ :=
    inducedFiltration_eq_top d _ hlo
  have hSbot : inducedFiltration d (degreeFiltration b q) hi = ⊥ :=
    inducedFiltration_eq_bot d _ hhi
  have : Nontrivial (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have : Module.Finite k
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx⟩ := exists_ne
    (0 : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
  -- a residue class on which `x` has a nonzero component
  have hex : ∃ r, residueProjH b q d hd r x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    rw [← sum_residueProjH b q d hd x]
    exact Finset.sum_eq_zero fun r _ => h r
  obtain ⟨r, hr⟩ := hex
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = residueProjH b q d hd r x := ⟨_, rfl⟩
  have hx₀ne : x₀ ≠ 0 := hx₀ ▸ hr
  have hP0 : residueProjH b q d hd r x₀ = x₀ := by
    rw [hx₀, residueProjH_residueProjH, if_pos rfl]
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = basisPermH b d τ hτd x₀ := ⟨_, rfl⟩
  have hXX : basisPermH b d τ hτd x₁ = x₀ := by
    rw [hx₁, basisPermH_basisPermH b d τ hτd hτ]
  have hx₁ne : x₁ ≠ 0 := by
    intro h
    apply hx₀ne
    rw [← hXX, h, map_zero]
  have hP1 : residueProjH b q d hd (r + 2) x₁ = x₁ := by
    rw [hx₁, ← basisPermH_residueProjH b q d hd τ hτd hτq, hP0]
  have hr2 : r ≠ r + 2 := by
    have hall4 : ∀ s : ZMod 4, s ≠ s + 2 := by decide
    exact hall4 r
  have hP01 : residueProjH b q d hd r x₁ = 0 := by
    rw [← hP1, residueProjH_residueProjH, if_neg hr2]
  have hP10 : residueProjH b q d hd (r + 2) x₀ = 0 := by
    rw [← hP0, residueProjH_residueProjH, if_neg (Ne.symm hr2)]
  -- the gradings of the two classes
  obtain ⟨a, ha⟩ := exists_hasGrading hanti hStop hSbot hx₀ne
  obtain ⟨c, hc⟩ := exists_hasGrading hanti hStop hSbot hx₁ne
  have key : ∀ (s : ZMod 4)
      (y : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (n : ℤ),
      residueProjH b q d hd s y = y →
      HasGrading (inducedFiltration d (degreeFiltration b q)) y n → ((n : ℤ) : ZMod 4) = s := by
    intro s y n hPy hy
    by_contra hne
    refine hy.2 ?_
    rw [← hPy]
    refine residueProjH_mem b q d hd s (fun t hnt hts => ?_) hy.1
    rcases eq_or_lt_of_le hnt with h | h
    · exact absurd (h ▸ hts) hne
    · omega
  have ha4 := key r x₀ a hP0 ha
  have hc4 := key (r + 2) x₁ c hP1 hc
  have h1 : a - 2 ≤ c := (hc.mem_iff hanti).1 (hx₁ ▸ basisPermH_mem b q d τ hτd hτq ha.1)
  have h2 : c - 2 ≤ a :=
    (ha.mem_iff hanti).1 (hXX ▸ basisPermH_mem b q d τ hτd hτq hc.1)
  have hdiff : c = a + 2 ∨ c = a - 2 := by
    have h4 : ((c - a - 2 : ℤ) : ZMod 4) = 0 := by
      push_cast
      rw [hc4, ha4]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    omega
  -- the two classes form a basis
  have hli : LinearIndependent k ![x₀, x₁] := by
    rw [LinearIndependent.pair_iff]
    intro α β h
    have hα : α = 0 := by
      have h' := congrArg (residueProjH b q d hd r) h
      rw [map_add, map_smul, map_smul, hP0, hP01, smul_zero, add_zero, map_zero] at h'
      exact (smul_eq_zero.1 h').resolve_right hx₀ne
    have hβ : β = 0 := by
      rw [hα, zero_smul, zero_add] at h
      exact (smul_eq_zero.1 h).resolve_right hx₁ne
    exact ⟨hα, hβ⟩
  have hspan : Submodule.span k (Set.range ![x₀, x₁]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hrank])
  -- every grading of a nonzero class is `a` or `c`
  have hall : ∀ (y : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
      (n : ℤ), HasGrading (inducedFiltration d (degreeFiltration b q)) y n → n = a ∨ n = c := by
    intro y n hy
    have hymem : y ∈ Submodule.span k (Set.range ![x₀, x₁]) := by rw [hspan]; trivial
    have hrange : Set.range ![x₀, x₁] = {x₀, x₁} := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        fin_cases t <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hrange, Submodule.mem_span_pair] at hymem
    obtain ⟨α, β, rfl⟩ := hymem
    by_cases hα : α = 0
    · right
      rw [hα, zero_smul, zero_add] at hy
      have hβ : β ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hy
        exact not_hasGrading_zero n hy
      exact ((hasGrading_smul_iff (IsUnit.mk0 β hβ)).1 hy).unique hanti hc
    · by_cases hβ : β = 0
      · left
        rw [hβ, zero_smul, add_zero] at hy
        exact ((hasGrading_smul_iff (IsUnit.mk0 α hα)).1 hy).unique hanti ha
      · have hna : n ≤ a := by
          have hmem := residueProjH_mem b q d hd r (n := n) (m := n) (fun t ht _ => ht) hy.1
          rw [map_add, map_smul, map_smul, hP0, hP01, smul_zero, add_zero] at hmem
          have hx₀mem : x₀ ∈ inducedFiltration d (degreeFiltration b q) n := by
            have := Submodule.smul_mem _ α⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
          exact (ha.mem_iff hanti).1 hx₀mem
        have hnc : n ≤ c := by
          have hmem := residueProjH_mem b q d hd (r + 2) (n := n) (m := n) (fun t ht _ => ht) hy.1
          rw [map_add, map_smul, map_smul, hP1, hP10, smul_zero, zero_add] at hmem
          have hx₁mem : x₁ ∈ inducedFiltration d (degreeFiltration b q) n := by
            have := Submodule.smul_mem _ β⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hβ, one_smul] at this
          exact (hc.mem_iff hanti).1 hx₁mem
        have hmin : min a c ≤ n := by
          refine (hy.mem_iff hanti).1 (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
            (Submodule.smul_mem _ _ ?_))
          · exact hanti (min_le_left a c) ha.1
          · exact hanti (min_le_right a c) hc.1
        rcases le_total a c with hac | hac
        · left
          rw [min_eq_left hac] at hmin
          omega
        · right
          rw [min_eq_right hac] at hmin
          omega
  obtain ⟨i, hi⟩ := exists_residue_of_residueProjH_ne_zero b q d hd r (hP0.symm ▸ hx₀ne)
  obtain ⟨j, hj⟩ := exists_residue_of_residueProjH_ne_zero b q d hd (r + 2) (hP1.symm ▸ hx₁ne)
  rcases hdiff with hca | hca
  · refine ⟨x₀, x₁, a, i, j, hli, ha, hca ▸ hc, ⟨⟨x₀, hx₀ne, ha⟩, ?_⟩,
      ⟨⟨x₁, hx₁ne, hca ▸ hc⟩, ?_⟩, ?_, ?_⟩
    · rintro n ⟨z, -, hz⟩
      rcases hall z n hz with h | h <;> omega
    · rintro n ⟨z, -, hz⟩
      rcases hall z n hz with h | h <;> omega
    · rw [ha4, hi]
    · rw [← hca, hc4, hj]
  · have hac : c + 2 = a := by omega
    refine ⟨x₁, x₀, c, j, i, LinearIndependent.pair_symm_iff.1 hli, hc, hac.symm ▸ ha,
      ⟨⟨x₁, hx₁ne, hc⟩, ?_⟩, ⟨⟨x₀, hx₀ne, hac.symm ▸ ha⟩, ?_⟩, ?_, ?_⟩
    · rintro n ⟨z, -, hz⟩
      rcases hall z n hz with h | h <;> omega
    · rintro n ⟨z, -, hz⟩
      rcases hall z n hz with h | h <;> omega
    · rw [hc4, hj]
    · rw [hac, ha4, hi]

end Main

end FilteredComplex

/-!
# Two-step filtrations for a matrix differential

`FilteredComplex.grading_of_involution` for the module of functions on a finite type with its
standard basis and an endomorphism given by a matrix of coefficients: the hypotheses become
conditions on the entries of the matrix.
-/

namespace FilteredComplex

open Module

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- The two-step filtration theorem for an endomorphism `d` of the functions on a finite type
whose value on `f` at `y` is `∑ x, f x * A x y`: if the coefficients `A x y` vanish unless the
degrees of `x` and `y` agree modulo four, an involution `τ` of the index set shifts degrees by
two and preserves the coefficients, and the homology of `d` has dimension two, then the least
and greatest gradings of nonzero homology classes are `a` and `a + 2` for some `a` congruent
modulo four to a degree, and they are attained on a basis of the homology. -/
theorem grading_of_involution_pi (d : (ι → k) →ₗ[k] (ι → k)) (A : ι → ι → k)
    (hdA : ∀ f y, d f y = ∑ x, f x * A x y) (q : ι → ℤ)
    (hA : ∀ x y, A x y ≠ 0 → ((q y : ℤ) : ZMod 4) = ((q x : ℤ) : ZMod 4))
    (τ : ι → ι) (hτ : Function.Involutive τ) (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2)
    (hτA : ∀ x y, A (τ x) (τ y) = A x y)
    (hrank : Module.finrank k
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2) :
    ∃ (x y : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (a : ℤ)
      (i j : ι), LinearIndependent k ![x, y] ∧
      HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun k ι) q)) x a ∧
      HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun k ι) q)) y (a + 2) ∧
      IsLeast {n | ∃ z, z ≠ 0 ∧
        HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun k ι) q)) z n} a ∧
      IsGreatest {n | ∃ z, z ≠ 0 ∧
        HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun k ι) q)) z n} (a + 2) ∧
      ((a : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4) ∧
      ((a + 2 : ℤ) : ZMod 4) = ((q j : ℤ) : ZMod 4) := by
  have hrow : ∀ i, d (Pi.basisFun k ι i) = fun y => A i y := by
    intro i
    funext y
    rw [hdA]
    simp [Pi.basisFun_apply, Pi.single_apply]
  have hperm : ∀ f : ι → k, basisPerm (Pi.basisFun k ι) τ f = fun z => f (τ z) := by
    intro f
    have hf : f = ∑ i, f i • Pi.basisFun k ι i := by
      funext z
      simp [Pi.basisFun_apply, Pi.single_apply]
    conv_lhs => rw [hf]
    rw [map_sum]
    simp only [map_smul, basisPerm_basis]
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (τ z)]
    · simp [hτ z]
    · intro i _ hi
      rw [if_neg]
      intro h
      exact hi (by rw [h, hτ i])
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine grading_of_involution (Pi.basisFun k ι) q d ?_ τ hτ hτq ?_ hrank
  · intro i
    have hmem : (fun y => A i y) ∈ Submodule.span k
        ((Pi.basisFun k ι) '' {j | ((q j : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4)}) := by
      rw [(Pi.basisFun k ι).mem_span_image]
      intro j hj
      have hj' : A i j ≠ 0 := by
        simpa [Finsupp.mem_support_iff] using hj
      exact hA i j hj'
    rw [hrow]
    exact hmem
  · refine (Pi.basisFun k ι).ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, basisPerm_basis, hrow, hrow, hperm]
    funext z
    rw [← hτA, hτ z]

end FilteredComplex
