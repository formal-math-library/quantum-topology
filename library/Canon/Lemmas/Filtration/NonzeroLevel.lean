/-
The least level of a filtration whose inclusion is non-zero on homology.
-/
import Canon.Lemmas.Filtration.Basic

/-!
# Levels of a filtration with non-zero image in homology

For an endomorphism `d` of a module and a family `F` of submodules, the term
`FilteredComplex.inducedFiltration d F n` of the induced filtration is the image in the homology
of `d` of the cycles that lie in `F n`.  It is non-zero exactly when some cycle of `F n` is not a
boundary, and for an increasing family the least such level is characterised by two conditions.
For the quotient by a submodule that `d` maps into itself, with the images of the `F n`, the
condition is stated with elements of the module itself
(`FilteredComplex.inducedFiltration_mapQ_ne_bot_iff`).
-/

namespace FilteredComplex

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The `n`-th term of the induced filtration is non-zero exactly when some cycle lying in
`F n` is not a boundary. -/
theorem inducedFiltration_ne_bot_iff (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (n : ℤ) :
    inducedFiltration d F n ≠ ⊥ ↔ ∃ c ∈ F n, d c = 0 ∧ c ∉ LinearMap.range d := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hx0⟩
    obtain ⟨z, hz, rfl⟩ := (mem_inducedFiltration_iff d F).1 hx
    refine ⟨z, hz, LinearMap.mem_ker.1 z.2, fun hr => hx0 ?_⟩
    exact (Submodule.Quotient.mk_eq_zero
      ((LinearMap.range d).submoduleOf (LinearMap.ker d))).2 hr
  · rintro ⟨c, hc, hdc, hr⟩
    refine ⟨Submodule.Quotient.mk ⟨c, LinearMap.mem_ker.2 hdc⟩,
      mk_mem_inducedFiltration d F ⟨c, LinearMap.mem_ker.2 hdc⟩ hc, fun h0 => hr ?_⟩
    exact (Submodule.Quotient.mk_eq_zero
      ((LinearMap.range d).submoduleOf (LinearMap.ker d))).1 h0

/-- For an increasing family `F`, the integer `n` is the least level whose term of the induced
filtration is non-zero exactly when some cycle of `F n` is not a boundary and every cycle of
`F (n - 1)` is a boundary. -/
theorem isLeast_inducedFiltration_ne_bot_iff (d : M →ₗ[R] M) {F : ℤ → Submodule R M}
    (hF : Monotone F) (n : ℤ) :
    IsLeast {k : ℤ | inducedFiltration d F k ≠ ⊥} n ↔
      (∃ c ∈ F n, d c = 0 ∧ c ∉ LinearMap.range d) ∧
        ∀ c ∈ F (n - 1), d c = 0 → c ∈ LinearMap.range d := by
  constructor
  · rintro ⟨hn, hl⟩
    refine ⟨(inducedFiltration_ne_bot_iff d F n).1 hn, fun c hc hdc => ?_⟩
    by_contra hr
    have := hl ((inducedFiltration_ne_bot_iff d F (n - 1)).2 ⟨c, hc, hdc, hr⟩)
    omega
  · rintro ⟨hn, hl⟩
    refine ⟨(inducedFiltration_ne_bot_iff d F n).2 hn, fun k hk => ?_⟩
    by_contra hkn
    obtain ⟨c, hc, hdc, hr⟩ := (inducedFiltration_ne_bot_iff d F k).1 hk
    exact hr (hl c (hF (by omega) hc) hdc)

/-- For an increasing family `F`, the integer `n` is the least level whose term of the induced
filtration is non-zero exactly when the `n`-th term is non-zero and the term before it is zero. -/
theorem isLeast_inducedFiltration_ne_bot_iff_pred (d : M →ₗ[R] M) {F : ℤ → Submodule R M}
    (hF : Monotone F) (n : ℤ) :
    IsLeast {k : ℤ | inducedFiltration d F k ≠ ⊥} n ↔
      inducedFiltration d F n ≠ ⊥ ∧ inducedFiltration d F (n - 1) = ⊥ := by
  have h : inducedFiltration d F (n - 1) = ⊥ ↔
      ∀ c ∈ F (n - 1), d c = 0 → c ∈ LinearMap.range d := by
    rw [← not_iff_not, ← ne_eq, inducedFiltration_ne_bot_iff]
    simp only [not_forall, exists_prop]
  rw [isLeast_inducedFiltration_ne_bot_iff d hF, inducedFiltration_ne_bot_iff, h]

/-- **The quotient by a submodule.**  Let the endomorphism `d` map the submodule `N` into itself.
For the endomorphism induced by `d` on the quotient by `N` and the images of the members of a
family `F`, the `n`-th term of the induced filtration is non-zero exactly when some element `c`
of `F n` with `d c` in `N` differs from every `d e` by an element that is not in `N`. -/
theorem inducedFiltration_mapQ_ne_bot_iff (N : Submodule R M) (d : M →ₗ[R] M)
    (h : N ≤ N.comap d) (F : ℤ → Submodule R M) (n : ℤ) :
    inducedFiltration (N.mapQ N d h) (fun k => (F k).map N.mkQ) n ≠ ⊥ ↔
      ∃ c ∈ F n, d c ∈ N ∧ ∀ e, c - d e ∉ N := by
  rw [inducedFiltration_ne_bot_iff]
  constructor
  · rintro ⟨z, hz, hdz, hzr⟩
    obtain ⟨c, hc, rfl⟩ := hz
    refine ⟨c, hc, ?_, fun e he => hzr ⟨N.mkQ e, ?_⟩⟩
    · rwa [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hdz
    · rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, eq_comm,
        Submodule.Quotient.eq]
      exact he
  · rintro ⟨c, hc, hdc, hce⟩
    refine ⟨N.mkQ c, ⟨c, hc, rfl⟩, ?_, ?_⟩
    · rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hdc
    · rintro ⟨q, hq⟩
      obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, eq_comm,
        Submodule.Quotient.eq] at hq
      exact hce e hq

/-- A linear equivalence that intertwines two endomorphisms and matches the level `n` of two
families carries the statement that the `n`-th term of the induced filtration is non-zero from
one side to the other. -/
theorem inducedFiltration_ne_bot_iff_of_equiv {M' : Type*} [AddCommGroup M'] [Module R M']
    (Φ : M ≃ₗ[R] M') {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} (hΦ : ∀ c, Φ (d c) = d' (Φ c))
    {F : ℤ → Submodule R M} {F' : ℤ → Submodule R M'} {n : ℤ}
    (hF : ∀ c, c ∈ F n ↔ Φ c ∈ F' n) :
    inducedFiltration d F n ≠ ⊥ ↔ inducedFiltration d' F' n ≠ ⊥ := by
  rw [inducedFiltration_ne_bot_iff, inducedFiltration_ne_bot_iff]
  constructor
  · rintro ⟨c, hc, hdc, hr⟩
    refine ⟨Φ c, (hF c).1 hc, by rw [← hΦ, hdc, map_zero], ?_⟩
    rintro ⟨b, hb⟩
    refine hr ⟨Φ.symm b, Φ.injective ?_⟩
    rw [hΦ, LinearEquiv.apply_symm_apply]
    exact hb
  · rintro ⟨c, hc, hdc, hr⟩
    refine ⟨Φ.symm c, (hF _).2 (by simpa using hc), Φ.injective ?_, ?_⟩
    · rw [hΦ, LinearEquiv.apply_symm_apply, hdc, map_zero]
    · rintro ⟨b, hb⟩
      refine hr ⟨Φ b, ?_⟩
      rw [← hΦ, hb, LinearEquiv.apply_symm_apply]

end FilteredComplex
