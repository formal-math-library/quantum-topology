import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Form

/-!
# The irreducible quotient of a vacuum representation

The kernel of the contravariant form is the largest stable subspace without the vacuum. The
quotient by it is irreducible, and the form on it is nondegenerate.
-/

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}
  (H : IsVacuum L c Ω)

include H

/-- The quotient by a stable subspace without the vacuum. -/
theorem IsVacuum.quotient {W : Submodule ℂ V} (hW : ∀ n, W ≤ W.comap (L n)) (hΩ : Ω ∉ W) :
    IsVacuum (fun n => W.mapQ W (L n) (hW n)) c (W.mkQ Ω) where
  commutator m n v := by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    have h := congrArg W.mkQ (H.commutator m n v)
    rw [map_add, map_add, map_smul, map_smul] at h
    exact h
  apply_vacuum n hn := by
    have h := congrArg W.mkQ (H.apply_vacuum n hn)
    rwa [map_zero] at h
  ne_zero h := hΩ ((Submodule.Quotient.mk_eq_zero W).1 h)
  eq_top U hΩU hU := by
    have h := H.eq_top (U.comap W.mkQ) hΩU fun n v hv => hU n _ hv
    refine (Submodule.eq_top_iff').2 fun v => ?_
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    have hv : v ∈ U.comap W.mkQ := h ▸ Submodule.mem_top
    exact hv

variable {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : IsContravariant L Ω B)

include hB

/-- The form pairs the vacuum with a vector to the coefficient of the vacuum. -/
theorem IsVacuum.form_vacuum {ε : V →ₗ[ℂ] ℂ} (hΩ : ε Ω = 1) (hε : ∀ n ≤ 0, ∀ v, ε (L n v) = 0) :
    B Ω = ε := by
  refine LinearMap.ext_on_range H.span_descendant fun l => ?_
  cases l with
  | nil => rw [descendant_nil, hB.apply_vacuum, hΩ]
  | cons n l =>
    rw [descendant_cons, hε _ (by omega), hB.symm, hB.adjoint, hB.symm, H.apply_vacuum _ (by omega),
      map_zero, LinearMap.zero_apply]

/-- A stable subspace without the vacuum lies in the kernel of the form. -/
theorem IsVacuum.form_eq_zero {W : Submodule ℂ V} (hW : ∀ n, W ≤ W.comap (L n)) (hΩ : Ω ∉ W)
    {w : V} (hw : w ∈ W) : B w = 0 := by
  obtain ⟨ε, hε, hε'⟩ := (H.quotient hW hΩ).exists_coefficient
  have h := H.form_vacuum hB (ε := ε ∘ₗ W.mkQ) hε fun n hn v => hε' n hn (W.mkQ v)
  refine LinearMap.ext_on_range H.span_descendant fun l => ?_
  rw [hB.symm, LinearMap.zero_apply]
  induction l generalizing w with
  | nil =>
    rw [descendant_nil, h, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).2 hw, map_zero]
  | cons n l ih => rw [descendant_cons, hB.adjoint, ih (hW _ hw)]

/-- If the form is nondegenerate, the representation is irreducible. -/
theorem IsVacuum.eq_bot_or_eq_top (hB' : ∀ v, B v = 0 → v = 0) {W : Submodule ℂ V}
    (hW : ∀ n, ∀ v ∈ W, L n v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hΩ : Ω ∈ W
  · exact Or.inr (H.eq_top W hΩ hW)
  · exact Or.inl ((Submodule.eq_bot_iff W).2 fun w hw => hB' w (H.form_eq_zero hB hW hΩ hw))

omit H in
theorem IsContravariant.ker_le_comap (n : ℤ) :
    LinearMap.ker B ≤ (LinearMap.ker B).comap (L n) := fun v hv => by
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  refine LinearMap.ext fun w => ?_
  rw [hB.adjoint, LinearMap.mem_ker.1 hv, LinearMap.zero_apply, LinearMap.zero_apply]

omit H in
/-- The form on the quotient by its kernel. -/
theorem IsContravariant.exists_quotient :
    ∃ B' : (V ⧸ LinearMap.ker B) →ₗ[ℂ] (V ⧸ LinearMap.ker B) →ₗ[ℂ] ℂ,
      IsContravariant (fun n => (LinearMap.ker B).mapQ _ (L n) (hB.ker_le_comap n))
        ((LinearMap.ker B).mkQ Ω) B' ∧ ∀ v, B' v = 0 → v = 0 := by
  have hker : LinearMap.ker B ≤ LinearMap.ker ((LinearMap.ker B).liftQ B le_rfl).flip := by
    refine fun v hv => LinearMap.mem_ker.2 (LinearMap.ext fun u => ?_)
    obtain ⟨u, rfl⟩ := (LinearMap.ker B).mkQ_surjective u
    change B u v = 0
    rw [hB.symm, LinearMap.mem_ker.1 hv, LinearMap.zero_apply]
  refine ⟨(LinearMap.ker B).liftQ _ hker, ⟨hB.apply_vacuum, fun n u v => ?_, fun u v => ?_⟩,
    fun v hv => ?_⟩
  · obtain ⟨u, rfl⟩ := (LinearMap.ker B).mkQ_surjective u
    obtain ⟨v, rfl⟩ := (LinearMap.ker B).mkQ_surjective v
    have h := hB.adjoint (-n) v u
    rw [neg_neg] at h
    exact h.symm
  · obtain ⟨u, rfl⟩ := (LinearMap.ker B).mkQ_surjective u
    obtain ⟨v, rfl⟩ := (LinearMap.ker B).mkQ_surjective v
    exact hB.symm v u
  · obtain ⟨v, rfl⟩ := (LinearMap.ker B).mkQ_surjective v
    refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (LinearMap.ext fun u => ?_))
    rw [hB.symm]
    exact LinearMap.congr_fun hv ((LinearMap.ker B).mkQ u)

end ComplementaryLemmas.VirasoroVacuum
