import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Semisimple

/-!
# Semisimple representations by matrices

A representation on `kⁿ` for which the standard basis consists of eigenvectors is semisimple, and
a semisimple representation by upper unitriangular matrices is trivial.
-/

namespace ComplementaryLemmas

variable {k G : Type*} [Field k] [Group G] {n : ℕ}

/-- A representation on `kⁿ` by diagonal matrices is semisimple: `kⁿ` is the sum of the stable
lines spanned by the standard basis vectors. -/
theorem isSemisimpleRepresentation_of_diagonal (ρ : Representation k G (Fin n → k))
    (h : ∀ g i, ∃ c : k, ρ g (Pi.single i 1) = c • Pi.single i 1) :
    ρ.IsSemisimpleRepresentation := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let L (i : Fin n) : Subrepresentation ρ :=
    { toSubmodule := Submodule.span k {Pi.single i 1}
      apply_mem_toSubmodule g v hv := by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
        obtain ⟨c, hc⟩ := h g i
        rw [map_smul, hc]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) }
  have hL (i : Fin n) : IsAtom (L i) := by
    have hatom : IsAtom (L i).toSubmodule :=
      nonzero_span_atom _ (by simp [Pi.single_eq_zero_iff])
    refine ⟨fun h0 => hatom.1 (congrArg Subrepresentation.toSubmodule h0), fun W hW => ?_⟩
    exact Subrepresentation.toSubmodule_injective (hatom.2 _ hW)
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  refine .of_sSup_simples_eq_top ?_
  have hle (i : Fin n) : L i ≤ e.symm (sSup { m | IsSimpleModule (MonoidAlgebra k G) m }) := by
    rw [OrderIso.le_symm_apply]
    exact le_sSup (isSimpleModule_iff_isAtom.2 ((e.isAtom_iff _).2 (hL i)))
  refine eq_top_iff.2 fun v _ => ?_
  change (v : Fin n → k) ∈ (e.symm (sSup { m | IsSimpleModule (MonoidAlgebra k G) m })).toSubmodule
  rw [show (v : Fin n → k) = ∑ i, (v : Fin n → k) i • Pi.single i 1 from pi_eq_sum_univ' v]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (hle i (Submodule.mem_span_singleton_self _))

/-- A semisimple representation by upper unitriangular matrices is trivial: a complement of the
fixed vectors contains no fixed vector other than zero, hence is zero. -/
theorem eq_one_of_isSemisimple_of_unitriangular (ρ : G →* GL (Fin n) k)
    (hss : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp ρ)))
    (htri : ∀ g, (ρ g : Matrix (Fin n) (Fin n) k).BlockTriangular id)
    (hdiag : ∀ g i, (ρ g : Matrix (Fin n) (Fin n) k) i i = 1) : ρ = 1 := by
  set r : Representation k G (Fin n → k) :=
    (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp ρ) with hr
  have hrapp (g : G) (v : Fin n → k) : r g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v := rfl
  -- the fixed vectors
  let F : Subrepresentation r :=
    { toSubmodule := ⨅ g, LinearMap.eqLocus (r g) LinearMap.id
      apply_mem_toSubmodule g v hv := by
        have hv' : ∀ g, r g v = v := by simpa using hv
        rw [hv' g]
        exact hv }
  have hF (v : Fin n → k) : v ∈ F ↔ ∀ g, r g v = v := by
    change v ∈ F.toSubmodule ↔ _
    simp [F]
  obtain ⟨W, hFW⟩ := hss.exists_isCompl F
  -- a stable subspace with a vector supported on the first `m` coordinates has a fixed vector
  have key (m : ℕ) : ∀ w ∈ W, (∀ j : Fin n, m ≤ j → w j = 0) → w = 0 := by
    induction m with
    | zero => exact fun w _ h => funext fun j => h j (Nat.zero_le _)
    | succ m ih =>
      intro w hw h
      have hfix : w ∈ F := (hF w).2 fun g => sub_eq_zero.1 (ih _
        (W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g hw) hw) fun j hj => by
          rw [Pi.sub_apply, hrapp, Matrix.mulVec, dotProduct, Finset.sum_eq_single j, hdiag,
            one_mul, sub_self]
          · intro i _ hij
            rcases lt_or_gt_of_ne hij with hlt | hlt
            · rw [htri g hlt, zero_mul]
            · rw [h i (by have := Fin.lt_def.1 hlt; omega), mul_zero]
          · simp)
      have h0 : w ∈ (F ⊓ W : Subrepresentation r) := ⟨hfix, hw⟩
      rw [hFW.inf_eq_bot] at h0
      exact h0
  have hW : W = ⊥ := eq_bot_iff.2 fun w hw => key n w hw fun j hj => absurd j.2 (by omega)
  have hFtop : F = ⊤ := by simpa [hW] using hFW.sup_eq_top
  ext g i j
  have := congrFun ((hF (Pi.single j 1)).1 (hFtop ▸ trivial) g) i
  rw [hrapp, Matrix.mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply] using this

end ComplementaryLemmas
