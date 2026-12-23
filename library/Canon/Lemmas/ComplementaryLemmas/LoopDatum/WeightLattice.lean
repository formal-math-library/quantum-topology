import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# The weight lattice of a semisimple Lie algebra

Let `g` be a Lie algebra of characteristic zero with nondegenerate Killing form and `H` a splitting
Cartan subalgebra. The weight lattice consists of the linear forms on `H` that are integral on the
coroots. It contains the roots, it is spanned by a basis of the dual of `H` (the fundamental
weights), and its forms are integral on the Cartan element of every `sl₂`-triple of eigenvectors.
-/

open LieAlgebra LieAlgebra.IsKilling LieModule Module

namespace ComplementaryLemmas

variable {k g : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
  [IsKilling k g] (H : LieSubalgebra k g) [H.IsCartanSubalgebra] [IsTriangularizable k H g]

/-- The weight lattice: the linear forms on the Cartan subalgebra integral on the coroots. -/
noncomputable def weightLattice : Submodule ℤ (Dual k H) where
  carrier := {l | ∀ α : Weight k H g, ∃ n : ℤ, l (coroot α) = n}
  zero_mem' α := ⟨0, by simp⟩
  add_mem' {l l'} h h' α := by
    obtain ⟨n, hn⟩ := h α
    obtain ⟨n', hn'⟩ := h' α
    exact ⟨n + n', by simp [hn, hn']⟩
  smul_mem' c l h α := by
    obtain ⟨n, hn⟩ := h α
    exact ⟨c * n, by simp [hn]⟩

variable {H}

/-- The weights of the adjoint representation lie in the weight lattice. -/
theorem toLinear_mem_weightLattice (β : Weight k H g) : β.toLinear ∈ weightLattice H := fun α ↦
  ⟨chainBotCoeff α β - chainTopCoeff α β, by simpa using apply_coroot_eq_cast α β⟩

variable (H)

/-- The fundamental weights are a basis of the dual of the Cartan subalgebra and span the weight
lattice. -/
theorem exists_basis_weightLattice : ∃ s : Set (Dual k H), LinearIndepOn k id s ∧
    Submodule.span k s = ⊤ ∧ Submodule.span ℤ s = weightLattice H := by
  classical
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  let c := b.toCoweightBasis
  refine ⟨Set.range c.dualBasis, c.dualBasis.linearIndependent.linearIndepOn_id,
    c.dualBasis.span_eq, le_antisymm (Submodule.span_le.2 ?_) fun l hl ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩ α
    by_cases hα : α.IsZero
    · exact ⟨0, by simp [coroot_eq_zero_iff.2 hα]⟩
    have hα' : α ∈ H.root := by simpa using hα
    have h := b.coroot_mem_span_int ⟨α, hα'⟩
    rw [rootSystem_coroot_apply] at h
    change ∃ n : ℤ, c.dualBasis i (coroot α) = n
    generalize coroot α = y at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [← b.toCoweightBasis_apply ⟨j, hj⟩, Basis.dualBasis_apply_self]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [map_add, hm, hn, Int.cast_add]⟩
    | smul a x _ hx =>
      obtain ⟨n, hn⟩ := hx
      exact ⟨a * n, by rw [map_zsmul, hn, zsmul_eq_mul, Int.cast_mul]⟩
  · rw [← c.sum_dual_apply_smul_coord l]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨n, hn⟩ := hl (i : H.root).1
    rw [b.toCoweightBasis_apply i, rootSystem_coroot_apply, hn,
      show (n : k) • c.coord i = n • c.coord i from LinearMap.ext fun x ↦ by simp]
    exact Submodule.smul_mem _ n (Submodule.subset_span ⟨i, congrFun c.coe_dualBasis i⟩)

/-- A Lie algebra with nondegenerate Killing form is spanned by eigenvectors of the Cartan
subalgebra whose weights lie in the weight lattice. -/
theorem iSup_eigenspace_weightLattice :
    ⨆ μ ∈ weightLattice H, ⨅ x : H, (ad k g x).eigenspace (μ x) = ⊤ := by
  have h := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' k H g)
  rw [LieSubmodule.iSup_toSubmodule] at h
  refine top_le_iff.1 (h.ge.trans (iSup_le fun α ↦ ?_))
  refine le_iSup₂_of_le α.toLinear (toLinear_mem_weightLattice α) (le_iInf fun x y hy ↦ ?_)
  rw [End.mem_eigenspace_iff]
  exact lie_eq_smul_of_mem_rootSpace hy x

variable {H}

/-- The forms of the weight lattice are integral on the Cartan element of every `sl₂`-triple of
eigenvectors. -/
theorem exists_int_of_isSl2Triple {h : H} {e f : g} (t : IsSl2Triple (h : g) e f)
    (he : ∀ x : H, ∃ c : k, ⁅(x : g), e⁆ = c • e) (hf : ∀ x : H, ∃ c : k, ⁅(x : g), f⁆ = c • f)
    {l : Dual k H} (hl : l ∈ weightLattice H) : ∃ n : ℤ, l h = n := by
  choose α hα using he
  choose β hβ using hf
  have h0 : (h : g) ≠ 0 := t.h_ne_zero
  have he0 : e ≠ 0 := t.e_ne_zero
  have hαβ : β = -α := by
    ext x
    have h1 : ⁅(x : g), (h : g)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H x h)
    rw [← t.lie_e_f, leibniz_lie, hα, hβ, smul_lie, lie_smul, t.lie_e_f, ← add_smul,
      smul_eq_zero_iff_left h0] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hmem : e ∈ rootSpace H α :=
    weightSpace_le_genWeightSpace g α ((mem_weightSpace α e).2 hα)
  have hmem' : f ∈ rootSpace H (-α) :=
    weightSpace_le_genWeightSpace g _ ((mem_weightSpace _ f).2 (hαβ ▸ hβ))
  let a : Weight k H g := ⟨α, fun h ↦ he0 (by simpa [h] using hmem)⟩
  have ha : a.IsNonZero := fun h' ↦ by
    have h1 : α h = 0 := congrFun h' h
    have h2 := hα h
    rw [t.lie_h_e_smul k, h1, zero_smul] at h2
    exact he0 ((smul_eq_zero_iff_right two_ne_zero).1 h2)
  obtain rfl : h = coroot a := Subtype.ext (t.h_eq_coroot ha hmem hmem')
  exact hl a

end ComplementaryLemmas
