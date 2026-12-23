import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Maximal isotropic subspaces

In a space of even finite dimension over an algebraically closed field, with a nondegenerate
symmetric form, the maximal isotropic subspaces are those that are their own orthogonal.
-/

namespace FurtherNotions.Pfaffian

open Module Submodule Polynomial
open LinearMap (BilinForm)
open LinearMap.BilinForm

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {B : BilinForm k V}

/-- A maximal isotropic subspace contains every isotropic vector orthogonal to it. -/
theorem mem_of_maximal (hB : B.IsSymm) {L : Submodule k V}
    (h : Maximal (fun M => M ≤ B.orthogonal M) L) {x : V} (hx : x ∈ B.orthogonal L)
    (hxx : B x x = 0) : x ∈ L := by
  refine h.2 (y := L ⊔ span k {x}) ?_ le_sup_left (mem_sup_right (mem_span_singleton_self x))
  intro v hv w hw
  obtain ⟨l, hl, _, hz, rfl⟩ := mem_sup.1 hv
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hz
  obtain ⟨l', hl', _, hz', rfl⟩ := mem_sup.1 hw
  obtain ⟨a', rfl⟩ := mem_span_singleton.1 hz'
  have h₁ : B l' l = 0 := h.1 hl l' hl'
  have h₂ : B l' x = 0 := hx l' hl'
  have h₃ : B x l = 0 := (hB.eq x l).trans (hx l hl)
  simp [h₁, h₂, h₃, hxx]

/-- **Lagrangian subspaces.** In a space of even finite dimension over an algebraically closed
field, with a nondegenerate symmetric form, the subspaces that are their own orthogonal are the
maximal isotropic ones. -/
theorem orthogonal_eq_self_iff_maximal [IsAlgClosed k] [FiniteDimensional k V]
    (hV : Even (finrank k V)) (hB : B.IsSymm) (hB' : B.Nondegenerate) (L : Submodule k V) :
    B.orthogonal L = L ↔ Maximal (fun M => M ≤ B.orthogonal M) L := by
  refine ⟨fun h => ⟨h.ge, fun M hM hLM => (hM.trans (orthogonal_le hLM)).trans h.le⟩, fun h => ?_⟩
  by_contra hne
  have hlt : L < B.orthogonal L := lt_of_le_of_ne h.1 (Ne.symm hne)
  obtain ⟨y, hy, hyL⟩ := SetLike.exists_of_lt hlt
  have hyy : B y y ≠ 0 := fun h0 => hyL (mem_of_maximal hB h hy h0)
  have hrank : finrank k L + 2 ≤ finrank k (B.orthogonal L) := by
    have := finrank_lt_finrank_of_lt hlt
    rw [finrank_orthogonal hB'] at this ⊢
    obtain ⟨m, hm⟩ := hV
    omega
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ B.orthogonal L, x ∉ L ⊔ span k {y} := by
    by_contra! hall
    have h₁ := finrank_mono (show B.orthogonal L ≤ L ⊔ span k {y} from hall)
    have h₂ := finrank_add_le_finrank_add_finrank L (span k {y})
    have h₃ := finrank_span_singleton (K := k) (v := y) fun h0 => hyL (h0 ▸ L.zero_mem)
    omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (C (B y y) * X ^ 2 + C (B x y + B y x) * X + C (B x x))
    (by rw [degree_quadratic hyy]; decide)
  have ht' : B (x + t • y) (x + t • y) = 0 := by
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at ht
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination ht
  have hmem := mem_of_maximal hB h (add_mem hx (smul_mem _ t hy)) ht'
  refine hxy ?_
  rw [← add_sub_cancel_right x (t • y)]
  exact sub_mem (mem_sup_left hmem) (mem_sup_right (smul_mem _ _ (mem_span_singleton_self y)))

end FurtherNotions.Pfaffian
