/-
Degree zero of the complexes of signed tuples.
-/
import Canon.BlobComplex.SignedComplex

/-!
# Degree zero of the complexes of signed tuples

There is one empty tuple, so the chains of degree zero are its labels, and the boundaries among
them are the sums of labels of single entries.

## Main results

* `BlobComplex.SignedComplex.exists_eq_gen_zero`: every chain of degree zero is one label.
* `BlobComplex.SignedComplex.mem_range_boundary_zero`: the boundaries of degree zero.
* `BlobComplex.SignedComplex.chainsZeroLift_comp_boundary`: maps vanishing on labels of one entry.
-/

open Function DirectSum

universe u v w

noncomputable section

namespace BlobComplex.SignedComplex

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  (V : ∀ m, (Fin m → β) → Submodule k L)
  (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
  (hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)),
    V (m + 1) B ≤ V m (B ∘ i.succAbove))

/-- The label zero gives zero. -/
theorem gen_zero {m : ℕ} (B : Fin m → β) : gen V hperm B 0 = 0 := by
  rw [gen, dif_pos (zero_mem _)]
  exact (congrArg Submodule.Quotient.mk
    ((DirectSum.lof k _ (fun B => ↥(V m B)) B).map_zero)).trans
    (Submodule.Quotient.mk_zero _)

/-- The class is additive in the label. -/
theorem gen_add {m : ℕ} (B : Fin m → β) {x y : L} (hx : x ∈ V m B) (hy : y ∈ V m B) :
    gen V hperm B (x + y) = gen V hperm B x + gen V hperm B y := by
  rw [gen, gen, gen, dif_pos hx, dif_pos hy, dif_pos (add_mem hx hy), ← Submodule.Quotient.mk_add,
    ← map_add]
  rfl

/-- Every chain of degree zero is the empty tuple with a label. -/
theorem exists_eq_gen_zero (z : Chains V hperm 0) :
    ∃ x ∈ V 0 Fin.elim0, z = gen V hperm (Fin.elim0 : Fin 0 → β) x := by
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction d using DirectSum.induction_on with
  | zero => exact ⟨0, zero_mem _, by rw [gen_zero]; rfl⟩
  | of B x =>
    obtain rfl : B = Fin.elim0 := Subsingleton.elim _ _
    exact ⟨x.1, x.2, (gen_eq V hperm _ x).symm⟩
  | add a b ha hb =>
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨y, hy, hyb⟩ := hb
    refine ⟨x + y, add_mem hx hy, ?_⟩
    rw [Submodule.Quotient.mk_add, hxa, hyb, gen_add V hperm _ hx hy]

include hdel in
/-- A sum of labels of single entries, on the empty tuple, is a boundary. -/
theorem mem_range_boundary_zero {x : L} (hx : x ∈ ⨆ B : Fin 1 → β, V 1 B) :
    ∃ _ : x ∈ V 0 Fin.elim0,
      gen V hperm Fin.elim0 x ∈ LinearMap.range (boundary V hperm hdel 0) := by
  induction hx using Submodule.iSup_induction' with
  | mem B x hx =>
    have hB : B ∘ (0 : Fin 1).succAbove = Fin.elim0 := Subsingleton.elim _ _
    refine ⟨hB ▸ hdel B 0 hx, gen V hperm B x, ?_⟩
    rw [boundary_gen V hperm hdel hx, Fin.sum_univ_one, hB, Fin.val_zero, pow_zero, one_smul]
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    rw [gen_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨hx, hxr⟩ := hx
    obtain ⟨hy, hyr⟩ := hy
    refine ⟨add_mem hx hy, ?_⟩
    rw [gen_add V hperm _ hx hy]
    exact add_mem hxr hyr

include hdel in
/-- A map that kills the labels of single entries kills the boundaries of degree zero. -/
theorem chainsZeroLift_comp_boundary {A : Type*} [AddCommGroup A] [Module k A]
    (f : ∀ B : Fin 0 → β, ↥(V 0 B) →ₗ[k] A)
    (hf : ∀ (B : Fin 1 → β) (B₀ : Fin 0 → β) (x : L) (h₀ : x ∈ V 0 B₀),
      x ∈ V 1 B → f B₀ ⟨x, h₀⟩ = 0) :
    chainsZeroLift V hperm f ∘ₗ boundary V hperm hdel 0 = 0 := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show chainsZeroLift V hperm f (boundary V hperm hdel 0 (Submodule.Quotient.mk (single V B x))) = 0
  rw [← gen_eq, boundary_gen V hperm hdel x.2, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    chainsZeroLift_gen V hperm f (hdel B 0 x.2)]
  exact hf B _ _ _ x.2

end BlobComplex.SignedComplex

end
