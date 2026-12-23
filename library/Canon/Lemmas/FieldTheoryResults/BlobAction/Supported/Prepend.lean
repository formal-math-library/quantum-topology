/-
Putting a new entry in front of signed tuples while changing the labels.
-/
import Canon.Lemmas.BlobComplex.SignedComplexZero

/-!
# Putting an entry in front

Let `g` be a linear map of the label modules that carries the labels of a tuple `B` in one family
to the labels of `B` with `a` in front in another.  Putting `a` in front with the new labels is
then a map of the complexes of signed tuples of degree one, and its boundary plus its value on the
boundary is the map that keeps tuples and changes labels by `g`.

## Main results

* `FieldTheoryResults.BlobAction.prependMap`, `FieldTheoryResults.BlobAction.prependMap_gen`: the map.
* `FieldTheoryResults.BlobAction.boundary_prependMap_gen_succ`,
  `FieldTheoryResults.BlobAction.boundary_prependMap_gen_zero`: the homotopy formula.
-/

open Function DirectSum BlobComplex

universe u v w

noncomputable section

namespace FieldTheoryResults.BlobAction

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  {V V' : ∀ m, (Fin m → β) → Submodule k L}
  (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
  (hperm' : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V' m (B ∘ σ) = V' m B)
  (hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)),
    V (m + 1) B ≤ V m (B ∘ i.succAbove))
  (hdel' : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)),
    V' (m + 1) B ≤ V' m (B ∘ i.succAbove))
  (a : β) (g : L →ₗ[k] L) (hg : ∀ m B, ∀ x ∈ V m B, g x ∈ V' (m + 1) (Fin.cons a B))

local instance prependDiagramsAddCommGroup (W : ∀ m, (Fin m → β) → Submodule k L) (m : ℕ) :
    AddCommGroup (SignedComplex.Diagrams W m) :=
  @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(W m B)) fun B => (W m B).addCommGroup

include hg in
/-- Putting `a` in front with changed label, on diagrams. -/
def prependPre (m : ℕ) :
    SignedComplex.Diagrams V m →ₗ[k] SignedComplex.Chains V' hperm' (m + 1) :=
  DirectSum.toModule k _ _ fun B => (SignedComplex.orderRelations V' hperm' (m + 1)).mkQ ∘ₗ
    DirectSum.lof k _ (fun B => ↥(V' (m + 1) B)) (Fin.cons a B) ∘ₗ g.restrict (hg m B)

/-- Putting `a` in front with changed label, on one diagram. -/
theorem prependPre_single {m : ℕ} (B : Fin m → β) (x : ↥(V m B)) :
    prependPre hperm' a g hg m (SignedComplex.single V B x) =
      SignedComplex.gen V' hperm' (Fin.cons a B) (g x.1) := by
  rw [prependPre, SignedComplex.single, DirectSum.toModule_lof]
  exact (SignedComplex.gen_eq V' hperm' (Fin.cons a B) ⟨g x.1, hg m B x.1 x.2⟩).symm

include hg in
/-- Putting `a` in front with changed label. -/
def prependMap (m : ℕ) :
    SignedComplex.Chains V hperm m →ₗ[k] SignedComplex.Chains V' hperm' (m + 1) :=
  (SignedComplex.orderRelations V hperm m).liftQ (prependPre hperm' a g hg m) (Submodule.span_le.2 (by
    rintro _ ⟨⟨B, σ, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, prependPre_single,
      prependPre_single, sub_eq_zero]
    have hfun : (Fin.cons a (B ∘ σ) : Fin (m + 1) → β) =
        Fin.cons a B ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
      funext i
      refine Fin.cases ?_ (fun l => ?_) i <;> simp
    rw [hfun, SignedComplex.gen_comp_perm, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl,
      one_mul]))

/-- Putting `a` in front with changed label, on a generator. -/
theorem prependMap_gen {m : ℕ} {B : Fin m → β} {x : L} (hx : x ∈ V m B) :
    prependMap hperm hperm' a g hg m (SignedComplex.gen V hperm B x) =
      SignedComplex.gen V' hperm' (Fin.cons a B) (g x) := by
  rw [SignedComplex.gen_eq V hperm B ⟨x, hx⟩]
  exact prependPre_single hperm' a g hg B ⟨x, hx⟩

include hdel in
/-- The homotopy formula in positive degrees. -/
theorem boundary_prependMap_gen_succ {m : ℕ} {B : Fin (m + 1) → β} {x : L} (hx : x ∈ V (m + 1) B) :
    prependMap hperm hperm' a g hg m
        (SignedComplex.boundary V hperm hdel m (SignedComplex.gen V hperm B x)) +
      SignedComplex.boundary V' hperm' hdel' (m + 1)
        (prependMap hperm hperm' a g hg (m + 1) (SignedComplex.gen V hperm B x)) =
      SignedComplex.gen V' hperm' B (g x) := by
  have h0 : (Fin.cons a B : Fin (m + 2) → β) ∘ (0 : Fin (m + 2)).succAbove = B :=
    funext fun i => by simp
  rw [prependMap_gen hperm hperm' a g hg hx, SignedComplex.boundary_gen _ _ hdel' (hg _ B x hx),
    Fin.sum_univ_succ, h0, Fin.val_zero, pow_zero, one_smul, SignedComplex.boundary_gen _ _ hdel hx,
    map_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro j _
  have hj : (Fin.cons a B : Fin (m + 2) → β) ∘ j.succ.succAbove =
      Fin.cons a (B ∘ j.succAbove) := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp
  rw [map_smul, prependMap_gen hperm hperm' a g hg (hdel B j hx), hj, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, add_neg_cancel]

/-- The homotopy formula in degree zero. -/
theorem boundary_prependMap_gen_zero {B : Fin 0 → β} {x : L} (hx : x ∈ V 0 B) :
    SignedComplex.boundary V' hperm' hdel' 0
        (prependMap hperm hperm' a g hg 0 (SignedComplex.gen V hperm B x)) =
      SignedComplex.gen V' hperm' B (g x) := by
  have h0 : (Fin.cons a B : Fin 1 → β) ∘ (0 : Fin 1).succAbove = B := funext fun i => i.elim0
  rw [prependMap_gen hperm hperm' a g hg hx, SignedComplex.boundary_gen _ _ hdel' (hg _ B x hx),
    Fin.sum_univ_one, h0, Fin.val_zero, pow_zero, one_smul]

/-- Chains are determined on the generators. -/
theorem chains_linearMap_ext {m : ℕ} {Q : Type*} [AddCommGroup Q] [Module k Q]
    {φ ψ : SignedComplex.Chains V hperm m →ₗ[k] Q}
    (h : ∀ (B : Fin m → β), ∀ x ∈ V m B,
      φ (SignedComplex.gen V hperm B x) = ψ (SignedComplex.gen V hperm B x)) : φ = ψ := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show φ (Submodule.Quotient.mk (SignedComplex.single V B x)) =
    ψ (Submodule.Quotient.mk (SignedComplex.single V B x))
  rw [← SignedComplex.gen_eq]
  exact h B x.1 x.2

end FieldTheoryResults.BlobAction

end
