/-
The chain complex of signed tuples with labels.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Chain complexes of signed tuples

A family of submodules `V B` of a module `L`, indexed by tuples `B`, that is invariant under
permutation of the entries and grows when an entry is forgotten gives a chain complex: the sum
of the `V B`, two orders differing by the sign, with the alternating sum of forgetting an entry.
-/

open Function DirectSum

universe u v w

noncomputable section

namespace BlobComplex.SignedComplex

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]
  (V : ∀ m, (Fin m → β) → Submodule k L)

/-- The sum over the tuples of their labels. -/
abbrev Diagrams (m : ℕ) : Type (max u v) := ⨁ B : Fin m → β, ↥(V m B)

local instance (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(V m B)) fun B => (V m B).addCommGroup

/-- The tuple `B` with label `x`. -/
abbrev single {m : ℕ} (B : Fin m → β) (x : ↥(V m B)) : Diagrams V m :=
  DirectSum.lof k _ (fun B => ↥(V m B)) B x

variable (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)

include hperm in
/-- The relations identifying two orders up to the sign. -/
def orderRelations (m : ℕ) : Submodule k (Diagrams V m) :=
  Submodule.span k (Set.range fun p : Σ B : Fin m → β, Equiv.Perm (Fin m) × ↥(V m B) =>
    single V (p.1 ∘ p.2.1) ⟨p.2.2.1, (hperm p.1 p.2.1).symm ▸ p.2.2.2⟩ -
      (Equiv.Perm.sign p.2.1 : ℤ) • single V p.1 p.2.2)

/-- The chains of degree `m`. -/
abbrev Chains (m : ℕ) : Type (max u v) := Diagrams V m ⧸ orderRelations V hperm m

/-- The class of the tuple `B` with label `x`, zero if `x` is no label of `B`. -/
def gen {m : ℕ} (B : Fin m → β) (x : L) : Chains V hperm m :=
  if h : x ∈ V m B then Submodule.Quotient.mk (single V B ⟨x, h⟩) else 0

theorem gen_eq {m : ℕ} (B : Fin m → β) (x : ↥(V m B)) :
    gen V hperm B x.1 = Submodule.Quotient.mk (single V B x) := by
  rw [gen, dif_pos x.2]

/-- Reordering multiplies by the sign. -/
theorem gen_comp_perm {m : ℕ} (B : Fin m → β) (σ : Equiv.Perm (Fin m)) (x : L) :
    gen V hperm (B ∘ σ) x = (Equiv.Perm.sign σ : ℤ) • gen V hperm B x := by
  by_cases h : x ∈ V m B
  · rw [gen_eq V hperm B ⟨x, h⟩,
      show gen V hperm (B ∘ σ) x = _ from gen_eq V hperm (B ∘ σ) ⟨x, (hperm B σ).symm ▸ h⟩,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨⟨B, σ, ⟨x, h⟩⟩, rfl⟩
  · rw [gen, gen, dif_neg h, dif_neg (by rwa [hperm]), smul_zero]

variable (hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)),
  V (m + 1) B ≤ V m (B ∘ i.succAbove))

include hdel in
/-- The alternating sum of forgetting an entry, on diagrams. -/
def boundaryPre (m : ℕ) : Diagrams V (m + 1) →ₗ[k] Chains V hperm m :=
  DirectSum.toModule k _ _ fun B => ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
    ((orderRelations V hperm m).mkQ ∘ₗ DirectSum.lof k _ (fun B => ↥(V m B)) (B ∘ i.succAbove) ∘ₗ
      Submodule.inclusion (hdel B i))

theorem boundaryPre_single {m : ℕ} (B : Fin (m + 1) → β) (x : ↥(V (m + 1) B)) :
    boundaryPre V hperm hdel m (single V B x) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen V hperm (B ∘ i.succAbove) x.1 := by
  rw [boundaryPre, single, DirectSum.toModule_lof, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show gen V hperm (B ∘ i.succAbove) x.1 = _ from gen_eq V hperm _ ⟨x.1, hdel B i x.2⟩]
  rfl

/-- The alternating sum respects the relations. -/
theorem orderRelations_le_ker (m : ℕ) :
    orderRelations V hperm (m + 1) ≤ LinearMap.ker (boundaryPre V hperm hdel m) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨B, σ, x⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, boundaryPre_single,
    boundaryPre_single, sub_eq_zero, Finset.smul_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  -- the permutation induced between the complements of `i` and of `σ i`
  let ρ : Equiv.Perm (Fin (m + 1)) := i.cycleRange.symm.trans (σ.trans (σ i).cycleRange)
  obtain ⟨⟨p, τ⟩, hρ⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have hp : p = 0 := by
    have := Equiv.Perm.decomposeFin_symm_apply_zero p τ
    rw [hρ] at this
    simpa [ρ, Fin.cycleRange_symm_zero, Fin.cycleRange_self] using this.symm
  subst hp
  have hcomm : ∀ l, σ (i.succAbove l) = (σ i).succAbove (τ l) := fun l => by
    have h1 := Equiv.Perm.decomposeFin_symm_apply_succ τ 0 l
    rw [hρ, Equiv.swap_self, Equiv.refl_apply] at h1
    apply (σ i).cycleRange.injective
    rw [Fin.cycleRange_succAbove]
    simpa [ρ, Fin.cycleRange_symm_succ] using h1
  have hsign : Equiv.Perm.sign τ = (-1) ^ (i : ℕ) * ((-1) ^ (σ i : ℕ) * Equiv.Perm.sign σ) := by
    have h1 := Equiv.Perm.decomposeFin.symm_sign 0 τ
    rw [hρ, if_pos rfl, one_mul] at h1
    rw [← h1]
    simp [ρ, mul_comm]
  have hfun : (B ∘ σ) ∘ i.succAbove = (B ∘ (σ i).succAbove) ∘ τ :=
    funext fun l => by simp [hcomm l]
  rw [hfun, gen_comp_perm, hsign]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  simp only [← Int.cast_smul_eq_zsmul k, smul_smul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mul_comm]

/-- The boundary. -/
def boundary (m : ℕ) : Chains V hperm (m + 1) →ₗ[k] Chains V hperm m :=
  (orderRelations V hperm (m + 1)).liftQ (boundaryPre V hperm hdel m)
    (orderRelations_le_ker V hperm hdel m)

theorem boundary_gen {m : ℕ} {B : Fin (m + 1) → β} {x : L} (hx : x ∈ V (m + 1) B) :
    boundary V hperm hdel m (gen V hperm B x) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen V hperm (B ∘ i.succAbove) x := by
  rw [gen_eq V hperm B ⟨x, hx⟩, boundary, Submodule.liftQ_apply, boundaryPre_single]

/-- The boundary squares to zero. -/
theorem boundary_comp (m : ℕ) :
    boundary V hperm hdel m ∘ₗ boundary V hperm hdel (m + 1) = 0 := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show boundary V hperm hdel m (boundary V hperm hdel (m + 1) (Submodule.Quotient.mk _)) = 0
  rw [← gen_eq, boundary_gen V hperm hdel x.2, map_sum]
  simp only [map_smul]
  rw [Finset.sum_congr rfl fun (i : Fin (m + 1 + 1)) _ =>
    congrArg ((-1 : k) ^ (i : ℕ) • ·) (boundary_gen V hperm hdel (hdel B i x.2))]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let S : Finset (Fin (m + 2) × Fin (m + 1)) := {p | (p.1 : ℕ) ≤ (p.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, ⟨p.1, by have := p.2.isLt; simp [S] at hp; omega⟩))
    (fun p hp => (p.2.castSucc, ⟨p.1 - 1, by have := p.1.isLt; simp [S] at hp; omega⟩))
    (fun p hp => by simp [S] at hp ⊢; omega) (fun p hp => by simp [S] at hp ⊢; omega)
    (fun p hp => by simp) (fun p hp => by simp [S] at hp; ext <;> simp; omega) fun p hp => ?_
  simp [S] at hp
  have hfun : (B ∘ p.1.succAbove) ∘ p.2.succAbove =
      (B ∘ p.2.succ.succAbove) ∘ Fin.succAbove ⟨p.1, by have := p.2.isLt; omega⟩ := by
    funext l
    simp only [Function.comp_apply]
    have := l.isLt; have := p.1.isLt; have := p.2.isLt
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
    grind
  rw [hfun, ← neg_smul]
  congr 1
  simp only [Fin.val_succ, pow_succ]
  ring

/-- A map out of the chains of degree `0` from maps on the labels of the empty tuples. -/
def chainsZeroLift {A : Type*} [AddCommGroup A] [Module k A]
    (f : ∀ B : Fin 0 → β, ↥(V 0 B) →ₗ[k] A) : Chains V hperm 0 →ₗ[k] A :=
  (orderRelations V hperm 0).liftQ (DirectSum.toModule k _ _ f) (Submodule.span_le.2 (by
    rintro _ ⟨⟨B, σ, x⟩, rfl⟩
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, map_one, Units.val_one, one_zsmul,
      sub_eq_zero]
    rfl))

theorem chainsZeroLift_gen {A : Type*} [AddCommGroup A] [Module k A]
    (f : ∀ B : Fin 0 → β, ↥(V 0 B) →ₗ[k] A) {B : Fin 0 → β} {x : L} (hx : x ∈ V 0 B) :
    chainsZeroLift V hperm f (gen V hperm B x) = f B ⟨x, hx⟩ := by
  rw [show gen V hperm B x = _ from gen_eq V hperm B ⟨x, hx⟩]
  exact DirectSum.toModule_lof (M := fun B => ↥(V 0 B)) (φ := f) k B ⟨x, hx⟩

include hdel in
/-- The chain complex of signed tuples with labels. -/
def complex : ChainComplex (ModuleCat.{max u v} k) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of k (Chains V hperm m))
    (fun m => ModuleCat.ofHom (boundary V hperm hdel m))
    fun m => ModuleCat.hom_ext (boundary_comp V hperm hdel m)

end BlobComplex.SignedComplex

end
