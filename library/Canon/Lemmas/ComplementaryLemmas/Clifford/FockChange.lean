/-
Units of the Clifford algebra that carry one Lagrangian subspace to another.
-/
import Canon.Lemmas.ComplementaryLemmas.Clifford.LagrangianDual
import Mathlib.LinearAlgebra.Reflection

/-!
# Commensurable Lagrangian subspaces

Let `N` and `L` be Lagrangian subspaces of a quadratic space over a field such that `L / (L ∩ N)`
has a finite dimension `d`.  A product of `d` anisotropic vectors, a unit of the Clifford algebra of
the parity of `d`, carries the left ideal of `N` to that of `L` by multiplication on the right.

## Main results

* `ComplementaryLemmas.isLagrangian_map`: isometries carry Lagrangian subspaces to Lagrangian subspaces.
* `ComplementaryLemmas.exists_unit_mul_mem`: the unit.
-/

open Module CliffordAlgebra QuadraticMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {Q : QuadraticForm k V}

namespace ComplementaryLemmas

/-- An isometry carries Lagrangian subspaces to Lagrangian subspaces. -/
theorem isLagrangian_map {L : Submodule k V} (hL : Q.IsLagrangian L) (g : V ≃ₗ[k] V)
    (hg : ∀ v, Q (g v) = Q v) : Q.IsLagrangian (L.map (g : V →ₗ[k] V)) := by
  have hp (x y : V) : polar Q (g x) (g y) = polar Q x y := by simp only [polar, ← map_add, hg]
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg x).trans (hL.1 x hx)
  · ext x
    constructor
    · intro hx
      refine ⟨g.symm x, mem_of_forall_polar_eq_zero hL fun y hy => ?_, g.apply_symm_apply x⟩
      rw [← hp, g.apply_symm_apply]
      exact LinearMap.BilinForm.mem_orthogonal_iff.1 hx _ ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine LinearMap.BilinForm.mem_orthogonal_iff.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hp y x).trans (polar_eq_zero_of_isLagrangian hL hy hx)

/-- Multiplication on the right carries the left ideal of a subspace to that of another if it does
so for the vectors. -/
theorem mul_mem_span_of_forall {N L : Submodule k V} {c : CliffordAlgebra Q}
    (h : ∀ x ∈ N, ι Q x * c ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' L))
    {y : CliffordAlgebra Q} (hy : y ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' N)) :
    y * c ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' L) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem _ a hy

/-- **The step.**  If a Lagrangian subspace `L` is not contained in `N`, then the reflection in some
vector `a` with `Q(a) = 1` carries `N` to a subspace that meets `L` in the span of `L ∩ N` and one
more vector. -/
theorem exists_reflection {N L : Submodule k V} (hN : Q.IsLagrangian N) (hL : Q.IsLagrangian L)
    (h : ¬L ≤ N) : ∃ (a w : V) (r : V ≃ₗ[k] V), Q a = 1 ∧ (∀ v, r v = v - polar Q a v • a) ∧
      w ∈ L ∧ w ∉ N ∧ L ⊓ N.map (r : V →ₗ[k] V) = L ⊓ N ⊔ Submodule.span k {w} := by
  obtain ⟨w, hw, hwN⟩ := Set.not_subset.1 h
  obtain ⟨e, he, hew⟩ : ∃ e ∈ N, polar Q e w = 1 := by
    by_contra! h0
    refine hwN (mem_of_forall_polar_eq_zero hN fun y hy => ?_)
    by_contra hy0
    refine h0 ((polar Q y w)⁻¹ • y) (N.smul_mem _ hy) ?_
    rw [polar_smul_left, smul_eq_mul, inv_mul_cancel₀ hy0]
  have ha : Q (e + w) = 1 := by rw [QuadraticMap.map_add Q, hN.1 e he, hL.1 w hw, hew]; simp
  have h2 : polarBilin Q (e + w) (e + w) = 2 := by
    rw [polarBilin_apply_apply, polar_self, ha]
    norm_num
  refine ⟨e + w, w, Module.reflection h2, ha, fun v => Module.reflection_apply _ _, hw, hwN, ?_⟩
  have hr (v : V) : Module.reflection h2 v = v - polar Q (e + w) v • (e + w) :=
    Module.reflection_apply _ _
  have hre : Module.reflection h2 e = -w := by
    rw [hr, polar_add_left, polar_eq_zero_of_isLagrangian hN he he, polar_comm, hew, zero_add,
      one_smul, sub_add_cancel_left]
  apply le_antisymm
  · rintro _ ⟨hy, x, hx, rfl⟩
    have hx1 : polar Q (e + w) x = polar Q w x := by
      rw [polar_add_left, polar_eq_zero_of_isLagrangian hN he hx, zero_add]
    have h3 : (Module.reflection h2 : V →ₗ[k] V) x =
        (x - polar Q w x • e) - polar Q w x • w := by
      show Module.reflection h2 x = _
      rw [hr, hx1]
      module
    rw [SetLike.mem_coe, h3] at hy
    rw [h3]
    refine sub_mem (Submodule.mem_sup_left ⟨?_, sub_mem hx (N.smul_mem _ he)⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
    simpa using add_mem hy (L.smul_mem (polar Q w x) hw)
  · refine sup_le (fun x hx => ⟨hx.1, x, hx.2, ?_⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨hw, -e, neg_mem he, ?_⟩)
    · show Module.reflection h2 x = x
      rw [hr, polar_add_left, polar_eq_zero_of_isLagrangian hN he hx.2,
        polar_eq_zero_of_isLagrangian hL hw hx.1, add_zero, zero_smul, sub_zero]
    · show Module.reflection h2 (-e) = w
      rw [map_neg, hre, neg_neg]

/-- The codimension drops by one when a vector is added. -/
theorem finrank_quotient_add_one {W : Type v} [AddCommGroup W] [Module k W] {A B : Submodule k W}
    [FiniteDimensional k (W ⧸ A)] {w : W} (hw : w ∉ A) (hB : B = A ⊔ Submodule.span k {w}) :
    FiniteDimensional k (W ⧸ B) ∧ finrank k (W ⧸ B) + 1 = finrank k (W ⧸ A) := by
  subst hB
  have h1 : (A ⊔ Submodule.span k {w}).map A.mkQ = Submodule.span k {A.mkQ w} := by
    rw [Submodule.map_sup, A.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  let e := Submodule.quotientQuotientEquivQuotient A (A ⊔ Submodule.span k {w}) le_sup_left
  refine ⟨e.finiteDimensional, ?_⟩
  rw [← e.finrank_eq, h1, ← finrank_span_singleton (K := k) (v := A.mkQ w)
    (fun h => hw ((Submodule.Quotient.mk_eq_zero A).1 h))]
  exact Submodule.finrank_quotient_add_finrank _

/-- **Commensurable Lagrangian subspaces.**  If `L / (L ∩ N)` has finite dimension, then a unit of
the parity of this dimension carries the left ideal of `N` to that of `L` and back. -/
theorem exists_unit_mul_mem {N L : Submodule k V} (hN : Q.IsLagrangian N) (hL : Q.IsLagrangian L)
    [hf : FiniteDimensional k (L ⧸ N.comap L.subtype)] : ∃ c : (CliffordAlgebra Q)ˣ,
      (c : CliffordAlgebra Q) ∈ evenOdd Q (finrank k (L ⧸ N.comap L.subtype)) ∧
      (∀ x ∈ N, ι Q x * c ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' L)) ∧
      ∀ x ∈ L, ι Q x * ↑c⁻¹ ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' N) := by
  obtain ⟨d, hd⟩ : ∃ d, finrank k (L ⧸ N.comap L.subtype) = d := ⟨_, rfl⟩
  rw [hd]
  induction d generalizing N with
  | zero =>
    have h0 : L ≤ N := fun x hx => by
      have := finrank_zero_iff.1 hd
      exact (Submodule.Quotient.mk_eq_zero (N.comap L.subtype)).1 (Subsingleton.elim
        (Submodule.Quotient.mk (p := N.comap L.subtype) ⟨x, hx⟩) 0)
    have h1 : N ≤ L := fun x hx => mem_of_forall_polar_eq_zero hL fun y hy =>
      polar_eq_zero_of_isLagrangian hN (h0 hy) hx
    refine ⟨1, Nat.cast_zero (R := ZMod 2) ▸ SetLike.one_mem_graded (evenOdd Q), fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [Units.val_one, mul_one]
      exact Submodule.subset_span ⟨x, h1 hx, rfl⟩
    · rw [inv_one, Units.val_one, mul_one]
      exact Submodule.subset_span ⟨x, h0 hx, rfl⟩
  | succ d ih =>
    have h0 : ¬L ≤ N := fun h => by
      rw [Submodule.comap_subtype_eq_top.2 h] at hd
      exact absurd (hd.symm.trans finrank_zero_of_subsingleton) d.succ_ne_zero
    obtain ⟨a, w, r, ha, hr, hw, hwN, hLN⟩ := exists_reflection hN hL h0
    have hB : (N.map (r : V →ₗ[k] V)).comap L.subtype =
        N.comap L.subtype ⊔ Submodule.span k {⟨w, hw⟩} := by
      refine Submodule.map_injective_of_injective L.injective_subtype ?_
      rw [Submodule.map_sup, Submodule.map_comap_subtype, Submodule.map_comap_subtype, hLN,
        Submodule.map_span, Set.image_singleton]
      rfl
    obtain ⟨hf', hd'⟩ := finrank_quotient_add_one (w := (⟨w, hw⟩ : L)) (fun h => hwN h) hB
    have hQr (v : V) : Q (r v) = Q v := by
      rw [hr, sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, QuadraticMap.map_smul,
        ha, polar_neg_right, polar_smul_right, polar_comm Q v, smul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨c, hc, hcN, hcL⟩ := ih (isLagrangian_map hN r hQr) (hf := hf') (by omega)
    have ha2 : ι Q a * ι Q a = 1 := by rw [ι_sq_scalar, ha, map_one]
    have har (v : V) : ι Q v * ι Q a = -(ι Q a * ι Q (r v)) := by
      rw [hr, map_sub, map_smul, mul_sub, mul_smul_comm, ha2, ← Algebra.algebraMap_eq_smul_one,
        ← ι_mul_ι_add_swap]
      abel
    let b : (CliffordAlgebra Q)ˣ := ⟨ι Q a, ι Q a, ha2, ha2⟩
    refine ⟨b * c, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := SetLike.mul_mem_graded (ι_mem_evenOdd_one Q a) hc
      rw [Nat.cast_succ, add_comm]
      exact this
    · rw [Units.val_mul, ← mul_assoc]
      show ι Q x * ι Q a * c ∈ _
      rw [har, neg_mul, mul_assoc]
      exact neg_mem (Submodule.smul_mem _ _ (hcN _ ⟨x, hx, rfl⟩))
    · rw [mul_inv_rev, Units.val_mul, ← mul_assoc]
      refine mul_mem_span_of_forall ?_ (hcL x hx)
      rintro _ ⟨y, hy, rfl⟩
      show ι Q (r y) * ι Q a ∈ _
      have hrr : r (r y) = y := by
        rw [hr (r y), hr y, polar_sub_right, polar_smul_right, polar_self, ha, smul_eq_mul]
        module
      rw [har, hrr]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩))

end ComplementaryLemmas
