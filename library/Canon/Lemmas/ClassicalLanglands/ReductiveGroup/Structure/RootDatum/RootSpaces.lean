/-
Root spaces for a non-degenerate trace form.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Bracket
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.TraceForm
import Mathlib.Algebra.Lie.Sl2

/-!
# Root spaces

Let the trace form `B` of a faithful representation `M` of `G = Spec H` be non-degenerate on the
Lie algebra, and let `T` be a closed torus.  A root vector `e` of a root `α` pairs with a vector
`f` of `-α`, their bracket is the vector of the torus dual to `B e f • α`, and after scaling it
takes the value `2` at `α`.  This coroot is integral on the characters, the space of a root is a
line and twice a root is not a root.

## Main results

* `HopfAlgebra.exists_coroot`: an `sl₂`-triple at a root.
* `HopfAlgebra.coroot_unique`: its middle vector depends only on the root.
* `HopfAlgebra.exists_int_coroot_apply`: integrality.
* `HopfAlgebra.mem_span_of_weight`: the space of a root is a line.
* `HopfAlgebra.eq_zero_of_weight_add_self`: twice a root is not a root.
-/

noncomputable section

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

open LieModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {M : FDComod k H}
  {α β : X} {e f : PointDerivation k H} {c : X →+ k}

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]

omit [IsAlgClosed k] in
/-- A weight vector pairs with a vector of the opposite weight. -/
theorem exists_weight_neg_traceForm_ne_zero
    (hB : ∀ ξ, (∀ η, traceForm k (PointDerivation k H) M ξ η = 0) → ξ = 0) (he0 : e ≠ 0)
    (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e) :
    ∃ f, (∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) ∧
      traceForm k (PointDerivation k H) M e f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine he0 (hB e fun η => ?_)
  obtain ⟨w, hw, rfl⟩ := exists_finsupp_torusWeight φ η
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun χ _ => ?_
  by_cases hχ : χ = -α
  · exact hcon _ (hχ ▸ hw χ)
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hχ
  have h := traceForm_apply_lie_apply k (PointDerivation k H) M e (torusLie φ l) (w χ)
  rw [hw, map_smul, ← lie_skew, he, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← neg_mul, ← sub_mul, mul_eq_zero] at h
  refine h.resolve_left fun h0 => hl ?_
  rw [map_neg]
  linear_combination -h0

omit [Algebra.FiniteType k H] [Module.Free ℤ X] [IsAlgClosed k] [CharZero k] in
/-- The pairing of the bracket of opposite weight vectors with a vector of the torus. -/
theorem traceForm_lie_torusLie (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f)
    (l : X →+ k) : traceForm k (PointDerivation k H) M ⁅e, f⁆ (torusLie φ l) =
      l α * traceForm k (PointDerivation k H) M e f := by
  rw [traceForm_apply_lie_apply, ← lie_skew, hf, map_neg, map_smul, smul_eq_mul, map_neg l,
    neg_mul, neg_neg]

variable (hφ : Function.Surjective φ) (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤)
  (hB : ∀ ξ, (∀ η, traceForm k (PointDerivation k H) M ξ η = 0) → ξ = 0)
  (hcent : ∀ ξ : PointDerivation k H, (∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = 0) →
    ξ ∈ LinearMap.range (torusLieHom φ))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
include hcent in
/-- The bracket of opposite weight vectors lies in the torus. -/
theorem exists_lie_eq_torusLie (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) :
    ∃ m : X →+ k, ⁅e, f⁆ = torusLie φ m := by
  obtain ⟨m, hm⟩ := hcent ⁅e, f⁆ fun l => by
    rw [lie_torusLie_lie he hf, add_neg_cancel, map_zero, zero_smul]
  exact ⟨m, hm.symm⟩

omit [IsAlgClosed k] in
include hφ hM hB hcent in
/-- **A root has an `sl₂`-triple whose middle vector is in the torus.** -/
theorem exists_coroot (hα : α ≠ 0) (he0 : e ≠ 0)
    (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e) :
    ∃ f c, (∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) ∧
      traceForm k (PointDerivation k H) M e f ≠ 0 ∧ c α = 2 ∧ ⁅e, f⁆ = torusLie φ c := by
  obtain ⟨f, hf, hef⟩ := exists_weight_neg_traceForm_ne_zero hB he0 he
  obtain ⟨m, hm⟩ := exists_lie_eq_torusLie hcent he hf
  have hmα : m α ≠ 0 := fun h0 => by
    have hm0 : m = 0 := eq_zero_of_forall_traceForm_torusLie hφ hM fun g => by
      rw [← hm, traceForm_lie_torusLie hf]
      simp [h0]
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hα
    refine hef ((mul_eq_zero.1 ?_).resolve_left (fun h => hl (h.trans (map_zero l).symm)))
    rw [← traceForm_lie_torusLie hf, hm, hm0, ← torusLieHom_apply, map_zero, map_zero,
      LinearMap.zero_apply]
  refine ⟨(2 / m α) • f, (2 / m α) • m, fun l => by rw [lie_smul, hf, smul_comm], ?_,
    div_mul_cancel₀ 2 hmα, ?_⟩
  · rw [map_smul, smul_ne_zero_iff]
    exact ⟨div_ne_zero two_ne_zero hmα, hef⟩
  · rw [lie_smul, hm, ← torusLieHom_apply, ← torusLieHom_apply, map_smul]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
include hφ hM in
/-- The middle vector depends only on the root. -/
theorem coroot_unique {e' f' : PointDerivation k H} {c' : X →+ k}
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) (hf' : ∀ l : X →+ k, ⁅torusLie φ l, f'⁆ = l (-α) • f')
    (hcα' : c' α = 2) (hef' : ⁅e', f'⁆ = torusLie φ c') : c = c' := by
  set b := traceForm k (PointDerivation k H) M e f with hb
  set b' := traceForm k (PointDerivation k H) M e' f' with hb'
  have hc : ∀ l, traceForm k (PointDerivation k H) M (torusLie φ c) (torusLie φ l) = l α * b :=
    fun l => by rw [← hef, traceForm_lie_torusLie hf]
  have h0 : b' • c - b • c' = 0 := eq_zero_of_forall_traceForm_torusLie hφ hM fun g => by
    rw [← torusLieHom_apply, map_sub, map_smul, map_smul, torusLieHom_apply, torusLieHom_apply,
      map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hc, ← hef', traceForm_lie_torusLie hf', ← hb', smul_eq_mul,
      smul_eq_mul]
    ring
  have hbb : b' = b := by
    have h := DFunLike.congr_fun h0 α
    rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hcα, hcα',
      smul_eq_mul, smul_eq_mul, AddMonoidHom.zero_apply, ← sub_mul, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right two_ne_zero)
  have hb0 : b ≠ 0 := fun hb0 => by
    have : c = 0 := eq_zero_of_forall_traceForm_torusLie hφ hM fun g => by
      rw [hc, hb0, mul_zero]
    simp [this] at hcα
  rw [hbb, ← smul_sub, smul_eq_zero] at h0
  exact sub_eq_zero.1 (h0.resolve_left hb0)

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
include hφ in
/-- The triple of a coroot is an `sl₂`-triple. -/
theorem isSl2Triple_coroot (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) : IsSl2Triple (torusLie φ c) e f where
  h_ne_zero h := by
    have h0 := torusLieHom_injective φ hφ (a₁ := c) (a₂ := 0) (by rw [map_zero]; exact h)
    simp [h0] at hcα
  lie_e_f := hef
  lie_h_e_nsmul := by rw [he, hcα, ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat]
  lie_h_f_nsmul := by
    rw [hf, map_neg, hcα, neg_smul, ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
include hφ in
/-- A coroot takes integral values on the characters. -/
theorem exists_int_coroot_apply (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) (x : X) : ∃ z : ℤ, c x = z := by
  classical
  obtain ⟨N, hN⟩ := FDComod.exists_weightSpace_ne_bot hφ x
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have t := isSl2Triple_coroot hφ he hf hcα hef
  set E := toEnd k (PointDerivation k H) N e with hE
  have hnil : ∃ n, (E ^ n) v = 0 := by
    obtain ⟨n, hn⟩ : _root_.IsNilpotent E :=
      isNilpotent_of_lie_eq_smul (H := toEnd k (PointDerivation k H) N (torusLie φ c))
        (two_ne_zero (α := k)) (by rw [← Ring.lie_def, hE, ← LieHom.map_lie, he, hcα, map_smul])
    exact ⟨n, by rw [hn, LinearMap.zero_apply]⟩
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (E ^ n) v = 0) (by simpa using hv0) hnil
  have hh : ∀ j : ℕ, ⁅torusLie φ c, (E ^ j) v⁆ = (c x + 2 * j) • (E ^ j) v := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, add_zero]
      exact FDComod.lieAction_torusLie_of_mem N hv c
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, hE, toEnd_apply_apply, leibniz_lie, ← hE, ih,
        lie_smul, he, hcα, smul_lie, ← add_smul]
      congr 1
      push_cast
      ring
  obtain ⟨m, hm⟩ := (⟨hn, hh n, by
    rw [pow_succ', Module.End.mul_apply] at hn'
    exact hn'⟩ : t.HasPrimitiveVectorWith ((E ^ n) v) (c x + 2 * n)).exists_nat
  exact ⟨(m : ℤ) - 2 * n, by push_cast; linear_combination hm⟩

omit [IsAlgClosed k] in
/-- A positive eigenvector of the middle vector of a triple is not killed by the lowering
vector. -/
theorem eq_zero_of_sl2_lowering {h : PointDerivation k H} (t : IsSl2Triple h e f)
    {v : PointDerivation k H} {n : ℕ} (hn : 0 < n) (hh : ⁅h, v⁆ = (n : k) • v)
    (hfv : ⁅f, v⁆ = 0) : v = 0 := by
  by_contra hv
  obtain ⟨m, hm⟩ := (⟨hv, by rw [neg_lie, hh, neg_smul], hfv⟩ :
    t.symm.HasPrimitiveVectorWith v (-(n : k))).exists_nat
  have h0 : ((m + n : ℕ) : k) = 0 := by push_cast; linear_combination -hm
  rw [Nat.cast_eq_zero] at h0
  omega

omit [IsAlgClosed k] [Module.Free ℤ X] in
include hφ hM hcent in
/-- **The space of a root is a line.** -/
theorem mem_span_of_weight (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f)
    (hB0 : traceForm k (PointDerivation k H) M e f ≠ 0) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) {e' : PointDerivation k H}
    (he' : ∀ l : X →+ k, ⁅torusLie φ l, e'⁆ = l α • e') : e' ∈ Submodule.span k {e} := by
  set r := traceForm k (PointDerivation k H) M e' f / traceForm k (PointDerivation k H) M e f
  have hd : ∀ l : X →+ k, ⁅torusLie φ l, e' - r • e⁆ = l α • (e' - r • e) := fun l => by
    rw [lie_sub, lie_smul, he, he', smul_sub, smul_comm]
  obtain ⟨m, hm⟩ := exists_lie_eq_torusLie hcent hd hf
  have hm0 : m = 0 := eq_zero_of_forall_traceForm_torusLie hφ hM fun g => by
    rw [← hm, traceForm_lie_torusLie hf, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hB0, sub_self, mul_zero]
  have h0 : e' - r • e = 0 := eq_zero_of_sl2_lowering (isSl2Triple_coroot hφ he hf hcα hef)
    (n := 2) two_pos (by rw [hd, hcα, Nat.cast_ofNat])
    (by rw [← lie_skew, hm, hm0, ← torusLieHom_apply, map_zero, neg_zero])
  exact Submodule.mem_span_singleton.2 ⟨r, (sub_eq_zero.1 h0).symm⟩

omit [IsAlgClosed k] [Module.Free ℤ X] in
include hφ hM hcent in
/-- **Twice a root is not a root.** -/
theorem eq_zero_of_weight_add_self (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f)
    (hB0 : traceForm k (PointDerivation k H) M e f ≠ 0) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) {v : PointDerivation k H}
    (hv : ∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l (α + α) • v) : v = 0 := by
  have hfv : ∀ l : X →+ k, ⁅torusLie φ l, ⁅f, v⁆⁆ = l α • ⁅f, v⁆ := fun l => by
    simpa using lie_torusLie_lie hf hv l
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (mem_span_of_weight hφ hM hcent he hf hB0 hcα hef hfv)
  have ha0 : a = 0 := by
    have h := congrArg (fun w => traceForm k (PointDerivation k H) M w f) ha
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← lie_skew f v, map_neg,
      LinearMap.neg_apply, traceForm_apply_lie_apply, lie_self, map_zero, neg_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hB0
  refine eq_zero_of_sl2_lowering (isSl2Triple_coroot hφ he hf hcα hef) (n := 4) four_pos ?_
    (by rw [← ha, ha0, zero_smul])
  rw [hv, map_add, hcα, Nat.cast_ofNat]
  norm_num

end HopfAlgebra
