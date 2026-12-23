import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Lifting maps out of semifree dg modules

Let `A` be a differential graded ring, with homological grading, and `M` a semifree dg module: a
module with a homogeneous basis, well-ordered so that the differential of a basis element only
involves earlier ones.  A map of dg modules out of `M` lifts through every map `p : V ⟶ W` that
is surjective with acyclic kernel (`DerivedGeometry.exists_lift_of_semifree`).  The dg structures
are given by gradings, differentials and the Leibniz rule, so that `V` and `W` may carry the
action of `A` through any map of dg rings.

## Main results

* `DerivedGeometry.exists_preimage_of_acyclic_kernel`: an element of the target whose differential
  is the image of a cycle has a preimage with that cycle as its differential.
* `DerivedGeometry.exists_lift_of_semifree`: the lifting property.
-/

universe uA uM uV uW uι

namespace DerivedGeometry

section Preimage

variable {V : Type uV} [AddCommGroup V] {W : Type uW} [AddCommGroup W]

/-- If `p` is a surjective map of complexes whose kernel is acyclic, an element `w` whose
differential is the image of a cycle `z` has a preimage with differential `z`. -/
theorem exists_preimage_of_acyclic_kernel (degV : ℤ → AddSubgroup V) (degW : ℤ → AddSubgroup W)
    (dV : V →+ V) (dW : W →+ W) (p : V →+ W)
    (hd : ∀ {n : ℤ} {v : V}, v ∈ degV n → dV v ∈ degV (n - 1))
    (hdd : ∀ v, dV (dV v) = 0) (hp : ∀ v, p (dV v) = dW (p v))
    (hsurj : ∀ (n : ℤ), ∀ w ∈ degW n, ∃ v ∈ degV n, p v = w)
    (hker : ∀ (n : ℤ), ∀ v ∈ degV n, p v = 0 → dV v = 0 →
      ∃ u ∈ degV (n + 1), p u = 0 ∧ dV u = v)
    (n : ℤ) {z : V} (hz : z ∈ degV (n - 1)) (hdz : dV z = 0) {w : W} (hw : w ∈ degW n)
    (hwz : dW w = p z) : ∃ v ∈ degV n, p v = w ∧ dV v = z := by
  obtain ⟨v, hv, hpv⟩ := hsurj n w hw
  obtain ⟨u, hu, hpu, hdu⟩ := hker (n - 1) (z - dV v) (sub_mem hz (hd hv))
    (by rw [map_sub, hp, hpv, hwz, sub_self]) (by rw [map_sub, hdz, hdd, sub_self])
  rw [sub_add_cancel] at hu
  exact ⟨v + u, add_mem hv hu, by rw [map_add, hpv, hpu, add_zero],
    by rw [map_add, hdu, add_sub_cancel]⟩

end Preimage

section Lift

variable {A : Type uA} [Ring A] {M : Type uM} [AddCommGroup M] [Module A M]
  {V : Type uV} [AddCommGroup V] [Module A V]

/-- If a linear map commutes with the differentials on a basis element, it commutes with them
on the multiples of this element by homogeneous elements. -/
theorem map_d_smul_of_map_d {ι : Type uι} {degA : ℤ → AddSubgroup A} {dA : A →+ A}
    {dM : M →+ M} {dV : V →+ V}
    (hM : ∀ {l : ℤ} {a : A} (m : M), a ∈ degA l →
      dM (a • m) = dA a • m + (l.negOnePow : ℤ) • (a • dM m))
    (hV : ∀ {l : ℤ} {a : A} (v : V), a ∈ degA l →
      dV (a • v) = dA a • v + (l.negOnePow : ℤ) • (a • dV v))
    (b : Module.Basis ι A M) (φ : M →ₗ[A] V) {i : ι} (hi : φ (dM (b i)) = dV (φ (b i))) {l : ℤ}
    {a : A} (ha : a ∈ degA l) : φ (dM (a • b i)) = dV (φ (a • b i)) := by
  rw [hM _ ha, map_add, map_zsmul, map_smul, map_smul, map_smul, hi, hV _ ha]

variable {W : Type uW} [AddCommGroup W] [Module A W]

/-- Maps of dg modules out of a semifree dg module lift through every map with the lifting
property of surjective maps with acyclic kernel. -/
theorem exists_lift_of_semifree {ι : Type uι} {degA : ℤ → AddSubgroup A} {dA : A →+ A}
    (hA : ⨆ l, degA l = ⊤) {dM : M →+ M} {degV : ℤ → AddSubgroup V} {dV : V →+ V}
    {degW : ℤ → AddSubgroup W} {dW : W →+ W}
    (hM : ∀ {l : ℤ} {a : A} (m : M), a ∈ degA l →
      dM (a • m) = dA a • m + (l.negOnePow : ℤ) • (a • dM m))
    (hMdd : ∀ m, dM (dM m) = 0)
    (hV : ∀ {l : ℤ} {a : A} (v : V), a ∈ degA l →
      dV (a • v) = dA a • v + (l.negOnePow : ℤ) • (a • dV v))
    (hVsmul : ∀ {l n : ℤ} {a : A} {v : V}, a ∈ degA l → v ∈ degV n → a • v ∈ degV (l + n))
    (b : Module.Basis ι A M) (deg : ι → ℤ) (r : ι → ι → Prop) (hr : WellFounded r)
    (hlower : ∀ i j, b.repr (dM (b i)) j ≠ 0 → r j i)
    (hhom : ∀ i j, b.repr (dM (b i)) j ∈ degA (deg i - 1 - deg j))
    (p : V →ₗ[A] W)
    (hpre : ∀ (n : ℤ) (z : V), z ∈ degV (n - 1) → dV z = 0 → ∀ w ∈ degW n, dW w = p z →
      ∃ v ∈ degV n, p v = w ∧ dV v = z)
    (ψ : M →ₗ[A] W) (hψdeg : ∀ i, ψ (b i) ∈ degW (deg i))
    (hψ : ∀ m, ψ (dM m) = dW (ψ m)) :
    ∃ φ : M →ₗ[A] V, (∀ i, φ (b i) ∈ degV (deg i)) ∧ (∀ m, φ (dM m) = dV (φ m)) ∧
      p ∘ₗ φ = ψ := by
  classical
  let Good (i : ι) (z v : V) : Prop := v ∈ degV (deg i) ∧ p v = ψ (b i) ∧ dV v = z
  let next : ∀ i, (∀ j, r j i → V) → V := fun i g =>
    Classical.epsilon (Good i (∑ j ∈ (b.repr (dM (b i))).support.attach,
      b.repr (dM (b i)) j.1 • g j.1 (hlower i j.1 (Finsupp.mem_support_iff.1 j.2))))
  let φ : M →ₗ[A] V := b.constr ℕ (hr.fix next)
  have hsum : ∀ i, dM (b i) =
      ∑ j ∈ (b.repr (dM (b i))).support, b.repr (dM (b i)) j • b j := fun i =>
    (b.linearCombination_repr _).symm.trans (Finsupp.linearCombination_apply _ _)
  have hφ : ∀ i, φ (b i) = Classical.epsilon (Good i (φ (dM (b i)))) := by
    intro i
    have hz : φ (dM (b i)) =
        ∑ j ∈ (b.repr (dM (b i))).support, b.repr (dM (b i)) j • φ (b j) := by
      conv_lhs => rw [hsum i]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [hz, ← Finset.sum_attach (b.repr (dM (b i))).support]
    simp only [φ, Module.Basis.constr_basis]
    rw [hr.fix_eq]
  have key : ∀ i, Good i (φ (dM (b i))) (φ (b i)) := by
    intro i
    induction i using hr.induction with
    | h i ih =>
      rw [hφ i]
      refine Classical.epsilon_spec (p := Good i (φ (dM (b i)))) ?_
      refine hpre (deg i) (φ (dM (b i))) ?_ ?_ _ (hψdeg i) ?_
      · rw [hsum i, map_sum]
        refine sum_mem fun j hj => ?_
        rw [map_smul, show deg i - 1 = (deg i - 1 - deg j) + deg j by ring]
        exact hVsmul (hhom i j) (ih j (hlower i j (Finsupp.mem_support_iff.1 hj))).1
      · calc dV (φ (dM (b i))) = φ (dM (dM (b i))) := ?_
          _ = 0 := by rw [hMdd, map_zero]
        conv_lhs => rw [hsum i]
        conv_rhs => rw [hsum i]
        simp only [map_sum]
        exact Finset.sum_congr rfl fun j hj => (map_d_smul_of_map_d hM hV b φ
          (ih j (hlower i j (Finsupp.mem_support_iff.1 hj))).2.2.symm (hhom i j)).symm
      · rw [← hψ]
        conv_lhs => rw [hsum i]
        conv_rhs => rw [hsum i]
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun j hj => congrArg (_ • ·)
          (ih j (hlower i j (Finsupp.mem_support_iff.1 hj))).2.1.symm
  refine ⟨φ, fun i => (key i).1, ?_, b.ext fun i => (key i).2.1⟩
  intro m
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmem : b.repr m i ∈ ⨆ l, degA l := hA ▸ AddSubgroup.mem_top _
  refine AddSubgroup.iSup_induction degA (C := fun a => φ (dM (a • b i)) = dV (φ (a • b i)))
    hmem (fun l a ha => map_d_smul_of_map_d hM hV b φ (key i).2.2.symm ha) ?_ ?_
  · simp
  · intro x y hx hy
    simp only [add_smul, map_add, hx, hy]

end Lift

end DerivedGeometry
