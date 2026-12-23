import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear
import Canon.Lemmas.DerivedGeometry.DGModule.Recursion

/-!
# Combinations of generators with scalar coefficients

In a semifree module over a dg algebra over `k` the combinations of generators with coefficients in
the image of `k` form a subgroup.  It is a subcomplex when the differentials of the generators lie
in it, and a multilinear map sends it into any `k`-stable subgroup that contains the values on the
tuples of generators.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.scalarSpan M`;
* `DerivedGeometry.MultilinearMap.mem_of_mem_scalarSpan`.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

/-- The differential kills scalars. -/
theorem d_algebraMap_eq_zero (A : DGAlgCat.{u} k) (c : k) :
    A.d (algebraMap k A.carrier c) = 0 := by
  have h : A.d 1 = 0 := by
    simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

namespace SemifreeModule

variable {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- The combinations of generators with scalar coefficients. -/
def scalarSpan : AddSubgroup M.toDGModule.carrier where
  carrier := {x | ∀ i : M.basis,
    (show M.basis →₀ A.carrier from x) i ∈ (algebraMap k A.carrier).range}
  zero_mem' _ := zero_mem _
  add_mem' hx hy i := add_mem (hx i) (hy i)
  neg_mem' hx i := neg_mem (hx i)

theorem mem_scalarSpan {x : M.basis →₀ A.carrier} :
    x ∈ M.scalarSpan ↔ ∀ i, x i ∈ (algebraMap k A.carrier).range :=
  Iff.rfl

theorem single_algebraMap_mem_scalarSpan (i : M.basis) (c : k) :
    Finsupp.single i (algebraMap k A.carrier c) ∈ M.scalarSpan := fun j => by
  classical
  rw [Finsupp.single_apply]
  split_ifs
  exacts [⟨c, rfl⟩, zero_mem _]

theorem gen_mem_scalarSpan (i : M.basis) : (M.gen i).val ∈ M.scalarSpan := by
  have h := M.single_algebraMap_mem_scalarSpan i 1
  rw [map_one] at h
  exact h

theorem algebraMap_smul_mem_scalarSpan (c : k) {x : M.toDGModule.carrier}
    (hx : x ∈ M.scalarSpan) : algebraMap k A.carrier c • x ∈ M.scalarSpan := fun i =>
  mul_mem ⟨c, rfl⟩ (hx i)

/-- If the differentials of the generators have scalar coefficients, the combinations with scalar
coefficients form a subcomplex. -/
theorem d_mem_scalarSpan (h : ∀ i, M.differential i ∈ M.scalarSpan) {x : M.basis →₀ A.carrier}
    (hx : x ∈ M.scalarSpan) : M.toDGModule.d x ∈ M.scalarSpan := fun i => by
  show extendD A M.differential x i ∈ _
  rw [M.extendD_apply]
  refine add_mem ?_ (sum_mem fun j _ => mul_mem ?_ (h j i))
  · obtain ⟨c, hc⟩ := hx i
    rw [← hc, d_algebraMap_eq_zero]
    exact zero_mem _
  · obtain ⟨c, hc⟩ := hx j
    refine ⟨c, ?_⟩
    rw [← hc, Twist.twist_apply (SetLike.algebraMap_mem_graded A.deg c), Int.negOnePow_zero,
      Units.val_one, one_smul]

end SemifreeModule

variable {A B : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
  {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj}

/-- A multilinear map whose values on tuples of generators lie in a subgroup stable under scalars
sends the combinations with scalar coefficients into it. -/
theorem MultilinearMap.mem_of_mem_scalarSpan
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N) (T : AddSubgroup N.carrier)
    (hT : ∀ (c : k) {v : N.carrier}, v ∈ T → algebraMap k B.obj.carrier c • v ∈ T)
    (h : ∀ i : Gens M S, f.toFun (genTuple i) ∈ T) (x : ∀ a, ((M a).toDGModule).Homog)
    (hx : ∀ a ∈ S, (x a).val ∈ (M a).scalarSpan) : f.toFun x ∈ T := by
  classical
  suffices key : ∀ U : Finset (Fin p), U ⊆ S → ∀ x : ∀ a, ((M a).toDGModule).Homog,
      (∀ a ∈ S, a ∉ U → ∃ i, x a = (M a).gen i) → (∀ a ∈ U, (x a).val ∈ (M a).scalarSpan) →
      f.toFun x ∈ T from
    key S subset_rfl x (fun a ha h => absurd ha h) hx
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ x hx _
    choose i hi using fun a : S => hx a.1 a.2 (Finset.notMem_empty _)
    rw [f.congr' (y := genTuple i) fun a ha => (hi ⟨a, ha⟩).trans (genTuple_of_mem i ha).symm]
    exact h i
  | insert a U haU ih =>
    intro hU x hx hxU
    rw [Finset.insert_subset_iff] at hU
    let l := SemifreeModule.coeffs (x a)
    have hl : ∀ j, l j ∈ A.obj.deg ((x a).degree - (M a).degree j) :=
      SemifreeModule.coeffs_mem _
    have hdec : (⟨(x a).val, (x a).mem⟩ : (M a).toDGModule.deg (x a).degree) =
        ∑ j ∈ l.support,
          ⟨Finsupp.single j (l j), (M a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
      refine Subtype.ext ?_
      rw [AddSubgroup.val_finsetSum]
      exact l.sum_single.symm
    rw [show f.toFun x = f.inSlot hU.1 x (x a).degree ⟨(x a).val, (x a).mem⟩ from
      congrArg f.toFun (Function.update_eq_self a x).symm, hdec, _root_.map_sum]
    refine sum_mem fun j _ => ?_
    let y := DGModule.slot x a ((M a).gen j)
    have hy : f.toFun y ∈ T := by
      refine ih hU.2 y (fun b hb hbU => ?_) fun b hb => ?_
      · rcases eq_or_ne b a with rfl | hba
        · exact ⟨j, Function.update_self _ _ _⟩
        · obtain ⟨i, hi⟩ := hx b hb (by simp [hba, hbU])
          exact ⟨i, (Function.update_of_ne hba _ _).trans hi⟩
      · have hba : b ≠ a := fun e => haU (e ▸ hb)
        rw [show y b = x b from Function.update_of_ne hba _ _]
        exact hxU b (Finset.mem_insert_of_mem hb)
    have e : DGModule.slot y a ((y a).smul (l j) (hl j)) =
        DGModule.slot x a ⟨(x a).degree, Finsupp.single j (l j),
          (M a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
      rw [show y a = (M a).gen j from Function.update_self _ _ _, DGModule.slot,
        show y = Function.update x a ((M a).gen j) from rfl, Function.update_idem]
      refine congrArg (Function.update x a) (DGModule.Homog.ext (sub_add_cancel _ _) ?_)
      change l j • Finsupp.single j (1 : A.obj.carrier) = Finsupp.single j (l j)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change f.toFun _ ∈ T
    rw [← e, f.map_smul' hU.1 y (l j) (hl j)]
    obtain ⟨c, hc⟩ := hxU a (Finset.mem_insert_self a U) j
    refine zsmul_mem ?_ _
    rw [show l j = algebraMap k A.obj.carrier c from hc.symm, φ.toAlgHom.commutes]
    exact hT c hy

end DerivedGeometry
