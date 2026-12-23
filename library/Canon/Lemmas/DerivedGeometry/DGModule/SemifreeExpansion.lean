import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear

/-!
# Multilinear maps on a combination of generators

A graded multilinear map out of semifree modules takes on a combination of generators in one
input the combination of its values on the generators, with the Koszul signs of moving the
coefficients out.

## Main results

* `DerivedGeometry.IsGradedMultilinear.apply_slot_finsupp`
-/

universe v u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
  {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj}

/-- The value on a combination of generators in one input. -/
theorem IsGradedMultilinear.apply_slot_finsupp {c s : ℤ}
    {f : (∀ a, ((M a).toDGModule).Homog) → N.carrier}
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c s f) {a : Fin p} (ha : a ∈ S)
    (x : ∀ b, ((M b).toDGModule).Homog) [Fintype (M a).basis] {n : ℤ}
    (l : (M a).basis →₀ A.obj.carrier) (hl : l ∈ (M a).degSubgroup n) :
    f (DGModule.slot x a ⟨n, l, hl⟩) = ∑ j,
      (((n - (M a).degree j) * (before S a (fun b => (x b).degree) + s)).negOnePow : ℤ) •
        (φ.toAlgHom (l j) • f (DGModule.slot x a ((M a).gen j))) := by
  classical
  let F : (M a).toDGModule.deg n →+ N.carrier :=
    AddMonoidHom.mk' (fun w => f (DGModule.slot x a ⟨n, w.1, w.2⟩))
      fun w w' => hf.map_add ha x w.1 w'.1 w.2 w'.2
  have hdec : (⟨l, hl⟩ : (M a).toDGModule.deg n) = ∑ j,
      ⟨Finsupp.single j (l j), (M a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    exact (Finsupp.univ_sum_single l).symm
  refine (congrArg F hdec).trans ((map_sum F _ _).trans (Finset.sum_congr rfl fun j _ => ?_))
  let y := DGModule.slot x a ((M a).gen j)
  have e : DGModule.slot y a ((y a).smul (l j) (hl j)) = DGModule.slot x a
      ⟨n, Finsupp.single j (l j), (M a).single_mem (hl j) (sub_add_cancel _ _)⟩ := by
    rw [show y a = (M a).gen j from Function.update_self _ _ _, DGModule.slot,
      show y = Function.update x a ((M a).gen j) from rfl, Function.update_idem]
    refine congrArg (Function.update x a) (DGModule.Homog.ext (sub_add_cancel _ _) ?_)
    change l j • Finsupp.single j (1 : A.obj.carrier) = Finsupp.single j (l j)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine (congrArg f e).symm.trans ((hf.map_smul ha y (l j) (hl j)).trans ?_)
  refine congrArg (fun z : ℤ => (((n - (M a).degree j) * (z + s)).negOnePow : ℤ) •
    (φ.toAlgHom (l j) • f y)) (Finset.sum_congr rfl fun b _ => ?_)
  split
  · next h => exact congrArg DGModule.Homog.degree (Function.update_of_ne h.ne _ _)
  · rfl

end DerivedGeometry
