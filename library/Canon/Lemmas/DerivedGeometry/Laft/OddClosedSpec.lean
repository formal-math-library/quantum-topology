import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.Laft.KoszulSpec

/-!
# The self-intersection of the origin in the affine line is locally almost of finite type

The free algebra on one closed generator of degree one is the algebra of the equation `0 = 0` in no
variables, so its spectrum is a derived zero locus.

## Main results

* `DerivedGeometry.Koszul.isLocallyAlmostOfFiniteType_spec_closedOdd`
-/

open CategoryTheory Opposite Simplicial CommDGAlgCat DerivedGeometry.DGExamples

noncomputable section

namespace DerivedGeometry.Koszul

/-- **The self-intersection of the origin in the affine line is locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec_closedOdd :
    (Prestack.Spec closedOddVertex).IsLocallyAlmostOfFiniteType := by
  let f : Fin 1 → MvPolynomial (Fin 0) ℚ := 0
  let g := (generators f).gen (eqIndex f 0)
  have hg : g ∈ (algebra f).obj.deg 1 := (generators f).gen_mem (eqIndex f 0)
  obtain ⟨φ, -, hφ⟩ := exists_hom (A := closedOddDual) f Fin.elim0 (fun _ => DualNumber.eps)
    (fun _ => oddEps_mem) fun _ => (map_zero _).symm
  let l : DualNumber ℚ →ₐ[ℚ] (algebra f).obj.carrier := DualNumber.lift
    ⟨(Algebra.ofId ℚ _, g), mul_self_eq_zero_of_odd odd_one hg,
      fun a => (Algebra.commutes a g).symm⟩
  have hl (x : DualNumber ℚ) : l x = algebraMap ℚ _ x.fst + x.snd • g := by
    rw [Algebra.smul_def]
    rfl
  have hm : ∀ i, ∀ x ∈ oddGrading i, l x ∈ (algebra f).obj.deg i := fun i x hx => by
    rw [hl]
    by_cases h0 : i = 0
    · subst h0
      rw [mem_oddGrading_zero.1 hx, zero_smul, add_zero]
      exact SetLike.algebraMap_mem_graded (algebra f).obj.deg _
    · by_cases h1 : i = 1
      · subst h1
        rw [mem_oddGrading_one.1 hx, map_zero, zero_add]
        exact Submodule.smul_mem _ _ hg
      · rw [(Submodule.mem_bot ℚ).1 ((oddGrading_eq_bot h0 h1).le hx)]
        simp
  have hd (x : DualNumber ℚ) : (algebra f).obj.d (l x) = 0 := by
    rw [hl, map_add, map_smul, d_gen_eq, show f 0 = 0 from rfl, map_zero, smul_zero, add_zero]
    exact (algebraMap ℚ (algebra f).zeroCycles x.fst).2.2
  let ψ : closedOddDual ⟶ algebra f := ObjectProperty.homMk
    { toAlgHom := l
      map_mem := fun {i x} => hm i x
      map_d := fun x => (map_zero l).trans (hd x).symm }
  have hf : IsSemifree (algebra f) := CellExtension.isSemifree_total (equationCells f)
    (CellExtension.isSemifree_total (variableCells ℚ 0) (isSemifree_groundAlgebra ℚ))
  refine (Prestack.isLocallyAlmostOfFiniteType_spec_iff (R := ⟨algebra f, hf⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (φ := φ)
    (isHomologyBijective_of_inverse (g := ψ) ?_ ?_)).1
      (isLocallyAlmostOfFiniteType_spec_algebra f hf)
  · refine CellExtension.hom_ext (variableAlgebra_hom_ext fun i => i.elim0) fun i => ?_
    exact (congrArg l (hφ i.down)).trans ((DualNumber.lift_apply_eps _).trans
      (by rw [Subsingleton.elim i (ULift.up 0)]; rfl))
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (DualNumber.algHom_ext
      ((congrArg φ.hom.toAlgHom (DualNumber.lift_apply_eps _)).trans (hφ 0))))

end DerivedGeometry.Koszul

end
