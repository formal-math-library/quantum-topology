import Canon.DerivedGeometry.DG.SingularSupport
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free

/-!
# The class of degree two of a closed odd generator

On the dual numbers with `ε` in degree one and zero differential, the partial derivative at the
generator of degree one is a class of degree two, and taking the value of a class at the
differential of that generator is a linear function to `H₀`.

* `DerivedGeometry.DGExamples.exists_linearMap_degreeTwoClass`: the class and the function.
* `DerivedGeometry.DGExamples.nontrivial_zeroHomology_closedOdd`: `H₀` is not zero.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CategoryTheory DirectSum CommDGAlgCat DG DGModule

attribute [local instance] FreeGenerators.order

theorem nontrivial_zeroHomology_closedOdd : Nontrivial closedOddDual.zeroHomology := by
  refine Ideal.Quotient.nontrivial_iff.2 fun ht => ?_
  obtain ⟨y, -, hy⟩ := (ht ▸ Submodule.mem_top : (1 : closedOddDual.zeroCycles) ∈
    zeroBoundaries closedOddDual)
  exact one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.fst (hy.symm.trans rfl))

/-- Some generator of the closed odd dual numbers has degree one. -/
theorem exists_degree_eq_one (G : FreeGenerators closedOddDual) : ∃ i, G.degree i = 1 := by
  by_contra h
  push Not at h
  have key : ∀ r : closedOddDual.obj.carrier, TrivSqZeroExt.snd (r : DualNumber ℚ) = 0 := by
    intro r
    induction r using G.induction_on with
    | hone => exact TrivSqZeroExt.snd_one
    | hzero => exact TrivSqZeroExt.snd_zero
    | hadd a b ha hb => exact (TrivSqZeroExt.snd_add _ _).trans (by rw [ha, hb, add_zero])
    | hsmul c a ha => exact (TrivSqZeroExt.snd_smul c _).trans (by rw [ha, smul_zero])
    | hgen i a ha =>
      have hg : (G.gen i : DualNumber ℚ) ∈ oddGrading (G.degree i) := G.gen_mem i
      have hsnd : TrivSqZeroExt.snd (G.gen i : DualNumber ℚ) = 0 := by
        rcases Nat.eq_zero_or_pos (G.degree i) with h0 | h0
        · rw [h0] at hg
          exact mem_oddGrading_zero.1 hg
        · rw [oddGrading_eq_bot (by omega) (fun e => h i (by exact_mod_cast e))] at hg
          exact (congrArg TrivSqZeroExt.snd
            ((Submodule.mem_bot ℚ).1 hg : (G.gen i : DualNumber ℚ) = 0)).trans
            TrivSqZeroExt.snd_zero
      exact (TrivSqZeroExt.snd_mul _ _).trans (by simp [hsnd, ha])
  exact one_ne_zero (α := ℚ) (key (DualNumber.eps : DualNumber ℚ))

/-- The differential of the module of differentials vanishes, as that of the algebra does. -/
theorem d_differentials_closedOdd (G : FreeGenerators closedOddDual)
    (w : (differentials closedOddDual).carrier) : (differentials closedOddDual).d w = 0 := by
  rw [← G.combineD_coordinates w]
  generalize G.coordinates w = x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j a =>
    rw [Finsupp.linearCombination_single, DGModule.d_smul_twist, G.d_universalDerivation_gen,
      closedOdd_d, closedOdd_d, map_zero, map_zero, smul_zero, zero_smul, add_zero]

/-- With both differentials zero, no non-zero map from the differentials is a boundary. -/
theorem eq_zero_of_mem_homBoundaries_closedOdd {n : ℤ}
    {g : (differentials closedOddDual).carrier →+ closedOddDual.obj.carrier}
    (hg : g ∈ homBoundaries (differentials closedOddDual) (DGModule.self closedOddDual.obj) n) :
    g = 0 := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree isSemifree_closedOddDual
  obtain ⟨h, -, rfl⟩ := hg
  refine AddMonoidHom.ext fun w => ?_
  let h' : (differentials closedOddDual).carrier →+ closedOddDual.obj.carrier := h
  change closedOddDual.obj.d (h' w) -
    ((n + 1).negOnePow : ℤ) • h' ((differentials closedOddDual).d w) = 0
  rw [closedOdd_d, d_differentials_closedOdd G w, map_zero, smul_zero, sub_zero]

instance : Fact (IsSemifree closedOddDual) :=
  ⟨isSemifree_closedOddDual⟩

/-- A class of degree two of the closed odd dual numbers and a linear function on the classes
that takes the value `1` on it. -/
theorem exists_linearMap_degreeTwoClass :
    ∃ (ξ : DegreeTwoClass closedOddDual)
      (l : DegreeTwoClass closedOddDual →ₗ[closedOddDual.zeroHomology]
        closedOddDual.zeroHomology), l ξ = 1 := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree isSemifree_closedOddDual
  obtain ⟨i, hi⟩ := exists_degree_eq_one G
  let R := closedOddDual
  let w : (differentials R).carrier := universalDerivation R (G.gen i)
  have hw : w ∈ (differentials R).deg 1 := by
    have := universalDerivation_mem (G.gen_mem i)
    rwa [hi, Nat.cast_one] at this
  -- the partial derivative at the generator, with the sign of its coefficient
  let f : (differentials R).carrier →+ R.obj.carrier :=
    AddMonoidHom.mk' (fun v => Twist.twist R.obj (G.coordinates v i)) fun v v' => by
      simp only [map_add, Finsupp.add_apply]
  have hf : f ∈ homCycles (differentials R) (DGModule.self R.obj) (-1) := by
    refine ⟨⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
    · have hc := G.coordinates_mem hx i
      rw [hi, Nat.cast_one, ← sub_eq_add_neg] at *
      change Twist.twist R.obj (G.coordinates x i) ∈ R.obj.deg (m - 1)
      rw [Twist.twist_apply hc]
      exact zsmul_mem hc _
    · change Twist.twist R.obj (G.coordinates (a • x) i) =
        _ • (a * Twist.twist R.obj (G.coordinates x i))
      rw [show G.coordinates (a • x) = a • G.coordinates x from
          map_smul G.ofDifferentials.toLinearMap a x,
        Finsupp.smul_apply, smul_eq_mul, Twist.twist_mul, Twist.twist_apply ha, smul_mul_assoc,
        show (-1 * e).negOnePow = e.negOnePow by rw [neg_one_mul, Int.negOnePow_neg]]
      rfl
    · change R.obj.d (f x) - ((-1 : ℤ).negOnePow : ℤ) • f ((differentials R).d x) = 0
      rw [closedOdd_d, d_differentials_closedOdd G x, map_zero, smul_zero, sub_zero]
  -- the value at the differential of the generator
  let g : homCycles (differentials R) (DGModule.self R.obj) (-1) →+ R.zeroCycles :=
    AddMonoidHom.mk' (fun c => ⟨c.1 w, c.2.1.1 hw, rfl⟩) fun c c' => Subtype.ext rfl
  let val : homCycles (differentials R) (DGModule.self R.obj) (-1) →+ R.zeroHomology :=
    (toZeroHomology R).toLinearMap.toAddMonoidHom.comp g
  let l₀ : DegreeTwoClass R →+ R.zeroHomology :=
    QuotientAddGroup.lift _ val fun c hc => by
      have h0 : c.1 = 0 := eq_zero_of_mem_homBoundaries_closedOdd hc
      refine (congrArg (toZeroHomology R) (Subtype.ext ?_)).trans (map_zero (toZeroHomology R))
      exact DFunLike.congr_fun h0 w
  refine ⟨homClass ⟨f, hf⟩,
    { toFun := l₀, map_add' := map_add l₀, map_smul' := fun a ξ => ?_ }, ?_⟩
  · obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    induction ξ using QuotientAddGroup.induction_on with
    | H c =>
      refine Eq.trans ?_ (map_mul (toZeroHomology R) a ⟨c.1 w, c.2.1.1 hw, rfl⟩)
      rfl
  · change toZeroHomology R ⟨Twist.twist R.obj (G.coordinates w i), _⟩ = 1
    refine (congrArg (toZeroHomology R) (Subtype.ext ?_)).trans (map_one (toZeroHomology R))
    change Twist.twist R.obj (G.coordinates (universalDerivation R (G.gen i)) i) = 1
    have hc : G.coordinates (universalDerivation R (G.gen i)) = Finsupp.single i 1 := by
      rw [G.universalDerivation_eq_combineD, G.coordinates_combineD, G.partialD_gen]
    rw [hc, Finsupp.single_eq_same, Twist.twist_apply (SetLike.one_mem_graded _),
      Int.negOnePow_zero, Units.val_one, one_smul]

end DerivedGeometry.DGExamples
