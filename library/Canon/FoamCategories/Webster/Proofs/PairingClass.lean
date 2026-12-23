/-
Modules of finite projective dimension pair through their classes.
-/
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Inputs
import Canon.Lemmas.FloerLinks.Webster.Proofs.ProjectiveSpan
import Canon.Lemmas.FloerLinks.Webster.TensorPairing

/-!
# The pairing with a module of finite projective dimension

A module of finite projective dimension has, up to a denominator, the graded dimensions of a
combination of the projective modules of the triples. Its pairing with a module without higher
`Tor` against it is the same combination of the graded dimensions of that module.

## Main results

* `FloerLinks.Webster.exists_pairingClass`
-/

noncomputable section

universe u v

open CategoryTheory Limits

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- **A module of finite projective dimension pairs through its class.** -/
theorem exists_pairingClass : ∀ (n : ℕ) (M : Mod C Q D ls ν), HasProjectiveDimensionLT
      ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).obj M) (n + 1) →
    ∃ d : QSeries, d ≠ 0 ∧ ∃ c : StendhalTriple ls ν → QSeries,
      (∀ u, d * pieceSeries u M = ∑ t, c t * gram C Q D ls u t) ∧
      ∀ X, torAcyclicModules (moduleBimodule M) X →
        d * tensorPairing M X = ∑ t, c t * pieceSeries t X := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have hP : Projective M := (projective_mod_iff C Q D ls ν M).2
      ((IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 hM))
    let M' : (GradedModuleCatB.isFGProjective (grading C Q D ls ν)).FullSubcategory :=
      ⟨M.obj, (isFiniteDimensional_iff_finite M.obj).1 M.property, (projective_iff M).1 hP⟩
    obtain ⟨d, hd, a, ha⟩ := hasProjectiveSpan (Q := Q) (KTheory.SplitK0.of M')
    refine ⟨shiftHom d, fun h => hd (shiftHom_injective (h.trans (map_zero shiftHom).symm)),
      fun t => shiftHom (a t), fun u => ?_, fun X _ => ?_⟩
    · have hid : CommutesWithShifts (𝟭 (Mod C Q D ls ν)) := fun _ => ⟨Iso.refl _⟩
      have h := congrArg (k0Series (𝟭 (Mod C Q D ls ν)) u) ha
      rw [k0Series_smul _ hid, map_sum] at h
      simp only [k0Series_smul _ hid] at h
      exact h.trans (Finset.sum_congr rfl fun t _ =>
        congrArg (_ * ·) (pieceSeries_projObj u t))
    · have hF := commutesWithShifts_tensorWith (moduleBimodule X)
      have h := congrArg (k0Series (tensorWith (moduleBimodule X)) (noTriple I)) ha
      rw [k0Series_smul _ hF, map_sum] at h
      simp only [k0Series_smul _ hF] at h
      rw [tensorPairing_comm]
      exact h.trans (Finset.sum_congr rfl fun t _ =>
        congrArg (_ * ·) (tensorPairing_projObj X t))
  | succ n ih =>
    intro M hM
    obtain ⟨b, hb⟩ := exists_grading_lower_bound C Q D ls ν
    obtain ⟨B, hB⟩ : ∃ B, IsLow C Q D ls ν B M := by
      obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ M.obj M.property
      obtain ⟨B, hB⟩ := S.bddBelow
      refine ⟨B - 1, fun i hi => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
      rw [← hS x]
      exact Finset.sum_eq_zero fun m hm =>
        GradedModule.component_of_mem_ne M.obj.isInternal hx (by have := hB hm; omega)
    obtain ⟨P, π, hP, -, hπ⟩ := exists_cover_isLow C Q D ls ν hb M hB
    let T : ShortComplex (Mod C Q D ls ν) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hT : T.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    obtain ⟨hi, hip, hp⟩ := functions_of_shortExact hT
    let U := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
    obtain ⟨_, _⟩ := ((Functor.exact_tfae U).out 2 3).1 (preservesHomology_forget C Q D ls ν)
    have hPm : Module.Projective (TensorProductAlgebra Q ls ν) P.obj :=
      (projective_mod_iff C Q D ls ν P).1 hP
    have hK : HasProjectiveDimensionLT (U.obj (kernel π)) (n + 1) :=
      ((hT.map_of_exact U).hasProjectiveDimensionLT_X₃_iff n
        ((IsProjective.iff_projective _).1 hPm : Projective (U.obj P))).1 hM
    obtain ⟨dK, hdK, cK, hK1, hK2⟩ := ih (kernel π) hK
    obtain ⟨dP, hdP, cP, hP1, hP2⟩ := ih P (by
      have : Projective (U.obj P) := (IsProjective.iff_projective _).1 hPm
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega))
    have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
    refine ⟨dK * dP, mul_ne_zero hdK hdP, fun t => dK * cP t - dP * cK t, fun u => ?_,
      fun X hX => ?_⟩
    · rw [eq_sub_of_add_eq' (pieceSeries_of_exact u T.f T.g hi hip hp).symm]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc dK, mul_assoc dP, ← Finset.mul_sum,
        ← hK1, ← hP1]
      show dK * (dP * (pieceSeries u P - pieceSeries u (kernel π))) = _
      ring
    · let i' : (kernel π).obj.carrier →ₗ[TensorProductAlgebra Q ls ν] P.obj.carrier := T.f.hom.1
      let p' : P.obj.carrier →ₗ[TensorProductAlgebra Q ls ν] M.obj.carrier := T.g.hom.1
      have hp' : Function.Surjective p' := hp
      have hXP : torAcyclicModules (moduleBimodule P) X := @isTorAcyclic_of_projective_right
        _ _ _ _ _ P.obj.carrier _ _ hPm
      have hXK : torAcyclicModules (moduleBimodule (kernel π)) X := fun m =>
        (torVanishes_succ_iff_right (i := i') (p := p') hi hip hp' m).1 (hX (m + 1))
      have hinj := (torOneVanishes_iff_right (M := (asRightModule X).carrier) (i := i') (p := p')
        hi hip hp').1 (hX 0)
      have hadd : tensorPairing X P = tensorPairing X (kernel π) + tensorPairing X M := by
        refine tensorPairing_of_exact X T.f T.g hip hp fun y y' e => ?_
        have key : ∀ z, tensorExchange X P (BalancedTensorProduct.map (asRightLinear T.f)
            (LinearMap.id : X.obj.carrier →ₗ[TensorProductAlgebra Q ls ν] X.obj.carrier) z) =
            BalancedTensorProduct.map LinearMap.id i' (tensorExchange X (kernel π) z) := fun z =>
          DFunLike.congr_fun (RightGradedModuleCat.GradedBimodule.balanced_ext
            (f := (tensorExchange X P).comp (BalancedTensorProduct.map (asRightLinear T.f)
              (LinearMap.id : X.obj.carrier →ₗ[TensorProductAlgebra Q ls ν] X.obj.carrier)))
            (g := (BalancedTensorProduct.map LinearMap.id i').comp (tensorExchange X (kernel π)))
            fun _ _ => rfl) z
        have h := hinj ((key y).symm.trans ((congrArg (tensorExchange X P) e).trans (key y')))
        exact (tensorExchange_tensorExchange X (kernel π) y).symm.trans
          ((congrArg (tensorExchange (kernel π) X) h).trans
            (tensorExchange_tensorExchange X (kernel π) y'))
      rw [tensorPairing_comm, eq_sub_of_add_eq' hadd.symm, tensorPairing_comm X,
        tensorPairing_comm X]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc dK, mul_assoc dP, ← Finset.mul_sum,
        ← hK2 X hXK, ← hP2 X hXP]
      ring

end FloerLinks.Webster

end
