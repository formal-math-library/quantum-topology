/-
The representations of a closed surface group in `SL₂(ℂ)` form a smooth variety at the irreducible
ones.
-/
import Canon.AlgebraicSet.Curve
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Density
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Irreducible
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.JacobianCriterion
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.RelatorJacobian
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Reduced

/-!
# Smooth points of the variety of representations

For the fundamental group of a closed oriented surface of genus at least two, the ring of regular
functions on the representations in `SL₂(ℂ)` is the quotient of the polynomials in the entries of
the generators by the equations of the surface group, as this quotient is reduced. By the Jacobian
criterion it is smooth at every irreducible representation.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_algEquiv_coordinateRing`: the ring by equations.
* `ComparisonTheorems.GoldmanBracket.isSmoothAt_vanishingIdeal`: smoothness.
-/

open AlgebraicSet CharacterVariety Matrix MvPolynomial
open Surface (surfaceRelator)

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {π : Type*} [Group π] {g : ℕ}

/-- The entries of the matrices of the standard generators at a representation of a surface
group. -/
def generatorEntries (e : π ≃* PresentedGroup {surfaceRelator g})
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ :=
  fun s => (ρ (e.symm (PresentedGroup.of s.1))).1 s.2.1 s.2.2

variable (e : π ≃* PresentedGroup {surfaceRelator g})

/-- The entries of the matrix of an element are polynomials in the entries of the generators. -/
theorem map_eval_generatorEntries (ρ : π →* SpecialLinearGroup (Fin 2) ℂ)
    (w : FreeGroup (Fin g ⊕ Fin g)) :
    (relatorMatrix ℂ w).map (eval (generatorEntries e ρ)) =
      (ρ (e.symm (PresentedGroup.mk _ w))).1 :=
  map_relatorMatrix ℂ (eval (generatorEntries e ρ))
    ((ρ.comp e.symm.toMonoidHom).comp (PresentedGroup.mk _)) (fun a => by
      ext i j
      simp [generatorMatrix, generatorEntries, PresentedGroup.of]) w

/-- The entries of the generators at a representation solve the equations of the surface group. -/
theorem eval_generatorEntries_surfaceEquations (ρ : π →* SpecialLinearGroup (Fin 2) ℂ)
    (i : (Fin g ⊕ Fin g) ⊕ Fin 3) : eval (generatorEntries e ρ) (surfaceEquations ℂ g i) = 0 := by
  have h := coe_apply_mk_eq_listMatrix _ (ρ.comp e.symm.toMonoidHom) (surfaceRelator g)
  rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_one] at h
  exact (forall_eval_surfaceEquations_iff (generatorEntries e ρ)).2
    ⟨fun a => (ρ (e.symm (PresentedGroup.of a))).2, h.symm⟩ i

/-- Every solution of the equations of the surface group is given by a representation. -/
theorem exists_generatorEntries_eq {x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ}
    (hx : ∀ i, eval x (surfaceEquations ℂ g i) = 0) :
    ∃ ρ : π →* SpecialLinearGroup (Fin 2) ℂ, generatorEntries e ρ = x := by
  obtain ⟨hdet, hrel⟩ := (forall_eval_surfaceEquations_iff x).1 hx
  let F : Fin g ⊕ Fin g → SpecialLinearGroup (Fin 2) ℂ := fun a => ⟨pointMatrix x a, hdet a⟩
  have hF : ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift F r = 1 := by
    rintro r rfl
    refine Subtype.ext (Eq.trans ?_ hrel)
    rw [show pointMatrix x = fun a => (F a).1 from rfl, listMatrix_eq_lift, FreeGroup.mk_toWord]
  refine ⟨(PresentedGroup.toGroup hF).comp e.toMonoidHom, funext fun s => ?_⟩
  show (PresentedGroup.toGroup hF (e (e.symm (PresentedGroup.of s.1)))).1 s.2.1 s.2.2 = x s
  rw [e.apply_symm_apply, PresentedGroup.toGroup.of]
  rfl

/-- The ring of regular functions on the representations of a surface group of genus at least two
is given by the equations of the surface group. -/
theorem exists_algEquiv_coordinateRing (hg : 2 ≤ g) :
    ∃ Φ : (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) ℂ ⧸
        Ideal.span (Set.range (surfaceEquations ℂ g))) ≃ₐ[ℂ] coordinateRing π,
      ∀ q ρ, (Φ (Ideal.Quotient.mk _ q)).1 ρ = eval (generatorEntries e ρ) q := by
  let J := Ideal.span (Set.range (surfaceEquations ℂ g))
  have hred : IsReduced (MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) ℂ ⧸ J) := by
    show IsReduced (_ ⧸ Ideal.span (Set.range (surfaceEquations ℂ g)))
    rw [← span_presentedRelations_surfaceRelator]
    exact isReduced_quotient_presentedRelations_surfaceRelator g hg
  let ev : MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) ℂ →ₐ[ℂ]
      ((π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) := AlgHom.pi fun ρ => aeval (generatorEntries e ρ)
  have hev : ∀ q ρ, ev q ρ = eval (generatorEntries e ρ) q := fun q ρ => rfl
  have hle : J ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine RingHom.mem_ker.2 (funext fun ρ => ?_)
    rw [hev, eval_generatorEntries_surfaceEquations]
    rfl
  let Ψ := Ideal.Quotient.liftₐ J ev fun q hq => hle hq
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun f => ?_).eq_zero
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf : ∀ p, f (Ideal.Quotient.mk J p) =
        eval (fun s => f (Ideal.Quotient.mk J (X s))) p := fun p =>
      DFunLike.congr_fun (MvPolynomial.algHom_ext (f := f.comp (Ideal.Quotient.mkₐ ℂ J))
        (g := aeval fun s => f (Ideal.Quotient.mk J (X s))) fun s => by simp) p
    obtain ⟨ρ, hρ⟩ := exists_generatorEntries_eq e
      (x := fun s => f (Ideal.Quotient.mk J (X s))) fun i => by
        have hi : surfaceEquations ℂ g i ∈ J := Ideal.subset_span ⟨i, rfl⟩
        rw [← hf, Ideal.Quotient.eq_zero_iff_mem.2 hi, map_zero]
    rw [hf, ← hρ]
    exact congrFun ha ρ
  have hrange : Ψ.range = coordinateRing π := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      show ev q ∈ coordinateRing π
      induction q using MvPolynomial.induction_on with
      | C c => exact (ev.commutes c).symm ▸ Subalgebra.algebraMap_mem _ c
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p s hp =>
        rw [map_mul, show ev (X s) = fun ρ => (ρ (e.symm (PresentedGroup.of s.1))).1 s.2.1 s.2.2
          from funext fun ρ => aeval_X _ _]
        exact mul_mem hp (entry_mem_coordinateRing _ _ _)
    · rintro _ ⟨⟨γ, i, j⟩, rfl⟩
      obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
      refine ⟨Ideal.Quotient.mk _ (relatorMatrix ℂ w i j), funext fun ρ => ?_⟩
      have h := congrFun (congrFun (map_eval_generatorEntries e ρ w) i) j
      rw [hw, e.symm_apply_apply] at h
      exact h
  exact ⟨(AlgEquiv.ofInjective Ψ hinj).trans (Subalgebra.equivOfEq _ _ hrange), fun q ρ => rfl⟩

/-- A matrix that commutes with the generators commutes with the representation. -/
theorem commute_of_forall_pointMatrix {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ a, pointMatrix (generatorEntries e ρ) a * X = X * pointMatrix (generatorEntries e ρ) a)
    (γ : π) : (ρ γ).1 * X = X * (ρ γ).1 := by
  have key : ∀ w : FreeGroup (Fin g ⊕ Fin g), (ρ (e.symm (PresentedGroup.mk _ w))).1 * X =
      X * (ρ (e.symm (PresentedGroup.mk _ w))).1 := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of a => exact hX a
    | inv_of a ha =>
      rw [map_inv, map_inv, map_inv, Matrix.SpecialLinearGroup.coe_inv,
        adjugate_eq_trace_smul_one_sub, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm,
        mul_one]
      exact congrArg _ (hX a)
    | mul v w hv hw =>
      rw [map_mul, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hw,
        ← Matrix.mul_assoc, hv, Matrix.mul_assoc]
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
  have h := key w
  rwa [hw, e.symm_apply_apply] at h

/-- **Smoothness.**  For the fundamental group of a closed oriented surface of genus at least two,
the variety of the representations in `SL₂(ℂ)` is smooth at every representation without a common
eigenvector. -/
theorem isSmoothAt_vanishingIdeal (e : π ≃* PresentedGroup {surfaceRelator g}) (hg : 2 ≤ g)
    {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v) :
    ∃ _ : (vanishingIdeal (coordinateRing π) {ρ}).IsPrime,
      Algebra.IsSmoothAt ℂ (vanishingIdeal (coordinateRing π) {ρ}) := by
  let p := vanishingIdeal (coordinateRing π) {ρ}
  have hp : p.IsPrime :=
    vanishingIdeal_isPrime _ _ (@isIrreducible_singleton _ (zariskiTopology _) ρ)
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_coordinateRing e hg
  have h := isSmoothAt_of_surjective_jacobian (surfaceEquations ℂ g) (generatorEntries e ρ)
    (surjective_jacobian_surfaceEquations (eval_generatorEntries_surfaceEquations e ρ)
      fun X hX => exists_smul_one_of_commute hρ (commute_of_forall_pointMatrix e hX)) (p.comap Φ)
    fun q hq => by rw [← hΦ]; exact hq ρ rfl
  exact ⟨hp, Algebra.FormallySmooth.of_equiv (A := Localization.AtPrime (p.comap Φ))
    (B := Localization.AtPrime p) (Localization.localAlgEquiv (p.comap Φ) p Φ rfl)⟩

end ComparisonTheorems.GoldmanBracket
