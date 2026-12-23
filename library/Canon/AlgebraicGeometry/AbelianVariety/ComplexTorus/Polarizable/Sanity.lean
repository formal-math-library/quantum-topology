import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus.Polarizable
import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism.Sanity
import Canon.AlgebraicGeometry.AbelianVariety.Polarization.Sanity
import Mathlib.Algebra.Algebra.Hom.Rat

open CategoryTheory Limits CartesianMonoidalCategory
open scoped MonObj TensorProduct

universe u

namespace AlgebraicGeometry.Sanity

/-- The kernel of the identity `A → A` of an abelian variety is the trivial group scheme:
the structure map `ker(1_A) → Spec K` is an isomorphism. -/
theorem isIso_toUnit_ker_id {K : Type u} [Field K] (A : Over (Spec (.of K))) [GrpObj A]
    [IsAbelianVariety A] : IsIso (toUnit (GrpObj.ker (𝟙 A))) := by
  change IsIso (toUnit (pullback (𝟙 A) η[A]))
  rw [toUnit_unique (toUnit _) (pullback.snd (𝟙 A) η[A])]
  infer_instance

end AlgebraicGeometry.Sanity

namespace AlgebraicGeometry.IsogenyCategory.Sanity

/-- Characterisation: a CM structure by `E` forces `[E : ℚ] = dim_ℚ H₁(A, ℚ)`
(so `[E : ℚ] = 2g`). -/
theorem finrank_E_eq {A : IsogenyCategory ℂ ℚ} {h : A.HodgeStructureH1} (c : CMStructure A h) :
    Module.finrank ℚ c.E = Module.finrank ℚ h.H1 := by
  obtain ⟨v, hv⟩ := c.exists_bijective
  let f : c.E →ₗ[ℚ] h.H1 :=
    { toFun := fun x => h.endAction (c.toEnd x) v
      map_add' := fun x y => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun r x => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact (LinearEquiv.ofBijective f hv).finrank_eq

/-- Characterisation: a CM abelian variety has a commutative `ℚ`-algebra `E` mapping to
`End⁰(A)` with `[E : ℚ] = dim_ℚ H₁(A, ℚ)`. -/
theorem IsCM.exists_finrank_eq {A : IsogenyCategory ℂ ℚ} {h : A.HodgeStructureH1}
    (hA : IsCM A h) : ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℚ E),
      Nonempty (E →ₐ[ℚ] End A) ∧ Module.finrank ℚ E = Module.finrank ℚ h.H1 := by
  obtain ⟨c⟩ := hA
  exact ⟨c.E, inferInstance, inferInstance, ⟨c.toEnd⟩, finrank_E_eq c⟩

/-- Degenerate case: an abelian variety with `End⁰(A) = 0` and `H₁(A, ℚ) = 0` (the zero abelian
variety `Spec ℂ`) is CM, with `E` the zero ring, the empty product of CM fields. -/
theorem isCM_of_subsingleton {A : IsogenyCategory ℂ ℚ} (h : A.HodgeStructureH1)
    [Subsingleton (End A)] [Subsingleton h.H1] : IsCM A h := by
  refine ⟨{ E := PUnit, isCMAlgebra := ?_, toEnd := ?_, exists_bijective := ?_ }⟩
  · refine ⟨Empty, inferInstance, fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance,
      fun i => i.elim, ⟨?_⟩⟩
    exact
      { toFun := fun _ i => i.elim
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun i => i.elim
        map_mul' := fun _ _ => funext fun i => i.elim
        map_add' := fun _ _ => funext fun i => i.elim }
  · exact
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
  · exact ⟨0, fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩

/-- Test, hypothetical form: a complex abelian variety whose `H₁(A, ℚ)` has dimension 2 (an
elliptic curve) with an action `i : K → End⁰(A)` of a CM field `K` of degree 2 (an imaginary
quadratic field) is CM, with `E = K`: the orbit map of any `v ≠ 0` is injective since `K` is a
field, hence bijective by dimension count.
UNINHABITED-BLOCK: no nonzero object of `IsogenyCategory ℂ ℚ` exists in the library (gap
WO-elliptic-curve-abelian-variety; -/
theorem isCM_of_finrank_eq_two (A : IsogenyCategory ℂ ℚ) (h : A.HodgeStructureH1) (K : Type)
    [Field K] [NumberField K] [NumberField.IsCMField K] (hK : Module.finrank ℚ K = 2)
    (hH : Module.finrank ℚ h.H1 = 2) (i : K →ₐ[ℚ] End A) : A.IsCM h := by
  have hnt : Nontrivial h.H1 := Module.nontrivial_of_finrank_pos (R := ℚ) (by rw [hH]; norm_num)
  have : FiniteDimensional ℚ h.H1 := Module.finite_of_finrank_pos (by rw [hH]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : h.H1)
  let φ : K →ₐ[ℚ] Module.End ℚ h.H1 := h.endAction.comp i
  let f : K →ₗ[ℚ] h.H1 := LinearMap.applyₗ v ∘ₗ φ.toLinearMap
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    apply hv
    have h1 : φ x⁻¹ * φ x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have := congrArg (fun g : Module.End ℚ h.H1 => g v) h1
    simp only [Module.End.mul_apply, Module.End.one_apply] at this
    rw [← this]
    change φ x⁻¹ (f x) = 0
    rw [hx, map_zero]
  have hb : Function.Bijective f :=
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hK.trans hH.symm)).1 hf⟩
  refine ⟨{ E := K, isCMAlgebra := ?_, toEnd := i, exists_bijective := ⟨v, hb⟩ }⟩
  exact ⟨Unit, inferInstance, fun _ => K, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ⟨(RingEquiv.piUnique fun _ : Unit => K).symm⟩⟩

/-- Non-instance: if `H₁(A, ℚ)` has odd `ℚ`-dimension, `A` is not CM, since a CM-algebra (a finite
product of CM fields, each of even degree) has even degree `[E : ℚ] = dim_ℚ H₁(A, ℚ)`.
UNINHABITED-BLOCK: no nonzero object of `IsogenyCategory ℂ ℚ` exists in the library (gap
WO-elliptic-curve-abelian-variety; -/
theorem not_isCM_of_odd {A : IsogenyCategory ℂ ℚ} {h : A.HodgeStructureH1}
    (hodd : Odd (Module.finrank ℚ h.H1)) : ¬ A.IsCM h := by
  rintro ⟨c⟩
  rw [← finrank_E_eq c, ← Nat.not_even_iff_odd] at hodd
  apply hodd
  obtain ⟨J, hJ, Kf, hF, hN, hCM, ⟨e⟩⟩ := c.isCMAlgebra
  have := Fintype.ofFinite J
  rw [e.toRatAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.even_sum _ fun i _ => ?_
  rw [NumberField.IsTotallyComplex.finrank]
  exact even_two_mul _

/-- The Hodge structure of `H₁ = 0` of the zero abelian variety `Spec ℂ`. -/
noncomputable def hodgeH1ZeroC : HodgeStructureH1 (zero ℂ ℚ) :=
  HodgeStructureH1.Sanity.nonempty_zero.some

/-- Degenerate witness: the CM structure on the zero abelian variety `Spec ℂ` (`End⁰ = 0`,
`H₁ = 0`) by the zero ring `E = 0`, the empty product of CM fields. -/
noncomputable def cmStructureZero : CMStructure (zero ℂ ℚ) hodgeH1ZeroC :=
  haveI : Subsingleton (End (zero ℂ ℚ)) := subsingleton_hom_zero _
  haveI : Subsingleton hodgeH1ZeroC.H1 := HodgeStructureH1.Sanity.subsingleton_H1_zero _
  { E := PUnit
    isCMAlgebra := by
      refine ⟨Empty, inferInstance, fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance,
        fun i => i.elim, ⟨?_⟩⟩
      exact
        { toFun := fun _ i => i.elim
          invFun := fun _ => PUnit.unit
          left_inv := fun _ => rfl
          right_inv := fun _ => funext fun i => i.elim
          map_mul' := fun _ _ => funext fun i => i.elim
          map_add' := fun _ _ => funext fun i => i.elim }
    toEnd :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    exists_bijective :=
      ⟨0, fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩ }

end AlgebraicGeometry.IsogenyCategory.Sanity

