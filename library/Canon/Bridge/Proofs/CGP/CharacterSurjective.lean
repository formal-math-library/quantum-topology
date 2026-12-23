/-
Characters of the first homology come from classes of degree one.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerCovering
import Canon.CGP.ClassCharacter

/-!
# Characters of the first homology

Every homomorphism `H₁(M) → ℂˣ` of a path-connected space is the character of a class in
`H¹(M; ℂ/2ℤ)`.

* `CGP.classCharacter_surjective`: every character comes from a class.
-/

open AlgebraicTopology

universe u

namespace CGP

/-- The homomorphism `x ↦ e^{iπx}` from `ℂ/2ℤ` to `ℂˣ` is onto. -/
theorem classCharacter.expPi_surjective : Function.Surjective classCharacter.expPi := fun z => by
  refine ⟨Multiplicative.ofAdd
    (QuotientAddGroup.mk (Complex.log z / (Real.pi * Complex.I))), Units.ext ?_⟩
  show Complex.exp (Real.pi * Complex.I * (Complex.log z / (Real.pi * Complex.I))) = z
  rw [mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero),
    Complex.exp_log z.ne_zero]

/-- The homomorphism `x ↦ e^{iπx}` from `ℂ/2ℤ` to `ℂˣ` is one to one. -/
theorem classCharacter.expPi_injective : Function.Injective classCharacter.expPi := by
  refine (injective_iff_map_eq_one _).2 fun a h => ?_
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  have h1 : Complex.exp (Real.pi * Complex.I * x) = 1 := congrArg Units.val h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff x).2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩))
  refine mul_left_cancel₀
    (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) ?_
  rw [hn, zsmul_eq_mul]
  ring

/-- Every homomorphism on the first homology of a path-connected space is the pairing with a
class of degree one. -/
theorem kronecker_one_surjective {M : Type u} [TopologicalSpace M] [PathConnectedSpace M]
    (A : Type) [AddCommGroup A] :
    Function.Surjective (singularCohomologyB.kronecker ℤ M A 1) := fun f => by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine ⟨(singularCohomologyOneEquivHom ℤ M A x).symm (f.toAddMonoidHom.comp
    (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x)),
    LinearMap.ext fun h => ?_⟩
  obtain ⟨g, rfl⟩ := (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
    ULift.moduleEquiv x).surjective h
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective g
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  show singularCohomologyB.kronecker ℤ M A 1 _ (Hurewicz.hurewiczAddEquiv _ x
    (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) =
    f (Hurewicz.hurewiczAddEquiv _ x
    (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
  rw [Hurewicz.hurewiczAddEquiv_apply]
  generalize hw : (singularCohomologyOneEquivHom ℤ M A x).symm _ = w
  refine (Canon.kronecker_loopClass w γ).trans ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  rw [singularCohomologyB.evalLoop_mk, ← singularCohomologyOneEquivHom_mk, ← hw,
    LinearEquiv.apply_symm_apply]
  rfl

/-- **Every character is the character of a class.** -/
theorem classCharacter_surjective {M : Type u} [TopologicalSpace M] [PathConnectedSpace M] :
    Function.Surjective (classCharacter (X := M)) := fun χ => by
  let E := MulEquiv.ofBijective classCharacter.expPi
    ⟨classCharacter.expPi_injective, classCharacter.expPi_surjective⟩
  obtain ⟨e, he⟩ : ∃ e : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      ∀ h, classCharacter.expPi (Multiplicative.ofAdd (e h)) = χ (Multiplicative.ofAdd h) := by
    exact ⟨MonoidHom.toAdditive (E.symm.toMonoidHom.comp χ), fun h => E.apply_symm_apply _⟩
  obtain ⟨w, hw⟩ := kronecker_one_surjective (M := M) _
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun n h => (congrArg e (int_smul_eq_zsmul _ n h)).trans (map_zsmul e n h) }
  refine ⟨w, MonoidHom.ext fun g => ?_⟩
  show classCharacter.expPi (Multiplicative.ofAdd
    (singularCohomologyB.kronecker ℤ M _ 1 w g.toAdd)) = χ g
  rw [hw]
  exact he g.toAdd

end CGP
