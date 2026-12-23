/-
The hexagon of twists consists of the twist automorphisms of Arthamonov and Shakirov.
-/
import Canon.DAHA.GenusTwo.Twist
import Canon.Lemmas.DAHA.GenusTwo.ShiftAlgebra
import Canon.Lemmas.DAHA.GenusTwo.TwistRelations

/-!
# The twist automorphisms exist for generic parameters
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

/-- The gauge automorphism of the q-difference operators is `b_{ij}`. -/
theorem isBAutomorphism_gaugeAutomorphism {U : K} (h : IsGeneric ((u : K) ^ 2) U) (k : Fin 3) :
    IsBAutomorphism u k (gaugeAutomorphism u h k) := by
  refine ⟨(gaugeAutomorphism_values u h k).1, fun i d hd => ?_⟩
  rw [(gaugeAutomorphism_values u h k).2 _ d hd]
  split_ifs with hik
  · subst hik; simp
  · rw [Pi.single_eq_of_ne (Ne.symm hik), hd]
    exact LinearMap.ext fun v => by simp

/-- The lifted algebra consists of lifted shifts and multiplications. -/
theorem liftedAlgebra_le_shiftAlgebra : liftedAlgebra u w ≤ shiftAlgebra u := by
  rw [liftedAlgebra, Algebra.adjoin_le_iff]
  rintro _ ⟨k | k, rfl⟩
  · exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (liftMul_mem u _) (liftShift_mem u _)
  · exact liftMul_mem u _

variable [CharZero K]

/-- The twist of `B k` is induced by the automorphism `b_{ij}`. -/
theorem isRestriction_twistB (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3)
    (a : sphericalDAHA u w) (d : qDifferenceOperators K (u ^ 2))
    (had : IsRestriction (a : Module.End K (symmetricPolynomials K)) d) :
    IsRestriction (twistB h k a : Module.End K (symmetricPolynomials K))
      (gaugeAutomorphism u h k d) := by
  obtain ⟨d₀, rfl⟩ := (descend_bijective h).2 a
  obtain ⟨D, rfl⟩ := (underlyingHom_bijective u h).2 d
  have hl : ∀ x : liftedAlgebra u w, Intertwines u x.1 (descend h x).1 := fun x =>
    (exists_intertwines h x).choose_spec
  have key : d₀.1 = D.1 := by
    refine eq_of_eqOn_shiftOrbit u h (symAlgebra K) symVar_mem
      (liftedAlgebra_le_shiftAlgebra d₀.2) D.2 fun v hv => ?_
    have e₁ := hl d₀ ⟨v, symAlgebra_le hv⟩
    have e₂ := had ⟨v, symAlgebra_le hv⟩
    rw [← shiftOrbit_underlying u D.2 v]
    refine e₁.symm.trans ?_
    exact congrArg (shiftOrbit u) e₂
  intro v
  rw [twistB_descend, gaugeAutomorphism_underlyingHom]
  show _ = underlying u (gaugeConj u k D.1) v.1
  rw [← shiftOrbit_zero u (underlying u (gaugeConj u k D.1) v.1)]
  refine (shiftOrbit_zero u _).symm.trans (congrFun ?_ 0)
  refine (hl _ v).trans ?_
  have hD : gaugeConj u k D.1 ∈ shiftAlgebra u :=
    (restrictAlgEquiv (gaugeConj u k) (map_gaugeConj_shiftAlgebra u k) D).2
  rw [shiftOrbit_underlying u hD]
  show gaugeConj u k d₀.1 _ = _
  rw [key]
  rfl

/-- For generic parameters the conjugation by the Gaussian operator is `a_k`. -/
theorem isAAutomorphism_gaussianConj (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (k : Fin 3) :
    IsAAutomorphism u w (macdonaldElement u w) k (gaussianConj h k) :=
  ⟨isMacdonaldFamily_macdonaldElement h h₂, span_macdonaldElement h,
    gaussianOperator h k, fun _ hj => gaussianOperator_macdonaldElement h hj k,
    fun f => LinearMap.ext fun v => by simp [gaussianConj, LinearEquiv.conjAlgEquiv_apply]⟩

/-- For generic parameters the six twists are the twist automorphisms. -/
theorem isTwistFamily_loopTwist (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) :
    IsTwistFamily u w (loopTwist h) :=
  ⟨⟨macdonaldElement u w, fun k => ⟨gaussianConj h k, isAAutomorphism_gaussianConj h h₂ k, fun _ => rfl⟩⟩,
    fun k => ⟨gaugeAutomorphism u h k, isBAutomorphism_gaugeAutomorphism h k,
      isRestriction_twistB h k⟩⟩

end GenusTwoDAHA
