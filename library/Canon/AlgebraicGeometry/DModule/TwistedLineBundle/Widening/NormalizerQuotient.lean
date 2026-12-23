import Canon.AlgebraicGeometry.DModule.TwistedLineBundle

noncomputable section

namespace Algebra

/-- For a left ideal `I` of a ring `R`, a subring `N` equal to its normaliser
`{P | I · P ⊆ I}`, and `I` seen as a two-sided ideal `J` of `N`: the ring `N / J` is the opposite
of `End_R(R / I)`, the class of `x` acting by `P mod I ↦ P x mod I`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §1.1.3 (auxiliary).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem exists_ringEquiv_endOp_of_normalizer {R : Type*} [Ring R] (I : Submodule R R)
    (N : Subring R) (J : TwoSidedIdeal N) (hJ : ∀ x : N, x ∈ J ↔ (x : R) ∈ I)
    (hN : ∀ x : N, ∀ Q ∈ I, Q * (x : R) ∈ I) (hN' : ∀ P : R, (∀ Q ∈ I, Q * P ∈ I) → P ∈ N) :
    ∃ e : J.ringCon.Quotient ≃+* (Module.End R (R ⧸ I))ᵐᵒᵖ,
      ∀ (x : N) (P : R),
        (e (J.ringCon.mk' x)).unop (Submodule.Quotient.mk P) =
          Submodule.Quotient.mk (P * x) := by
  let r : N → Module.End R (R ⧸ I) := fun x =>
    Submodule.mapQ I I (LinearMap.toSpanSingleton R R (x : R)) fun Q hQ => hN x Q hQ
  have hr (x : N) (P : R) :
      r x (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P * (x : R)) := rfl
  have hext {f g : Module.End R (R ⧸ I)}
      (h : ∀ P, f (Submodule.Quotient.mk P) = g (Submodule.Quotient.mk P)) : f = g :=
    Submodule.linearMap_qext I (LinearMap.ext h)
  let φ : N →+* (Module.End R (R ⧸ I))ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (r x)
      map_one' := congrArg MulOpposite.op (hext fun P =>
        congrArg Submodule.Quotient.mk (mul_one P))
      map_mul' := fun x y => by
        rw [← MulOpposite.op_mul]
        exact congrArg MulOpposite.op (hext fun P =>
          congrArg Submodule.Quotient.mk (mul_assoc P (x : R) y).symm)
      map_zero' := congrArg MulOpposite.op (hext fun P =>
        (congrArg Submodule.Quotient.mk (mul_zero P)).trans (Submodule.Quotient.mk_zero I))
      map_add' := fun x y => by
        rw [← MulOpposite.op_add]
        exact congrArg MulOpposite.op (hext fun P =>
          (congrArg Submodule.Quotient.mk (mul_add P (x : R) y)).trans
            (Submodule.Quotient.mk_add I)) }
  let ψ := RingCon.lift J.ringCon φ fun x y h => by
    rw [TwoSidedIdeal.rel_iff] at h
    refine congrArg MulOpposite.op (hext fun P => ?_)
    rw [hr, hr, Submodule.Quotient.eq, ← mul_sub]
    exact I.smul_mem P ((hJ _).1 h)
  have hinj : Function.Injective ψ := by
    intro a b hab
    revert hab
    refine Quotient.inductionOn₂' a b fun x y hxy => ?_
    have hxy' : φ x = φ y := hxy
    have h1 : r x (Submodule.Quotient.mk 1) = r y (Submodule.Quotient.mk 1) :=
      congrArg (fun g => (MulOpposite.unop g) (Submodule.Quotient.mk 1)) hxy'
    rw [hr, hr, one_mul, one_mul, Submodule.Quotient.eq] at h1
    exact Quotient.sound' ((TwoSidedIdeal.rel_iff _ _ _).2 ((hJ _).2 h1))
  have hsurj : Function.Surjective ψ := by
    intro g
    obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective I (g.unop (Submodule.Quotient.mk 1))
    have hg (P : R) : g.unop (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P * x0) := by
      have e1 := map_smul g.unop P (Submodule.Quotient.mk 1)
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← hx0,
        ← Submodule.Quotient.mk_smul, smul_eq_mul] at e1
      exact e1
    have hx0N : x0 ∈ N := hN' x0 fun Q hQ => by
      rw [← Submodule.Quotient.mk_eq_zero, ← hg, (Submodule.Quotient.mk_eq_zero I).2 hQ,
        map_zero]
    refine ⟨RingCon.toQuotient ⟨x0, hx0N⟩, ?_⟩
    apply MulOpposite.unop_injective
    exact hext fun P => (hg P).symm
  exact ⟨RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun x P => rfl⟩

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- For a left ideal `I` of `D_U`, the quotient of its normaliser by `I` is the opposite of the
ring of `D_U`-linear endomorphisms of `D_U / I`, the class of `x` acting by `P mod I ↦ P x mod I`.
The left ideal `I` is typed through `Ring`, as in `diffOpNormalizerOf`, so that the quotient
`D_U ⧸ I` elaborates.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem exists_normalizerQuotient_ringEquiv_endOp
    (I : @Submodule (diffOp k A) (diffOp k A) Ring.toSemiring
      (diffOp k A).toRing.toAddCommGroup.toAddCommMonoid Semiring.toModule) :
    ∃ e : (normalizerIdealOf I).ringCon.Quotient ≃+*
        (Module.End (diffOp k A) (diffOp k A ⧸ I))ᵐᵒᵖ,
      ∀ (x : diffOpNormalizerOf I) (P : diffOp k A),
        (e ((normalizerIdealOf I).ringCon.mk' x)).unop (Submodule.Quotient.mk P)
          = Submodule.Quotient.mk (P * (x : diffOp k A)) := by
  have key (R : diffOpNormalizerOf I) :
      R ∈ normalizerIdealOf I ↔ (R : diffOp k A) ∈ I := by
    rw [normalizerIdealOf, TwoSidedIdeal.mem_mk']
    rfl
  exact exists_ringEquiv_endOp_of_normalizer I (diffOpNormalizerOf I) (normalizerIdealOf I) key
    (fun x => x.2) fun _ h => h

end Algebra
