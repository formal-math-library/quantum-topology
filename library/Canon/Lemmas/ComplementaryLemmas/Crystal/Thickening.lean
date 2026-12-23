import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.QuasiFinite
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Quasi-finite maps of finite type and nilpotent thickenings

Let `f : A → B` be a map of rings and `J` a finitely generated ideal of `B`. If `A → B/J` is of
finite type (and quasi-finite), so is `A → B/Jⁿ` for every `n`.

* `ComplementaryLemmas.Thickening.finiteType_of_comp`, `ComplementaryLemmas.Thickening.quasiFinite_of_comp`: both
  properties pass from a quotient by a nilpotent ideal to the ring.
* `ComplementaryLemmas.Thickening.finiteType_mk_pow_comp`,
  `ComplementaryLemmas.Thickening.quasiFinite_mk_pow_comp`: the case of the powers of an ideal.
-/

namespace ComplementaryLemmas.Thickening

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {g : A →+* B} {h : B →+* C}

/-- Let `h : B → C` be surjective with finitely generated nilpotent kernel. If `C` is of finite type
over `A`, so is `B`. -/
theorem finiteType_of_comp (hs : Function.Surjective h) (hfg : (RingHom.ker h).FG)
    (hN : RingHom.ker h ≤ nilradical B) (hC : (h.comp g).FiniteType) : g.FiniteType := by
  algebraize [g, h, h.comp g]
  obtain ⟨n, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := C)).1
    inferInstance
  choose σ hσ using hs
  let e : MvPolynomial (Fin n) A →ₐ[A] B := MvPolynomial.aeval fun i => σ (p (MvPolynomial.X i))
  have he : (IsScalarTower.toAlgHom A B C).comp e = p := MvPolynomial.algHom_ext fun i => by
    simp only [AlgHom.comp_apply, e, MvPolynomial.aeval_X]
    exact hσ _
  algebraize [e.toRingHom, p.toRingHom]
  have : Module.Finite (MvPolynomial (Fin n) A) C := .of_surjective (Algebra.linearMap _ C) hp
  let q : B →ₐ[MvPolynomial (Fin n) A] C := ⟨h, fun x => DFunLike.congr_fun he x⟩
  have : Module.Finite (MvPolynomial (Fin n) A) B :=
    Module.finite_of_surjective_of_ker_le_nilradical q (fun c => ⟨σ c, hσ c⟩) hN hfg
  have : IsScalarTower A (MvPolynomial (Fin n) A) B :=
    .of_algebraMap_eq fun a => (e.commutes a).symm
  exact Algebra.FiniteType.trans (S := MvPolynomial (Fin n) A) inferInstance inferInstance

/-- Let `h : B → C` be surjective with kernel in the nilradical and `B` of finite type over `A`. If
`C` is quasi-finite over `A`, so is `B`. -/
theorem quasiFinite_of_comp (hs : Function.Surjective h) (hN : RingHom.ker h ≤ nilradical B)
    (hC : (h.comp g).QuasiFinite) (hg : g.FiniteType) : g.QuasiFinite := by
  algebraize [g, h, h.comp g]
  refine Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.2 fun x => ?_
  refine ((Algebra.QuasiFinite.finite_comap_preimage_singleton (S := C) x).image
    (PrimeSpectrum.comap h)).subset fun y hy => ?_
  obtain ⟨z, rfl⟩ : y ∈ Set.range (PrimeSpectrum.comap h) := by
    rw [range_comap_of_surjective _ _ hs]
    exact hN.trans (nilradical_le_prime _)
  exact ⟨z, hy, rfl⟩

variable {f : A →+* B} {J : Ideal B}

/-- The kernel of `B/Jⁿ⁺¹ → B/J` is nilpotent. -/
theorem ker_factor_le_nilradical (n : ℕ) :
    RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := J) n.succ_ne_zero)) ≤
      nilradical (B ⧸ J ^ (n + 1)) := by
  intro x hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  refine mem_nilradical.2 ⟨n + 1, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hx _

/-- If `A → B/J` is of finite type, so is `A → B/Jⁿ`. -/
theorem finiteType_mk_pow_comp (hJ : J.FG) (h : ((Ideal.Quotient.mk J).comp f).FiniteType) (n : ℕ) :
    ((Ideal.Quotient.mk (J ^ n)).comp f).FiniteType := by
  rcases n with _ | n
  · have : Subsingleton (B ⧸ J ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact .of_surjective _ fun x => ⟨0, Subsingleton.elim _ _⟩
  refine finiteType_of_comp (h := Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero))
    (Ideal.Quotient.factor_surjective _) ?_ (ker_factor_le_nilradical n) h
  rw [Ideal.Quotient.factor_ker]
  exact hJ.map _

/-- If `A → B/J` is quasi-finite of finite type, `A → B/Jⁿ` is quasi-finite. -/
theorem quasiFinite_mk_pow_comp (hJ : J.FG) (h : ((Ideal.Quotient.mk J).comp f).FiniteType)
    (hq : ((Ideal.Quotient.mk J).comp f).QuasiFinite) (n : ℕ) :
    ((Ideal.Quotient.mk (J ^ n)).comp f).QuasiFinite := by
  rcases n with _ | n
  · have : Subsingleton (B ⧸ J ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact .of_finite (.of_surjective _ fun x => ⟨0, Subsingleton.elim _ _⟩)
  exact quasiFinite_of_comp (h := Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero))
    (Ideal.Quotient.factor_surjective _) (ker_factor_le_nilradical n) hq
    (finiteType_mk_pow_comp hJ h _)

end ComplementaryLemmas.Thickening
