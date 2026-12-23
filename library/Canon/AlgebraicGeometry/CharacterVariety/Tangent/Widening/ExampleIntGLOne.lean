import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.RingTheory.DedekindDomain.Dvr


noncomputable section

open MvPolynomial LaurentPolynomial

namespace Matrix.GeneralLinearGroup.TangentExampleIntGLOne

theorem eq_zero_of_mem_vanishingIdeal {q : MvPolynomial (Fin 1 × Fin 1) ℂ}
    (hq : q ∈ vanishingIdeal ℂ {x : Fin 1 × Fin 1 → ℂ | ∃ g ∈ (⊤ : Subgroup (GL (Fin 1) ℂ)),
      x = fun ij => (g : Matrix (Fin 1) (Fin 1) ℂ) ij.1 ij.2}) : q = 0 :=
  MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    rw [map_zero]
    exact (mem_vanishingIdeal_iff).1 hq _ ⟨g, Subgroup.mem_top g, rfl⟩

def topPoints (A : Type) [CommRing A] [Algebra ℂ A] :
    GL (Fin 1) A →* points (⊤ : Subgroup (GL (Fin 1) ℂ)) A :=
  MonoidHom.codRestrict (MonoidHom.id _) _ fun _ _ hq => by
    rw [eq_zero_of_mem_vanishingIdeal hq, map_zero]

def unitGL (A : Type) [CommRing A] : Aˣ →* GL (Fin 1) A :=
  Units.map (Matrix.scalar (Fin 1) : A →+* Matrix (Fin 1) (Fin 1) A).toMonoidHom

theorem unitGL_apply (A : Type) [CommRing A] (a : Aˣ) (i j : Fin 1) :
    ((unitGL A a : GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A) i j = a := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [unitGL]

def tPow : Multiplicative ℤ →* (LaurentPolynomial ℂ)ˣ where
  toFun γ := ⟨T (Multiplicative.toAdd γ), T (-Multiplicative.toAdd γ),
    by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩
  map_one' := Units.ext T_zero
  map_mul' γ δ := Units.ext (T_add _ _)

def laurentRep :
    Multiplicative ℤ →* points (⊤ : Subgroup (GL (Fin 1) ℂ)) (LaurentPolynomial ℂ) :=
  (topPoints _).comp ((unitGL _).comp tPow)

def toLaurent :
    RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) →ₐ[ℂ]
      LaurentPolynomial ℂ :=
  RepresentationAlgebra.lift laurentRep

theorem toLaurent_mk (γ : Multiplicative ℤ) (i j : Fin 1) :
    toLaurent (Ideal.Quotient.mk _ (X (γ, i, j))) = T (Multiplicative.toAdd γ) :=
  (aeval_X _ _).trans (unitGL_apply _ _ _ _)

def coord :
    Multiplicative ℤ →* RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) where
  toFun γ := Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1)))
  map_one' := by
    have h := congrFun (congrFun (RepresentationAlgebra.universalMatrix_one
      (G := (⊤ : Subgroup (GL (Fin 1) ℂ))) (Γ := Multiplicative ℤ)) 0) 0
    rw [Matrix.one_apply_eq] at h
    exact h
  map_mul' γ δ := by
    have h := congrFun (congrFun (RepresentationAlgebra.universalMatrix_mul
      (G := (⊤ : Subgroup (GL (Fin 1) ℂ))) γ δ) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one] at h
    exact h

theorem coord_apply (γ : Multiplicative ℤ) :
    coord γ = Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1))) :=
  rfl

def ofLaurent :
    LaurentPolynomial ℂ →ₐ[ℂ]
      RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
  AddMonoidAlgebra.lift ℂ _ ℤ coord

def laurentEquiv :
    RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) ≃ₐ[ℂ]
      LaurentPolynomial ℂ :=
  AlgEquiv.ofAlgHom toLaurent ofLaurent
    ((AddMonoidAlgebra.lift ℂ _ ℤ).symm.injective (MonoidHom.ext fun γ => by
      change toLaurent (ofLaurent (AddMonoidAlgebra.single (Multiplicative.toAdd γ) 1)) =
        AddMonoidAlgebra.single (Multiplicative.toAdd γ) 1
      rw [ofLaurent, AddMonoidAlgebra.lift_single, one_smul, ofAdd_toAdd, coord_apply,
        toLaurent_mk]
      rfl))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => by
      obtain ⟨γ, i, j⟩ := x
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      change ofLaurent (toLaurent (Ideal.Quotient.mk _ (X (γ, 0, 0)))) =
        Ideal.Quotient.mk _ (X (γ, 0, 0))
      rw [toLaurent_mk, ofLaurent, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul,
        ofAdd_toAdd, coord_apply]))

theorem isDedekindDomain_laurent : IsDedekindDomain (LaurentPolynomial ℂ) :=
  IsLocalization.isDedekindDomain (Polynomial ℂ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) _

theorem isRegularRing_int_gl1 :
    IsRegularRing (RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ))) :=
  have := isDedekindDomain_laurent
  IsRegularRing.of_ringEquiv laurentEquiv.symm.toRingEquiv

theorem isSchemeSmoothRep_int_gl1 (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))) :
    IsSchemeSmoothRep ρ := by
  have := isRegularRing_int_gl1
  have := RingHom.ker_isPrime (repPoint ρ)
  unfold IsSchemeSmoothRep
  exact IsRegularRing.isRegularLocalRing_localization _

theorem repPoint_mk_int (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)))
    (γ : Multiplicative ℤ) :
    repPoint ρ (Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1)))) =
      ((ρ γ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
  aeval_X _ _

def rhoTwo : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
  zpowersHom _ ⟨unitGL ℂ (Units.mk0 2 two_ne_zero), Subgroup.mem_top _⟩

theorem mk_sub_one_ne_zero :
    (Ideal.Quotient.mk _ (X (Multiplicative.ofAdd (1 : ℤ), (0 : Fin 1), (0 : Fin 1))) - 1 :
      RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ))) ≠ 0 := by
  intro h
  have h2 := congrArg (repPoint rhoTwo) h
  rw [map_sub, map_one (repPoint rhoTwo), map_zero (repPoint rhoTwo), repPoint_mk_int] at h2
  norm_num [rhoTwo, unitGL_apply] at h2

theorem maximalIdeal_ne_bot_int_gl1 :
    (have := RingHom.ker_isPrime (repPoint (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))))
    IsLocalRing.maximalIdeal (Localization.AtPrime
      (RingHom.ker (repPoint (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)))))) ≠ ⊥) := by
  set P := RingHom.ker (repPoint (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))))
  have : P.IsPrime := RingHom.ker_isPrime _
  set y : RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
    Ideal.Quotient.mk _ (X (Multiplicative.ofAdd (1 : ℤ), (0 : Fin 1), (0 : Fin 1))) - 1 with hy
  have hyP : y ∈ P := by
    rw [RingHom.mem_ker, hy, map_sub, map_one (repPoint _), repPoint_mk_int]
    simp
  have hy0 : algebraMap _ (Localization.AtPrime P) y ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ y).1 h0
    have h := congrArg laurentEquiv hm
    rw [map_mul, map_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact m.2 (by rw [laurentEquiv.map_eq_zero_iff.1 h]; exact P.zero_mem)
    · exact mk_sub_one_ne_zero (laurentEquiv.map_eq_zero_iff.1 h)
  intro _ hbot
  have hmem : algebraMap _ (Localization.AtPrime P) y ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hyP
  rw [hbot, Ideal.mem_bot] at hmem
  exact hy0 hmem

end Matrix.GeneralLinearGroup.TangentExampleIntGLOne
