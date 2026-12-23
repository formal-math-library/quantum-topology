/-
Two crossing planes and the involution that exchanges them.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.BracketGenerators
import Canon.Lemmas.Hamiltonian.PlanePoints
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CrossingPlanes
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteGroup
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Two crossing planes, exchanged

The two planes `y = 0` and `z = 0` with the bracket `{x, y} = y`, `{x, z} = z`, `{y, z} = 0` are
symplectic at their smooth points.  The involution that exchanges `y` and `z` respects the bracket.
The functions that it fixes are the polynomials in `x` and `w = y + z`, and `{x, w} = w`.  This
bracket vanishes on a line of the plane, so the quotient is smooth and not symplectic.  The reason is
the line of points in which the two planes cross, each of which is a symplectic leaf.

## Main definitions

* `ComplementaryLemmas.Hamiltonian.crossingSwap`: the involution.
* `ComplementaryLemmas.Hamiltonian.swapAction`: the action of the group of order two.
* `ComplementaryLemmas.Hamiltonian.crossingScaling`: the action of `ℂ^×`.
* `ComplementaryLemmas.Hamiltonian.crossingFold`: the functions on the quotient.

## Main results

* `ComplementaryLemmas.Hamiltonian.mem_range_crossingFold_iff`: these are the fixed functions.
* `ComplementaryLemmas.Hamiltonian.not_isHolomorphicSymplecticVariety`: the quotient is not symplectic.
-/

noncomputable section

open MvPolynomial HamiltonianWitness FurtherTheorems.MooreTachikawa
open PoissonPlane (Plane planeBracket)

namespace ComplementaryLemmas.Hamiltonian

/-- The coordinates generate the functions on the two planes. -/
theorem adjoin_crossingX : Algebra.adjoin ℂ (Set.range crossingX) = ⊤ := by
  have h : Set.range crossingX = Ideal.Quotient.mkₐ ℂ crossingIdeal '' Set.range X :=
    Set.range_comp _ _
  rw [h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

/-- The exchange of the two planes, on functions. -/
def crossingSwapHom : CrossingPlanes →ₐ[ℂ] CrossingPlanes :=
  Ideal.Quotient.liftₐ crossingIdeal (aeval ![crossingX 0, crossingX 2, crossingX 1]) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact (congrArg _ ((mul_comm _ _).trans crossingX_mul)).trans (mul_zero _)

theorem crossingSwapHom_crossingX (i : Fin 3) :
    crossingSwapHom (crossingX i) = ![crossingX 0, crossingX 2, crossingX 1] i :=
  aeval_X _ i

/-- The involution that exchanges the two planes. -/
def crossingSwap : CrossingPlanes ≃ₐ[ℂ] CrossingPlanes :=
  have h : crossingSwapHom.comp crossingSwapHom = AlgHom.id ℂ CrossingPlanes :=
    crossingPlanes_algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, crossingSwapHom_crossingX]
      fin_cases i <;> exact crossingSwapHom_crossingX _
  AlgEquiv.ofAlgHom crossingSwapHom crossingSwapHom h h

theorem crossingSwap_crossingX (i : Fin 3) :
    crossingSwap (crossingX i) = ![crossingX 0, crossingX 2, crossingX 1] i :=
  crossingSwapHom_crossingX i

theorem crossingSwap_crossingSwap (a : CrossingPlanes) : crossingSwap (crossingSwap a) = a :=
  crossingSwap.symm_apply_apply a

/-- The involution respects the bracket. -/
theorem crossingSwap_bracket (a b : CrossingPlanes) : crossingSwap (crossingBracket.bracket a b) =
    crossingBracket.bracket (crossingSwap a) (crossingSwap b) := by
  refine GarsideBaxter.MooreTachikawa.map_bracket_of_adjoin_eq_top crossingBracket crossingBracket
    crossingSwap.toAlgHom adjoin_crossingX ?_ a b
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  show crossingSwap _ = crossingBracket.bracket (crossingSwap _) (crossingSwap _)
  rw [crossingSwap_crossingX, crossingSwap_crossingX]
  fin_cases i <;> fin_cases j <;>
    simp [crossingBracket_crossingX, pderiv_X, crossingSwap_crossingX]

/-- The group of order two acts on the two planes. -/
def swapHom : ℤˣ →* (CrossingPlanes ≃ₐ[ℂ] CrossingPlanes) where
  toFun u := if u = 1 then 1 else crossingSwap
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : crossingSwap * crossingSwap = 1 := AlgEquiv.ext crossingSwap_crossingSwap
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [h]

theorem swapHom_neg_one : swapHom (-1) = crossingSwap := by
  simp [swapHom]

/-- The Hamiltonian action of the group of order two, with the moment map zero. -/
def swapAction : HamiltonianAction crossingBracket (constantGroup ℤˣ) :=
  finiteAction swapHom fun u a b ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one]
      rfl
    · rw [swapHom_neg_one, crossingSwap_bracket]

/-- The group fixes the functions that the involution fixes. -/
theorem forall_swapAction_iff (a : CrossingPlanes) :
    (∀ g, swapAction.act g a = a) ↔ crossingSwap a = a := by
  refine ⟨fun h ↦ ?_, fun h p ↦ ?_⟩
  · exact (congrArg (· a) swapHom_neg_one.symm).trans
      ((finiteAction_act _ _ (-1) a).symm.trans (h (constantPoint (-1))))
  · obtain ⟨u, rfl⟩ := exists_constantPoint p
    refine (finiteAction_act _ _ u a).trans ?_
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one]
      rfl
    · rw [swapHom_neg_one, h]

/-- The action of `ℂ^×` on the two planes that scales the symplectic form. -/
def crossingScaling : Scaling crossingBracket where
  coaction := crossingComodule
  coact_one := isAlgebraCoaction_crossingComodule.coact_one
  coact_mul := isAlgebraCoaction_crossingComodule.coact_mul
  scale_bracket := crossingComodule_bracket

theorem crossingScaling_crossingX (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (i : Fin 3) :
    crossingScaling.act t (crossingX i) =
      t (LaurentPolynomial.T (![2, 0, 0] i)) • crossingX i := by
  refine (crossingScaling.act_apply t _).trans ((formAction_crossingComodule t (X i)).trans ?_)
  rw [weightAct_X]
  exact map_smul (Ideal.Quotient.mkₐ ℂ crossingIdeal) _ _

/-- The scaling commutes with the group of order two. -/
theorem crossingScaling_swapAction (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (g : (constantGroup ℤˣ).Point) (a : CrossingPlanes) :
    crossingScaling.act t (swapAction.act g a) = swapAction.act g (crossingScaling.act t a) := by
  obtain ⟨u, rfl⟩ := exists_constantPoint g
  have h : ∀ a, swapAction.act (constantPoint u) a = swapHom u a := finiteAction_act _ _ u
  rw [h, h]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one]
    rfl
  · rw [swapHom_neg_one]
    have key : (crossingScaling.act t).comp crossingSwap.toAlgHom =
        crossingSwap.toAlgHom.comp (crossingScaling.act t) := crossingPlanes_algHom_ext fun i ↦ by
      show crossingScaling.act t (crossingSwap _) = crossingSwap (crossingScaling.act t _)
      rw [crossingSwap_crossingX, crossingScaling_crossingX, map_smul, crossingSwap_crossingX]
      fin_cases i <;> simp [crossingScaling_crossingX]
    exact DFunLike.congr_fun key a

/-- The functions `x` and `w = y + z` on the two planes, as coordinates on the quotient. -/
def crossingFold : Plane ℂ →ₐ[ℂ] CrossingPlanes :=
  aeval ![crossingX 0, crossingX 1 + crossingX 2]

theorem crossingFold_X (i : Fin 2) :
    crossingFold (X i) = ![crossingX 0, crossingX 1 + crossingX 2] i :=
  aeval_X _ i

/-- The restriction to the plane `z = 0`. -/
def restrictPlane : CrossingPlanes →ₐ[ℂ] Plane ℂ :=
  Ideal.Quotient.liftₐ crossingIdeal (aeval ![X 0, X 1, 0]) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp

theorem restrictPlane_crossingX (i : Fin 3) :
    restrictPlane (crossingX i) = ![X 0, X 1, 0] i :=
  aeval_X _ i

theorem restrictPlane_crossingFold (a : Plane ℂ) : restrictPlane (crossingFold a) = a := by
  have h : restrictPlane.comp crossingFold = AlgHom.id ℂ (Plane ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [crossingFold_X, restrictPlane_crossingX]
  exact DFunLike.congr_fun h a

theorem crossingFold_injective : Function.Injective crossingFold :=
  Function.LeftInverse.injective restrictPlane_crossingFold

theorem crossingSwap_crossingFold (a : Plane ℂ) : crossingSwap (crossingFold a) = crossingFold a := by
  have h : crossingSwap.toAlgHom.comp crossingFold = crossingFold :=
    MvPolynomial.algHom_ext fun i ↦ by
      refine (congrArg crossingSwap (crossingFold_X i)).trans (Eq.trans ?_ (crossingFold_X i).symm)
      fin_cases i <;> simp [crossingSwap_crossingX, add_comm]
  exact DFunLike.congr_fun h a

/-- A polynomial that vanishes on a coordinate plane is a multiple of the coordinate. -/
theorem X_dvd_of_apply_eq_zero {i : Fin 3} {B : Type} [CommRing B] [Algebra ℂ B]
    {φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] B}
    (ψ : B →ₐ[ℂ] MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {(X i : MvPolynomial (Fin 3) ℂ)})
    (h : ∀ j, ψ (φ (X j)) = Ideal.Quotient.mk _ (X j)) {p : MvPolynomial (Fin 3) ℂ}
    (hp : φ p = 0) : X i ∣ p := by
  have hψ : ψ.comp φ = Ideal.Quotient.mkₐ ℂ _ := MvPolynomial.algHom_ext h
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (DFunLike.congr_fun hψ p).symm.trans ((congrArg ψ hp).trans (map_zero ψ))

/-- A function that vanishes on both planes is zero. -/
theorem eq_zero_of_restrictPlane {a : CrossingPlanes} (h : restrictPlane a = 0)
    (h' : restrictPlane (crossingSwap a) = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h2 : X 2 ∣ p := X_dvd_of_apply_eq_zero (φ := restrictPlane.comp (Ideal.Quotient.mkₐ ℂ _))
    (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)]) (fun j ↦ by
      refine (congrArg _ (restrictPlane_crossingX j)).trans ?_
      fin_cases j
      · simp
      · simp
      · exact (map_zero _).trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm) h
  have h1 : X 1 ∣ p := X_dvd_of_apply_eq_zero
    (φ := (restrictPlane.comp crossingSwapHom).comp (Ideal.Quotient.mkₐ ℂ _))
    (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 2)]) (fun j ↦ by
      refine (congrArg (fun z ↦ aeval _ (restrictPlane z)) (crossingSwapHom_crossingX j)).trans ?_
      fin_cases j
      · simp [restrictPlane_crossingX]
      · refine (congrArg _ (restrictPlane_crossingX 2)).trans ?_
        exact (map_zero _).trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm
      · simp [restrictPlane_crossingX]) h'
  obtain ⟨q, rfl⟩ := h2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_comm (X 1)]
  exact mul_dvd_mul_left _ ((X_prime.dvd_mul.1 h1).resolve_left fun h ↦ by simp [X_dvd_X] at h)

/-- The polynomials in `x` and `w` are the functions that the group fixes. -/
theorem mem_range_crossingFold_iff (a : CrossingPlanes) :
    a ∈ crossingFold.range ↔ ∀ g, swapAction.act g a = a := by
  rw [forall_swapAction_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ hb ▸ crossingSwap_crossingFold b, fun h ↦ ⟨restrictPlane a, ?_⟩⟩
  refine (sub_eq_zero.1 (eq_zero_of_restrictPlane ?_ ?_)).symm
  · rw [map_sub, sub_eq_zero]
    exact (restrictPlane_crossingFold _).symm
  · rw [map_sub, h, map_sub, sub_eq_zero]
    exact ((congrArg _ (crossingSwap_crossingFold _)).trans (restrictPlane_crossingFold _)).symm

/-- On the quotient `{x, w} = w`. -/
theorem crossingFold_bracket (a b : Plane ℂ) : crossingFold ((planeBracket (X 1)).bracket a b) =
    crossingBracket.bracket (crossingFold a) (crossingFold b) := by
  refine GarsideBaxter.MooreTachikawa.map_bracket_of_adjoin_eq_top (planeBracket (X 1))
    crossingBracket crossingFold (MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 2)) ?_ a b
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [crossingFold_X, crossingFold_X]
  fin_cases i <;> fin_cases j <;>
    simp [PoissonPlane.planeBracket_apply, crossingBracket_crossingX, pderiv_X, crossingFold_X,
      add_comm]

/-- The plane with `{x, w} = w` is not symplectic at the origin. -/
theorem not_isHolomorphicSymplecticVariety :
    ¬ (planeBracket (X 1 : Plane ℂ)).IsHolomorphicSymplecticVariety := fun h ↦ by
  have := origin_isMaximal
  refine X_zero_notMem_sq (h.nondegenerate _
    (plane_localRing (vanishingIdeal ℂ {(0 : Fin 2 → ℂ)})).2.2 (X 0)
      ((mem_vanishingIdeal_singleton_iff _ _).2 (by simp)) fun b ↦
        (mem_vanishingIdeal_singleton_iff _ _).2 ?_)
  simp [PoissonPlane.planeBracket_apply]

/-- The quotient is not symplectic, however its functions are presented. -/
theorem not_isHolomorphicSymplecticVariety_of_crossingSwap {A : Type} [CommRing A] [Algebra ℂ A]
    {P : PoissonAlgebra ℂ A} {f : A →ₐ[ℂ] CrossingPlanes} (hf : Function.Injective f)
    (hr : ∀ u, u ∈ f.range ↔ crossingSwap u = u)
    (hb : ∀ a b, f (P.bracket a b) = crossingBracket.bracket (f a) (f b)) :
    ¬P.IsHolomorphicSymplecticVariety := fun h ↦ by
  have hfr : crossingFold.range = f.range := SetLike.ext fun u ↦
    (mem_range_crossingFold_iff u).trans ((forall_swapAction_iff u).trans (hr u).symm)
  let e : Plane ℂ ≃ₐ[ℂ] A := (AlgEquiv.ofInjective crossingFold crossingFold_injective).trans
    ((Subalgebra.equivOfEq _ _ hfr).trans (AlgEquiv.ofInjective f hf).symm)
  have he : ∀ p, f (e p) = crossingFold p := fun p ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply _)
  have heb : ∀ p q, e ((planeBracket (X 1)).bracket p q) = P.bracket (e p) (e q) := fun p q ↦
    hf (by rw [he, hb, he, he, crossingFold_bracket])
  refine not_isHolomorphicSymplecticVariety
    ⟨inferInstance, inferInstance, fun m hm hreg p hp hpb ↦ ?_⟩
  have : (m.comap e.symm.toRingEquiv).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
  have hreg' : IsRegularLocalRing (Localization.AtPrime (m.comap e.symm.toRingEquiv)) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (m.comap e.symm.toRingEquiv)) (Localization.AtPrime m)
      e.symm.toRingEquiv (e.symm.toRingEquiv.map_primeCompl_comap_eq m)).symm
  have key := Ideal.mem_map_of_mem e.symm.toRingEquiv
    (h.nondegenerate _ hreg' (e p) (by simpa using hp) fun q ↦ by
      have hq : e.symm (P.bracket (e p) q) = (planeBracket (X 1)).bracket p (e.symm q) := by
        rw [e.symm_apply_eq, heb, e.apply_symm_apply]
      exact (congrArg (· ∈ m) hq).mpr (hpb _))
  rw [Ideal.map_pow] at key
  exact Ideal.pow_right_mono Ideal.map_comap_le 2 (by simpa using key)

end ComplementaryLemmas.Hamiltonian
