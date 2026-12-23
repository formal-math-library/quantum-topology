/-
Theta functions on the cluster Poisson variety as those of weight zero on `A_prin`.
-/
import Canon.GarsideBaxter.ThetaFunctions
import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OneExchangeable

/-!
# Theta functions of weight zero

The weight of the exponent `(m, n)` of a monomial on `A_prin` is `w (m, n) = m - p* n`.  All the
monomials of a theta function on `A_prin` have the same weight, so the theta functions of the
exponents of weight zero are invariant under the torus, and these are exactly the theta functions
on the cluster Poisson variety `X`, the quotient by the torus: `Θ(X) = Θ(A_prin) ∩ w⁻¹(0)`.

## Main results

* `Checks.PoissonTheta.weight_eq`: a theta function on `A_prin` is homogeneous for the weight.
* `Checks.PoissonTheta.isThetaFunction_iff`: the theta functions of weight zero on `A_prin` are
  the pullbacks of the theta functions on `X`.
* `Checks.PoissonTheta.exists_iff`: the labels in `Θ(X)` are those of weight zero in `Θ(A_prin)`.
-/

namespace Checks.PoissonTheta

open Cluster GarsideBaxter

variable {J : Type*} [Fintype J]

/-- The weight `w (m, n) = m - p* n` of the exponent `(m, n)` of a monomial on `A_prin`. -/
def weight (ε : Matrix J J ℤ) (p : J ⊕ J → ℤ) (i : J) : ℤ :=
  p (.inl i) - ∑ j, ε j i * p (.inr j)

/-- The exponents of weight zero are the lifts of the exponents on the Poisson variety. -/
theorem weight_eq_zero_iff {ε : Matrix J J ℤ} {p : J ⊕ J → ℤ} :
    weight ε p = 0 ↔ p = principalLift ε fun j => p (.inr j) := by
  refine ⟨fun h => funext fun x => ?_, fun h => funext fun i => ?_⟩
  · rcases x with i | i
    · exact sub_eq_zero.1 (congrFun h i)
    · rfl
  · exact sub_eq_zero.2 (congrFun h (.inl i))

/-- Adding a lift does not change the weight. -/
theorem weight_add_principalLift (ε : Matrix J J ℤ) (p : J ⊕ J → ℤ) (n : J → ℤ) :
    weight ε (p + principalLift ε n) = weight ε p := by
  funext i
  simp only [weight, principalLift, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, mul_add,
    Finset.sum_add_distrib]
  ring

variable [DecidableEq J] {ε : Matrix J J ℤ} {ex : Finset J}

/-- The exponent of a wall is the lift of its normal. -/
theorem exists_wallExponent_eq (ε : Matrix J J ℤ)
    (ν : (ex.map Function.Embedding.inl : Finset (J ⊕ J)) →₀ ℕ) :
    ∃ n : J → ℤ, wallExponent (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1) ν = principalLift ε n := by
  refine ⟨fun a => ∑ e, (ν e : ℤ) * if a = Sum.elim id id (e : J ⊕ J) then 1 else 0,
    funext fun x => ?_⟩
  rcases x with i | i
  · simp only [wallExponent, Matrix.mulVec, dotProduct, principalCoefficientMatrix, Matrix.of_apply,
      Sum.elim_inl, Function.comp_apply, principalLift, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (Sum.elim id id (e : J ⊕ J))]
    · rw [if_pos rfl, mul_one]
    · intro j _ hj
      rw [if_neg hj, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [wallExponent, Matrix.mulVec, dotProduct, principalCoefficientMatrix, Matrix.of_apply,
      Sum.elim_inr, Function.comp_apply, principalLift]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm]
    congr 1
    refine if_congr Iff.rfl ?_ rfl
    simp [OneExchangeable.multiplierLcm_const_one]

omit [DecidableEq J] in
/-- The positive chamber has a general point. -/
theorem exists_point (ex : Finset J) :
    ∃ Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl) : Set (J ⊕ J → ℝ)),
      LinearIndependent ℚ Q := by
  refine exists_linearIndependent_mem_nhds (y := fun _ => (1 : ℝ)) (interior_mem_nhds.2 ?_)
  refine Filter.mem_of_superset (set_pi_mem_nhds (Set.toFinite Set.univ)
    fun _ _ => Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)) fun x hx j _ => ?_
  exact le_of_lt (hx j trivial)

/-- **A theta function on `A_prin` is homogeneous**: all its monomials have the weight of its
label. -/
theorem weight_eq {p : J ⊕ J → ℤ} {θ : (J ⊕ J → ℤ) →₀ ℚ} (h : IsThetaFunction ε ex p θ)
    {a : J ⊕ J → ℤ} (ha : θ a ≠ 0) : weight ε a = weight ε p := by
  obtain ⟨-, ⟨𝔇, h𝔇⟩, hall⟩ := h
  obtain ⟨Q, hQ, hli⟩ := exists_point ex
  rw [← hall 𝔇 h𝔇 Q hQ hli] at ha
  rcases eq_or_ne p 0 with rfl | hp
  · rw [ScatteringDiagram.multiplierTheta, if_pos rfl] at ha
    rw [show a = 0 by by_contra h0; exact ha (if_neg h0)]
  · rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale h𝔇.1
      (OneExchangeable.isMultiplierExponent_const_one p)] at ha
    by_contra hne
    refine ha (ScatteringDiagram.quantumTheta_eq_zero hp fun ν hν => hne ?_)
    obtain ⟨n, hn⟩ := exists_wallExponent_eq ε ν
    rw [hν, hn, weight_add_principalLift]

/-- **The theta functions of weight zero on `A_prin`** are the pullbacks of the theta functions on
the cluster Poisson variety, each of exactly one. -/
theorem isThetaFunction_iff {p : J ⊕ J → ℤ} (hp : weight ε p = 0) (θ : (J ⊕ J → ℤ) →₀ ℚ) :
    IsThetaFunction ε ex p θ ↔
      ∃! η : (J → ℤ) →₀ ℚ, IsXThetaFunction ε ex (fun j => p (.inr j)) η ∧
        η.mapDomain (principalLift ε) = θ := by
  have hinj : Function.Injective (principalLift ε) :=
    fun _ _ e => funext fun j => congrFun e (Sum.inr j)
  rw [weight_eq_zero_iff] at hp
  refine ⟨fun h => ?_, fun ⟨η, ⟨h, hη⟩, _⟩ => ?_⟩
  · have hs : ∀ a ∈ θ.support, a ∈ Set.range (principalLift ε) := fun a ha =>
      ⟨_, (weight_eq_zero_iff.1 ((weight_eq h (Finsupp.mem_support_iff.1 ha)).trans
        (weight_eq_zero_iff.2 hp))).symm⟩
    have hθ : (θ.comapDomain (principalLift ε) hinj.injOn).mapDomain (principalLift ε) = θ :=
      Finsupp.mapDomain_comapDomain _ hinj _ hs
    refine ⟨θ.comapDomain (principalLift ε) hinj.injOn, ⟨?_, hθ⟩, fun η hη =>
      Finsupp.mapDomain_injective hinj (hη.2.trans hθ.symm)⟩
    rwa [IsXThetaFunction, hθ, ← hp]
  · rwa [IsXThetaFunction, hη, ← hp] at h

/-- **The labels of the theta functions on the Poisson variety**: `l` has a theta function there
exactly when its lift, an exponent of weight zero, has one on `A_prin`. -/
theorem exists_iff (l : J → ℤ) :
    (∃ η, IsXThetaFunction ε ex l η) ↔ ∃ θ, IsThetaFunction ε ex (principalLift ε l) θ := by
  refine ⟨fun ⟨η, h⟩ => ⟨_, h⟩, fun ⟨θ, h⟩ => ?_⟩
  obtain ⟨η, ⟨h, -⟩, -⟩ := (isThetaFunction_iff (weight_eq_zero_iff.2 rfl) θ).1 h
  exact ⟨η, h⟩

end Checks.PoissonTheta
