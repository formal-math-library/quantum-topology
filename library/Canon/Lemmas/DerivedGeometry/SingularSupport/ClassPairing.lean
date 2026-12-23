import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.PairExpansion
import Canon.Lemmas.DerivedGeometry.SingularSupport.ImageValues

/-!
# Semilinear functions on classes of degree two vanish on trivial combinations

Let `A` be a quasi-smooth semifree algebra with a map `Φ : A ⟶ C`. If a combination with
coefficients in `H₀(C)` of the values of classes of degree two of `A` comes from degree zero, the
same combination of the values of any semilinear function on the classes vanishes: the classes
are the functionals on a finite projective module of pairs, modulo the coordinate functionals,
whose classes vanish.

* `DerivedGeometry.sum_mul_eq_zero_of_values_trivial`: the statement.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG

namespace DerivedGeometry

open Amplitude FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A)

/-- **Semilinear functions on classes vanish on trivial combinations.** -/
theorem sum_mul_eq_zero_of_values_trivial [Fact (IsSemifree A)] [IsNoetherianRing A.zeroHomology]
    {n : ℕ} {x : Fin n → A.zeroCycles} (hx : Function.Surjective (Presentation.classMap x))
    (hexact : IsExactAfterTensor GA) (hfin : IsFiniteDegreeOne GA) (f : A ⟶ B)
    {L : Type*} [CommRing L] (ev : B.zeroHomology →+* L) (Λ : DegreeTwoClass A →+ L)
    (hΛ : ∀ c ξ, Λ (c • ξ) = ev (mapZeroHomology f c) * Λ ξ) {ι : Type*} [Fintype ι]
    (b : ι → B.zeroHomology)
    (g : ι → DGModule.homCycles (differentials A) (DGModule.self A.obj) (-1))
    (ψ : GA.Index → B.zeroHomology)
    (hψ : ∀ i, GA.degree i = 1 → ∑ r, b r * mapZeroHomology f (classValue GA GA (g r).1 i) =
      evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i)))) :
    ∑ r, ev (b r) * Λ (DGModule.homClass (g r)) = 0 := by
  obtain ⟨m, q, C, hC, hCq⟩ := exists_pairClasses_expansion GA x hx hexact hfin
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (pairDiff GA x) LinearMap.id
    (surjective_pairDiff GA x hx)
  let P : GA.linearPiece 1 × (Fin n → A.zeroHomology) →ₗ[A.zeroHomology]
      LinearMap.ker (pairDiff GA x) :=
    (LinearMap.id - σ.comp (pairDiff GA x)).codRestrict _ fun w => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearMap.id_apply, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  have hP : ∀ η, P (GA.linearDiff 1 η, 0) = pairBoundary GA x η := fun η => Subtype.ext (by
    show (GA.linearDiff 1 η, (0 : Fin n → A.zeroHomology)) -
      σ (pairDiff GA x (GA.linearDiff 1 η, 0)) = _
    rw [show pairDiff GA x (GA.linearDiff 1 η, 0) = 0 from (pairBoundary GA x η).2, map_zero,
      sub_zero]
    rfl)
  -- the classes of the covectors
  let T : Fin m → degreeOneCocycles GA := fun j =>
    ⟨(C j).comp (P.comp (LinearMap.inl A.zeroHomology _ _)), LinearMap.ext fun η => by
      show C j (P (GA.linearDiff 1 η, 0)) = 0
      rw [hP, hC]⟩
  have hcontract := exists_contraction GA x hx hexact hfin
  let e := degreeTwoClassEquiv GA hexact hcontract
  let ζ : Fin m → DegreeTwoClass A := fun j => e.symm (Submodule.Quotient.mk (T j))
  have hmk : ∀ (t : Fin m → A.zeroHomology),
      e (∑ j, t j • ζ j) = Submodule.Quotient.mk (∑ j, t j • T j) := fun t => by
    rw [← Submodule.mkQ_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, map_smul, LinearEquiv.apply_symm_apply]
      rfl
  let F : ι → GA.Index → A.zeroHomology := fun r => classValue GA GA (g r).1
  have hclass : ∀ r, DGModule.homClass (g r) =
      ∑ j, Finsupp.linearCombination A.zeroHomology (F r) (q j).1.1.1 • ζ j := fun r => by
    refine e.injective ?_
    rw [hmk]
    refine (Submodule.Quotient.eq _).2 ?_
    let θ : GA.linearPiece 0 →ₗ[A.zeroHomology] A.zeroHomology :=
      (classFunctional GA (g r)).1.comp ((LinearMap.fst _ _ _).comp σ)
    refine ⟨θ, LinearMap.ext fun z => ?_⟩
    obtain ⟨η, hη⟩ := hCq (P (z, 0))
    have h0 := congrArg (fun w : LinearMap.ker (pairDiff GA x) =>
      (classFunctional GA (g r)).1 w.1.1) hη
    have hd : pairDiff GA x (z, 0) = GA.linearDiff 0 z := Subtype.ext (by
      simp [coe_pairDiff, FreeGenerators.coe_linearDiff])
    have hbd : (classFunctional GA (g r)).1 (pairBoundary GA x η).1.1 = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 (classFunctional GA (g r)).2) η
    have hl : (P (z, 0)).1.1 = z - (σ (GA.linearDiff 0 z)).1 := by
      rw [← hd]
      rfl
    simp only [hl, Submodule.coe_add, Prod.fst_add, Submodule.coe_sum, Prod.fst_sum,
      Submodule.coe_smul, Prod.smul_fst, map_add, map_sum, map_smul, map_sub, hbd, zero_add] at h0
    show (classFunctional GA (g r)).1 (σ (GA.linearDiff 0 z)).1 =
      ((classFunctional GA (g r) - ∑ j, _ • T j : degreeOneCocycles GA)).1 z
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (eq_sub_of_add_eq' (eq_add_of_sub_eq h0).symm).trans
      (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [smul_eq_mul, mul_comm]
    rfl
  -- the coordinates have trivial classes
  have hcoord : ∀ i, ∑ j, (q j).1.2 i • ζ j = 0 := fun i => by
    refine e.injective ?_
    rw [hmk, map_zero, Submodule.Quotient.mk_eq_zero]
    refine ⟨-(LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp σ), LinearMap.ext fun z => ?_⟩
    obtain ⟨η, hη⟩ := hCq (P (z, 0))
    have h0 := congrArg (fun w : LinearMap.ker (pairDiff GA x) => w.1.2 i) hη
    have hd : pairDiff GA x (z, 0) = GA.linearDiff 0 z := Subtype.ext (by
      simp [coe_pairDiff, FreeGenerators.coe_linearDiff])
    have hl : (P (z, 0)).1.2 i = -(σ (GA.linearDiff 0 z)).2 i := by
      rw [← hd]
      exact zero_sub _
    simp only [hl, Submodule.coe_add, Prod.snd_add, Submodule.coe_sum, Prod.snd_sum,
      Submodule.coe_smul, Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, pairBoundary, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      LinearMap.inl_apply, Pi.zero_apply, zero_add] at h0
    show -(σ (GA.linearDiff 0 z)).2 i = ((∑ j, _ • T j : degreeOneCocycles GA)).1 z
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    refine h0.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact mul_comm _ _
  let μ : Fin n → B.zeroHomology := fun i => evalValues GA f ψ (GA.linearPart (x i).1)
  have hr : ∀ j, ∑ r, b r * mapZeroHomology f
      (Finsupp.linearCombination A.zeroHomology (F r) (q j).1.1.1) =
        ∑ i, mapZeroHomology f ((q j).1.2 i) * μ i := fun j => by
    have hd : GA.linearD (q j).1.1.1 = ∑ i, (q j).1.2 i • GA.linearPart (x i).1 := by
      have h := congrArg Subtype.val (LinearMap.mem_ker.1 (q j).2)
      rwa [coe_pairDiff, ZeroMemClass.coe_zero, sub_eq_zero] at h
    have h := evalValues_eq_evalValues_linearD GA f
      (φ := fun i => ∑ r, b r * mapZeroHomology f (F r i)) (ψ := ψ) hψ (q j).1.1.2
    rw [hd, evalValues_sum_mul, map_sum] at h
    simp only [evalValues_mapZeroHomology, LinearMap.map_smulₛₗ, smul_eq_mul] at h
    exact h
  calc ∑ r, ev (b r) * Λ (DGModule.homClass (g r))
      = ∑ r, ∑ j, ev (b r * mapZeroHomology f
          (Finsupp.linearCombination A.zeroHomology (F r) (q j).1.1.1)) * Λ (ζ j) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hclass r, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hΛ, map_mul]; ring
    _ = ∑ j, ∑ i, ev (mapZeroHomology f ((q j).1.2 i) * μ i) * Λ (ζ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum ev, ← map_sum ev, hr j]
    _ = ∑ i, ev (μ i) * Λ (∑ j, (q j).1.2 i • ζ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hΛ, map_mul]; ring
    _ = 0 := by simp [hcoord]

end DerivedGeometry
