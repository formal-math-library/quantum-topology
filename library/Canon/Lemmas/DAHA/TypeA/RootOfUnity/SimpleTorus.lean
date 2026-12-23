/-
The space of the torus as a representation of the spherical algebra.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Level
import Canon.Lemmas.Hecke.PermSum
import Canon.Lemmas.Links2.HeckeA.WeightedSum

/-!
# The representation of the spherical algebra on the space of the torus

At a level the space of the torus is a finite-dimensional simple representation of the spherical
algebra. Let a subspace be invariant and not zero. The symmetrizer of the `T_i` acts by a non-zero
scalar, so the subspace is also invariant under the symmetric functions of the `Y` and of the `X`.
With the former one projects a vector to an eigenvector, with the latter the eigenvector to the
delta function, and the symmetric functions of the `Y` make all vectors of the delta function.

## Main results

* `DAHA.TypeA.exists_finiteSymmetrizer`: the symmetrizer.
* `DAHA.TypeA.IsRefinedLevel.torusSpace_simple`: the representation.
-/

noncomputable section

open Finset Garside.Perm Published2.HeckeA

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β k : ℕ} {r v : Kˣ}

/-- The algebra has an element that every `T_i` multiplies by `v` from either side and that acts on
the symmetric polynomials by the Poincaré polynomial of the symmetric group at `v²`. -/
theorem exists_finiteSymmetrizer (n : ℕ) (q e v : Kˣ) : ∃ E : ScaledAlgebra n q e v,
    (∀ i : Fin n, ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * E = (v : K) • E ∧
      E * ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) = (v : K) • E) ∧
    ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) → scaledRep n q e v E f =
      (∏ j ∈ range (n + 1), ∑ i ∈ range (j + 1), ((v : K) ^ 2) ^ i) • f := by
  have hc : (1 : K) * (v : K) ^ 2 = ((v : K) - ↑v⁻¹) * v + 1 := by
    rw [sub_mul, Units.inv_mul]
    ring
  set φ : HeckeAlgebraB K ((v : K) - ↑v⁻¹) 1 (n + 1) →ₐ[K] ScaledAlgebra n q e v :=
    HeckeAlgebraB.lift _ _
      (fun i : Fin n => ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v))
      (fun i => by
        have h := tUnit_quadratic (q := q) (e := e) (v := v) i.2
        rw [sub_mul, mul_add, mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
          ← map_mul, Units.mul_inv, map_one] at h
        rw [sub_smul, map_one]
        linear_combination (norm := module) h)
      (fun i j h => by
        have hij : (j : ℕ) = i + 1 := h
        rw [hij, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
        exact congrArg Units.val (rels.2.2.1 (i : ℕ) (hij ▸ j.2)))
      (fun i j h => congrArg Units.val (rels.2.2.2.1 (i : ℕ) j h j.2)) with hφ
  have hT : ∀ i : Fin n, φ (HeckeAlgebraB.T _ _ i) =
      ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := fun i =>
    HeckeAlgebraB.lift_T (n := n + 1) _ _ _ _ _ _ i
  refine ⟨φ (∑ π, (v : K) ^ invCount π • standardBasis _ _ (n + 1) π), fun i => ⟨?_, ?_⟩,
    fun f hf => ?_⟩
  · rw [← hT, ← map_mul, T_mul_weightedSum hc, one_mul, map_smul]
  · rw [← hT, ← map_mul, weightedSum_mul_T hc, one_mul, map_smul]
  · have hw : ∀ w : List (Fin (n + 1 - 1)),
        scaledRep n q e v (φ (w.map (HeckeAlgebraB.T _ _)).prod) f =
          (v : K) ^ w.length • f := fun w => by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.map_cons, List.prod_cons, map_mul, map_mul, Module.End.mul_apply, ih, map_smul, hT,
          polynomialRep_tUnit_apply, heckeUnit_of_symmetric hf i.2, smul_smul, List.length_cons,
          pow_succ]
    rw [map_sum, map_sum, LinearMap.sum_apply, ← sum_pow_invCount, sum_smul]
    refine sum_congr rfl fun π _ => ?_
    obtain ⟨w, hwπ⟩ := exists_isReducedWord π
    rw [map_smul, map_smul, LinearMap.smul_apply, standardBasis_apply _ _ hwπ, hw,
      length_eq_invCount hwπ, smul_smul, ← mul_pow, ← sq]

section

variable [NeZero M] {P : (Fin (n + 1) → ZMod M) → Laurent K n} (hβ : 0 < β)
  (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot (r ^ 2) M) (ht : v ^ 2 = (r ^ 2) ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p))

omit [NeZero M] in
include hβ hM hq ht in
/-- A subspace of the space of the torus that is invariant under the spherical algebra is invariant
under all elements that commute with the `T_i`. -/
theorem map_mem_of_sphericalAlgebra {W : Submodule K (TorusSpace n r v)}
    (hW : ∀ H ∈ sphericalAlgebra n r v, ∀ A, ActsOnTorusSpace H A → W ≤ W.comap A)
    {H : ScaledAlgebra n (r ^ 2) 1 v} (hH : H ∈ finiteHeckeCentralizer n r v)
    {A : Module.End K (TorusSpace n r v)} (hA : ActsOnTorusSpace H A)
    {z : TorusSpace n r v} (hz : z ∈ W) : A z ∈ W := by
  obtain ⟨E, hE, hEf⟩ := exists_finiteSymmetrizer n (r ^ 2) 1 v
  set c : K := ∏ j ∈ range (n + 1), ∑ i ∈ range (j + 1), ((v : K) ^ 2) ^ i with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun j hj h0 => by
    rw [mem_range] at hj
    have h := geom_sum_mul ((v : K) ^ 2) (j + 1)
    rw [h0, zero_mul, eq_comm, sub_eq_zero] at h
    refine hq.pow_ne_one_of_pos_of_lt (l := β * (j + 1)) (by positivity)
      ((Nat.mul_le_mul_left β hj).trans_lt hM) (Units.ext ?_)
    rwa [pow_mul, ← ht, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
  have hHE : H * E ∈ sphericalAlgebra n r v := fun i => by
    have h := (mem_finiteHeckeCentralizer.1 hH i i.2).eq
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← h, mul_assoc, (hE i).1, mul_smul_comm]
    · rw [mul_assoc, (hE i).2, mul_smul_comm]
  have hcA : ActsOnTorusSpace (H * E) (c • A) := fun f => by
    obtain ⟨g, hg, hAf⟩ := hA f
    refine ⟨c • g, ?_, ?_⟩
    · rw [map_mul, Module.End.mul_apply]
      change c • (g : Laurent K n) = scaledRep n (r ^ 2) 1 v H (scaledRep n (r ^ 2) 1 v E f)
      rw [hEf f (mem_symmetricLaurent.1 f.2), map_smul, hg]
    · rw [LinearMap.smul_apply, hAf, Submodule.Quotient.mk_smul]
  exact (Submodule.smul_mem_iff W hc0).1 (hW _ hHE _ hcA hz)

include hβ hM hq ht hP in
/-- **The space of the torus is simple**: a subspace that is invariant under the spherical algebra
is zero or everything. -/
theorem eq_bot_or_eq_top_of_sphericalAlgebra {W : Submodule K (TorusSpace n r v)}
    (hW : ∀ H ∈ sphericalAlgebra n r v, ∀ A, ActsOnTorusSpace H A → W ≤ W.comap A) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have hact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ f : symmetricLaurent K n,
      Submodule.Quotient.mk f ∈ W → ∀ g : symmetricLaurent K n,
        (g : Laurent K n) = scaledRep n (r ^ 2) 1 v H f → Submodule.Quotient.mk g ∈ W := by
    intro H hH f hf g hg
    obtain ⟨A, hA⟩ := exists_actsOnTorusSpace hβ hM hq ht hP hH
    exact InducesOnTorus.apply hA hg ▸ map_mem_of_sphericalAlgebra hβ hM hq ht hW hH hA hf
  have hY : ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) →
      yLaurent f ∈ finiteHeckeCentralizer n r v := fun f hf =>
    mem_finiteHeckeCentralizer.2 fun i _ => (commute_tUnit_yLaurent hf i).symm
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- an eigenvector in the subspace
  obtain ⟨p, hp, hpW⟩ : ∃ p, ∃ hp : IsAdmissiblePoint β p,
      Submodule.Quotient.mk ⟨P p, mem_symmetricLaurent.2 (hP p hp).1⟩ ∈ W := by
    choose p hp hpS using fun S : {S // S ∈ admissibleSets n M β} => mem_image.1 S.2
    replace hp := fun S => (mem_filter.1 (hp S)).2
    obtain ⟨b, hb⟩ := exists_torus_basis hβ hM hq ht hP hp
      (Q := fun S => ⟨P (p S), mem_symmetricLaurent.2 (hP _ (hp S)).1⟩) (fun S => hP _ (hp S))
      (by convert Function.bijective_id using 2 with S; exact Subtype.ext (hpS S))
    obtain ⟨S, hS⟩ : ∃ S, b.repr z S ≠ 0 := by
      by_contra! h
      exact hz0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    refine ⟨p S, hp S, hb S ▸ (Submodule.smul_mem_iff W hS).1 ?_⟩
    have hI := simpleSwap_setIndicator (K := K) (n := n) (r ^ 2) v S.1
    obtain ⟨A, hA⟩ := exists_actsOnTorusSpace hβ hM hq ht hP (hY _ hI)
    have hAb : ∀ T, A (b T) = if T = S then b T else 0 := fun T => by
      rw [hb, InducesOnTorus.apply hA (g := (if T = S then (1 : K) else 0) •
        ⟨P (p T), mem_symmetricLaurent.2 (hP _ (hp T)).1⟩) ?_]
      · split_ifs
        · rw [one_smul]
        · rw [zero_smul, Submodule.Quotient.mk_zero]
      · change (if T = S then (1 : K) else 0) • P (p T) = scaledRep n (r ^ 2) 1 v _ (P (p T))
        rw [(hP _ (hp T)).2.2 _ hI, evalPoint_setIndicator hβ hq S.2 (hp T), hpS]
        simp only [Subtype.ext_iff]
    have hAz : A z = b.repr z S • b S := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum, sum_eq_single S (fun T _ hT => by rw [map_smul, hAb, if_neg hT, smul_zero])
        (fun h => absurd (mem_univ S) h), map_smul, hAb, if_pos rfl]
    exact hAz ▸ map_mem_of_sphericalAlgebra hβ hM hq ht hW (hY _ hI) hA hz
  -- the delta function in the subspace
  set δ : symmetricLaurent K n :=
    ⟨deltaFunction (r ^ 2) v β P, mem_symmetricLaurent.2 (simpleSwap_deltaFunction hP)⟩ with hδ
  have hδW : Submodule.Quotient.mk δ ∈ W := by
    obtain ⟨h, hh, hρ, hz⟩ := exists_symmetric_indicator (K := K) (v := v) hM hβ hq
    have hδ0 := evalPoint_deltaFunction_rho_ne_zero hβ hM hq ht hP
    set a : K := evalPoint (pointCoord (r ^ 2) v (rhoPoint n M β)) h * evalRho v (P p) /
      evalPoint (pointCoord (r ^ 2) v (rhoPoint n M β)) (deltaFunction (r ^ 2) v β P) with ha
    have ha0 : a ≠ 0 := div_ne_zero (mul_ne_zero hρ (hP p hp).2.1) hδ0
    have hg := hact _ (ofLaurent_mem_finiteHeckeCentralizer (mem_symmetricLaurent.2 hh)) _ hpW
      ⟨h * P p, mul_mem (mem_symmetricLaurent.2 hh) (mem_symmetricLaurent.2 (hP p hp).1)⟩
      (polynomialRep_ofLaurent _ _).symm
    refine (Submodule.smul_mem_iff W ha0).1 ?_
    rw [← Submodule.Quotient.mk_smul]
    convert hg using 1
    refine ((torusMk_eq_iff hβ hM hq ht hP).2 fun p' hp' => ?_).symm
    change evalPoint _ (h * P p - a • deltaFunction (r ^ 2) v β P) = 0
    rw [map_sub, map_mul, map_smul, smul_eq_mul]
    by_cases hpρ : p' = rhoPoint n M β
    · rw [hpρ, ha, div_mul_cancel₀ _ hδ0, evalPoint_rhoPoint hq.pow_eq_one ht, sub_self]
    · rw [hz p' hp' hpρ, evalPoint_deltaFunction_eq_zero hβ hM hq ht hP hp' hpρ, zero_mul, mul_zero,
        sub_zero]
  -- everything
  obtain ⟨S, hS⟩ := exists_fourier_unit hβ hM hq ht hP
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (S⁻¹.val w)
  obtain ⟨g, hg, hSf⟩ := hS f
  have hw : w = Submodule.Quotient.mk g := by
    rw [← hSf, hf, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  exact hw ▸ hact _ (hY _ (simpleSwap_invertVars (mem_symmetricLaurent.1 f.2))) δ hδW g hg

end

/-- **At a level the space of the torus is a finite-dimensional simple representation of the
spherical algebra.** It is not zero, each element of the spherical algebra acts on it by exactly one
endomorphism, and no subspace other than `⊥` and `⊤` is invariant under all of them. -/
theorem IsRefinedLevel.torusSpace_simple {r v : ℂˣ} (hL : IsRefinedLevel n k β r v) :
    FiniteDimensional ℂ (TorusSpace n r v) ∧ Nontrivial (TorusSpace n r v) ∧
      (∀ H ∈ sphericalAlgebra n r v, ∃! A, ActsOnTorusSpace H A) ∧
      ∀ W : Submodule ℂ (TorusSpace n r v),
        (∀ H ∈ sphericalAlgebra n r v, ∀ A, ActsOnTorusSpace H A → W ≤ W.comap A) →
          W = ⊥ ∨ W = ⊤ := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨P, hP⟩ := hL.exists_pointEigenvectors
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨e, -⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hq hL.sq_root hP
  have : Nonempty {S // S ∈ admissibleSets n (k + β * (n + 1)) β} :=
    ⟨⟨_, image_mem_admissibleSets (isAdmissiblePoint_rhoPoint hL.lt_order)⟩⟩
  refine ⟨finiteDimensional_torusSpace hL.beta_pos hL.lt_order hq hL.sq_root hP,
    e.toEquiv.nontrivial, fun H hH => ?_, fun W hW =>
      eq_bot_or_eq_top_of_sphericalAlgebra hL.beta_pos hL.lt_order hq hL.sq_root hP hW⟩
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hq hL.sq_root hP
    (mem_finiteHeckeCentralizer_of_spherical hH)
  exact ⟨A, hA, fun A' hA' => actsOnTorusSpace_unique hA' hA⟩

end DAHA.TypeA

end
