/-
A bound on the number of translates of one chart that cover `GL_n`.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Covering
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# At most `n² + 1` charts

A translate of a nonzero function by a rational point can be chosen outside each of finitely many
given primes.  Choosing translates one at a time outside the minimal primes over those already
chosen raises the height each time, and the coordinate ring of `GL_n` has dimension at most `n²`.

## Main results

* `AffineGroup.exists_leftTranslate_notMem`: one translate outside finitely many primes.
* `AffineGroup.exists_finset_card_le_span_leftTranslate_eq_top`: `n² + 1` translates suffice.
* `AffineGroup.exists_finset_card_le_semiInvariant_totalIntegral`: the bounded family of
  semi-invariants.
-/

noncomputable section

open TensorProduct MvPolynomial
open scoped MatrixGroups

namespace AffineGroup

variable {d : ℕ} {k : Type*} [Field k]

/-- A translate of a nonzero function avoids finitely many given primes. -/
theorem exists_leftTranslate_notMem [Infinite k] {q : GLCoord d k} (hq : q ≠ 0)
    {Ps : Set (Ideal (GLCoord d k))} (hfin : Ps.Finite) (hprime : ∀ P ∈ Ps, P.IsPrime) :
    ∃ h : GL (Fin d) k, ∀ P ∈ Ps, leftTranslate h q ∉ P := by
  classical
  obtain ⟨r, p, hp⟩ := IsLocalization.Away.surj (Matrix.genDet (Fin d) k) q
  have hpq : toGLCoord d k p = q * toGLCoord d k (Matrix.genDet (Fin d) k) ^ r := hp.symm
  -- a functional killing `P` makes the bad translates the zeros of a nonzero polynomial
  have hG : ∀ P ∈ Ps, ∃ G : MvPolynomial (Fin d × Fin d) k, G ≠ 0 ∧
      ∀ h : GL (Fin d) k, eval (fun s ↦ (h : Matrix (Fin d) (Fin d) k) s.1 s.2) G ≠ 0 →
        leftTranslate h q ∉ P := by
    intro P hP
    have := hprime P hP
    obtain ⟨h₀, hh₀⟩ : ∃ h : GL (Fin d) k, leftTranslate h q ∉ P := by
      by_contra! hall
      refine this.ne_top (eq_top_iff.2 ?_)
      rw [← span_range_leftTranslate_eq_top hq, Ideal.span_le]
      rintro _ ⟨h, rfl⟩
      exact hall h
    have hh₀' : leftTranslate h₀ (toGLCoord d k p) ∉ P.restrictScalars k := by
      rw [Submodule.restrictScalars_mem, hpq, map_mul, map_pow, this.mul_mem_iff_mem_or_mem]
      rintro (h | h)
      · exact hh₀ h
      · exact this.ne_top (Ideal.eq_top_of_isUnit_mem _ h
          ((isUnit_toGLCoord_genDet.map (leftTranslate h₀)).pow r))
    obtain ⟨ℓ, hℓ₀, hℓP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hh₀' inferInstance
    let G : MvPolynomial (Fin d × Fin d) k :=
      TensorProduct.rid k _ (ℓ.lTensor _ (polyCoact k entryFun p))
    have heval : ∀ h : GL (Fin d) k,
        eval (fun s ↦ (h : Matrix (Fin d) (Fin d) k) s.1 s.2) G =
          ℓ (leftTranslate h (toGLCoord d k p)) := by
      intro h
      let v : Fin d × Fin d → k := fun s ↦ (h : Matrix (Fin d) (Fin d) k) s.1 s.2
      let Ψ : MvPolynomial (Fin d × Fin d) k ⊗[k] GLCoord d k →ₐ[k] GLCoord d k :=
        Algebra.TensorProduct.lift ((Algebra.ofId k _).comp (aeval v)) (AlgHom.id k _)
          fun _ _ ↦ Commute.all _ _
      have hΨ : Ψ.comp (polyCoact k entryFun) = (leftTranslate h).comp (toGLCoord d k) := by
        refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
        have := leftTranslate_entry h i j
        rw [entry] at this
        simp [Ψ, v, polyCoact, this, entryFun]
      have hz : ∀ z, eval v (TensorProduct.rid k _ (ℓ.lTensor _ z)) = ℓ (Ψ z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          have h2 : Ψ (a ⊗ₜ b) = eval v a • b := by simp [Ψ, Algebra.smul_def]
          rw [h2, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_eval,
            smul_eq_mul, mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      exact (hz _).trans (congrArg ℓ (AlgHom.congr_fun hΨ p))
    refine ⟨G, fun hG0 ↦ hℓ₀ ?_, fun h hh hmem ↦ hh ?_⟩
    · rw [← heval, hG0, map_zero]
    · rw [heval]
      have hm : ℓ (leftTranslate h (toGLCoord d k p)) ∈ (P.restrictScalars k).map ℓ :=
        Submodule.mem_map_of_mem (by
          rw [Submodule.restrictScalars_mem, hpq, map_mul]
          exact P.mul_mem_right _ hmem)
      rwa [hℓP, Submodule.mem_bot] at hm
  choose G hG0 hG using hG
  let F : MvPolynomial (Fin d × Fin d) k :=
    (∏ P : hfin.toFinset, G P.1 (hfin.mem_toFinset.1 P.2)) * Matrix.genDet (Fin d) k
  have hF : F ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun P _ ↦ hG0 _ _)
    (Matrix.det_mvPolynomialX_ne_zero _ _)
  obtain ⟨u, hu⟩ : ∃ u : Fin d × Fin d → k, eval u F ≠ 0 := by
    by_contra! hall
    exact hF (MvPolynomial.funext fun u ↦ by rw [hall u, map_zero])
  rw [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at hu
  have hdet : (Matrix.of fun i j ↦ u (i, j)).det ≠ 0 := fun h ↦
    hu.2 ((Matrix.eval_det_mvPolynomialX (s := u)).trans h)
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, fun P hP ↦ hG P hP _
    (hu.1 ⟨P, hfin.mem_toFinset.2 hP⟩ (Finset.mem_univ _))⟩

/-- Primes of the coordinate ring of `GL_n` have height at most `n²`. -/
theorem height_le_sq (P : Ideal (GLCoord d k)) [P.IsPrime] : P.height ≤ (d ^ 2 : ℕ) := by
  rw [← IsLocalization.height_under (Submonoid.powers (Matrix.genDet (Fin d) k)) P]
  have h := Ideal.height_le_ringKrullDim_of_isPrime
    (I := P.under (MvPolynomial (Fin d × Fin d) k))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_prod, Nat.card_fin, ← pow_two] at h
  exact_mod_cast h

/-- At most `n² + 1` translates of a nonzero function have no common zero. -/
theorem exists_finset_card_le_span_leftTranslate_eq_top [Infinite k] {q : GLCoord d k}
    (hq : q ≠ 0) :
    ∃ s : Finset (GL (Fin d) k), s.card ≤ d ^ 2 + 1 ∧
      Ideal.span ((fun h ↦ leftTranslate h q) '' (s : Set (GL (Fin d) k))) = ⊤ := by
  classical
  let f : GL (Fin d) k → GLCoord d k := fun h ↦ leftTranslate h q
  have hstep : ∀ j : ℕ, ∃ s : Finset (GL (Fin d) k), s.card ≤ j ∧
      ∀ P : Ideal (GLCoord d k), P.IsPrime → f '' s ⊆ P → (j : ℕ∞) ≤ P.height := by
    intro j
    induction j with
    | zero => exact ⟨∅, le_rfl, fun P _ _ ↦ by simp⟩
    | succ j ih =>
      obtain ⟨s, hcard, hs⟩ := ih
      let I : Ideal (GLCoord d k) := Ideal.span (f '' s)
      obtain ⟨h, hh⟩ := exists_leftTranslate_notMem hq
        I.finite_minimalPrimes_of_isNoetherianRing fun P hP ↦ hP.isPrime
      refine ⟨insert h s, (Finset.card_insert_le h s).trans (by omega), fun P hP hsub ↦ ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_subset_iff] at hsub
      obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := I) (Ideal.span_le.2 hsub.2)
      have := hp.isPrime
      have hlt : p < P := lt_of_le_of_ne hle fun e ↦ hh p hp (e.symm ▸ hsub.1)
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ p.height + 1 := by gcongr; exact hs p this (Ideal.span_le.1 hp.le)
        _ ≤ P.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  obtain ⟨s, hcard, hs⟩ := hstep (d ^ 2 + 1)
  refine ⟨s, hcard, ?_⟩
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have := (hs M hM.isPrime (Ideal.span_le.1 hle)).trans (height_le_sq M)
  exact absurd (ENat.natCast_le_natCast.1 this) (by omega)

variable {H : Type*} [CommRing H] [HopfAlgebra k H] {c : Fin d → Fin d → H}
  (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- At most `n² + 1` semi-invariants without common zero whose localisations have total
integrals. -/
theorem exists_finset_card_le_semiInvariant_totalIntegral [Infinite k]
    (htop : Algebra.adjoin k (Set.range fun p : Fin d × Fin d ↦ c p.1 p.2) = ⊤) :
    ∃ s : Finset (GLCoord d k), s.card ≤ d ^ 2 + 1 ∧ Ideal.span (s : Set (GLCoord d k)) = ⊤ ∧
      ∀ q ∈ s, ∃ (hq : (coordComodule hc).IsSemiInvariant q) (φ : H →ₗ[k] Localization.Away q),
        ((isAlgebraCoaction_coordComodule hc).away (Localization.Away q) q hq).IsTotalIntegral
          φ := by
  classical
  obtain ⟨q, hq0, hq, φ, hφ⟩ := exists_semiInvariant_totalIntegral hc htop
  obtain ⟨s, hcard, hspan⟩ := exists_finset_card_le_span_leftTranslate_eq_top hq0
  refine ⟨s.image fun h ↦ leftTranslate h q, Finset.card_image_le.trans hcard, ?_, fun q' hq' ↦ ?_⟩
  · rwa [Finset.coe_image]
  · obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hq'
    exact ⟨isSemiInvariant_leftTranslate hc h hq, exists_totalIntegral_leftTranslate hc h hq hφ⟩

end AffineGroup
