import Canon.ClassicalLanglands.ProjectiveLine
import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.Chart
import Canon.Lemmas.ComplementaryLemmas.Toric.ProjChart

/-!
# The projective line from two affine lines

## Main results

* `exists_charts_projectiveLine`: the projective line is covered by two affine lines, and where the
  coordinates are invertible they are glued by taking inverses.
-/

universe u

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Opposite

namespace ComplementaryLemmas.Toric

/-- Scaling the variables of a homogeneous polynomial. -/
theorem aeval_smul_of_isHomogeneous {k B σ : Type*} [CommRing k] [CommRing B] [Algebra k B]
    {f : MvPolynomial σ k} {n : ℕ} (hf : f.IsHomogeneous n) (v : σ → B) (u : B) :
    MvPolynomial.aeval v f * u ^ n = MvPolynomial.aeval (fun i => v i * u) f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, mul_assoc]
  congr 1
  have h := hf (MvPolynomial.mem_support_iff.1 hm)
  have h1 : ∑ i ∈ m.support, m i = n := by
    rw [← h, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [← h1, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_pow _ _ _).symm

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The two charts of the projective line are affine lines.** -/
theorem exists_away_ringEquiv_projectiveLine (k : Type*) [CommRing k] (j : Fin 2) :
    ∃ ψ : Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X j) ≃+* Polynomial k,
      ∀ n a ha, ψ (Away.mk _ (MvPolynomial.isHomogeneous_X k j) n a ha) =
        MvPolynomial.aeval (fun i => if i = j then 1 else Polynomial.X) a := by
  let φ : (MvPolynomial (Fin 2) k ⧸
      Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 2) k) - 1}) →ₐ[k] Polynomial k :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun i => if i = j then 1 else Polynomial.X)
      fun a ha => by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
        simp
  let χ : Polynomial k →ₐ[k] (MvPolynomial (Fin 2) k ⧸
      Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 2) k) - 1}) :=
    Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X (1 - j)))
  have hφ (i : Fin 2) : φ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      if i = j then 1 else Polynomial.X := MvPolynomial.aeval_X _ i
  have hχ : χ Polynomial.X = Ideal.Quotient.mk _ (MvPolynomial.X (1 - j)) := Polynomial.aeval_X _
  have h1 : φ.comp χ = AlgHom.id k _ := Polynomial.algHom_ext (by
    rw [AlgHom.comp_apply, hχ, hφ, if_neg (by omega)]
    rfl)
  have h2 : χ.comp φ = AlgHom.id k _ :=
    Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => (congrArg χ (hφ i)).trans (by
      split_ifs with h
      · rw [map_one, h]
        exact (ProjectiveScheme.mk_eq_one _).symm
      · rw [hχ, show 1 - j = i by omega]
        rfl))
  refine ⟨(ProjectiveScheme.awayEquiv _ (MvPolynomial.isHomogeneous_X k j)).trans
    (AlgEquiv.ofAlgHom φ χ h1 h2).toRingEquiv, fun n a ha => ?_⟩
  exact congrArg φ (ProjectiveScheme.awayToQuotient_mk _ (MvPolynomial.isHomogeneous_X k j) n a ha)

instance isSeparated_projectiveLine (k : Type u) [CommRing k] :
    IsSeparated (projectiveLine k).hom :=
  isSeparated_projOver (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- **The projective line from two affine lines**: the points of coordinates `w` and `w⁻¹` in the
two charts agree. -/
theorem exists_charts_projectiveLine (k : Type u) [CommRing k] :
    ∃ c : Fin 2 → ((algSpec (.of k)).obj (op (.of k (Polynomial k))) ⟶ projectiveLine k),
      (∀ j, IsOpenImmersion (c j).left) ∧ (∀ x : (projectiveLine k).left, ∃ j y, (c j).left y = x) ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (w w' : B), w * w' = 1 →
        Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) w).toRingHom) ≫ (c 0).left =
          Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) w').toRingHom) ≫ (c 1).left := by
  choose ψ hψ using exists_away_ringEquiv_projectiveLine k
  choose c hc ho hcov using fun j : Fin 2 =>
    exists_chart (k := k) (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.isHomogeneous_X k j) one_pos (ψ j) fun r ha =>
        (hψ j 0 _ ha).trans (AlgHom.commutes _ r)
  refine ⟨c, ho, fun x => ?_, fun B _ _ w w' h => ?_⟩
  · have h : ⨆ j, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X j) =
        ⊤ := by
      refine Proj.iSup_basicOpen_eq_top' _ _ (fun j => ⟨1, MvPolynomial.isHomogeneous_X k j⟩)
        (top_le_iff.1 fun a _ => ?_)
      induction a using MvPolynomial.induction_on with
      | C r =>
        exact Subalgebra.algebraMap_mem _
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0) r)
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p j hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.ge (Set.mem_univ x))
    exact ⟨j, hcov j x hj⟩
  · let Φ : MvPolynomial (Fin 2) k →+* B := (MvPolynomial.aeval (R := k) ![1, w]).toRingHom
    have hΦ (i : Fin 2) : Φ (MvPolynomial.X i) = ![1, w] i := MvPolynomial.aeval_X _ i
    have key (j : Fin 2) (z : B) (hz : ∀ i, (if i = j then 1 else z) * ![1, w] j = ![1, w] i) (n a)
        (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k (n • 1)) :
        ((Polynomial.aeval (R := k) z).toRingHom.comp (ψ j).toRingHom)
          (Away.mk _ (MvPolynomial.isHomogeneous_X k j) n a ha) * Φ (MvPolynomial.X j) ^ n =
            Φ a := by
      have ha' : a.IsHomogeneous n := by rwa [smul_eq_mul, mul_one] at ha
      have h1 : Polynomial.aeval (R := k) z (MvPolynomial.aeval
          (fun i => if i = j then 1 else Polynomial.X) a) =
          MvPolynomial.aeval (fun i => if i = j then 1 else z) a := by
        rw [MvPolynomial.comp_aeval_apply]
        refine congrArg (fun v => MvPolynomial.aeval v a) (funext fun i => ?_)
        split_ifs <;> simp
      refine (congrArg (· * _) ((congrArg (Polynomial.aeval z) (hψ j n a ha)).trans h1)).trans ?_
      rw [hΦ, aeval_smul_of_isHomogeneous ha']
      exact congrArg (fun v => MvPolynomial.aeval v a) (funext hz)
    refine (hc 0 _).trans (Eq.trans ?_ (hc 1 _).symm)
    refine specMap_awayι_eq _ (MvPolynomial.isHomogeneous_X k 0) one_pos
      (MvPolynomial.isHomogeneous_X k 1) one_pos ?_ ?_ (key 0 w fun i => ?_) (key 1 w' fun i => ?_)
    · rw [hΦ]
      exact isUnit_one
    · rw [hΦ]
      exact .of_mul_eq_one w' h
    · fin_cases i <;> simp
    · fin_cases i <;> simp [mul_comm w', h]

end ComplementaryLemmas.Toric
