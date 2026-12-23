import Canon.Lemmas.CubicCode.Curve
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ranks of translates of a pattern on a finite torus

A list of offsets for each type of qubit gives, at each site `v` of a finite commutative group
`G`, the bit pattern with a qubit flipped at `v + o` for each offset `o`. The columns of the matrix
of these patterns are the translates of the reflected lists, which span an ideal of the group
algebra of `G`. So the rank of the patterns is `|G|` less the dimension of the quotient by this
ideal.

For the torus `(ℤ/L)^σ` the group algebra is the quotient of the polynomial ring by the ideal of
the `x_i ^ L - 1`. Applied to the patterns of the cubic code this gives the rank `L ^ 3 - d`, where
`d` is the dimension of the quotient by the two syndrome polynomials and the `x_i ^ L - 1`.
-/

namespace CubicCode

open Module

section Translates

variable {K : Type*} [Field K] {G κ : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Finite κ]

omit [Finite κ] [Fintype G] in
/-- Multiplying the sum of the monomials at the negatives of a list of offsets by the monomial at
`w` gives the function that counts, at `v`, the offsets `o` with `v + o = w`. -/
theorem coeff_single_mul_sum_single_neg (l : List G) (w v : G) :
    (AddMonoidAlgebra.single w (1 : K) *
        (l.map fun o => AddMonoidAlgebra.single (-o) (1 : K)).sum).coeff v =
      (l.map fun o => if v + o = w then (1 : K) else 0).sum := by
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, ih, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    congr 1
    exact if_congr (by rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]) rfl rfl

/-- The rank of the translates of a pattern with given offset lists and the dimension of the
quotient of the group algebra by the reflected lists add up to the order of the group. -/
theorem finrank_span_translates_add_finrank_quotient (D : κ → List G)
    (pat : G → G × κ → K)
    (hpat : ∀ v w j, pat v (w, j) =
      ((D j).map fun o => if v + o = w then (1 : K) else 0).sum) :
    finrank K (Submodule.span K (Set.range pat)) +
        finrank K (AddMonoidAlgebra K G ⧸ Ideal.span
          (Set.range fun j => ((D j).map fun o => AddMonoidAlgebra.single (-o) (1 : K)).sum)) =
      Fintype.card G := by
  cases nonempty_fintype κ
  set q : κ → AddMonoidAlgebra K G := fun j =>
    ((D j).map fun o => AddMonoidAlgebra.single (-o) (1 : K)).sum
  set I : Ideal (AddMonoidAlgebra K G) := Ideal.span (Set.range q)
  let e : AddMonoidAlgebra K G ≃ₗ[K] (G → K) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).trans (Finsupp.linearEquivFunOnFinite K K G)
  have hbasis : Submodule.span K (Set.range fun a : G => AddMonoidAlgebra.single a (1 : K)) = ⊤ :=
    (AddMonoidAlgebra.basis G K).span_eq ▸ congrArg (Submodule.span K)
      (congrArg Set.range (funext fun a => (AddMonoidAlgebra.basis_apply K a).symm))
  have hI : I.restrictScalars K =
      Submodule.span K (Set.range fun p : G × κ => AddMonoidAlgebra.single p.1 (1 : K) * q p.2) := by
    rw [show I.restrictScalars K = _ from (Submodule.span_smul_of_span_eq_top hbasis _).symm]
    congr 1
    ext x
    simp only [Set.mem_smul, Set.mem_range, Prod.exists, exists_exists_eq_and, smul_eq_mul]
  have hmap : (I.restrictScalars K).map (e : AddMonoidAlgebra K G →ₗ[K] G → K) =
      Submodule.span K (Set.range (Matrix.of pat).col) := by
    rw [hI, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext ⟨w, j⟩ v
    exact (coeff_single_mul_sum_single_neg (D j) w v).trans (hpat v w j).symm
  have hrank : finrank K (Submodule.span K (Set.range pat)) = finrank K (I.restrictScalars K) := by
    rw [← e.finrank_map_eq (I.restrictScalars K), hmap, ← Matrix.rank_eq_finrank_span_cols,
      (Matrix.of pat).rank_eq_finrank_span_row]
    rfl
  have hdim : finrank K (AddMonoidAlgebra K G) = Fintype.card G := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card]
  have : Module.Finite K (AddMonoidAlgebra K G) := Module.Finite.equiv e.symm
  rw [hrank, ← (Submodule.Quotient.restrictScalarsEquiv K I).finrank_eq, add_comm,
    Submodule.finrank_quotient_add_finrank, hdim]

end Translates

section Polynomial

variable (K : Type*) [Field K] (L : ℕ) [NeZero L] (σ : Type*) [Fintype σ] [DecidableEq σ]

/-- The evaluation of polynomials in the group algebra of the torus `(ℤ/L)^σ` is onto. -/
theorem surjective_aeval_single :
    Function.Surjective (MvPolynomial.aeval (R := K) fun i : σ =>
      (AddMonoidAlgebra.single (Pi.single i 1 : σ → ZMod L) 1 :
        AddMonoidAlgebra K (σ → ZMod L))) := by
  intro x
  induction x using AddMonoidAlgebra.induction with
  | zero => exact ⟨0, map_zero _⟩
  | single_add v c x _ _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨MvPolynomial.C c * ∏ i, MvPolynomial.X i ^ (v i).val + p, ?_⟩
    rw [map_add, hp, map_mul, map_prod]
    simp only [map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow,
      one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    congr 2
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [nsmul_one, ZMod.natCast_zmod_val]

/-- The kernel of the evaluation of polynomials in the group algebra of the torus `(ℤ/L)^σ` is the
ideal of the `x_i ^ L - 1`. -/
theorem ker_aeval_single :
    RingHom.ker (MvPolynomial.aeval (R := K) fun i : σ =>
      (AddMonoidAlgebra.single (Pi.single i 1 : σ → ZMod L) 1 :
        AddMonoidAlgebra K (σ → ZMod L))) =
      Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial σ K) ^ L - 1) := by
  set φ := MvPolynomial.aeval (R := K) fun i : σ =>
    (AddMonoidAlgebra.single (Pi.single i 1 : σ → ZMod L) 1 :
      AddMonoidAlgebra K (σ → ZMod L))
  set J : Ideal (MvPolynomial σ K) :=
    Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial σ K) ^ L - 1)
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.mpr ?_)
  · let x : σ → MvPolynomial σ K ⧸ J := fun i => Ideal.Quotient.mkₐ K J (MvPolynomial.X i)
    have hx : ∀ i, x i ^ L = 1 := fun i => by
      rw [← map_pow, ← map_one (Ideal.Quotient.mkₐ K J)]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    let F : Multiplicative (σ → ZMod L) →* MvPolynomial σ K ⧸ J :=
      { toFun := fun v => ∏ i, x i ^ (v.toAdd i).val
        map_one' := by simp
        map_mul' := fun u v => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [toAdd_mul, Pi.add_apply, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ (hx i)] }
    have h : (AddMonoidAlgebra.lift K _ _ F).comp φ = Ideal.Quotient.mkₐ K J := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X, AddMonoidAlgebra.lift_single,
        one_smul]
      change ∏ j, x j ^ ((Pi.single i 1 : σ → ZMod L) j).val = x i
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same,
        ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hx i), pow_one]
    have h' := AlgHom.congr_fun h p
    rw [AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.mp h'.symm
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rw [map_sub, map_pow, map_one, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
    simp [← Pi.single_smul', AddMonoidAlgebra.one_def]

/-- The quotient of the group algebra of the torus by the images of a set of polynomials under the
evaluation, followed by an automorphism, has the dimension of the quotient of the polynomial ring
by these polynomials and the `x_i ^ L - 1`. -/
theorem finrank_quotient_span_image (r : AddMonoidAlgebra K (σ → ZMod L) ≃ₐ[K]
      AddMonoidAlgebra K (σ → ZMod L)) (S : Set (MvPolynomial σ K)) :
    finrank K (AddMonoidAlgebra K (σ → ZMod L) ⧸ Ideal.span
        ((fun p => r (MvPolynomial.aeval (fun i : σ =>
          (AddMonoidAlgebra.single (Pi.single i 1 : σ → ZMod L) 1 :
            AddMonoidAlgebra K (σ → ZMod L))) p)) '' S)) =
      finrank K (MvPolynomial σ K ⧸ Ideal.span S ⊔
        Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial σ K) ^ L - 1)) := by
  set φ := MvPolynomial.aeval (R := K) fun i : σ =>
    (AddMonoidAlgebra.single (Pi.single i 1 : σ → ZMod L) 1 :
      AddMonoidAlgebra K (σ → ZMod L))
  let ψ : MvPolynomial σ K →ₐ[K] AddMonoidAlgebra K (σ → ZMod L) := r.toAlgHom.comp φ
  have hψ : Function.Surjective ψ := r.surjective.comp (surjective_aeval_single K L σ)
  set T : Ideal (AddMonoidAlgebra K (σ → ZMod L)) := Ideal.span ((fun p => r (φ p)) '' S)
  have hπ : Function.Surjective ((Ideal.Quotient.mkₐ K T).comp ψ) :=
    (Ideal.Quotient.mkₐ_surjective K T).comp hψ
  have hker : RingHom.ker ((Ideal.Quotient.mkₐ K T).comp ψ) = Ideal.span S ⊔
      Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial σ K) ^ L - 1) := by
    have hT : T = (Ideal.span S).map ψ := (Ideal.map_span ψ S).symm
    have h1 : RingHom.ker ((Ideal.Quotient.mkₐ K T).comp ψ) = T.comap ψ := by
      ext p
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [h1, hT, Ideal.comap_map_of_surjective ψ hψ, ← ker_aeval_single K L σ]
    congr 1
    ext p
    simp [ψ, φ, RingHom.mem_ker]
  rw [← ((Ideal.quotientEquivAlgOfEq K hker).symm.trans
    (Ideal.quotientKerAlgEquivOfSurjective hπ)).toLinearEquiv.finrank_eq]

end Polynomial

section CubicCode

variable (L : ℕ) [NeZero L]

/-- The range of a family with two members is the pair of the two. -/
theorem range_fin_two {α : Type*} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- The patterns with offsets `0, e₀+e₁, e₁+e₂, e₂+e₀` on the first qubit and `0, e₀, e₁, e₂` on
the second have rank `L ^ 3 - d`, for `d` the dimension of the quotient of the polynomial ring by
the two syndrome polynomials and the `x_i ^ L - 1`. -/
theorem finrank_span_xOffsets_add (pat : (Fin 3 → ZMod L) → (Fin 3 → ZMod L) × Fin 2 → ZMod 2)
    (hpat : ∀ v w j, pat v (w, j) = ((![[0, Pi.single 0 1 + Pi.single 1 1,
        Pi.single 1 1 + Pi.single 2 1, Pi.single 2 1 + Pi.single 0 1],
        [0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]] j : List (Fin 3 → ZMod L)).map
        fun o => if v + o = w then (1 : ZMod 2) else 0).sum) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range pat)) +
      finrank (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2) ⧸ syndromeIdeal ⊔ Ideal.span
        (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) ^ L - 1)) =
      L ^ 3 := by
  rw [show L ^ 3 = Fintype.card (Fin 3 → ZMod L) by simp,
    ← finrank_span_translates_add_finrank_quotient _ pat hpat, syndromeIdeal,
    ← finrank_quotient_span_image (ZMod 2) L (Fin 3) (AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg (Fin 3 → ZMod L)))]
  refine congrArg _ (congrArg (fun I : Ideal (AddMonoidAlgebra (ZMod 2) (Fin 3 → ZMod L)) =>
    finrank (ZMod 2) (_ ⧸ I)) (congrArg Ideal.span ?_))
  rw [range_fin_two, Set.image_pair, Set.pair_comm]
  simp only [syndromePoly₁, syndromePoly₂, map_add, map_mul, map_one,
    MvPolynomial.aeval_X, AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply, AddMonoidAlgebra.single_mul_single]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, neg_zero, neg_add, mul_one, add_assoc,
    ← AddMonoidAlgebra.one_def]

/-- The patterns with offsets `0, -e₀, -e₁, -e₂` on the first qubit and
`0, -e₀-e₁, -e₁-e₂, -e₂-e₀` on the second have rank `L ^ 3 - d`, for `d` the dimension of the
quotient of the polynomial ring by the two syndrome polynomials and the `x_i ^ L - 1`. -/
theorem finrank_span_zOffsets_add (pat : (Fin 3 → ZMod L) → (Fin 3 → ZMod L) × Fin 2 → ZMod 2)
    (hpat : ∀ v w j, pat v (w, j) = ((![[0, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1],
        [0, -(Pi.single 0 1 + Pi.single 1 1), -(Pi.single 1 1 + Pi.single 2 1),
        -(Pi.single 2 1 + Pi.single 0 1)]] j : List (Fin 3 → ZMod L)).map
        fun o => if v + o = w then (1 : ZMod 2) else 0).sum) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range pat)) +
      finrank (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2) ⧸ syndromeIdeal ⊔ Ideal.span
        (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) ^ L - 1)) =
      L ^ 3 := by
  rw [show L ^ 3 = Fintype.card (Fin 3 → ZMod L) by simp,
    ← finrank_span_translates_add_finrank_quotient _ pat hpat, syndromeIdeal,
    ← finrank_quotient_span_image (ZMod 2) L (Fin 3) AlgEquiv.refl]
  refine congrArg _ (congrArg (fun I : Ideal (AddMonoidAlgebra (ZMod 2) (Fin 3 → ZMod L)) =>
    finrank (ZMod 2) (_ ⧸ I)) (congrArg Ideal.span ?_))
  rw [range_fin_two, Set.image_pair]
  simp only [syndromePoly₁, syndromePoly₂, map_add, map_mul, map_one,
    MvPolynomial.aeval_X, AlgEquiv.coe_refl, id_eq, AddMonoidAlgebra.single_mul_single]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, neg_zero, neg_add, neg_neg, mul_one, add_assoc,
    ← AddMonoidAlgebra.one_def]

end CubicCode

end CubicCode
