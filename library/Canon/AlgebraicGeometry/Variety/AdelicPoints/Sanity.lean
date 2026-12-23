import Canon.AlgebraicGeometry.Variety.AdelicPoints
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Topology.Algebra.Polynomial

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum LaurentPolynomial
open scoped RestrictedProduct LaurentPolynomial Polynomial

noncomputable section

namespace AdelicPointsSanity

/-- The height-one prime `(2)` of `ℤ`. -/
def twoAdic : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {2}
  isPrime := (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  ne_bot := by
    simp only [ne_eq, Submodule.span_eq_bot, Set.mem_singleton_iff, forall_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true]

/-- The coordinates `T, T⁻¹` of `𝔾_m = Spm ℚ[T, T⁻¹]`. -/
def gmCoords : Bool → ℚ[T;T⁻¹] := fun b => bif b then T 1 else T (-1)

/-- The point of `𝔾_m` with coordinate the unit `u`. -/
def gmPoint {S : Type*} [CommRing S] [Algebra ℚ S] (u : Sˣ) : ℚ[T;T⁻¹] →ₐ[ℚ] S :=
  (LaurentPolynomial.eval₂ (algebraMap ℚ S) u).toRatAlgHom

lemma gmPoint_T_one {S : Type*} [CommRing S] [Algebra ℚ S] (u : Sˣ) : gmPoint u (T 1) = u := by
  show LaurentPolynomial.eval₂ _ u (T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one]

lemma gmPoint_T_neg_one {S : Type*} [CommRing S] [Algebra ℚ S] (u : Sˣ) :
    gmPoint u (T (-1)) = ↑u⁻¹ := by
  show LaurentPolynomial.eval₂ _ u (T (-1)) = _
  rw [LaurentPolynomial.eval₂_T, zpow_neg_one]

lemma gm_algHom_ext {S : Type*} [CommRing S] [Algebra ℚ S] {P Q : ℚ[T;T⁻¹] →ₐ[ℚ] S}
    (h1 : P (T 1) = Q (T 1)) (h2 : P (T (-1)) = Q (T (-1))) : P = Q := by
  refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
  change P (T m) = Q (T m)
  refine Int.induction_on m (by simp only [T_zero, map_one]) (fun i ih => ?_) (fun i ih => ?_)
  · rw [T_add, map_mul, map_mul, ih, h1]
  · rw [T_sub, map_mul, map_mul, ih, h2]

/-- The component at `v` of a finite idèle, as a unit of `ℚ_v`. -/
def unitAt (u : (FiniteAdeleRing ℤ ℚ)ˣ) (v : HeightOneSpectrum ℤ) : (v.adicCompletion ℚ)ˣ :=
  ⟨(u : FiniteAdeleRing ℤ ℚ) v, (↑u⁻¹ : FiniteAdeleRing ℤ ℚ) v,
    congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) u.mul_inv,
    congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) u.inv_mul⟩

/-- `GL_n` as an algebraic subgroup of itself (no equations). -/
def glAlg (n : ℕ) : Matrix.GeneralLinearGroup.AlgebraicSubgroup n where
  equations := ∅
  one_mem := by
    intros; simp only [Matrix.GeneralLinearGroup.zeroLocus, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.ofPred_true, Set.mem_univ]
  mul_mem := by
    intros; simp only [Matrix.GeneralLinearGroup.zeroLocus, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.ofPred_true, Set.mem_univ]
  inv_mem := by
    intros; simp only [Matrix.GeneralLinearGroup.zeroLocus, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, Set.ofPred_true, Set.mem_univ]

/-- `𝔾_m(𝔸_f) = 𝔸_f^×`; the finite adèlic points of `𝔾_m = Spm ℚ[T, T⁻¹]` are the finite
idèles, by `P ↦ (P_v(T))_v`. -/
theorem gm_finiteAdelicPoints_equiv_units :
    ∃ e : FiniteAdelicPoints ℤ ℚ gmCoords ≃ (FiniteAdeleRing ℤ ℚ)ˣ,
      ∀ P v, (e P : FiniteAdeleRing ℤ ℚ) v = P v (T 1) := by
  refine ⟨
    { toFun := fun P =>
        ⟨RestrictedProduct.mk (fun v => P v (T 1)) (P.2.mono fun v hv => hv true),
         RestrictedProduct.mk (fun v => P v (T (-1))) (P.2.mono fun v hv => hv false),
         FiniteAdeleRing.ext ℚ fun v => by
           show P v (T 1) * P v (T (-1)) = 1
           rw [← map_mul, ← T_add]; simp only [Int.reduceNeg, add_neg_cancel, T_zero, map_one],
         FiniteAdeleRing.ext ℚ fun v => by
           show P v (T (-1)) * P v (T 1) = 1
           rw [← map_mul, ← T_add]; simp only [Int.reduceNeg, neg_add_cancel, T_zero, map_one]⟩
      invFun := fun u =>
        RestrictedProduct.mk (fun v => gmPoint (unitAt u v))
          (((u : FiniteAdeleRing ℤ ℚ).2.and (↑u⁻¹ : FiniteAdeleRing ℤ ℚ).2).mono fun v hv i => by
            cases i
            · show gmPoint (unitAt u v) (T (-1)) ∈ _
              rw [gmPoint_T_neg_one]; exact hv.2
            · show gmPoint (unitAt u v) (T 1) ∈ _
              rw [gmPoint_T_one]; exact hv.1)
      left_inv := fun P => RestrictedProduct.ext (h := fun v => gm_algHom_ext
        (by rw [RestrictedProduct.mk_apply, gmPoint_T_one]; rfl)
        (by rw [RestrictedProduct.mk_apply, gmPoint_T_neg_one]; rfl))
      right_inv := fun u => Units.ext <| FiniteAdeleRing.ext ℚ fun v => by
        show gmPoint (unitAt u v) (T 1) = _
        rw [gmPoint_T_one]; rfl }, fun P v => rfl⟩

/-- Agreement: `𝔸¹(𝔸_f) = 𝔸_f`; the finite adèlic points of the affine line `Spm ℚ[X]` are the
finite adèles, by `P ↦ (P_v(X))_v`. -/
theorem affineLine_finiteAdelicPoints_equiv :
    ∃ e : FiniteAdelicPoints ℤ ℚ (fun _ : Unit => (Polynomial.X : ℚ[X])) ≃ FiniteAdeleRing ℤ ℚ,
      ∀ P v, e P v = P v Polynomial.X := by
  refine ⟨
    { toFun := fun P =>
        RestrictedProduct.mk (fun v => P v Polynomial.X) (P.2.mono fun v hv => hv ())
      invFun := fun a => RestrictedProduct.mk (fun v => Polynomial.aeval (a v))
        (a.2.mono fun v hv _ => by rw [Polynomial.aeval_X]; exact hv)
      left_inv := fun P => RestrictedProduct.ext (h := fun v => Polynomial.algHom_ext
        (by rw [RestrictedProduct.mk_apply, Polynomial.aeval_X]; rfl))
      right_inv := fun a => FiniteAdeleRing.ext ℚ fun v => by
        show Polynomial.aeval (a v) Polynomial.X = a v
        exact Polynomial.aeval_X _ }, fun P v => rfl⟩

/-- Degenerate case: the point `Spm ℚ` (no coordinates) has exactly one finite adèlic point. -/
theorem point_finiteAdelicPoints_unique :
    Nonempty (Unique (FiniteAdelicPoints ℤ ℚ (Empty.elim : Empty → ℚ))) :=
  ⟨{ default := RestrictedProduct.mk (fun v => Algebra.ofId ℚ (v.adicCompletion ℚ))
        (Filter.Eventually.of_forall fun _ i => i.elim)
     uniq := fun _ => RestrictedProduct.ext (h := fun _ => Subsingleton.elim _ _) }⟩

/-- The topology on `V(ℚ_v)`: `𝔸¹(ℚ_v)` is homeomorphic to `ℚ_v` by the coordinate. -/
theorem affineLine_adicPoints_homeomorph (v : HeightOneSpectrum ℤ) :
    ∃ e : (ℚ[X] →ₐ[ℚ] v.adicCompletion ℚ) ≃ₜ v.adicCompletion ℚ, ∀ P, e P = P Polynomial.X :=
  ⟨{ toFun := fun P => P Polynomial.X
     invFun := fun c => Polynomial.aeval c
     left_inv := fun _ => Polynomial.algHom_ext (Polynomial.aeval_X _)
     right_inv := fun c => Polynomial.aeval_X c
     continuous_toFun := (continuous_apply Polynomial.X).comp continuous_induced_dom
     continuous_invFun := continuous_induced_rng.2
       (continuous_pi fun p => Polynomial.continuous_aeval p) }, fun _ => rfl⟩

lemma structureRingHom_apply (x : ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ)
    (v : HeightOneSpectrum ℤ) :
    FiniteAdeleRing.structureRingHom ℤ ℚ x v = (x v : v.adicCompletion ℚ) := rfl

lemma finiteAdeleRing_zero_apply (v : HeightOneSpectrum ℤ) :
    (0 : FiniteAdeleRing ℤ ℚ) v = 0 := rfl

/-- Non-instance: all of `GL₁(𝔸_f)` is not a basic compact open subgroup (it is not compact: the
scalar `1/2` is not in `GL₁(Ẑ)`, as `1/2 ∉ ℤ₂`). -/
theorem not_isBasicCompactOpen_top : ¬ (glAlg 1).IsBasicCompactOpen ⊤ := by
  rintro ⟨N, Kloc, -, -, hK⟩
  let g : GL (Fin 1) (FiniteAdeleRing ℤ ℚ) := Matrix.GeneralLinearGroup.scalar (Fin 1)
    (Units.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)).toMonoidHom (Units.mk0 (2⁻¹ : ℚ) (by norm_num)))
  have hg00 : (g : Matrix (Fin 1) (Fin 1) (FiniteAdeleRing ℤ ℚ)) 0 0 =
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) 2⁻¹ := by
    rfl
  have hg : g ∈ (⊤ : Subgroup (GL (Fin 1) (FiniteAdeleRing ℤ ℚ))) := Subgroup.mem_top g
  rw [hK, Subgroup.mem_inf, Subgroup.mem_map] at hg
  obtain ⟨_, k, _, hk⟩ := hg
  have h00 := congrArg (fun g : GL (Fin 1) (FiniteAdeleRing ℤ ℚ) =>
    (g : Matrix (Fin 1) (Fin 1) (FiniteAdeleRing ℤ ℚ)) 0 0 twoAdic) hk
  simp only [Matrix.GeneralLinearGroup.map_apply, structureRingHom_apply] at h00
  rw [hg00, FiniteAdeleRing.algebraMap_apply] at h00
  have hint := h00 ▸ (k.val 0 0 twoAdic).2
  have hv := (mem_adicCompletionIntegers ℤ ℚ twoAdic).1 hint
  rw [valuedAdicCompletion_eq_valuation'] at hv
  have hden : (2⁻¹ : ℚ).den = 2 := by norm_num
  refine Rat.valuation_le_one_iff_den.1 hv ?_
  rw [hden]
  exact Ideal.subset_span (by simp only [Nat.cast_ofNat, Set.mem_singleton_iff])

lemma mem_ker_map_mk_iff {n : ℕ} {S : Type*} [CommRing S] (I : Ideal S) (g : GL (Fin n) S) :
    g ∈ (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker ↔
      ∀ i j, g i j - (1 : Matrix (Fin n) (Fin n) S) i j ∈ I := by
  rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one, ← Ideal.Quotient.eq,
    Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp only [map_one, map_zero]

lemma mem_span_natCast_pi (N : ℕ) (a : ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ) :
    a ∈ Ideal.span {(N : ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ)} ↔
      ∀ v, a v ∈ Ideal.span {(N : v.adicCompletionIntegers ℚ)} := by
  simp only [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩ v
    exact ⟨c v, by simp only [Pi.mul_apply, Pi.natCast_apply]⟩
  · intro h
    choose c hc using h
    exact ⟨c, funext fun v => by simpa only [Pi.mul_apply, Pi.natCast_apply] using hc v⟩

/-- Instance: the principal congruence subgroup `K(N)` of `G(𝔸_f)` is basic for every `N ≥ 1`
(with local factors the kernels of reduction `GL_n(ℤ_v) → GL_n(ℤ_v/N)`). -/
theorem isBasicCompactOpen_adelicPrincipalCongruenceSubgroup {n : ℕ}
    (G : Matrix.GeneralLinearGroup.AlgebraicSubgroup n) (N : ℕ) (hN : 1 ≤ N) :
    G.IsBasicCompactOpen (G.adelicPrincipalCongruenceSubgroup N) := by
  refine ⟨N, fun v => (Matrix.GeneralLinearGroup.map
    (Ideal.Quotient.mk (Ideal.span {(N : v.adicCompletionIntegers ℚ)}))).ker,
    by omega, le_rfl, ?_⟩
  unfold Matrix.GeneralLinearGroup.AlgebraicSubgroup.adelicPrincipalCongruenceSubgroup
  congr 2
  ext g
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap, mem_ker_map_mk_iff, mem_span_natCast_pi,
    Matrix.GeneralLinearGroup.map_apply]
  constructor
  · intro h v i j
    have := h i j v
    rw [Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;>
      simpa only [Pi.evalRingHom_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, sub_zero]
        using this
  · intro h i j v
    have := h v i j
    rw [Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;>
      simpa only [Pi.evalRingHom_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, sub_zero]
        using this

/-- Non-instance: the trivial subgroup of `GL₂(𝔸_f)` is not a basic compact open subgroup (it
contains no `K(N)`, `N ≥ 1`, since `[[1, N], [0, 1]] ∈ K(N)`). -/
theorem not_isBasicCompactOpen_bot : ¬ (glAlg 2).IsBasicCompactOpen ⊥ := by
  rintro ⟨N, Kloc, hN, hle, -⟩
  let Zhat := ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ
  let h : GL (Fin 2) Zhat := ⟨!![1, (N : Zhat); 0, 1], !![1, -(N : Zhat); 0, 1],
    by
      simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
        Matrix.head_cons, one_smul, Matrix.tail_cons, Matrix.smul_cons, smul_eq_mul, mul_zero,
        mul_one, Matrix.smul_empty, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        Matrix.one_fin_two, EmbeddingLike.apply_eq_iff_eq, Matrix.vecCons_inj, and_true, true_and]
      exact neg_add_cancel _,
    by
      simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
        Matrix.head_cons, one_smul, Matrix.tail_cons, neg_smul, Matrix.smul_cons, smul_eq_mul,
        mul_zero, mul_one, Matrix.smul_empty, Matrix.neg_cons, neg_zero, Matrix.neg_empty,
        Matrix.empty_vecMul, add_zero, Matrix.add_cons, add_neg_cancel, Matrix.empty_add_empty,
        zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.one_fin_two]⟩
  let u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ) :=
    Matrix.GeneralLinearGroup.map (FiniteAdeleRing.structureRingHom ℤ ℚ) h
  have hu : u ∈ (glAlg 2).adelicPrincipalCongruenceSubgroup N := by
    unfold Matrix.GeneralLinearGroup.AlgebraicSubgroup.adelicPrincipalCongruenceSubgroup
    refine Subgroup.mem_inf.mpr ⟨?_, h, ?_, rfl⟩
    · simp only [Matrix.GeneralLinearGroup.AlgebraicSubgroup.points,
        Matrix.GeneralLinearGroup.zeroLocus, glAlg, Set.mem_empty_iff_false, IsEmpty.forall_iff,
        implies_true, Set.ofPred_true, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
        Set.mem_univ]
    · rw [SetLike.mem_coe, mem_ker_map_mk_iff]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, sub_self,
          sub_zero, zero_mem, Submodule.mem_span_singleton_self, h]
  have hu1 : u = 1 := Subgroup.mem_bot.mp (hle hu)
  have e1 := congrArg (fun g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ) =>
    (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing ℤ ℚ)) 0 1 twoAdic) hu1
  have e2 : (((N : twoAdic.adicCompletionIntegers ℚ) : twoAdic.adicCompletion ℚ)) = 0 := e1
  have : (N : twoAdic.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (twoAdic.adicCompletion ℚ))]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)
  exact this (by simpa only [SubringClass.coe_natCast] using e2)

end AdelicPointsSanity

end
