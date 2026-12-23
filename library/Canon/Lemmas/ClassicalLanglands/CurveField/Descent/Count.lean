/-
The number of halves of a divisor class under extension of the constants.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Sections
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Specialisation

/-!
# Counting halves

In coordinates with respect to sections of divisors of `K₀`, having `n` halves is a finite system
of equations and inequations over `k₀`, with auxiliary systems that must have no solution.  A
solution over `k` specialises to one over `k₀`, so the number of halves is kept.

## Main results

* `CurveField.Descent.exists_family_descends`, `CurveField.Descent.natCard_halves_extendClass`.
-/

open MvPolynomial AlgebraicSet Module

namespace CurveField.Descent

variable {k₀ K₀ k K : Type*} [Field k₀] [Field K₀] [Field k] [Field K] [Algebra k₀ K₀]
  [Algebra k₀ k] [Algebra k K] [Algebra K₀ K] [Algebra k₀ K] [IsScalarTower k₀ k K]
  [IsScalarTower k₀ K₀ K]

/-- A combination of elements of `K₀` with polynomial coefficients vanishes exactly at the zeros
of finitely many polynomials, over `k` as over `k₀`. -/
theorem IsConstantExtension.exists_equations (h : IsConstantExtension k₀ K₀ k K) {σ I : Type*}
    [Fintype I] (z : I → K₀) (P : I → MvPolynomial σ k₀) :
    ∃ E : Finset (MvPolynomial σ k₀),
      (∀ x : σ → k, (∀ p ∈ E, aeval x p = 0) ↔
        ∑ i, aeval x (P i) • algebraMap K₀ K (z i) = 0) ∧
      ∀ x : σ → k₀, (∀ p ∈ E, aeval x p = 0) ↔ ∑ i, aeval x (P i) • z i = 0 := by
  classical
  have : FiniteDimensional k₀ (Submodule.span k₀ (Set.range z)) :=
    FiniteDimensional.span_of_finite k₀ (Set.finite_range z)
  set S := Submodule.span k₀ (Set.range z)
  let b := finBasis k₀ S
  let r : I → Fin (finrank k₀ S) → k₀ := fun i l =>
    b.repr ⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩ l
  have hz : ∀ i, z i = ∑ l, r i l • (b l : K₀) := fun i => by
    have h := congrArg S.subtype (b.sum_repr ⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩)
    rw [map_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun l _ => S.subtype.map_smul _ _)
  have hli := b.linearIndependent.map' S.subtype S.ker_subtype
  refine ⟨Finset.univ.image fun l => ∑ i, r i l • P i, fun x => ?_, fun x => ?_⟩
  · have hsum : ∑ i, aeval x (P i) • algebraMap K₀ K (z i) =
        ∑ l, aeval x (∑ i, r i l • P i) • algebraMap K₀ K (b l : K₀) := by
      simp only [hz, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def (r i l) (b l : K₀), map_mul, ← IsScalarTower.algebraMap_apply k₀ K₀ K,
        IsScalarTower.algebraMap_apply k₀ k K, Algebra.smul_def (r i l) (aeval x (P i)),
        Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    rw [hsum]
    refine ⟨fun hE => Finset.sum_eq_zero fun l _ => by
      rw [hE _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)), zero_smul], fun hE p hp => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
    exact Fintype.linearIndependent_iff.1 (h.linearIndependent hli)
      (fun l => aeval x (∑ i, r i l • P i)) hE l
  · have hsum : ∑ i, aeval x (P i) • z i =
        ∑ l, aeval x (∑ i, r i l • P i) • (b l : K₀) := by
      simp only [hz, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_eq_mul, mul_comm]
    rw [hsum]
    refine ⟨fun hE => Finset.sum_eq_zero fun l _ => by
      rw [hE _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)), zero_smul], fun hE p hp => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
    exact Fintype.linearIndependent_iff.1 hli (fun l => aeval x (∑ i, r i l • P i)) hE l

variable [IsAlgClosed k₀] [IsCurveField k₀ K₀] [CharZero k₀] [IsAlgClosed k] [IsCurveField k K]
  (h : IsConstantExtension k₀ K₀ k K)

include h in
/-- The sections of an extended divisor in the coordinates of a basis. -/
theorem exists_eq_sum_of_mem_H0 {D : Place k₀ K₀ →₀ ℤ} {a : ℕ}
    (u : Basis (Fin a) k₀ (H0 (divisorLattice D))) {f : K}
    (hf : f ∈ H0 (divisorLattice (extendDivisor h D))) :
    ∃ c : Fin a → k, f = ∑ i, c i • algebraMap K₀ K (u i : K₀) := by
  refine (Submodule.mem_span_range_iff_exists_fun k).1 ?_ |>.imp fun c hc => hc.symm
  rw [H0_extendDivisor h] at hf
  refine (Submodule.span_le.2 ?_) hf
  rintro _ ⟨z, hz, rfl⟩
  have h' := congrArg (H0 (divisorLattice D)).subtype (u.sum_repr ⟨z, hz⟩)
  rw [map_sum] at h'
  rw [show z = _ from h'.symm, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, Submodule.subtype_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply k₀ K₀ K, IsScalarTower.algebraMap_apply k₀ k K,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include h in
/-- A combination of sections is a section of the extended divisor. -/
theorem sum_smul_mem_H0 {D : Place k₀ K₀ →₀ ℤ} {a : ℕ}
    (u : Basis (Fin a) k₀ (H0 (divisorLattice D))) (c : Fin a → k) :
    ∑ i, c i • algebraMap K₀ K (u i : K₀) ∈ H0 (divisorLattice (extendDivisor h D)) := by
  rw [H0_extendDivisor h]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (u i).2, rfl⟩)

variable [CharZero k]

include h in
/-- **Finitely many halves over `k` give as many over `k₀`.** -/
theorem exists_family_descends {G : Place k₀ K₀ →₀ ℤ} {d : ℕ} (hG : degree G = 2 * d)
    (hd : genus k₀ K₀ ≤ d) {n : ℕ}
    (hK : ∃ c : Fin n → halves (extendClass h (G : DivisorClass k₀ K₀)), Function.Injective c) :
    ∃ c : Fin n → halves (G : DivisorClass k₀ K₀), Function.Injective c := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k₀) (K := K₀)
  obtain ⟨O, -⟩ := exists_notMem_ring (K := K₀) ht
  set m := 2 * d + 2 * genus k₀ K₀ + 1 with hm
  set r := m - d + 1 - genus k₀ K₀
  obtain ⟨f, hf, hne⟩ := (exists_halves_family_iff (G := extendDivisor h G) (d := d) (m := m)
    (by rw [degree_extendDivisor, hG]) (by rw [genus_eq h]; exact hd) (extendPlace h O)
    (by rw [genus_eq h, hm]; omega) (Fin n)).1 hK
  rw [exists_halves_family_iff hG hd O (m := m) (by omega)]
  rw [genus_eq h] at hf
  set DU : Place k₀ K₀ →₀ ℤ := Finsupp.single O (m : ℤ)
  set DT : Place k₀ K₀ →₀ ℤ := Finsupp.single O (2 * m : ℤ) - G
  have hDU : Finsupp.single (extendPlace h O) (m : ℤ) = extendDivisor h DU :=
    Finsupp.mapDomain_single.symm
  have hDT : Finsupp.single (extendPlace h O) (2 * m : ℤ) - extendDivisor h G =
      extendDivisor h DT := by
    rw [map_sub]
    congr 1
    exact Finsupp.mapDomain_single.symm
  simp only [IsHalvable, hDU, hDT] at hf
  choose hf0 hfG w hwli hwU t' ht'T hwt using hf
  have := (isLatticeFamily_divisorLattice G).isFiniteFamily.1
  have := (isLatticeFamily_divisorLattice DU).isFiniteFamily.1
  have := (isLatticeFamily_divisorLattice DT).isFiniteFamily.1
  let u := finBasis k₀ (H0 (divisorLattice G))
  let v := finBasis k₀ (H0 (divisorLattice DU))
  let s := finBasis k₀ (H0 (divisorLattice DT))
  set a := finrank k₀ (H0 (divisorLattice G))
  set b := finrank k₀ (H0 (divisorLattice DU))
  set e := finrank k₀ (H0 (divisorLattice DT))
  choose C hC using fun i => exists_eq_sum_of_mem_H0 h u (hfG i)
  choose W hW using fun i p => exists_eq_sum_of_mem_H0 h v (hwU i p)
  choose T hT using fun i p q => exists_eq_sum_of_mem_H0 h s (ht'T i p q)
  -- a left inverse of the coordinates of each subspace
  have hleft : ∀ i, ∃ L : Fin b → Fin r → k,
      ∀ p q, ∑ j, W i p j * L j q = if p = q then 1 else 0 := fun i => by
    have hWli : LinearIndependent k (W i) := Fintype.linearIndependent_iff.2 fun c hc p => by
      refine Fintype.linearIndependent_iff.1 (hwli i) c ?_ p
      simp only [hW i, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← Finset.sum_smul, this, zero_smul]
    obtain ⟨g, hg⟩ := (Fintype.linearCombination k (W i)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hWli.fintypeLinearCombination_injective)
    refine ⟨fun j q => g (Pi.single j 1) q, fun p q => ?_⟩
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single p 1)) q
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      pi_eq_sum_univ' (W i p), map_sum, Finset.sum_apply] at h1
    simpa [Pi.single_apply, eq_comm] using h1
  choose L hL using hleft
  choose α hα using fun i => show ∃ α, C i α ≠ 0 from by
    by_contra! h0
    exact hf0 i (by rw [hC i]; simp [h0])
  -- the unknowns and the equations
  let σ := (Fin n × Fin a) ⊕ (Fin n × Fin r × Fin b) ⊕ (Fin n × Fin b × Fin r) ⊕
    (Fin n × Fin r × Fin r × Fin e)
  let x : σ → k := Sum.elim (fun i => C i.1 i.2) <| Sum.elim (fun i => W i.1 i.2.1 i.2.2) <|
    Sum.elim (fun i => L i.1 i.2.1 i.2.2) fun i => T i.1 i.2.1 i.2.2.1 i.2.2.2
  let xc : Fin n → Fin a → MvPolynomial σ k₀ := fun i β => X (.inl (i, β))
  let xw : Fin n → Fin r → Fin b → MvPolynomial σ k₀ := fun i p j => X (.inr (.inl (i, p, j)))
  let xl : Fin n → Fin b → Fin r → MvPolynomial σ k₀ := fun i j q =>
    X (.inr (.inr (.inl (i, j, q))))
  let xt : Fin n → Fin r → Fin r → Fin e → MvPolynomial σ k₀ := fun i p q l =>
    X (.inr (.inr (.inr (i, p, q, l))))
  choose E hEk hE₀ using fun i p q => h.exists_equations
    (Sum.elim (fun jj : Fin b × Fin b => (v jj.1 : K₀) * v jj.2)
      fun βl : Fin a × Fin e => (u βl.1 : K₀) * s βl.2)
    (Sum.elim (fun jj => xw i p jj.1 * xw i q jj.2) fun βl => -(xc i βl.1 * xt i p q βl.2))
  choose A hAk hA₀ using fun ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2} => h.exists_equations
    (fun βγ : Fin a × Fin a => (u βγ.1 : K₀) * u βγ.2)
    (fun βγ => (X (.inr βγ.1) * X (.inr βγ.2) -
      rename Sum.inl (xc ij.1.1 βγ.1 * xc ij.1.2 βγ.2) : MvPolynomial (σ ⊕ Fin a) k₀))
  have hprod : ∀ (f g : Fin a → k), (∑ β, f β • algebraMap K₀ K (u β : K₀)) *
      (∑ γ, g γ • algebraMap K₀ K (u γ : K₀)) =
        ∑ βγ : Fin a × Fin a, (f βγ.1 * g βγ.2) • algebraMap K₀ K ((u βγ.1 : K₀) * u βγ.2) := by
    intro f g
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [smul_mul_smul_comm, map_mul]
  let eqns : Set (MvPolynomial σ k₀) := (⋃ i, ⋃ p, ⋃ q, (E i p q : Set (MvPolynomial σ k₀))) ∪
      ⋃ i, ⋃ p, ⋃ q, {∑ j, xw i p j * xl i j q - if p = q then 1 else 0}
  have hxE : ∀ P ∈ eqns, aeval x P = 0 := by
    intro P hP
    simp only [eqns, Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Set.mem_singleton_iff] at hP
    rcases hP with ⟨i, p, q, hP⟩ | ⟨i, p, q, rfl⟩
    · refine (hEk i p q x).2 ?_ P hP
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, map_mul, map_neg, aeval_X, xw, xc, xt, x, neg_smul,
        Finset.sum_neg_distrib, Fintype.sum_prod_type, ← smul_mul_smul_comm]
      rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← hW i p, ← hW i q, ← hC i, ← hT i p q,
        hwt i p q, add_neg_cancel]
    · simp only [map_sub, map_sum, map_mul, aeval_X, xw, xl, x, Sum.elim_inl, Sum.elim_inr,
        hL i p q]
      split <;> simp
  have hxI : ∀ P ∈ Finset.univ.image (fun i => xc i (α i)), aeval x P ≠ 0 := by
    intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    simpa [xc, x] using hα i
  have hxA : ∀ ij, ¬∃ y : Fin a → k, ∀ P ∈ A ij, aeval (Sum.elim x y) P = 0 := by
    rintro ij ⟨y, hy⟩
    refine hne ij.1.1 ij.1.2 ij.2 _ (sum_smul_mem_H0 h u y) ?_
    have h1 := (hAk ij _).1 hy
    simp only [map_sub, map_mul, aeval_X, aeval_rename, Sum.elim_inr, Sum.elim_comp_inl, xc, x,
      Sum.elim_inl, sub_smul, Finset.sum_sub_distrib] at h1
    rw [sq, hC, hC, hprod, hprod]
    simp only [map_mul]
    exact sub_eq_zero.1 h1
  obtain ⟨x₀, heq, hineq, haux⟩ :=
    exists_specialisation eqns (Finset.univ.image fun i => xc i (α i)) A x hxE hxI hxA
  -- the solution over `k₀`
  let f₀ : Fin n → K₀ := fun i => ∑ β, x₀ (.inl (i, β)) • (u β : K₀)
  let w₀ : Fin n → Fin r → K₀ := fun i p => ∑ j, x₀ (.inr (.inl (i, p, j))) • (v j : K₀)
  refine ⟨f₀, fun i => ⟨fun h0 => hineq _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) ?_,
    sum_mem fun β _ => Submodule.smul_mem _ _ (u β).2, w₀ i, ?_,
    fun p => sum_mem fun j _ => Submodule.smul_mem _ _ (v j).2, fun p q => ?_⟩, fun i j hij g hg h2 => ?_⟩
  · simp only [xc, aeval_X]
    exact Fintype.linearIndependent_iff.1 (u.linearIndependent.map' _ (Submodule.ker_subtype _))
      (fun β => x₀ (.inl (i, β))) h0 (α i)
  · refine Fintype.linearIndependent_iff.2 fun c hc q => ?_
    have hcW : ∀ j, ∑ p, c p * x₀ (.inr (.inl (i, p, j))) = 0 :=
      Fintype.linearIndependent_iff.1 (v.linearIndependent.map' _ (Submodule.ker_subtype _))
        (fun j => ∑ p, c p * x₀ (.inr (.inl (i, p, j)))) <| by
        rw [← hc]
        simp only [w₀, Finset.smul_sum, smul_smul, Finset.sum_smul, Function.comp_apply,
          Submodule.subtype_apply]
        exact Finset.sum_comm
    have hδ : ∀ p, ∑ j, x₀ (.inr (.inl (i, p, j))) * x₀ (.inr (.inr (.inl (i, j, q)))) =
        if p = q then 1 else 0 := fun p => by
      have := heq _ (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2
        ⟨q, rfl⟩⟩⟩))
      simp only [map_sub, map_sum, map_mul, aeval_X, xw, xl] at this
      rw [sub_eq_zero.1 this]
      split <;> simp
    have h3 : ∑ j, (∑ p, c p * x₀ (.inr (.inl (i, p, j)))) *
        x₀ (.inr (.inr (.inl (i, j, q)))) = 0 := Finset.sum_eq_zero fun j _ => by
      rw [hcW, zero_mul]
    simp only [Finset.sum_mul, mul_assoc] at h3
    rw [Finset.sum_comm] at h3
    simpa [← Finset.mul_sum, hδ] using h3
  · refine ⟨∑ l, x₀ (.inr (.inr (.inr (i, p, q, l)))) • (s l : K₀),
      sum_mem fun l _ => Submodule.smul_mem _ _ (s l).2, ?_⟩
    have h1 := (hE₀ i p q x₀).1 fun P hP => heq P (Or.inl (Set.mem_iUnion.2 ⟨i,
      Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨q, hP⟩⟩⟩))
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, map_mul, map_neg, aeval_X, xw, xc, xt, neg_smul,
      Finset.sum_neg_distrib, Fintype.sum_prod_type, ← smul_mul_smul_comm] at h1
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum] at h1
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h1)
  · obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun k₀).1
      (u.mem_span ⟨g, hg⟩ : (⟨g, hg⟩ : H0 (divisorLattice G)) ∈ Submodule.span k₀ (Set.range u))
    refine haux ⟨(i, j), hij⟩ ⟨y, (hA₀ ⟨(i, j), hij⟩ _).2 ?_⟩
    have hgy : ∑ β, y β • (u β : K₀) = g := by
      have h' := congrArg (H0 (divisorLattice G)).subtype hy
      simpa using h'
    simp only [map_sub, map_mul, aeval_X, aeval_rename, Sum.elim_inr, Sum.elim_comp_inl, xc,
      sub_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type, ← smul_mul_smul_comm]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hgy, ← sq, h2, sub_self]

include h in
/-- **The number of halves is kept.** -/
theorem natCard_halves_extendClass {G : Place k₀ K₀ →₀ ℤ} {d : ℤ} (hG : degree G = 2 * d) :
    Nat.card (halves (extendClass h (G : DivisorClass k₀ K₀))) =
      Nat.card (halves (G : DivisorClass k₀ K₀)) := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k₀) (K := K₀)
  obtain ⟨O, -⟩ := exists_notMem_ring (K := K₀) ht
  -- twice a class raises `d` to at least the genus
  obtain ⟨j, d', hd', hdj⟩ : ∃ (j : ℤ) (d' : ℕ), genus k₀ K₀ ≤ d' ∧ d + j = d' :=
    ⟨(genus k₀ K₀ : ℤ) - d, genus k₀ K₀, le_rfl, by ring⟩
  rw [← natCard_halves_add (G : DivisorClass k₀ K₀) (Finsupp.single O j : Place k₀ K₀ →₀ ℤ),
    ← natCard_halves_add (extendClass h (G : DivisorClass k₀ K₀))
      (extendClass h (Finsupp.single O j : Place k₀ K₀ →₀ ℤ)),
    ← map_nsmul, ← map_add, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
  set G' := G + (2 : ℕ) • Finsupp.single O j
  have hG' : degree G' = 2 * (d' : ℤ) := by
    rw [← hdj, show G' = G - (-((2 : ℕ) • Finsupp.single O j)) by rw [sub_neg_eq_add], degree_sub,
      hG, two_nsmul, neg_add, ← Finsupp.single_neg, ← Finsupp.single_add]
    have : degree (Finsupp.single O (-j + -j)) = -j + -j := Finsupp.sum_single_index rfl
    rw [this]
    ring
  let ψ : halves (G' : DivisorClass k₀ K₀) → halves (extendClass h (G' : DivisorClass k₀ K₀)) :=
    fun c => ⟨extendClass h c, by rw [mem_halves, ← map_nsmul, c.2]⟩
  have hψ : Function.Injective ψ := fun c c' hc =>
    Subtype.ext (extendClass_injective h (congrArg Subtype.val hc))
  rcases finite_or_infinite (halves (G' : DivisorClass k₀ K₀)) with hfin | hinf
  · by_contra hne
    have hK : ∃ c : Fin (Nat.card (halves (G' : DivisorClass k₀ K₀)) + 1) →
        halves (extendClass h (G' : DivisorClass k₀ K₀)), Function.Injective c := by
      rcases finite_or_infinite (halves (extendClass h (G' : DivisorClass k₀ K₀))) with hK | hK
      · have hle := Nat.card_le_card_of_injective ψ hψ
        have hlt : Nat.card (halves (G' : DivisorClass k₀ K₀)) + 1 ≤
            Nat.card (halves (extendClass h (G' : DivisorClass k₀ K₀))) := by omega
        exact ⟨fun i => (Finite.equivFin _).symm (Fin.castLE hlt i),
          (Finite.equivFin _).symm.injective.comp (Fin.castLE_injective hlt)⟩
      · exact ⟨fun i => Infinite.natEmbedding _ i,
          (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩
    obtain ⟨c, hc⟩ := exists_family_descends h hG' hd' hK
    have := Nat.card_le_card_of_injective c hc
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · have := Infinite.of_injective ψ hψ
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

end CurveField.Descent
