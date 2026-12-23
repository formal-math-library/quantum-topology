import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoSplitting

/-!
# The root datum of `SL₂`

Over an algebraically closed field the roots of a splitting of `SL₂` are twice a character of the
torus (`exists_two_zsmul_eq_root`). So `SL₂` is not its own dual (`rootDatum_ne_flip`).
-/

noncomputable section

open HopfAlgebra HopfAlgebra.SLTwo Matrix Multiplicative

namespace ComplementaryLemmas.SLTwoSplitting

variable {k : Type} [Field k] [IsAlgClosed k] {ι X Y : Type} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- A root that is a positive multiple of the first weight is twice this weight. -/
theorem eq_two_of_pos {S : SplitReductiveGroup k (Coord k) ι X Y} {V : WeightRep S.torus 2}
    (hV : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤)
    (hdet : (Matrix.of V.c).det = 1) {i : ι} {m : ℤ} (hm : m • V.χ 0 = S.rootDatum.root i)
    (hpos : 0 < m) : m = 2 := by
  obtain ⟨u, hu, -⟩ := S.exists_rootHom
  have key (x : k) : ∃ c : k, V.mat (rootPoint (u i) x) = !![1, c; 0, 1] :=
    (exists_rootPoint_eq_iff hV hdet hm hpos (hu i) _).1 ⟨x, rfl⟩
  let q : Polynomial k := u i (V.c 0 1)
  have hmat (x : k) : V.mat (rootPoint (u i) x) = !![1, q.eval x; 0, 1] := by
    obtain ⟨c, hc⟩ := key x
    have h : q.eval x = c := congrFun (congrFun hc 0) 1
    rw [hc, h]
  -- the parameter of the root subgroup is a linear function
  have hq : q.natDegree = 1 := by
    have hrange : (⊤ : Subalgebra k (Coord k)) ≤ (Algebra.adjoin k {q}).comap (u i) := by
      rw [← hV]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      show u i (V.c a b) ∈ Algebra.adjoin k {q}
      have hc (c : k) (h : ∀ x, (u i (V.c a b)).eval x = c) :
          u i (V.c a b) ∈ Algebra.adjoin k {q} := by
        rw [show u i (V.c a b) = algebraMap k _ c from Polynomial.funext fun x => by simp [h x]]
        exact Subalgebra.algebraMap_mem _ c
      fin_cases a <;> fin_cases b
      · exact hc 1 fun x => congrFun (congrFun (hmat x) 0) 0
      · exact Algebra.subset_adjoin rfl
      · exact hc 0 fun x => congrFun (congrFun (hmat x) 1) 0
      · exact hc 1 fun x => congrFun (congrFun (hmat x) 1) 1
    obtain ⟨z, hz⟩ := (hu i).1 Polynomial.X
    have hX : (Polynomial.X : Polynomial k) ∈ Algebra.adjoin k {q} := hz ▸ hrange Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hX
    obtain ⟨r, hr⟩ := hX
    have h := congrArg Polynomial.natDegree hr
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.comp_eq_aeval,
      Polynomial.natDegree_comp, Polynomial.natDegree_X] at h
    exact Nat.eq_one_of_mul_eq_one_left h
  have h0 : q.coeff 0 = 0 := by
    have h := congrFun (congrFun (hmat 0) 0) 1
    rw [(hu i).rootPoint_zero, V.mat_one] at h
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h.symm
  have h1 : q.coeff 1 ≠ 0 := by
    rw [← hq, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    intro h
    rw [h] at hq
    exact zero_ne_one hq
  have heval (x : k) : q.eval x = q.coeff 1 * x := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq.le]
    simp [h0]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hpow (a : k) (ha : a ≠ 0) : a ^ n = a ^ 2 := by
    obtain ⟨t, ht⟩ := exists_character hV hdet (Units.mk0 a ha)
    have htα : t (ofAdd (S.rootDatum.root i)) = a ^ n := by
      rw [← hm, natCast_zsmul, ofAdd_nsmul, map_pow, ht, Units.val_mk0]
    have h := (hu i).conj_rootPoint t (1 : k)
    rw [mul_inv_eq_iff_eq_mul, htα, mul_one] at h
    have h' := congrFun (congrFun (congrArg V.mat h) 0) 1
    rw [V.mat_mul, V.mat_mul, mat_torusPoint_eq hdet t ht, hmat, hmat, heval, heval] at h'
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, Units.val_mk0, Units.val_inv_eq_inv_val, mul_zero, add_zero, zero_add,
      cons_val_fin_one, mul_one] at h'
    field_simp at h'
    exact h'.symm
  have h : (Polynomial.X ^ n : Polynomial k) = Polynomial.X ^ 2 :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono
      fun a ha => by simpa using hpow a ha)
  have h2 := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at h2
  rw [h2]
  rfl

/-- The roots of a splitting of `SL₂` are twice a character of the torus. -/
theorem exists_two_zsmul_eq_root (S : SplitReductiveGroup k (Coord k) ι X Y) (i : ι) :
    ∃ x : X, (2 : ℤ) • x = S.rootDatum.root i := by
  obtain ⟨V, -, hV, hdet, -⟩ := exists_slTwo_weightRep S.torus
  obtain ⟨m, hm0, hm, -⟩ := exists_zsmul_eq_root hV hdet i
  obtain h | h := hm0.lt_or_gt
  · have hr : -m • V.χ 0 = S.rootDatum.root (S.rootDatum.reflectionPerm i i) := by
      rw [neg_smul, hm, S.rootDatum.root_reflectionPerm, S.rootDatum.reflection_apply_self]
    refine ⟨-V.χ 0, ?_⟩
    rw [← hm, ← eq_two_of_pos hV hdet hr (by omega), neg_smul_neg]
  · exact ⟨V.χ 0, by rw [← hm, eq_two_of_pos hV hdet hm h]⟩

/-- The group `SL₂` is not its own dual. -/
theorem rootDatum_ne_flip (S : SplitReductiveGroup k (Coord k) ι X Y)
    (S' : SplitReductiveGroup k (Coord k) ι Y X) : S'.rootDatum ≠ S.rootDatum.flip := fun h => by
  obtain ⟨i⟩ := nonempty_roots_slTwo S
  obtain ⟨x, hx⟩ := exists_two_zsmul_eq_root S i
  obtain ⟨y, hy⟩ := exists_two_zsmul_eq_root S' i
  rw [h] at hy
  have hy : (2 : ℤ) • y = S.rootDatum.coroot i := hy
  have h2 := S.rootDatum.root_coroot_two i
  rw [← hx, ← hy, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h2
  omega

end ComplementaryLemmas.SLTwoSplitting
