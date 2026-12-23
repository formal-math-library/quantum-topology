import Canon.Lemmas.AlgebraicGroup.SLTwoSplit
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.WeightMatrix

/-!
# The splittings of `SL₂`

Over an algebraically closed field every splitting of `SL₂` with a base of its roots is conjugate to
the diagonal torus with the upper unitriangular matrices.

## Main results

* `ComplementaryLemmas.SLTwoSplitting.exists_conj`: the torus and the positive root subgroup of a
  splitting.
-/

noncomputable section

open HopfAlgebra HopfAlgebra.SLTwo Matrix Multiplicative

namespace ComplementaryLemmas.SLTwoSplitting

/-- Two roots on a line have proportional heights. -/
theorem mul_height_eq_of_smul_root_eq {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {i j : ι} {m n : ℤ} (h : m • P.root i = n • P.root j) : m * b.height i = n * b.height j := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int j
  rw [RootPairing.Base.height_eq_sum hf, RootPairing.Base.height_eq_sum hg, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h0 : ∑ l ∈ b.support, (m * f l - n * g l) • P.root l = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [← hf, ← hg, h, sub_self]
  have := linearIndepOn_iff'.1 (b.linearIndepOn_root.restrict_scalars' ℤ) b.support
    (fun l => m * f l - n * g l) subset_rfl h0 l hl
  exact sub_eq_zero.1 this

section

variable {k : Type} [Field k] {X : Type} [AddCommGroup X]

/-- The generators of the coordinate ring of `SL₂` multiply like matrices. -/
theorem isComatrix_gen : FDComod.IsComatrix (k := k) (gen k) :=
  ⟨fun i j => by rw [comul_gen, Fin.sum_univ_two], counit_gen k⟩

/-- For a torus in `SL₂` there is a basis of weight vectors with a change of basis `h` of
determinant one. -/
theorem exists_weightRep_gen [IsAlgClosed k] (T : Coord k →ₐc[k] AddMonoidAlgebra k X) :
    ∃ (V : WeightRep T 2) (h : SpecialLinearGroup (Fin 2) k),
      Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤ ∧
        (Matrix.of V.c).det = 1 ∧ M k = h.1.map (algebraMap k (Coord k)) * Matrix.of V.c *
          (h⁻¹).1.map (algebraMap k (Coord k)) := by
  obtain ⟨V, B, hV, hB⟩ := exists_weightRep_conjugate T isComatrix_gen (adjoin_gen k)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (↑B⁻¹ : Matrix (Fin 2) (Fin 2) k).det two_pos
  have hdet : (B : Matrix (Fin 2) (Fin 2) k).det * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) k).det = 1 := by
    rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  have hc0 : c ≠ 0 := fun h => by
    rw [← hc, h] at hdet
    simp at hdet
  let h : SpecialLinearGroup (Fin 2) k := ⟨c • (B : Matrix (Fin 2) (Fin 2) k), by
    rw [det_smul, Fintype.card_fin, hc, mul_comm, hdet]⟩
  have h1 : (h⁻¹).1 = c⁻¹ • (↑B⁻¹ : Matrix (Fin 2) (Fin 2) k) := by
    refine left_inv_eq_right_inv (a := h.1) ?_ ?_
    · exact congrArg Subtype.val (inv_mul_cancel h)
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]
  have hM : M k = h.1.map (algebraMap k (Coord k)) * Matrix.of V.c *
      (h⁻¹).1.map (algebraMap k (Coord k)) := by
    refine hB.trans ?_
    rw [h1, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), smul_mul_assoc,
      smul_mul_smul_comm, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_smul]
  have hdet1 : ∀ g : SpecialLinearGroup (Fin 2) k, (g.1.map (algebraMap k (Coord k))).det = 1 :=
    fun g => (SpecialLinearGroup.map (algebraMap k (Coord k)) g).2
  exact ⟨V, h, hV, by rw [← det_M k, hM, det_mul, det_mul, hdet1, hdet1, one_mul, mul_one], hM⟩

/-- For a torus in `SL₂` there is a basis of weight vectors with a change of basis of determinant
one. -/
theorem exists_slTwo_weightRep [IsAlgClosed k] (T : Coord k →ₐc[k] AddMonoidAlgebra k X) :
    ∃ (V : WeightRep T 2) (h : Points k (Coord k) k),
      Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤ ∧
        (Matrix.of V.c).det = 1 ∧
          ∀ g : Points k (Coord k) k, V.mat g = ptMat k (h⁻¹ * g * h) := by
  obtain ⟨V, h, hV, hdet, hM⟩ := exists_weightRep_gen T
  refine ⟨V, toHom k k h, hV, hdet, fun g => ?_⟩
  have hmap : ∀ A : Matrix (Fin 2) (Fin 2) k,
      g.val.ofConv.mapMatrix (A.map (algebraMap k (Coord k))) = A := fun A => by
    ext i j
    exact g.val.ofConv.commutes _
  have hg : ptMat k g = h.1 * V.mat g * (h⁻¹).1 := by
    have h' := congrArg g.val.ofConv.mapMatrix hM
    rwa [map_mul, map_mul, hmap, hmap] at h'
  rw [map_mul, map_mul, ← map_inv, ptMat_toHom, ptMat_toHom, hg]
  have h1 : (h⁻¹).1 * h.1 = 1 := congrArg Subtype.val (inv_mul_cancel h)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
    Matrix.mul_one]

/-- The weights of the two basis vectors are opposite. -/
theorem weight_one_eq_neg {T : Coord k →ₐc[k] AddMonoidAlgebra k X} {V : WeightRep T 2}
    (hdet : (Matrix.of V.c).det = 1) : V.χ 1 = -V.χ 0 := by
  have h := congrArg T hdet
  rw [det_fin_two, map_sub, map_mul, map_mul, map_one] at h
  simp only [of_apply, V.torus_c] at h
  simp only [if_true, Fin.isValue, zero_ne_one, if_false, zero_mul, sub_zero,
    AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def] at h
  exact eq_neg_of_add_eq_zero_right ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h)

/-- The weights of the two basis vectors generate the character group of a closed torus. -/
theorem exists_zsmul_eq {T : Coord k →ₐc[k] AddMonoidAlgebra k X} (hT : Function.Surjective T)
    {V : WeightRep T 2}
    (hV : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤)
    (hdet : (Matrix.of V.c).det = 1) (x : X) : ∃ m : ℤ, m • V.χ 0 = x := by
  let π : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k (X ⧸ AddSubgroup.zmultiples (V.χ 0)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' _)
  have hπ : ∀ (y : X) (r : k), π (AddMonoidAlgebra.single y r) =
      AddMonoidAlgebra.single (QuotientAddGroup.mk y) r := fun y r => by
    simp [π]
  have hbot : (⊤ : Subalgebra k (Coord k)) ≤
      (⊥ : Subalgebra k (AddMonoidAlgebra k (X ⧸ AddSubgroup.zmultiples (V.χ 0)))).comap
        (π.comp (T : Coord k →ₐ[k] AddMonoidAlgebra k X)) := by
    rw [← hV]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    show π (T (V.c i j)) ∈ (⊥ : Subalgebra k _)
    rw [V.torus_c]
    split_ifs with h
    · have h0 : (QuotientAddGroup.mk (V.χ i) : X ⧸ AddSubgroup.zmultiples (V.χ 0)) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]
        fin_cases i
        · exact AddSubgroup.mem_zmultiples _
        · rw [show V.χ ((fun i => i) ⟨1, by omega⟩) = V.χ 1 from rfl, weight_one_eq_neg hdet]
          exact neg_mem (AddSubgroup.mem_zmultiples _)
      rw [hπ, h0, ← AddMonoidAlgebra.one_def]
      exact one_mem _
    · rw [map_zero]
      exact zero_mem _
  obtain ⟨a, ha⟩ := hT (AddMonoidAlgebra.single x 1)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (hbot (Algebra.mem_top (x := a)))
  have h1 : AddMonoidAlgebra.single (QuotientAddGroup.mk x : X ⧸ AddSubgroup.zmultiples (V.χ 0))
      (1 : k) = AddMonoidAlgebra.single 0 r := by
    rw [← hπ, ← ha]
    exact hr.symm
  rcases AddMonoidAlgebra.single_inj.1 h1 with ⟨h, -⟩ | ⟨h, -⟩
  · exact AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff x).1 h)
  · exact absurd h one_ne_zero

/-- A subalgebra with the entries of the adjugate, up to transposition, has the entries. -/
theorem apply_mem_of_adjugate {c : Fin 2 → Fin 2 → Coord k} (φ : Coord k →ₗ[k] Coord k)
    {A : Subalgebra k (Coord k)}
    (h : ∀ i j, φ (![![c 1 1, -c 1 0], ![-c 0 1, c 0 0]] i j) ∈ A) (i j : Fin 2) :
    φ (c i j) ∈ A := by
  have h00 := h 1 1
  have h01 := neg_mem (h 1 0)
  have h10 := neg_mem (h 0 1)
  have h11 := h 0 0
  simp only [cons_val_zero, cons_val_one, map_neg, neg_neg] at h00 h01 h10 h11
  fin_cases i <;> fin_cases j <;> assumption

/-- The weight vectors in the opposite order. -/
def swapWeights {T : Coord k →ₐc[k] AddMonoidAlgebra k X} (V : WeightRep T 2) : WeightRep T 2 where
  c := ![![V.c 1 1, -V.c 1 0], ![-V.c 0 1, V.c 0 0]]
  χ := ![V.χ 1, V.χ 0]
  isComatrix := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [V.isComatrix.1, Fin.sum_univ_two, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          add_comm]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [V.isComatrix.2]
  adjoin_eq_top := by
    rw [eq_top_iff, ← V.adjoin_eq_top]
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact apply_mem_of_adjugate .id
        (fun i j => Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)) i j
    · exact apply_mem_of_adjugate (HopfAlgebra.antipode k)
        (fun i j => Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)) i j
  torus_c i j := by
    fin_cases i <;> fin_cases j <;> simp [V.torus_c]

/-- The coefficients generate in the opposite order of the weight vectors too. -/
theorem adjoin_swapWeights {T : Coord k →ₐc[k] AddMonoidAlgebra k X} {V : WeightRep T 2}
    (hV : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤) :
    Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => (swapWeights V).c p.1 p.2) = ⊤ := by
  rw [eq_top_iff, ← hV]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact apply_mem_of_adjugate .id
    (fun i j => Algebra.subset_adjoin (Set.mem_range.2 ⟨(i, j), rfl⟩)) i j

/-- The determinant does not depend on the order of the weight vectors. -/
theorem det_swapWeights {T : Coord k →ₐc[k] AddMonoidAlgebra k X} (V : WeightRep T 2) :
    (Matrix.of (swapWeights V).c).det = (Matrix.of V.c).det := by
  rw [det_fin_two, det_fin_two]
  simp only [swapWeights, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The matrix of a point in the opposite order of the weight vectors. -/
theorem mat_swapWeights {T : Coord k →ₐc[k] AddMonoidAlgebra k X} (V : WeightRep T 2)
    (g : Points k (Coord k) k) :
    (swapWeights V).mat g = !![V.mat g 1 1, -V.mat g 1 0; -V.mat g 0 1, V.mat g 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [WeightRep.mat_apply, swapWeights]

end

section

variable {k : Type} [Field k] [IsAlgClosed k] {ι X Y : Type} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (S : SplitReductiveGroup k (Coord k) ι X Y)

include S in
/-- A splitting of `SL₂` has roots. -/
theorem nonempty_roots_slTwo : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  obtain ⟨V, h, -, -, hV⟩ := exists_slTwo_weightRep S.torus
  obtain ⟨u, -, -, b, lneg, lpos, -, -, -, -, hinj, -⟩ := S.exists_rootHom
  have h0 : V.c 0 1 = 0 := by
    apply hinj
    rw [map_zero, Subsingleton.elim lneg [], Subsingleton.elim lpos []]
    rw [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one, torusPoint,
      ← Points.toAlgHom, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      V.torus_c, if_neg (by decide), map_zero]
  let x : SpecialLinearGroup (Fin 2) k := ⟨!![1, 1; 0, 1], by simp⟩
  have h1 := hV (h * toHom k k x * h⁻¹)
  rw [show h⁻¹ * (h * toHom k k x * h⁻¹) * h = toHom k k x by group, ptMat_toHom] at h1
  have h2 := congrFun (congrFun h1 0) 1
  rw [WeightRep.mat_apply, h0, map_zero] at h2
  exact zero_ne_one h2

variable {S} {V : WeightRep S.torus 2}
  (hV : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤)
  (hdet : (Matrix.of V.c).det = 1)

omit [IsAlgClosed k] in
include hV hdet in
/-- A root of `SL₂` is a multiple, not zero, of the weights, which have infinite order. -/
theorem exists_zsmul_eq_root (i : ι) : ∃ m : ℤ, m ≠ 0 ∧ m • V.χ 0 = S.rootDatum.root i ∧
    ∀ n : ℤ, n • V.χ 0 = 0 → n = 0 := by
  obtain ⟨m, hm⟩ := exists_zsmul_eq S.torus_surjective hV hdet (S.rootDatum.root i)
  have h2 := S.rootDatum.root_coroot_two i
  rw [← hm, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at h2
  refine ⟨m, fun h => by simp [h] at h2, hm, fun n hn => ?_⟩
  have h3 := congrArg (fun x => S.rootDatum.toLinearMap x (S.rootDatum.coroot i)) hn
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply,
    mul_eq_zero] at h3
  exact h3.resolve_right fun h => by simp [h] at h2

include hV hdet in
/-- Every value of the weight is taken at a point of the torus. -/
theorem exists_character (a : kˣ) : ∃ t : Multiplicative X →* k, t (ofAdd (V.χ 0)) = a := by
  obtain ⟨i⟩ := nonempty_roots_slTwo S
  obtain ⟨-, -, -, hinf⟩ := exists_zsmul_eq_root hV hdet i
  let e : ℤ ≃+ X := AddEquiv.ofBijective (zmultiplesHom X (V.χ 0))
    ⟨(injective_iff_map_eq_zero _).2 hinf, exists_zsmul_eq S.torus_surjective hV hdet⟩
  have he : e.symm (V.χ 0) = 1 := e.symm_apply_eq.2 (one_zsmul _).symm
  refine ⟨(Units.coeHom k).comp ((zpowersHom kˣ a).comp
    (AddMonoidHom.toMultiplicative e.symm.toAddMonoidHom)), ?_⟩
  show ((a ^ (e.symm (V.χ 0)) : kˣ) : k) = a
  rw [he, zpow_one]

omit [IsAlgClosed k] in
include hdet in
/-- The matrix of a point of the torus. -/
theorem mat_torusPoint_eq (t : Multiplicative X →* k) {a : kˣ} (ha : t (ofAdd (V.χ 0)) = a) :
    V.mat (torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t) =
      !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] := by
  have h1 : t (ofAdd (V.χ 1)) = ((a⁻¹ : kˣ) : k) := by
    refine (Units.eq_inv_of_mul_eq_one_right ?_)
    rw [← ha, ← map_mul, ← ofAdd_add, weight_one_eq_neg hdet, neg_add_cancel, ofAdd_zero, map_one]
  rw [V.mat_torusPoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, h1]

include hV hdet in
/-- The points of the torus are the diagonal matrices of determinant one. -/
theorem exists_torusPoint_eq_iff (g : Points k (Coord k) k) :
    (∃ t, torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t = g) ↔
      ∃ a : kˣ, V.mat g = !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] := by
  constructor
  · rintro ⟨t, rfl⟩
    have h : IsUnit (t (ofAdd (V.χ 0))) := (Group.isUnit (ofAdd (V.χ 0))).map t
    exact ⟨h.unit, mat_torusPoint_eq hdet t rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨t, ht⟩ := exists_character hV hdet a
    exact ⟨t, V.ext_mat ((mat_torusPoint_eq hdet t ht).trans ha.symm)⟩

/-- Polynomials that agree off zero agree at zero. -/
theorem eval_zero_eq_of_forall_ne {p q : Polynomial k}
    (h : ∀ a : k, a ≠ 0 → p.eval a = q.eval a) : p.eval 0 = q.eval 0 := by
  rw [Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton (0 : k)).infinite_compl.mono fun a ha => h a ha)]

include hV hdet in
/-- The root subgroup of a root that is a positive multiple of the first weight consists of the
upper unitriangular matrices. -/
theorem exists_rootPoint_eq_iff {i : ι} {m : ℤ} (hm : m • V.χ 0 = S.rootDatum.root i)
    (hpos : 0 < m) {u : Coord k →ₐ[k] Polynomial k}
    (hu : IsRootHom (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) (S.rootDatum.root i) u)
    (g : Points k (Coord k) k) :
    (∃ x : k, rootPoint u x = g) ↔ ∃ c : k, V.mat g = !![1, c; 0, 1] := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hn : 0 < n := by exact_mod_cast hpos
  let p : Fin 2 → Fin 2 → Polynomial k := fun i j => u (V.c i j)
  have hp : ∀ x : k, V.mat (rootPoint u x) = Matrix.of fun i j => (p i j).eval x := fun x => rfl
  have hconj : ∀ a : k, a ≠ 0 → V.mat (rootPoint u (a ^ n)) =
      !![(p 0 0).eval 1, a ^ 2 * (p 0 1).eval 1; a⁻¹ ^ 2 * (p 1 0).eval 1, (p 1 1).eval 1] := by
    intro a ha
    obtain ⟨t, ht⟩ := exists_character hV hdet (Units.mk0 a ha)
    have htα : t (ofAdd (S.rootDatum.root i)) = a ^ n := by
      rw [← hm, natCast_zsmul, ofAdd_nsmul, map_pow, ht, Units.val_mk0]
    have h := hu.conj_rootPoint t (1 : k)
    rw [mul_inv_eq_iff_eq_mul, htα, mul_one] at h
    have h' := congrArg V.mat h
    rw [V.mat_mul, V.mat_mul, mat_torusPoint_eq hdet t ht, hp 1, ← Matrix.ext_iff] at h'
    have h00 := h' 0 0
    have h01 := h' 0 1
    have h10 := h' 1 0
    have h11 := h' 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, Units.val_mk0, Units.val_inv_eq_inv_val, zero_mul, mul_zero, add_zero, zero_add,
      cons_val_fin_one] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j
    · show V.mat _ 0 0 = (p 0 0).eval 1
      field_simp at h00
      exact h00.symm
    · show V.mat _ 0 1 = a ^ 2 * (p 0 1).eval 1
      field_simp at h01
      exact h01.symm
    · show V.mat _ 1 0 = a⁻¹ ^ 2 * (p 1 0).eval 1
      field_simp at h10 ⊢
      exact h10.symm
    · show V.mat _ 1 1 = (p 1 1).eval 1
      field_simp at h11
      exact h11.symm
  have h0 : ∀ i j, (p i j).eval 0 = (1 : Matrix (Fin 2) (Fin 2) k) i j := fun i j => by
    rw [← V.mat_one (R := k), ← hu.rootPoint_zero (R := k), hp]
    rfl
  have hij : ∀ a : k, a ≠ 0 → ∀ i j, (p i j).eval (a ^ n) =
      !![(p 0 0).eval 1, a ^ 2 * (p 0 1).eval 1; a⁻¹ ^ 2 * (p 1 0).eval 1, (p 1 1).eval 1] i j :=
    fun a ha i j => by rw [← hconj a ha, hp]; rfl
  have h00 : (p 0 0).eval 1 = 1 := by
    have := eval_zero_eq_of_forall_ne (p := (p 0 0).comp (.X ^ n)) (q := .C ((p 0 0).eval 1))
      fun a ha => by simpa using hij a ha 0 0
    simpa [hn.ne', h0] using this.symm
  have h11 : (p 1 1).eval 1 = 1 := by
    have := eval_zero_eq_of_forall_ne (p := (p 1 1).comp (.X ^ n)) (q := .C ((p 1 1).eval 1))
      fun a ha => by simpa using hij a ha 1 1
    simpa [hn.ne', h0] using this.symm
  have h10 : (p 1 0).eval 1 = 0 := by
    have := eval_zero_eq_of_forall_ne (p := .X ^ 2 * (p 1 0).comp (.X ^ n))
      (q := .C ((p 1 0).eval 1)) fun a ha => by
        have := hij a ha 1 0
        simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at this
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_C, this]
        field_simp
    simpa using this.symm
  have hmat : ∀ a : k, V.mat (rootPoint u (a ^ n)) = !![1, a ^ 2 * (p 0 1).eval 1; 0, 1] := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_pow hn.ne', hu.rootPoint_zero, V.mat_one]
      simp [Matrix.one_fin_two]
    · rw [hconj a ha, h00, h11, h10, mul_zero]
  have h01 : (p 0 1).eval 1 ≠ 0 := fun h => by
    have h1 : V.mat (rootPoint u (1 : k)) = V.mat (rootPoint u 0) := by
      have e1 := hmat 1
      have e0 := hmat 0
      rw [one_pow, h, mul_zero] at e1
      rw [zero_pow hn.ne', h, mul_zero] at e0
      exact e1.trans e0.symm
    obtain ⟨z, hz⟩ := hu.1 Polynomial.X
    have h2 := congrArg (fun g => Points.toAlgHom g z) (V.ext_mat h1)
    simp only [rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, hz,
      Polynomial.aeval_X] at h2
    exact one_ne_zero h2
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hn
    exact ⟨_, hmat a⟩
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c / (p 0 1).eval 1) two_pos
    refine ⟨a ^ n, V.ext_mat ?_⟩
    rw [hmat, hc, ha, div_mul_cancel₀ _ h01]

/-- For a base of the roots of a splitting of `SL₂` there is a basis of weight vectors, with a
change of basis of determinant one, such that each positive root is a positive multiple of the first
weight. -/
theorem exists_weightRep_pos (b : S.rootDatum.Base) :
    ∃ (V : WeightRep S.torus 2) (h : Points k (Coord k) k),
      Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => V.c p.1 p.2) = ⊤ ∧
        (Matrix.of V.c).det = 1 ∧
          (∀ g : Points k (Coord k) k, V.mat g = ptMat k (h⁻¹ * g * h)) ∧
            ∀ i, b.IsPos i → ∃ m : ℤ, 0 < m ∧ m • V.χ 0 = S.rootDatum.root i := by
  obtain ⟨V, h, hV, hdet, hmat⟩ := exists_slTwo_weightRep S.torus
  by_cases hpos : ∀ i, b.IsPos i → ∃ m : ℤ, 0 < m ∧ m • V.χ 0 = S.rootDatum.root i
  · exact ⟨V, h, hV, hdet, hmat, hpos⟩
  push Not at hpos
  obtain ⟨i, hi, hneg⟩ := hpos
  obtain ⟨m, hm0, hm, -⟩ := exists_zsmul_eq_root hV hdet i
  have hmneg : m < 0 := lt_of_le_of_ne (not_lt.1 fun h => hneg m h hm) hm0
  let w : SpecialLinearGroup (Fin 2) k := ⟨!![0, -1; 1, 0], by simp⟩
  refine ⟨swapWeights V, h * toHom k k w, adjoin_swapWeights hV, (det_swapWeights V).trans hdet,
    fun g => ?_, fun j hj => ?_⟩
  · have e : ptMat k ((h * toHom k k w)⁻¹ * g * (h * toHom k k w)) =
        !![0, 1; -1, 0] * ptMat k (h⁻¹ * g * h) * !![0, -1; 1, 0] := by
      have hw : (w⁻¹).1 = !![0, 1; -1, 0] := by
        rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
        simp [w]
      rw [← hw, show (h * toHom k k w)⁻¹ * g * (h * toHom k k w) =
        toHom k k w⁻¹ * (h⁻¹ * g * h) * toHom k k w by rw [map_inv]; group, map_mul, map_mul,
        ptMat_toHom, ptMat_toHom]
    rw [mat_swapWeights, hmat, e]
    generalize ptMat k (h⁻¹ * g * h) = M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  · obtain ⟨l, hl0, hl, -⟩ := exists_zsmul_eq_root hV hdet j
    refine ⟨-l, ?_, ?_⟩
    · have := mul_height_eq_of_smul_root_eq b (i := i) (j := j) (m := l) (n := m) (by
        rw [← hm, ← hl, smul_smul, smul_smul, mul_comm])
      have hi' : 0 < b.height i := hi
      have hj' : 0 < b.height j := hj
      by_contra hl'
      have h1 : 0 ≤ l * b.height i := mul_nonneg (by omega) hi'.le
      have h2 : m * b.height j < 0 := mul_neg_of_neg_of_pos hmneg hj'
      omega
    · rw [← hl]
      show -l • V.χ 1 = _
      rw [weight_one_eq_neg hdet, neg_smul_neg]

/-- **The splittings of `SL₂` are conjugate.** Over an algebraically closed field, for every
splitting of `SL₂` and every base of its roots there is a point `h` such that conjugation by `h`
takes the diagonal matrices to the torus and the upper unitriangular matrices to the root subgroup
of each positive root. -/
theorem exists_conj (b : S.rootDatum.Base) :
    ∃ h : Points k (Coord k) k,
      (∀ g, (∃ t, torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t = g) ↔
        ∃ a : kˣ, ptMat k (h⁻¹ * g * h) = !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)]) ∧
      (∃ i, b.IsPos i) ∧
      ∀ i, b.IsPos i → ∀ u : Coord k →ₐ[k] Polynomial k,
        IsRootHom (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) (S.rootDatum.root i) u →
          ∀ g, (∃ x : k, rootPoint u x = g) ↔ ∃ c : k, ptMat k (h⁻¹ * g * h) = !![1, c; 0, 1] := by
  obtain ⟨V, h, hV, hdet, hmat, hpos⟩ := exists_weightRep_pos (S := S) b
  refine ⟨h, ?_⟩
  simp only [← hmat]
  refine ⟨exists_torusPoint_eq_iff hV hdet, ?_, fun i hi u hu g => ?_⟩
  · obtain ⟨i⟩ := nonempty_roots_slTwo S
    let := S.rootDatum.indexNeg
    exact (RootPairing.Base.IsPos.or_neg b i).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  · obtain ⟨m, hm0, hm⟩ := hpos i hi
    exact exists_rootPoint_eq_iff hV hdet hm hm0 hu g

end

end ComplementaryLemmas.SLTwoSplitting
