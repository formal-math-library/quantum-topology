import Canon.Algebra.Lie.SLTwoTriple.Principal
import Mathlib.Algebra.Lie.SerreConstruction

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PrincipalSanity

section Serre

variable (R : Type*) [CommRing R] {B : Type*} [DecidableEq B] (CM : Matrix B B ℤ)

/-- The quotient map `FreeLieAlgebra R X → Matrix.ToLieAlgebra R CM`. -/
abbrev mkT (x : FreeLieAlgebra R (CartanMatrix.Generators B)) : Matrix.ToLieAlgebra R CM :=
  LieSubmodule.Quotient.mk x

/-- The quotient map commutes with iterated brackets. -/
lemma mkT_ad_pow (x y : FreeLieAlgebra R (CartanMatrix.Generators B)) (n : ℕ) :
    (ad R (Matrix.ToLieAlgebra R CM) (mkT R CM x) ^ n) (mkT R CM y) =
      mkT R CM ((ad R _ x ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, ad_apply, ad_apply]
    exact (LieSubmodule.Quotient.mk_bracket ..).symm

/-- Agreement with Mathlib: the generators `E_i, F_i` of the Serre presentation
`Matrix.ToLieAlgebra R A` satisfy `SatisfiesSerreRelations R A`, for every integer matrix `A`.
Catalogue: rt-def-serre-relations. -/
theorem serreRelations_toLieAlgebra :
    SatisfiesSerreRelations R CM
      (fun i => mkT R CM (FreeLieAlgebra.of R (CartanMatrix.Generators.E i)))
      (fun i => mkT R CM (FreeLieAlgebra.of R (CartanMatrix.Generators.F i))) := by
  intro i j _
  refine ⟨?_, ?_⟩
  · rw [mkT_ad_pow, pow_succ, Module.End.mul_apply, ad_apply]
    exact (LieSubmodule.Quotient.mk_eq_zero').mpr
      (LieSubmodule.subset_lieSpan (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
  · rw [mkT_ad_pow, pow_succ, Module.End.mul_apply, ad_apply]
    exact (LieSubmodule.Quotient.mk_eq_zero').mpr
      (LieSubmodule.subset_lieSpan (Or.inr ⟨(i, j), rfl⟩))

end Serre

/-- `𝔤𝔩₃(ℚ)`. -/
abbrev Gl3 : Type := Matrix (Fin 3) (Fin 3) ℚ

/-- `E₁₂`. -/ def e12 : Gl3 := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
/-- `E₂₃`. -/ def e23 : Gl3 := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
/-- `E₁₃`. -/ def e13 : Gl3 := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
/-- `E₂₁`. -/ def e21 : Gl3 := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
/-- `E₃₂`. -/ def e32 : Gl3 := !![0, 0, 0; 0, 0, 0; 0, 1, 0]
/-- `E₃₁`. -/ def e31 : Gl3 := !![0, 0, 0; 0, 0, 0; 1, 0, 0]

/-- The Cartan matrix of `A₂`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The Chevalley generators `e₁ = E₁₂, e₂ = E₂₃` of `𝔰𝔩₃ ⊂ 𝔤𝔩₃`. -/
def eSl3 : Fin 2 → Gl3 := ![e12, e23]

/-- The Chevalley generators `f₁ = E₂₁, f₂ = E₃₂` of `𝔰𝔩₃ ⊂ 𝔤𝔩₃`. -/
def fSl3 : Fin 2 → Gl3 := ![e21, e32]

lemma lie_e12_e23 : ⁅e12, e23⁆ = e13 := by
  rw [LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> simp [e12, e23, e13]

lemma lie_e23_e12 : ⁅e23, e12⁆ = -e13 := by rw [← lie_skew, lie_e12_e23]

lemma lie_e12_e13 : ⁅e12, e13⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> simp [e12, e13]

lemma lie_e23_e13 : ⁅e23, e13⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> simp [e23, e13]

lemma lie_e21_e32 : ⁅e21, e32⁆ = -e31 := by
  rw [LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> simp [e21, e32, e31]

lemma lie_e32_e21 : ⁅e32, e21⁆ = e31 := by rw [← lie_skew, lie_e21_e32, neg_neg]

lemma lie_e21_e31 : ⁅e21, e31⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> simp [e21, e31]

lemma lie_e32_e31 : ⁅e32, e31⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> simp [e32, e31]

/-- The Chevalley generators of `𝔰𝔩₃` satisfy the Serre relations for the Cartan matrix of
`A₂`: `(ad e₁)² e₂ = 0`, `(ad e₂)² e₁ = 0`, and likewise for `f`.
Catalogue: rt-def-serre-relations. -/
theorem serreRelations_sl3 : SatisfiesSerreRelations ℚ cartanA2 eSl3 fSl3 := by
  intro i j hij
  have hexp : (-cartanA2 i j).toNat + 1 = 2 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  rw [hexp, pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ad_apply, ad_apply,
    ad_apply, ad_apply]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [eSl3, fSl3, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [lie_e12_e23, lie_e12_e13, lie_e21_e32, lie_neg, lie_e21_e31, neg_zero]
    exact ⟨rfl, rfl⟩
  · simp only [eSl3, fSl3, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [lie_e23_e12, lie_neg, lie_e23_e13, neg_zero, lie_e32_e21, lie_e32_e31]
    exact ⟨rfl, rfl⟩
  · exact absurd rfl hij

/-- Non-instance: for the zero matrix the Serre exponent is `1`, and `⁅e₁, e₂⁆ = E₁₃ ≠ 0`, so the
generators of `𝔰𝔩₃` do not satisfy the Serre relations of `0`.
Catalogue: rt-def-serre-relations. -/
theorem not_serreRelations_sl3_zero : ¬ SatisfiesSerreRelations ℚ 0 eSl3 fSl3 := by
  intro h
  have h1 := (h 0 1 (by decide)).1
  rw [Matrix.zero_apply, neg_zero, Int.toNat_zero, zero_add, pow_one, ad_apply] at h1
  have h2 : e13 0 2 = 0 := by
    simpa [eSl3, lie_e12_e23] using congrFun (congrFun h1 0) 2
  simp [e13] at h2

section SerreBasis

variable {ι K L : Type*} [Fintype ι] [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- `⁅h_i, e_j⁆ = a • e_j` determines the integer `a`: it is Frenkel's `a_ij = b.A j i`. -/
lemma eq_A_of_lie_h_e [CharZero K] {i j : ι} {a : ℤ} (ha : ⁅b.h i, b.e j⁆ = a • b.e j) :
    a = b.A j i := by
  rw [b.lie_h_e j i, ← sub_eq_zero, ← sub_smul, ← Int.cast_smul_eq_zsmul K] at ha
  have := (smul_eq_zero.mp ha).resolve_right (b.sl2 j).e_ne_zero
  exact (sub_eq_zero.mp (Int.cast_eq_zero.mp this)).symm

/-- Characterisation (the exponent read off the bracket): `b.SerreRelations` says that for `i ≠ j`
and `⁅h_i, e_j⁆ = a_ij e_j`, `(ad e_i)^{1 - a_ij} e_j = 0` and `(ad f_i)^{1 - a_ij} f_j = 0`.
So the matrix of `b.SerreRelations` is `a_ij = b.A j i`, the transpose of `b.A`.
Catalogue: rt-def-serre-relations. -/
theorem serreRelations_iff [CharZero K] : b.SerreRelations ↔
    ∀ i j, i ≠ j → ∀ a : ℤ, ⁅b.h i, b.e j⁆ = a • b.e j →
      (ad K L (b.e i) ^ ((-a).toNat + 1)) (b.e j) = 0 ∧
        (ad K L (b.f i) ^ ((-a).toNat + 1)) (b.f j) = 0 := by
  refine ⟨fun h i j hij a ha => ?_, fun h i j hij => h i j hij _ (b.lie_h_e j i)⟩
  rw [eq_A_of_lie_h_e b ha]
  exact h i j hij

/-- Theorem (Frenkel §A.3): Chevalley generators of a finite-dimensional Lie algebra over a field
of characteristic zero satisfy the Serre relations. For `i ≠ j`, `e_j` is a lowest weight vector of
weight `a_ij = b.A j i` for the `sl₂`-triple `(h_i, e_i, f_i)`, and `f_j` a highest weight vector
of weight `-a_ij`, so `a_ij ≤ 0` and `(ad e_i)^{1 - a_ij} e_j = 0 = (ad f_i)^{1 - a_ij} f_j`.
Catalogue: rt-def-serre-relations. -/
theorem serreRelations_of_finite [CharZero K] [Module.Finite K L] : b.SerreRelations := by
  intro i j hij
  have hfe : ⁅b.f i, b.e j⁆ = 0 := by rw [← lie_skew, b.lie_e_f_ne j i hij.symm, neg_zero]
  have Pe : (b.sl2 i).symm.HasPrimitiveVectorWith (b.e j) ((-b.A j i : ℤ) : K) :=
    { ne_zero := (b.sl2 j).e_ne_zero
      lie_h := by rw [neg_lie, b.lie_h_e, Int.cast_neg, neg_smul, Int.cast_smul_eq_zsmul]
      lie_e := hfe }
  have Pf : (b.sl2 i).HasPrimitiveVectorWith (b.f j) ((-b.A j i : ℤ) : K) :=
    { ne_zero := (b.sl2 j).f_ne_zero
      lie_h := by rw [b.lie_h_f, Int.cast_neg, neg_smul, neg_smul, Int.cast_smul_eq_zsmul]
      lie_e := b.lie_e_f_ne i j hij }
  obtain ⟨n, hn⟩ := Pe.exists_nat
  have hn' : (-b.A j i).toNat = n := by
    have : -b.A j i = n := by exact_mod_cast hn
    rw [this, Int.toNat_natCast]
  simp only [Matrix.transpose_apply, hn']
  exact ⟨Pe.pow_toEnd_f_eq_zero_of_eq_nat hn, Pf.pow_toEnd_f_eq_zero_of_eq_nat hn⟩

end SerreBasis

/-- `𝔰𝔩₂(ℚ)`. -/
abbrev Sl2 : Type := sl (Fin 2) ℚ

/-- `e = E₁₂`. -/ def sE : Sl2 := single 0 1 zero_ne_one 1
/-- `f = E₂₁`. -/ def sF : Sl2 := single 1 0 one_ne_zero 1
/-- `h = diag(1, -1)`. -/ def sH : Sl2 := singleSubSingle 0 1 1

lemma bracket_val (x y : Sl2) : (⁅x, y⁆ : Sl2).val = x.val * y.val - y.val * x.val := rfl

lemma lie_sH_sE : ⁅sH, sE⁆ = 2 • sE := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;>
    norm_num [sH, sE, Matrix.mul_apply, Matrix.single]

lemma lie_sH_sF : ⁅sH, sF⁆ = -(2 • sF) := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;>
    norm_num [sH, sF, Matrix.mul_apply, Matrix.single]

lemma lie_sE_sF : ⁅sE, sF⁆ = sH := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;>
    simp [sH, sE, sF, Matrix.mul_apply, Matrix.single]

lemma sH_ne_zero : sH ≠ 0 := fun h => by
  have := congrArg (fun x : Sl2 => x.val 0 0) h
  simp [sH, Matrix.single] at this

lemma sE_ne_zero : sE ≠ 0 := fun h => by
  have := congrArg (fun x : Sl2 => x.val 0 1) h
  simp [sE, Matrix.single] at this

lemma sE_ne_sF : sE ≠ sF := fun h => by
  have := congrArg (fun x : Sl2 => x.val 0 1) h
  simp [sE, sF, Matrix.single] at this

/-- The Cartan subalgebra `ℚ h` of `𝔰𝔩₂(ℚ)`. -/
abbrev cartanSl2 : LieSubalgebra ℚ Sl2 := LieSubalgebra.lieSpan ℚ Sl2 (Set.range fun _ : Unit => sH)

/-- The Chevalley generators `(h, e, f)` of `𝔰𝔩₂(ℚ)`, Cartan matrix `(2)`. -/
def sl2Basis : LieAlgebra.Basis Unit cartanSl2 where
  A := Matrix.of fun _ _ => 2
  h _ := sH
  e _ := sE
  f _ := sF
  cartan_eq_lieSpan := rfl
  span_ef := by
    refine eq_top_iff.mpr fun x _ => ?_
    have htr : x.val 0 0 + x.val 1 1 = 0 := by
      rw [← Matrix.trace_fin_two]; exact x.2
    have htr' : x.val 1 1 = -x.val 0 0 := by linarith
    have hx : x = x.val 0 1 • sE + x.val 1 0 • sF + x.val 0 0 • ⁅sE, sF⁆ := by
      rw [lie_sE_sF]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [sH, sE, sF, Matrix.single, htr']
    rw [hx]
    have hE : sE ∈ LieSubalgebra.lieSpan ℚ Sl2
        (Set.range (fun _ : Unit => sE) ∪ Set.range fun _ : Unit => sF) :=
      LieSubalgebra.subset_lieSpan (Or.inl ⟨(), rfl⟩)
    have hF : sF ∈ LieSubalgebra.lieSpan ℚ Sl2
        (Set.range (fun _ : Unit => sE) ∪ Set.range fun _ : Unit => sF) :=
      LieSubalgebra.subset_lieSpan (Or.inr ⟨(), rfl⟩)
    exact add_mem (add_mem (LieSubalgebra.smul_mem _ _ hE) (LieSubalgebra.smul_mem _ _ hF))
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _ hE hF))
  linInd := linearIndependent_unique_iff.mpr sH_ne_zero
  nondegen := Matrix.nondegenerate_iff_det_ne_zero.mpr (by rw [Matrix.det_unique]; simp)
  sl2 _ := ⟨sH_ne_zero, lie_sE_sF, lie_sH_sE, lie_sH_sF⟩
  lie_h_h _ _ := lie_self _
  lie_h_e _ _ := by rw [Matrix.of_apply, two_zsmul, ← two_nsmul]; exact lie_sH_sE
  lie_h_f _ _ := by rw [Matrix.of_apply, neg_smul, two_zsmul, ← two_nsmul]; exact lie_sH_sF
  lie_e_f_ne i j h := absurd (Subsingleton.elim i j) h

instance : Unique {x : Unit // x ∈ (Finset.univ : Finset Unit)} :=
  ⟨⟨⟨(), Finset.mem_univ _⟩⟩, fun _ => Subtype.ext rfl⟩

/-- Test (Frenkel §4.2.4 for `n = 2`): `2ρ̌ = diag(n-1, …, 1-n) = diag(1, -1) = h`.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem twoRhoCheck_sl2 : sl2Basis.twoRhoCheck = sH := by
  have hM : (((sl2Basis.A.submatrix (↑) (↑) :
      Matrix {x : Unit // x ∈ (Finset.univ : Finset Unit)}
        {x : Unit // x ∈ (Finset.univ : Finset Unit)} ℤ).map (Int.cast : ℤ → ℚ)))⁻¹ =
      Matrix.of fun _ _ => (1 / 2 : ℚ) := by
    apply Matrix.inv_eq_left_inv
    ext a b
    obtain rfl := Subsingleton.elim a b
    simp [Matrix.mul_apply, sl2Basis]
  simp only [Basis.twoRhoCheck, Basis.twoRhoCheckOn, hM]
  simp [Matrix.mulVec, dotProduct, sl2Basis]

/-- Test (Frenkel §4.2.4 for `n = 2`): `p₋₁ = Σ E_{i+1,i} = f`.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem principalNilpotent_sl2 : sl2Basis.principalNilpotent = sF := by
  simp [Basis.principalNilpotent, sl2Basis]

/-- Test (Frenkel §4.2.4 for `n = 2`): `p₁ = Σ i(n-i) E_{i,i+1} = e` completes the principal
triple.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem isPrincipalSl2Triple_sl2 : sl2Basis.IsPrincipalSl2Triple sE := by
  rw [Basis.IsPrincipalSl2Triple, twoRhoCheck_sl2, principalNilpotent_sl2]
  exact ⟨LieSubalgebra.subset_lieSpan ⟨(), rfl⟩, lie_sH_sE, lie_sH_sF, lie_sE_sF⟩

/-- Non-instance (uniqueness of `p₁`): `2e` does not complete the principal triple of `𝔰𝔩₂`,
since `⁅2e, f⁆ = 2h ≠ h`.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem not_isPrincipalSl2Triple_two_smul : ¬ sl2Basis.IsPrincipalSl2Triple (2 • sE) := by
  rintro ⟨-, -, -, h⟩
  rw [twoRhoCheck_sl2, principalNilpotent_sl2, nsmul_lie, lie_sE_sF, two_nsmul] at h
  exact sH_ne_zero (by simpa using h)

/-- The principal `sl₂` of `𝔰𝔩₂` is all of `𝔰𝔩₂`.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem principalSl2_sl2 : sl2Basis.principalSl2 = ⊤ := by
  rw [eq_top_iff, ← sl2Basis.span_ef, LieSubalgebra.lieSpan_le]
  rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩)
  · exact LieSubalgebra.subset_lieSpan (Or.inr isPrincipalSl2Triple_sl2)
  · exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inl principalNilpotent_sl2.symm))

section TwoRhoCheck

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- Characterisation: `⁅2ρ̌_J, e_j⁆ = 2 e_j` for `j ∈ J`, when `A_J` is invertible over `K`. With
`⁅h_k, e_j⁆ = b.A j k • e_j` this needs `c = A_J⁻¹ (2, …, 2)`, not `(A_Jᵀ)⁻¹ (2, …, 2)`.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem lie_twoRhoCheckOn_e (J : Finset ι) {j : ι} (hj : j ∈ J)
    (hdet : ((b.A.submatrix (↑) (↑) : Matrix J J ℤ).map (Int.cast : ℤ → K)).det ≠ 0) :
    ⁅b.twoRhoCheckOn J, b.e j⁆ = (2 : K) • b.e j := by
  set M := (b.A.submatrix (↑) (↑) : Matrix J J ℤ).map (Int.cast : ℤ → K) with hM
  have h2 : M.mulVec (M⁻¹.mulVec fun _ => (2 : K)) = fun _ => 2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hj2 := congrFun h2 ⟨j, hj⟩
  simp only [Basis.twoRhoCheckOn, ← hM, sum_lie, smul_lie, b.lie_h_e, ← Int.cast_smul_eq_zsmul K,
    smul_smul, ← Finset.sum_smul]
  congr 1
  exact Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) hj2

end TwoRhoCheck

section PrincipalSpan

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- Characterisation (the principal `sl₂` is three-dimensional, not all of `𝔤`): when `p₁` is the
unique principal element, `b.principalSl2` is the linear span of `{p₋₁, 2ρ̌, p₁}`, since the span of
an `sl₂`-triple is closed under the bracket.
Catalogue: rt-con-principal-sl2-subalgebra. -/
theorem principalSl2_eq_span {p : L} (hp : b.IsPrincipalSl2Triple p)
    (hu : ∀ q, b.IsPrincipalSl2Triple q → q = p) :
    b.principalSl2.toSubmodule = Submodule.span K {b.principalNilpotent, b.twoRhoCheck, p} := by
  obtain ⟨hpn, hhp, hhf, hpf⟩ := hp
  set S : Set L := {b.principalNilpotent, b.twoRhoCheck, p}
  have mf : b.principalNilpotent ∈ Submodule.span K S := Submodule.subset_span (Or.inl rfl)
  have mh : b.twoRhoCheck ∈ Submodule.span K S := Submodule.subset_span (Or.inr (Or.inl rfl))
  have mp : p ∈ Submodule.span K S := Submodule.subset_span (Or.inr (Or.inr rfl))
  have key : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ Submodule.span K S := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    · rw [lie_self]; exact zero_mem _
    · rw [← lie_skew, hhf, neg_neg]; exact nsmul_mem mf 2
    · rw [← lie_skew, hpf]; exact neg_mem mh
    · rw [hhf]; exact neg_mem (nsmul_mem mf 2)
    · rw [lie_self]; exact zero_mem _
    · rw [hhp]; exact nsmul_mem mp 2
    · rw [hpf]; exact mh
    · rw [← lie_skew, hhp]; exact neg_mem (nsmul_mem mp 2)
    · rw [lie_self]; exact zero_mem _
  let B : L →ₗ[K] L →ₗ[K] L :=
    LinearMap.mk₂ K (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  let T : LieSubalgebra K L :=
    { Submodule.span K S with
      lie_mem' := fun {x y} hx hy => by
        have hle : Submodule.span K (Set.image2 (fun x y => B x y) S S) ≤ Submodule.span K S :=
          Submodule.span_le.mpr fun _ ⟨x, hx, y, hy, hxy⟩ => hxy ▸ key x hx y hy
        exact hle (Submodule.map₂_span_span K B S S ▸ Submodule.apply_mem_map₂ B hx hy) }
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have : b.principalSl2 ≤ T := by
      refine LieSubalgebra.lieSpan_le.mpr ?_
      rintro x ((rfl | rfl) | hx)
      · exact mf
      · exact mh
      · rw [hu x hx]; exact mp
    exact this
  · rintro x (rfl | rfl | rfl)
    · exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inl rfl))
    · exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inr rfl))
    · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨hpn, hhp, hhf, hpf⟩)

end PrincipalSpan

/-- For `J` all simple roots of `𝔰𝔩₂`, the identity `sl₂ → 𝔰𝔩₂` is the pinned `sl₂`.
Catalogue: rt-def-pinned-sl2-associated-levi-l. -/
theorem isPinnedSl2_id : sl2Basis.IsPinnedSl2 Finset.univ (LieHom.id : Sl2 →ₗ⁅ℚ⁆ Sl2) := by
  refine ⟨?_, twoRhoCheck_sl2.symm⟩
  simp [sl2Basis, sE]

/-- Non-instance: for the empty Levi (`J = ∅`) the identity is not pinned, as `e ≠ 0`.
Catalogue: rt-def-pinned-sl2-associated-levi-l. -/
theorem not_isPinnedSl2_id_empty : ¬ sl2Basis.IsPinnedSl2 ∅ (LieHom.id : Sl2 →ₗ⁅ℚ⁆ Sl2) := by
  rintro ⟨h, -⟩
  exact sE_ne_zero (by simpa [sE] using h)

section PinnedEmpty

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- Degenerate value: `φ = 0` is the pinned `sl₂` of the empty Levi (`J = ∅`, `2ρ̌_∅ = 0`).
Catalogue: rt-def-pinned-sl2-associated-levi-l. -/
theorem isPinnedSl2_empty_zero : b.IsPinnedSl2 ∅ 0 := by
  have : IsEmpty {x // x ∈ (∅ : Finset ι)} := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
  refine ⟨by simp, ?_⟩
  simp [Basis.twoRhoCheckOn]

end PinnedEmpty

section Pinning

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L]
  [LieAlgebra K L] {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

omit [CharZero K] in
/-- `κ(2 e_j, f_i) = κ(h_j, ⁅e_j, f_i⁆)` by invariance of the Killing form. -/
lemma two_killing_e_f (i j : ι) :
    (2 : K) * killingForm K L (b.e j) (b.f i) = killingForm K L (b.h j) ⁅b.e j, b.f i⁆ := by
  have h1 : killingForm K L ⁅b.h j, b.e j⁆ (b.f i) = killingForm K L (b.h j) ⁅b.e j, b.f i⁆ :=
    LieModule.traceForm_apply_lie_apply K L L _ _ _
  rw [(b.sl2 j).lie_h_e_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h1
  exact_mod_cast h1

/-- Degenerate value: the pinning nilpotent `f ∈ 𝔤*` vanishes on the Cartan subalgebra: each `f_α`
lies in `(𝔤*)_{-α}`, `α ≠ 0`, which kills `𝔥 = 𝔤_0`.
Catalogue: rt-not-principal-nilpotent-element-determined-pinning. -/
theorem pinningNilpotent_h (k : ι) : b.pinningNilpotent (b.h k) = 0 := by
  simp only [Basis.pinningNilpotent, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : killingForm K L ⁅b.f i, b.h i⁆ (b.h k) = killingForm K L (b.f i) ⁅b.h i, b.h k⁆ :=
    LieModule.traceForm_apply_lie_apply K L L _ _ _
  rw [← lie_skew, (b.sl2 i).lie_h_f_nsmul, neg_neg, map_nsmul, LinearMap.smul_apply,
    nsmul_eq_mul, b.lie_h_h, map_zero] at h1
  have h2 : killingForm K L (b.f i) (b.h k) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (by norm_num)
    · exact h
  rw [h2, mul_zero]

/-- Characterisation, easiest instance: `f` is the dual basis of the `e_j`, `f(e_j) = 1`, as soon as
`κ(h_j, h_j) ≠ 0` (true for a semisimple Lie algebra in characteristic zero).
Catalogue: rt-not-principal-nilpotent-element-determined-pinning. -/
theorem pinningNilpotent_e (j : ι) (hκ : killingForm K L (b.h j) (b.h j) ≠ 0) :
    b.pinningNilpotent (b.e j) = 1 := by
  have hcomm : ∀ i, killingForm K L (b.f i) (b.e j) = killingForm K L (b.e j) (b.f i) :=
    fun i => LieModule.traceForm_comm K L L _ _
  have hoff : ∀ i, i ≠ j → killingForm K L (b.e j) (b.f i) = 0 := fun i hij => by
    have := two_killing_e_f b i j
    rw [b.lie_e_f_ne j i hij.symm, map_zero] at this
    simpa using this
  have hdiag : killingForm K L (b.e j) (b.f j) ≠ 0 := fun h0 => hκ (by
    have := two_killing_e_f b j j
    rwa [h0, mul_zero, (b.sl2 j).lie_e_f, eq_comm] at this)
  simp only [Basis.pinningNilpotent, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hcomm]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [hoff i hij, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h)]
  exact inv_mul_cancel₀ hdiag

end Pinning

/-- `𝔤𝔩₂(ℚ)`. -/
abbrev Gl2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- `H = diag(1, -1)`. -/ def matH : Gl2 := !![1, 0; 0, -1]
/-- `E = E₁₂`. -/ def matE : Gl2 := !![0, 1; 0, 0]
/-- `F = E₂₁`. -/ def matF : Gl2 := !![0, 0; 1, 0]

/-- Test (`𝔰𝔩₂`, exponent `1`): the principal nilpotent `E` lies in `𝔞_2`, the degree
`2 m₁ = 2` part of `𝔞 = 𝔤(E)`.
Catalogue: rt-con-graded-abelian-lie-algebra. -/
theorem matE_mem_gradedCentralizer : matE ∈ gradedCentralizer ℚ matH matE 2 := by
  refine Submodule.mem_inf.mpr
    ⟨fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact lie_self _, ?_⟩
  rw [Module.End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket]
  ext a b; fin_cases a <;> fin_cases b <;> norm_num [matH, matE, Matrix.mul_apply, Fin.sum_univ_two]

/-- Degree zero: the centre (the identity of `𝔤𝔩₂`) lies in `𝔞_0`.
Catalogue: rt-con-graded-abelian-lie-algebra. -/
theorem one_mem_gradedCentralizer_zero : (1 : Gl2) ∈ gradedCentralizer ℚ matH matE 0 := by
  refine Submodule.mem_inf.mpr ⟨fun x hx => by
    rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self], ?_⟩
  rw [Module.End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket, mul_one,
    one_mul, sub_self, Int.cast_zero, zero_smul]

/-- Non-instance: `F` (weight `-2` for `ad H`) does not centralise `E`, so `F ∉ 𝔞_{-2}`.
Catalogue: rt-con-graded-abelian-lie-algebra. -/
theorem matF_not_mem_gradedCentralizer : matF ∉ gradedCentralizer ℚ matH matE (-2) := by
  rintro ⟨h, -⟩
  have h1 := congrFun (congrFun (h matE rfl) 0) 0
  rw [LieRing.of_associative_ring_bracket] at h1
  norm_num [matE, matF, Matrix.mul_apply, Fin.sum_univ_two] at h1

section DGOmega

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The differential `𝔤_Ω⁻¹ → 𝔤_Ω⁰` is `id_𝔤`: `d(ε ⊗ x) = 1 ⊗ x`.
Catalogue: rt-con-dg-lie-algebra-g. -/
theorem d_eps_tmul (x : L) : DGOmega.d R L (DualNumber.eps ⊗ₜ x) = 1 ⊗ₜ x := by
  simp [DGOmega.d, DualNumber.snd_eps]

/-- The differential vanishes on `𝔤_Ω⁰`: `d(1 ⊗ x) = 0`.
Catalogue: rt-con-dg-lie-algebra-g. -/
theorem d_one_tmul (x : L) : DGOmega.d R L ((1 : DualNumber R) ⊗ₜ x) = 0 := by
  simp [DGOmega.d]

/-- `𝔤_Ω⁻¹` is abelian: `⁅ε ⊗ x, ε ⊗ y⁆ = 0`.
Catalogue: rt-con-dg-lie-algebra-g. -/
theorem lie_eps_tmul_eps_tmul (x y : L) :
    ⁅(DualNumber.eps ⊗ₜ x : DGOmega R L), (DualNumber.eps ⊗ₜ y : DGOmega R L)⁆ = 0 := by
  rw [ExtendScalars.bracket_tmul, DualNumber.eps_mul_eps, zero_tmul]

/-- `ε ⊗ x` has degree `-1` and `1 ⊗ x` has degree `0`.
Catalogue: rt-con-dg-lie-algebra-g. -/
theorem mem_component (x : L) :
    (DualNumber.eps ⊗ₜ x : DGOmega R L) ∈ DGOmega.component R L (-1) ∧
      ((1 : DualNumber R) ⊗ₜ x : DGOmega R L) ∈ DGOmega.component R L 0 := by
  refine ⟨?_, ?_⟩
  · rw [DGOmega.component, if_neg (by decide), if_pos rfl]
    exact ⟨1 ⊗ₜ x, rfl⟩
  · rw [DGOmega.component, if_pos rfl]
    exact ⟨1 ⊗ₜ x, by simp⟩

/-- Characterisation: `𝔤_Ω = 𝔤_Ω⁰ ⊕ 𝔤_Ω⁻¹` is the internal direct sum of its components of degree
`0` and `-1`, which are disjoint and together span `𝔤_Ω`.
Catalogue: rt-con-dg-lie-algebra-g. -/
theorem isCompl_component :
    IsCompl (DGOmega.component R L 0) (DGOmega.component R L (-1)) := by
  let A := Algebra.linearMap R (DualNumber R)
  let I := TrivSqZeroExt.inrHom R R
  let P := A ∘ₗ (TrivSqZeroExt.fstHom R R R).toLinearMap
  have h0 : DGOmega.component R L 0 = LinearMap.range (A.rTensor L) := by
    rw [DGOmega.component, if_pos rfl]
  have h1 : DGOmega.component R L (-1) = LinearMap.range (I.rTensor L) := by
    rw [DGOmega.component, if_neg (by decide), if_pos rfl]
  have hPA : P ∘ₗ A = A :=
    LinearMap.ext fun r => TrivSqZeroExt.ext (by simp [P, A]) (by simp [P, A])
  have hPI : P ∘ₗ I = 0 :=
    LinearMap.ext fun r => TrivSqZeroExt.ext (by simp [P, I]) (by simp [P, I])
  have hid : P + I ∘ₗ TrivSqZeroExt.sndHom R R = LinearMap.id :=
    LinearMap.ext fun x => TrivSqZeroExt.ext (by simp [P, A, I]; rfl) (by simp [P, A, I]; rfl)
  rw [h0, h1]
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => ?_)⟩
  · rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
    have hu : P.rTensor L (A.rTensor L u) = A.rTensor L u := by
      rw [← LinearMap.rTensor_comp_apply, hPA]
    rw [← hu, ← hw, ← LinearMap.rTensor_comp_apply, hPI, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  · have hv : v = P.rTensor L v + (I ∘ₗ TrivSqZeroExt.sndHom R R).rTensor L v := by
      rw [← LinearMap.add_apply, ← LinearMap.rTensor_add, hid, LinearMap.rTensor_id,
        LinearMap.id_apply]
    rw [hv]
    exact Submodule.add_mem_sup ⟨_, (LinearMap.rTensor_comp_apply ..).symm⟩
      ⟨_, (LinearMap.rTensor_comp_apply ..).symm⟩

end DGOmega

end PrincipalSanity
