/-
Integrality of points of reductive groups over valuation rings.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.LanglandsSatake.Semisimple.ReductiveQuotient
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedBlocks
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Integral points of reductive groups

Let `G = Spec H` be a connected reductive group over an algebraically closed field of
characteristic zero, and `F` an extension with a valuation ring `𝒱` that contains the constants.
A point of `G` over `F` is a point over `𝒱` if its adjoint action is integral and the characters
of `G` have integral values at it.

The coordinate ring is spanned by the coefficients of simple comodules. The matrix of the point in
a simple comodule intertwines the action of the Lie algebra with a conjugate, both over `𝒱`, and
the action has no invariant subspace over the residue field. So a multiple of the matrix is
invertible over `𝒱`, and the determinant, a character, shows that the factor is a unit.

## Main results

* `ValuationSubring.apply_mem_of_mul_eq_mul`: matrices that intertwine integral matrices.
* `HopfAlgebra.apply_mem_of_adjoint_mem`: **integral points**.
-/

noncomputable section

open CategoryTheory TensorProduct Module Matrix

universe u

open IsLocalRing in
/-- **Integral matrices.** A matrix over a valued field that intertwines two families of integral
matrices is integral if its determinant is a unit and the first family has no common invariant
subspace over the residue field. -/
theorem ValuationSubring.apply_mem_of_mul_eq_mul {F ι J : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] {𝒱 : ValuationSubring F} {G : Matrix ι ι F} (hG : 𝒱.valuation G.det = 1)
    {M N : J → Matrix ι ι 𝒱} (hMN : ∀ l, (N l).map 𝒱.subtype * G = G * (M l).map 𝒱.subtype)
    (hM : ∀ W : Submodule (ResidueField 𝒱) (ι → ResidueField 𝒱),
      (∀ l, ∀ w ∈ W, (M l).map (residue 𝒱) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) (i j : ι) : G i j ∈ 𝒱 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : ι × ι ↦ 𝒱.valuation (G p.1 p.2)
  have hy : G p.1 p.2 ≠ 0 := fun h ↦ by
    have h0 : G = 0 := by
      ext a b
      simpa [h] using hp (a, b)
    simp [h0] at hG
  have hA (a b : ι) : (G p.1 p.2)⁻¹ * G a b ∈ 𝒱 := by
    rw [← 𝒱.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hp (a, b)) zero_le
  let A : Matrix ι ι 𝒱 := of fun a b ↦ ⟨_, hA a b⟩
  have hAG : A.map 𝒱.subtype = (G p.1 p.2)⁻¹ • G := rfl
  have hNA (l : J) : N l * A = A * M l := by
    refine Matrix.map_injective (f := 𝒱.subtype) Subtype.val_injective ?_
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, hAG, Matrix.mul_smul, hMN, Matrix.smul_mul]
  have hker : LinearMap.ker (A.map (residue 𝒱)).mulVecLin = ⊥ := by
    refine (hM _ fun l w hw ↦ ?_).resolve_right fun h ↦ ?_
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
      rw [mulVec_mulVec, ← Matrix.map_mul, ← hNA, Matrix.map_mul, ← mulVec_mulVec, hw, mulVec_zero]
    · have h1 : A p.1 p.2 = 1 := Subtype.ext (inv_mul_cancel₀ hy)
      have h2 : (A.map (residue 𝒱)).mulVecLin (Pi.single p.2 1) = 0 :=
        LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      simpa [h1] using congr_fun h2 p.1
  have hdet : IsUnit A.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    intro h
    obtain ⟨w, hw, h⟩ := exists_mulVec_eq_zero_iff.2 h
    exact hw ((Submodule.mem_bot _).1 (hker ▸ LinearMap.mem_ker.2 h))
  rw [𝒱.valuation_eq_one_iff] at hdet
  have h : (A.det : F) = (A.map 𝒱.subtype).det := RingHom.map_det 𝒱.subtype A
  rw [h, hAG, det_smul, map_mul, hG, mul_one, map_pow, map_inv₀, inv_pow, inv_eq_one,
    pow_eq_one_iff_of_nonneg zero_le Fintype.card_ne_zero] at hdet
  rw [← 𝒱.valuation_le_one_iff]
  exact (hp (i, j)).trans_eq hdet

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ}
  {d : Fin n → Fin n → H} (b : Basis (Fin n) k (PointDerivation k H))

/-- The derivatives of the coefficients of a simple comodule have no common invariant subspace. -/
theorem eq_bot_or_eq_top_of_forall_toForm [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] {Z : FDComod k H} [Simple Z] {m : ℕ} (v : Basis (Fin m) k Z)
    {K : Type*} [Field K] [Algebra k K] {W : Submodule K (Fin m → K)}
    (hW : ∀ l, ∀ w ∈ W, (of fun i j ↦ PointDerivation.toForm k H (b l)
      (FDComod.coeff Z v i j)).map (algebraMap k K) *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let M (ξ : PointDerivation k H) : Matrix (Fin m) (Fin m) k :=
    of fun i j ↦ PointDerivation.toForm k H ξ (FDComod.coeff Z v i j)
  have hv (ξ : PointDerivation k H) (j : Fin m) : Z.lieAction ξ (v j) = ∑ i, M ξ i j • v i := by
    rw [FDComod.lieAction_apply, FDComod.act_apply, FDComod.coact_basis]
    simp [M]
  have hM (ξ : PointDerivation k H) (u : Fin m → k) :
      Z.lieAction ξ (v.equivFun.symm u) = v.equivFun.symm (M ξ *ᵥ u) := by
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul, hv, mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  refine eq_bot_or_eq_top_of_irreducible (S := Set.range fun l ↦ (M (b l))ᵀ) (fun U hU ↦ ?_) ?_
  · have h := FDComod.eq_bot_or_eq_top_of_simple Z (U.map v.equivFun.symm.toLinearMap)
      fun φ w hw ↦ FDComod.act_mem_of_forall_lieAction (fun ξ z hz ↦ ?_) φ hw
    · exact h.imp (fun h ↦ (Submodule.map_eq_bot_iff (e := v.equivFun.symm)).1 h)
        fun h ↦ (Submodule.map_eq_top_iff (e := v.equivFun.symm)).1 h
    · obtain ⟨u, hu, rfl⟩ := hz
      rw [← b.sum_repr ξ, map_sum, LinearMap.sum_apply]
      refine sum_mem fun l _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _
        ⟨_, vecMul_transpose (M (b l)) u ▸ hU _ ⟨l, rfl⟩ u hu, (hM (b l) u).symm⟩
  · rintro _ ⟨l, rfl⟩ w hw
    exact vecMul_transpose ((M (b l)).map (algebraMap k K)) w ▸ hW l w hw

variable {b}

/-- The derivatives of the coefficients of a comodule at a conjugate element. -/
theorem of_sum_toForm_mul_of (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {m : ℕ}
    {c : Fin m → Fin m → H} (hc : FDComod.IsComatrix (k := k) c) (l : Fin n) :
    (of fun i j ↦ ∑ t, PointDerivation.toForm k H (b t) (c i j) • d t l) * of c =
      of c * (of fun i j ↦ PointDerivation.toForm k H (b l) (c i j)).map (algebraMap k H) := by
  have h : (of fun i j ↦ ∑ t, PointDerivation.toForm k H (b t) (c i j) • d t l) =
      of c * (of fun i j ↦ PointDerivation.toForm k H (b l) (c i j)).map (algebraMap k H) *
        of fun i j ↦ antipode k (c i j) := by
    ext i j
    rw [of_apply, ← conjugatedForm_basis b hb, conjugatedForm_apply, conjugationAlgHom_coeff hc]
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, mul_apply, of_apply,
      map_apply, Finset.sum_mul, Algebra.smul_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have h' : (of fun i j ↦ antipode k (c i j)) * of c = 1 := by
    ext i j
    exact (hc.sum_antipode_mul i j).trans (one_apply ..).symm
  rw [h, Matrix.mul_assoc, h', Matrix.mul_one]

/-- A point of a reductive group is integral if its adjoint action and its characters are. -/
theorem apply_mem_of_adjoint_mem [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {F : Type u} [Field F] [Algebra k F]
    {𝒱 : ValuationSubring F} (hk : ∀ r : k, algebraMap k F r ∈ 𝒱) {g : H →ₐ[k] F}
    (hg : ∀ i j, g (d i j) ∈ 𝒱) (hχ : ∀ χ, IsGroupLikeElem k χ → g χ ∈ 𝒱) (a : H) : g a ∈ 𝒱 := by
  let ι : k →+* 𝒱 := (algebraMap k F).codRestrict 𝒱.toSubring hk
  let _ : Algebra k (IsLocalRing.ResidueField 𝒱) := ((IsLocalRing.residue 𝒱).comp ι).toAlgebra
  let S : Submodule k H :=
    { carrier := {a | g a ∈ 𝒱}
      zero_mem' := (congrArg (· ∈ 𝒱) (map_zero g)).mpr (zero_mem 𝒱)
      add_mem' := fun hx hy ↦ (congrArg (· ∈ 𝒱) (map_add g _ _)).mpr (add_mem hx hy)
      smul_mem' := fun r x hx ↦ (congrArg (· ∈ 𝒱) ((map_smul g r x).trans
        (Algebra.smul_def r (g x)))).mpr (mul_mem (hk r) hx) }
  suffices h : ∀ Z : {Z : FDComod k H // Simple Z}, FDComod.coeffSpan Z.1 ≤ S by
    obtain ⟨X, hX⟩ := FDComod.exists_mem_coeffSpan (k := k) a
    exact (LanglandsSatake.coeffSpan_le_of_isActSemisimple (hH.isActSemisimple X)).trans
      (iSup_le h) hX
  rintro ⟨Z, hZ⟩
  let v := finBasis k Z
  have hc := FDComod.isComatrix_coeff Z v
  have hdet := isGroupLikeElem_det hc
  rw [FDComod.coeffSpan_eq_span_of_basis Z v _ (FDComod.coact_basis Z v), Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ValuationSubring.apply_mem_of_mul_eq_mul (G := (of (FDComod.coeff Z v)).map g)
    (M := fun l ↦ of fun i j ↦ ι (PointDerivation.toForm k H (b l) (FDComod.coeff Z v i j)))
    (N := fun l ↦ of fun i j ↦ ∑ t,
      ι (PointDerivation.toForm k H (b t) (FDComod.coeff Z v i j)) * ⟨g (d t l), hg t l⟩)
    ?_ (fun l ↦ ?_) (fun W hW ↦ eq_bot_or_eq_top_of_forall_toForm b v hW) i j
  · have h : IsUnit (⟨g (of (FDComod.coeff Z v)).det, hχ _ hdet⟩ : 𝒱) :=
      .of_mul_eq_one ⟨_, hχ _ hdet.antipode⟩ (Subtype.ext (by
        simpa using congrArg g hdet.mul_antipode_cancel))
    exact (congrArg _ (AlgHom.map_det g (of (FDComod.coeff Z v)))).symm.trans
      ((𝒱.valuation_eq_one_iff _).1 h)
  · have h := congrArg (fun A ↦ A.map g) (of_sum_toForm_mul_of hb hc l)
    beta_reduce at h
    rw [Matrix.map_mul, Matrix.map_mul] at h
    convert h using 2
    · ext i j
      simp [Algebra.smul_def, ι]
    · ext i j
      simp [ι]

end HopfAlgebra
