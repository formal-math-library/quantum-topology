/-
The velocities that are not stable have complex codimension at least two.
-/
import Canon.Lemmas.Checks.HitchinSingular.SemipositiveCocycles
import Canon.Lemmas.FurtherProofs.LaszloCone.Polarised
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The codimension of the velocities that are not stable

At a tuple in `SU(n)` with a central value at the relator, the positive velocities that preserve the
range of a projection, together with the matrices that commute with the tuple and move this range,
leave at least two dimensions, unless the genus and `n` are two.

## Main results

* `HitchinSingular.finrank_le_of_nonneg`: the positive part is as large as every semipositive space.
* `HitchinSingular.finrank_preserving_add_two_le`: the codimension.
-/

open Matrix FlatConnection FurtherTheory.Faithful Module LaszloCone
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

namespace HitchinSingular

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : E →ₗ[ℂ] E}

/-- For a symmetric projection `L` that commutes with an injective symmetric operator, the image of
the positive part in the range of `L` is at least as large as every space on which the operator is
not negative. -/
theorem finrank_le_of_nonneg (hT : T.IsSymmetric) (hi : ∀ x, T x = 0 → x = 0) {L : E →ₗ[ℂ] E}
    (hL : L.IsSymmetric) (hLT : ∀ x, T (L x) = L (T x)) {U : Submodule ℂ E}
    (hUL : ∀ u ∈ U, L u = u) (hU : ∀ u ∈ U, 0 ≤ (⟪T u, u⟫_ℂ).re) :
    finrank ℂ U ≤ finrank ℂ ((positivePart T).map L) := by
  let f : U →ₗ[ℂ] (positivePart T).map L :=
    (L.restrict (p := positivePart T) (q := (positivePart T).map L)
      fun v hv => Submodule.mem_map_of_mem hv) ∘ₗ
        (positivePart T).orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := f)
    ((injective_iff_map_eq_zero f).2 fun u hu => Subtype.ext ?_)
  have h1 : L ((positivePart T).orthogonalProjectionOnto u.1) = 0 := congrArg Subtype.val hu
  have h2 : ∀ v ∈ positivePart T, ⟪v, u.1⟫_ℂ = 0 := fun v hv => by
    have hLv := map_mem_positivePart (L := L) (L' := L) hL hLT hv
    have h2 := (positivePart T).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨L v, hLv⟩ u.1
    rw [← hUL u.1 u.2, ← hL, ← h2, Submodule.coe_inner, hL, h1, inner_zero_right]
  have h3 : ∀ i, hT.eigenvalues rfl i * ‖⟪hT.eigenvectorBasis rfl i, u.1⟫_ℂ‖ ^ 2 ≤ 0 := fun i => by
    rcases le_or_gt (hT.eigenvalues rfl i) 0 with hi | hi
    · exact mul_nonpos_of_nonpos_of_nonneg hi (by positivity)
    · rw [h2 _ (mem_positivePart_of_eigenvector hT hi (hT.apply_eigenvectorBasis rfl i)), norm_zero]
      simp
  have h4 := hU u.1 u.2
  rw [re_inner_eq_sum hT] at h4
  have h5 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h3 i).1
    (h4.antisymm' (Finset.sum_nonpos fun i _ => h3 i))
  show u.1 = 0
  rw [← (hT.eigenvectorBasis rfl).sum_repr' u.1]
  refine Finset.sum_eq_zero fun i hi' => smul_eq_zero_of_left ?_ _
  refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (h5 i hi')).resolve_left
    fun h6 => (hT.eigenvectorBasis rfl).orthonormal.ne_zero i (hi _ ?_)))
  rw [hT.apply_eigenvectorBasis, h6]
  exact zero_smul ℂ _

end Positive

variable {g n : ℕ} {a : Tuple g n} {P : Matrix (Fin n) (Fin n) ℂ}

/-- The matrices that map the range of a projection to its complement do not form a line when there
are more than two columns. -/
theorem two_le_finrank_lowerPart (hP : IsStarProjection P) (h0 : P ≠ 0) (h1 : P ≠ 1) (hn : 3 ≤ n) :
    2 ≤ finrank ℂ (lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P) := by
  obtain ⟨v, hv⟩ : ∃ v, (1 - P) *ᵥ v ≠ 0 := by
    by_contra! h
    exact h1 (sub_eq_zero.1 (ext_of_mulVec_single fun i => by rw [h, zero_mulVec])).symm
  obtain ⟨w, hw⟩ : ∃ w, w ᵥ* P ≠ 0 := by
    by_contra! h
    exact h0 (ext_of_single_vecMul fun i => by rw [h, vecMul_zero])
  have hmem : ∀ v w, vecMulVec ((1 - P) *ᵥ v) (w ᵥ* P) ∈ lowerPart (∅ : Set _) P := fun v w =>
    ⟨fun _ h => h.elim, by
      rw [mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, vecMul_vecMul,
        hP.one_sub.isIdempotentElem.eq, hP.isIdempotentElem.eq]⟩
  -- the ranks of the two projections are at most the dimension
  have key : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (f : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      (∀ y, f y = 0 → y = 0) → (∀ y, f (A *ᵥ y) ∈ lowerPart (∅ : Set _) P) →
        A.rank ≤ finrank ℂ (lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P) := fun A f hf hA =>
    LinearMap.finrank_le_finrank_of_injective (f := f.restrict (p := LinearMap.range A.mulVecLin)
      (q := lowerPart ∅ P) (by
        rintro _ ⟨y, rfl⟩
        exact hA y)) ((injective_iff_map_eq_zero _).2 fun y hy =>
          Subtype.ext (hf y.1 (congrArg Subtype.val hy)))
  have h2 := key (1 - P) ((vecMulVecBilin ℂ ℂ).flip (w ᵥ* P))
    (fun y hy => by
      by_contra h
      exact vecMulVec_ne_zero h hw hy) fun y => hmem y w
  have h3 := key Pᵀ (vecMulVecBilin ℂ ℂ ((1 - P) *ᵥ v))
    (fun y hy => by
      by_contra h
      exact vecMulVec_ne_zero hv h hy) fun y => by
        rw [mulVec_transpose]
        exact hmem v y
  rw [rank_transpose] at h3
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (1 - P).mulVecLin)
    (LinearMap.range P.mulVecLin)
  have h5 : LinearMap.range (1 - P).mulVecLin ⊔ LinearMap.range P.mulVecLin = ⊤ :=
    Submodule.eq_top_iff'.2 fun y => Submodule.mem_sup.2 ⟨_, ⟨y, rfl⟩, _, ⟨y, rfl⟩, by
      rw [mulVecLin_apply, mulVecLin_apply, ← add_mulVec, sub_add_cancel, one_mulVec]⟩
  rw [h5, finrank_top, finrank_fin_fun] at h4
  rw [rank] at h2 h3
  omega

/-- **The velocities that preserve the range of a projection have codimension at least two**, also
when the matrices that move this range are added, unless the genus and `n` are two. -/
theorem finrank_preserving_add_two_le (hg : 2 ≤ g) (hgn : g = 2 → 3 ≤ n)
    (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X)
    (hP : IsStarProjection P) (hPa : P ∈ Subalgebra.centralizer ℂ (letters a)) (h0 : P ≠ 0)
    (h1 : P ≠ 1) : finrank ℂ (lowerPart (letters a) P) +
      finrank ℂ (preserving (Polarised.incl a) P) + 2 ≤ finrank ℂ (Polarised a) := by
  have hX0 : lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P ≠ ⊥ := fun h => by
    obtain ⟨x, hx, hx0⟩ := exists_mem_lowerPart hP h0 h1
    rw [h] at hx
    exact hx0 hx
  obtain ⟨U, hU, hUd⟩ := exists_isSemipositive (a := a)
    (fun w x hx => wordAd_mem_lowerPart hPa w hx) hX0 hg fun h =>
      two_le_finrank_lowerPart hP h0 h1 (hgn h)
  have hUs : ∀ u ∈ U, sandwich (1 - P) P u = u := fun u hu => funext fun s => (hU.mem u hu s).2
  let L := harmonicSandwich (sub_mem (one_mem _) hPa) hPa
  let V : Submodule ℂ (Velocity g n) := U
  let π := (complexHarmonic a).orthogonalProjectionOnto.toLinearMap
  have h2 : finrank ℂ (V.map π) ≤ finrank ℂ ((positivePart (cupOperator a)).map L) :=
    finrank_le_of_nonneg isSymmetric_cupOperator (fun _ => eq_zero_of_cupOperator hr)
      (fun u v => by
        rw [inner_harmonicSandwich]
        simp only [hP.isSelfAdjoint.star_eq, hP.one_sub.isSelfAdjoint.star_eq]
        ) (cupOperator_harmonicSandwich _ _) (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨Z, hZ⟩ := exists_sub_mem_complexHarmonic hr (hU.le hu)
      have h2 := velocitySandwich_mem (sub_mem (one_mem _) hPa) hPa hZ
      have h3 : velocitySandwich g (1 - P) P u = u := hUs u hu
      rw [map_sub, h3, velocitySandwich_conjugationVelocity (sub_mem (one_mem _) hPa) hPa] at h2
      show L ((complexHarmonic a).orthogonalProjectionOnto u) =
        (complexHarmonic a).orthogonalProjectionOnto u
      conv_rhs => rw [orthogonalProjectionOnto_eq h2]
      rw [orthogonalProjectionOnto_eq hZ]
      refine Subtype.ext ?_
      show velocitySandwich g (1 - P) P (u - conjugationVelocity a Z) = _
      rw [map_sub, h3, velocitySandwich_conjugationVelocity (sub_mem (one_mem _) hPa) hPa]) (by
      rintro _ ⟨u, hu, rfl⟩
      show 0 ≤ (⟪cupOperator a ((complexHarmonic a).orthogonalProjectionOnto u),
        (complexHarmonic a).orthogonalProjectionOnto u⟫_ℂ).re
      rw [inner_cupOperator_projection hr (hU.le hu)]
      exact hU.nonneg u hu)
  have h3 : finrank ℂ V ≤ finrank ℂ (V.map π) :=
    LinearMap.finrank_le_finrank_of_injective (f := π.restrict fun u => Submodule.mem_map_of_mem)
      ((injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext (by
        obtain ⟨Z, hZ⟩ := exists_sub_mem_complexHarmonic hr (hU.le u.2)
        have h4 : (complexHarmonic a).orthogonalProjectionOnto u.1 = 0 := congrArg Subtype.val hu
        rw [orthogonalProjectionOnto_eq hZ] at h4
        have h5 : u.1 = conjugationVelocity a Z := sub_eq_zero.1 (congrArg Subtype.val h4)
        have h6 : velocitySandwich g (1 - P) P u.1 = u.1 := hUs u.1 u.2
        rw [h5, velocitySandwich_conjugationVelocity (sub_mem (one_mem _) hPa) hPa] at h6
        exact hU.eq_zero u.1 u.2 ((1 - P) * Z * P) ⟨fun _ h => h.elim, by
          rw [mul_assoc, mul_assoc _ P, hP.isIdempotentElem.eq, ← mul_assoc, ← mul_assoc,
            hP.one_sub.isIdempotentElem.eq]⟩ (h5.trans h6.symm)))
  have h4 : finrank ℂ ((positivePart (cupOperator a)).map L) +
      finrank ℂ (preserving (Polarised.incl a) P) = finrank ℂ (Polarised a) := by
    have h5 : LinearMap.range (Polarised.val a) = positivePart (cupOperator a) :=
      Submodule.range_subtype _
    have h6 : LinearMap.ker (L ∘ₗ Polarised.val a) = preserving (Polarised.incl a) P :=
      Submodule.ext fun v => Subtype.ext_iff
    rw [← LinearMap.finrank_range_add_finrank_ker (L ∘ₗ Polarised.val a), LinearMap.range_comp, h5,
      h6]
  have h5 : finrank ℂ (lowerPart (letters a) P) ≤
      finrank ℂ (fixed a (lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P)) :=
    Submodule.finrank_mono fun x hx => (Submodule.mem_iInf _).2 fun i =>
      ⟨⟨fun _ h => h.elim, hx.2⟩, fun k => by
        rw [wordAd_apply, (commute_lift hx.1 _).eq, mul_assoc, su_mul_star, mul_one]⟩
  have h6 : finrank ℂ V = finrank ℂ U := rfl
  omega

end HitchinSingular

end
