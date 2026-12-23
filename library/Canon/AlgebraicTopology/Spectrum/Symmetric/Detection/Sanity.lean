import Canon.AlgebraicTopology.Spectrum.Symmetric.Detection

open CategoryTheory OnePoint MatrixGroupSpectrum
open scoped Matrix

universe u

namespace DetectionSanity

/-- The morphism `(0, z) : 0 → 1` of `Σ`, `O` (the empty embedding, complement `z`). -/
noncomputable def pointHom (k : IndexingKind) (z : EuclideanSpace ℝ (Fin 1)) :
    k.homSet 0 1 :=
  ⟨OnePoint.some ⟨(0, z), fun x => by simp only [Subsingleton.elim x 0, map_zero, norm_zero],
    fun x => by simp only [zero_apply, inner_zero_left]⟩, by
    cases k
    case orth => exact Set.mem_univ _
    all_goals
      intro p hp
      obtain rfl := OnePoint.coe_injective hp
      exact ⟨Fin.elim0, by first | exact fun a => Fin.elim0 a | trivial, fun _ a => Fin.elim0 a⟩⟩

/-- The reflection `(-1, 0) : 1 → 1` of `O`. -/
noncomputable def negHom : IndexingKind.homSet .orth 1 1 :=
  ⟨OnePoint.some ⟨(-ContinuousLinearMap.id ℝ _, 0), fun x => by
    simp only [neg_apply, ContinuousLinearMap.id_apply, norm_neg],
    fun x => by simp only [inner_zero_right]⟩, Set.mem_univ _⟩

/-- In `Σ`, the sum of `(0, z), (0, y) : 0 → 1` is `(0, (z, y)) : 0 → 2`: the complement vectors
are placed side by side, the first summand's in the first slot.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec. -/
theorem permSum_point_add_point (z y : EuclideanSpace ℝ (Fin 1))
    (r : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2)))
    (hr : (IndexingCategory.permSum.map (X := (⟨0⟩, ⟨0⟩)) (Y := (⟨1⟩, ⟨1⟩))
      (pointHom .perm z, pointHom .perm y)).1 = OnePoint.some r) :
    r.1.2 0 = z 0 ∧ r.1.2 1 = y 0 := by
  obtain rfl := OnePoint.coe_injective hr
  constructor
  · rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.finAddSplit, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_castAdd,
      WithLp.toLp_fst]
  · rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.finAddSplit, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_natAdd,
      WithLp.toLp_snd]

/-- In `Σ`, `(0, z) + 1₁ : 0 + 1 → 1 + 1` embeds `ℝ¹` as the second coordinate (the shuffle
`χ_{n', m-n} = χ_{1,1}`) with complement `(z, 0)`.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec. -/
theorem permSum_point_add_id (z : EuclideanSpace ℝ (Fin 1))
    (r : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))
    (hr : (IndexingCategory.permSum.map (X := (⟨0⟩, ⟨1⟩)) (Y := (⟨1⟩, ⟨1⟩))
      (pointHom .perm z, 𝟙 _)).1 = OnePoint.some r) (x : EuclideanSpace ℝ (Fin 1)) :
    r.1.1 x 0 = 0 ∧ r.1.1 x 1 = x 0 ∧ r.1.2 0 = z 0 ∧ r.1.2 1 = 0 := by
  obtain rfl := OnePoint.coe_injective hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.blockSum, OrthogonalEmbeddingSpace.finAddSplit,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
      LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.comp_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      ContinuousLinearMap.coe_prodMap', FunLike.coe_zero, ContinuousLinearMap.coe_id',
      Prod.map_apply, Pi.zero_apply, id_eq, WithLp.prodContinuousLinearEquiv_symm_apply,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_castAdd,
      WithLp.toLp_fst, WithLp.ofLp_zero]
  · rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.blockSum, OrthogonalEmbeddingSpace.finAddSplit,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
      LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.comp_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      ContinuousLinearMap.coe_prodMap', FunLike.coe_zero, ContinuousLinearMap.coe_id',
      Prod.map_apply, Pi.zero_apply, id_eq, WithLp.prodContinuousLinearEquiv_symm_apply,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_natAdd,
      WithLp.toLp_snd]
    rfl
  · rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.finAddSplit, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_castAdd,
      WithLp.toLp_fst]
  · rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.finAddSplit, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_natAdd,
      WithLp.toLp_snd, WithLp.ofLp_zero]
    rfl

/-- In `Σ`, `∞ + g = ∞`: the basepoint is absorbing.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec. -/
theorem permSum_infty_left {X Y : IndexingCategory .perm × IndexingCategory .perm}
    (f : X ⟶ Y) (hf : f.1.1 = ∞) : (IndexingCategory.permSum.map f).1 = ∞ := by
  revert hf
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := f
  rintro rfl
  rfl

/-- In `O`, `(-1, 0) + 1₁ = (diag(-1, 1), 0)`: the sum acts blockwise, by the reflection in the
first coordinate.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
theorem orthSum_reflection_add_id
    (r : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hr : (IndexingCategory.orthSum.map (X := (⟨1⟩, ⟨1⟩)) (Y := (⟨1⟩, ⟨1⟩))
      (negHom, 𝟙 _)).1 = OnePoint.some r) (x : EuclideanSpace ℝ (Fin 2)) :
    r.1.1 x 0 = -x 0 ∧ r.1.1 x 1 = x 1 ∧ r.1.2 = 0 := by
  obtain rfl := OnePoint.coe_injective hr
  refine ⟨?_, ?_, ?_⟩
  · rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.blockSum, OrthogonalEmbeddingSpace.finAddSplit,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
      LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.comp_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.coe_id', Prod.map_apply, id_eq,
      WithLp.prodContinuousLinearEquiv_symm_apply,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_castAdd,
      WithLp.toLp_fst, neg_apply, Pi.neg_apply, WithLp.ofLp_neg]
    rfl
  · rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl]
    simp only [OrthogonalEmbeddingSpace.blockSum, OrthogonalEmbeddingSpace.finAddSplit,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
      LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.comp_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.coe_id', Prod.map_apply, id_eq,
      WithLp.prodContinuousLinearEquiv_symm_apply,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, finSumFinEquiv_symm_apply_natAdd,
      WithLp.toLp_snd, neg_apply]
    rfl
  · simp only [EmbeddingLike.map_eq_zero_iff, WithLp.toLp_eq_zero, Prod.mk_eq_zero, and_self]

/-- In `O`, `1ₙ + 1ₙ' = 1ₙ₊ₙ'`: the sum of identities is the unit `(Id, 0)`.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
theorem orthSum_map_id (n n' : ℕ) :
    (IndexingCategory.orthSum.map (𝟙 (X := ((⟨n⟩, ⟨n'⟩) : IndexingCategory .orth ×
      IndexingCategory .orth)))).1 =
      OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin (n + n'))) :=
  congrArg Subtype.val (IndexingCategory.orthSum.map_id _)

/-- In `O`, `f + ∞ = ∞`: the basepoint is absorbing.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
theorem orthSum_infty_right {X Y : IndexingCategory .orth × IndexingCategory .orth}
    (f : X ⟶ Y) (hg : f.2.1 = ∞) : (IndexingCategory.orthSum.map f).1 = ∞ := by
  revert hg
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := f
  rintro rfl
  induction f using OnePoint.rec <;> rfl

end DetectionSanity
