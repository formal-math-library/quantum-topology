import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Composition
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.TensorAction

/-!
# Precomposition with embeddings of representations

The morphisms `(f, w)` from `V` to `W` of the category that indexes orthogonal spectra act on pairs
over `W ⊗ U` by precomposition with `(f ⊗ 1, w ⊗ e)`. This is continuous.

## Main results

* `ComplementaryLemmas.exists_isCompact_precomp`
-/

open CategoryTheory CoordinateFree OnePoint Topology TensorProduct FoundationalLemmas

noncomputable section

namespace ComplementaryLemmas

variable {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A morphism other than `∞` as a pair. -/
def embeddingPair (b : OrthogonalComplementBundle V W) :
    ThomPoint (⊤ : Submodule ℝ V) (⊤ : Submodule ℝ W) where
  isometry := ⟨⟨b.1.1, b.2.1⟩⟩
  vector := b.1.2
  map_mem _ _ := trivial
  vector_mem := trivial
  inner_eq_zero v _ := b.2.2 v

/-- The isometries `f ⊗ 1` from `V ⊗ U` to `W ⊗ U`. -/
def tensorIsometry (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (f : {f : V →L[ℝ] W // ∀ v, ‖f v‖ = ‖v‖}) : LinearIsometrySpace (V ⊗[ℝ] U) (W ⊗[ℝ] U) :=
  ⟨(⟨f.1, f.2⟩ : V →ₗᵢ[ℝ] W).rTensor U⟩

omit [FiniteDimensional ℝ V] in
theorem continuous_tensorIsometry : Continuous (tensorIsometry (V := V) (W := W) U) := by
  refine continuous_isometries_iff.2 fun A hA => ?_
  obtain ⟨s, hs⟩ := hA.fg_top
  obtain ⟨B, hB, hAB⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (Subtype.val '' (s : Set A)) (s.finite_toSet.image _)
  have hA' : A ≤ LinearMap.range (B.subtype.lTensor V) := by
    have : A = Submodule.span ℝ (Subtype.val '' (s : Set A)) := by
      refine Eq.trans ?_ (Submodule.map_span A.subtype (s : Set A))
      rw [hs, Submodule.map_top, Submodule.range_subtype]
    rw [this]
    exact Submodule.span_le.2 hAB
  let C : Submodule ℝ (W ⊗[ℝ] U) := LinearMap.range (B.subtype.lTensor W)
  have hC (f : {f : V →L[ℝ] W // ∀ v, ‖f v‖ = ‖v‖}) (a : V ⊗[ℝ] U) (ha : a ∈ A) :
      tensorIsometry U f a ∈ C := by
    obtain ⟨x, rfl⟩ := hA' ha
    refine ⟨LinearMap.rTensor B f.1.toLinearMap x, ?_⟩
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
    exact (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ _ _) x).symm
  have hpt (a : V ⊗[ℝ] U) :
      Continuous fun f : {f : V →L[ℝ] W // ∀ v, ‖f v‖ = ‖v‖} => tensorIsometry U f a := by
    induction a with
    | zero => exact continuous_const.congr fun f => (map_zero (tensorIsometry U f).1).symm
    | add x y hx hy => exact (hx.add hy).congr fun f => (map_add (tensorIsometry U f).1 x y).symm
    | tmul v u =>
      exact continuous_tmul.comp (((continuous_eval_const v).comp continuous_subtype_val).prodMk
        continuous_const)
  have hj : Continuous fun q : {f : V →L[ℝ] W // ∀ v, ‖f v‖ = ‖v‖} × A =>
      tensorIsometry U q.1 (q.2 : V ⊗[ℝ] U) := by
    refine continuous_iff_continuousAt.2 fun ⟨f, x⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
    have h₁ := Metric.tendsto_nhds.1 (((hpt x).comp continuous_fst).tendsto (f, x)) _ (half_pos hε)
    have h₂ := Metric.tendsto_nhds.1 (continuous_snd.tendsto (f, x)) _ (half_pos hε)
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    refine (dist_triangle _ (tensorIsometry U q.1 (x : V ⊗[ℝ] U)) _).trans_lt ?_
    have := (tensorIsometry U q.1).toLinearIsometry.dist_map (q.2 : V ⊗[ℝ] U) x
    refine (add_lt_add (this.le.trans_lt hq₂) hq₁).trans_eq (add_halves ε)
  exact @Continuous.comp _ C (W ⊗[ℝ] U) _ _ (colimitTopology _) _ _
    (FoundationalLemmas.continuous_subspace_val C) (hj.subtype_mk fun q => hC q.1 q.2 q.2.2)

/-- The isometries between two finite-dimensional spaces form a compact space. -/
instance : CompactSpace {f : V →L[ℝ] W // ∀ v, ‖f v‖ = ‖v‖} := by
  have hc : IsClosed {f : V →L[ℝ] W | ∀ v, ‖f v‖ = ‖v‖} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (continuous_eval_const v).norm continuous_const
  have : ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ _
  refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : V →L[ℝ] W) 1).of_isClosed_subset
    hc fun f hf => mem_closedBall_zero_iff.2 ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (hf v).le.trans (one_mul _).ge

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem isClosed_bundle : IsClosed {b : (V →L[ℝ] W) × W |
    (∀ v, ‖b.1 v‖ = ‖v‖) ∧ ∀ v, inner ℝ (b.1 v) b.2 = 0} := by
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (isClosed_iInter fun v => isClosed_eq
    ((continuous_eval_const v).comp continuous_fst).norm continuous_const).inter
      (isClosed_iInter fun v => isClosed_eq
        (((continuous_eval_const v).comp continuous_fst).inner continuous_snd) continuous_const)

instance : LocallyCompactSpace (OrthogonalComplementBundle V W) := by
  have : ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ _
  exact isClosed_bundle.isClosedEmbedding_subtypeVal.locallyCompactSpace

variable (e : U)

/-- A morphism other than `∞` as a pair over `V ⊗ U`. -/
def embeddingPart (b : OrthogonalComplementBundle V W) :
    {p : ThomPoint (tensorCopy V e) (tensorCopy W e) //
      p.isometry ∈ Set.range (tensorIsometry (V := V) (W := W) U)} :=
  ⟨(embeddingPair b).tensor e, ⟨b.1.1, b.2.1⟩, rfl⟩

theorem continuous_map_embeddingPart (he : e ≠ 0) :
    Continuous (OnePoint.map (embeddingPart (V := V) (W := W) e)) := by
  have hc : Continuous (embeddingPart (V := V) (W := W) e) := by
    refine Continuous.subtype_mk (ThomPoint.isEmbedding_pair.continuous_iff.2 ?_) _
    exact (continuous_tensorIsometry.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun b => b.2.1)).prodMk (continuous_tmul.comp
        ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))
  refine OnePoint.continuous_map hc ?_
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs => ?_
  obtain ⟨r, hr⟩ := (hs.image (ThomPoint.continuous_vector.comp
    continuous_subtype_val)).isBounded.subset_closedBall 0
  have : ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ _
  have hK : IsCompact
      (Metric.closedBall (0 : V →L[ℝ] W) 1 ×ˢ Metric.closedBall (0 : W) (r / ‖e‖)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine ⟨_, isClosed_bundle.isClosedEmbedding_subtypeVal.isCompact_preimage hK,
    fun b hb' hmem => hb' ?_⟩
  have h := mem_closedBall_zero_iff.1 (hr (Set.mem_image_of_mem _ hmem))
  refine ⟨mem_closedBall_zero_iff.2 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    (b.2.1 v).le.trans (one_mul _).ge), mem_closedBall_zero_iff.2 ?_⟩
  exact (le_div_iff₀ (norm_pos_iff.2 he)).2 ((norm_tmul (𝕜 := ℝ) b.1.2 e).symm.le.trans h)

/-- Precomposition with the morphisms from `V` to `W` is continuous on Thom spaces. -/
theorem exists_isCompact_precomp (he : e ≠ 0) {Z : Submodule ℝ U} [FiniteDimensional ℝ Z]
    {K : Set (LinearIsometrySpace (W ⊗[ℝ] U) U)} (hK : IsCompact K) :
    ∃ K' : Set (LinearIsometrySpace (V ⊗[ℝ] U) U), IsCompact K' ∧
      ∃ h : ∀ (q : {q : ThomPoint (tensorCopy W e) Z // q.isometry ∈ K})
          (b : OrthogonalComplementBundle V W),
        (q.1.comp ((embeddingPair b).tensor e)).isometry ∈ K',
      Continuous fun x : OnePoint {q : ThomPoint (tensorCopy W e) Z // q.isometry ∈ K} ×
          OrthogonalEmbeddingSpace V W =>
        (x.1.elim ∞ fun q => x.2.elim ∞ fun b =>
          OnePoint.some ⟨q.1.comp ((embeddingPair b).tensor e), h q b⟩ :
            OnePoint {p : ThomPoint (tensorCopy V e) Z // p.isometry ∈ K'}) := by
  obtain ⟨K', hK', h, hc⟩ := exists_isCompact_comp (V := tensorCopy V e) (W := tensorCopy W e)
    (Z := Z) hK (isCompact_range (continuous_tensorIsometry (V := V) (W := W)))
  refine ⟨K', hK', fun q b => h q (embeddingPart e b), (hc.comp (continuous_fst.prodMk
    ((continuous_map_embeddingPart e he).comp continuous_snd))).congr fun x => ?_⟩
  obtain ⟨q, b⟩ := x
  induction q using OnePoint.rec with
  | infty => rfl
  | coe q => induction b using OnePoint.rec <;> rfl

end ComplementaryLemmas
