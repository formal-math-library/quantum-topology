/-
A cobordism read with both of its ends incoming.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Geometry.Manifold.Bordism.OneDimensional.Oriented
import Canon.Geometry.Manifold.Bordism.SmoothCob
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum

/-!
# Bent cobordisms

The outgoing end of a cobordism from `Y₀` to `Y₁` can be read as an incoming end with the reversed
orientation: the same manifold is a cobordism from `Y₀ ⊔ Y₁*` to the empty manifold. For the
cylinder on `Y` this gives the U-tube, and for a point an arc with both end points incoming.

## Main results

* `ComplementaryLemmas.CollarGluing.bend`: the bent cobordism.
* `ComplementaryLemmas.CollarGluing.exists_isUTube`: every closed manifold has a U-tube.
* `ComplementaryLemmas.CollarGluing.exists_arc`: an arc with two incoming end points.
-/

noncomputable section

open Set Topology Manifold ClosedOrientedManifold SmoothCob.SumObject
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.CollarGluing

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- A closed manifold with the opposite orientation. -/
def reverse (Y : ClosedOrientedManifold.{u} n) : ClosedOrientedManifold.{u} n where
  carrier := Y
  orientation := Y.orientation.neg

/-- The two ends of a cobordism together are immersed. -/
theorem isImmersionOfComplement_ends (W : Cobordism Y₀ Y₁) :
    IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Sum.elim W.inclIn W.inclOut) := by
  obtain ⟨F, _, _, hF⟩ := W.isSmoothEmbedding_inclIn.isImmersion
  obtain ⟨F', _, _, hF'⟩ := W.isSmoothEmbedding_inclOut.isImmersion
  have h := SmoothCob.EmbeddingAux.isImmersionOfComplement_line hF
  have h' := SmoothCob.EmbeddingAux.isImmersionOfComplement_line hF'
  rintro (x | x)
  · have hx := h x
    refine IsImmersionAtOfComplement.mk_of_charts hx.equiv
      (hx.domChart.lift_openEmbedding (X' := Y₀ ⊕ Y₁) IsOpenEmbedding.inl) hx.codChart
      ⟨x, hx.mem_domChart_source, rfl⟩ hx.mem_codChart_source
      (SmoothCob.EmbeddingAux.lift_inl_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
      hx.codChart_mem_maximalAtlas ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hx.source_subset_preimage_source hz
    · intro z hz
      have hz' : z ∈ (hx.domChart.extend (𝓡 n)).target := by
        simpa [OpenPartialHomeomorph.extend_target] using hz
      have := hx.writtenInCharts hz'
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      simp [OpenPartialHomeomorph.lift_openEmbedding_symm]
  · have hx := h' x
    refine IsImmersionAtOfComplement.mk_of_charts hx.equiv
      (hx.domChart.lift_openEmbedding (X' := Y₀ ⊕ Y₁) IsOpenEmbedding.inr) hx.codChart
      ⟨x, hx.mem_domChart_source, rfl⟩ hx.mem_codChart_source
      (SmoothCob.EmbeddingAux.lift_inr_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
      hx.codChart_mem_maximalAtlas ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hx.source_subset_preimage_source hz
    · intro z hz
      have hz' : z ∈ (hx.domChart.extend (𝓡 n)).target := by
        simpa [OpenPartialHomeomorph.extend_target] using hz
      have := hx.writtenInCharts hz'
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      simp [OpenPartialHomeomorph.lift_openEmbedding_symm]

/-- The two ends of a cobordism together are embedded. -/
theorem isEmbedding_ends (W : Cobordism Y₀ Y₁) : IsEmbedding (Sum.elim W.inclIn W.inclOut) :=
  (Continuous.isClosedEmbedding (W.isSmoothEmbedding_inclIn.isEmbedding.continuous.sumElim
    W.isSmoothEmbedding_inclOut.isEmbedding.continuous)
    (W.isSmoothEmbedding_inclIn.isEmbedding.injective.sumElim
      W.isSmoothEmbedding_inclOut.isEmbedding.injective fun a b h =>
        disjoint_left.1 W.disjoint_range ⟨a, rfl⟩ ⟨b, h.symm⟩)).isEmbedding

/-- On the first summand the differential of the two ends together is that of the incoming end. -/
theorem mfderiv_ends_inl (W : Cobordism Y₀ Y₁) (y : Y₀) (v : TangentSpace (𝓡 n) y) :
    mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim W.inclIn W.inclOut) (Sum.inl y) v =
      mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) W.inclIn y v := by
  have h := mfderiv_comp (I' := 𝓡 n) (I'' := (𝓡 n).prod (𝓡∂ 1)) (g := Sum.elim W.inclIn W.inclOut) y
    (((isImmersionOfComplement_ends W).isImmersion.contMDiff (Sum.inl y)).mdifferentiableAt
      (by simp))
    ((ContMDiff.inl (I := 𝓡 n) (n := ∞) (M' := Y₁) y).mdifferentiableAt (by simp))
  rw [mfderiv_sumInl (p := Sum.inl y)] at h
  exact (congrArg (fun L => L v) h).symm

/-- On the second summand the differential of the two ends together is that of the outgoing end. -/
theorem mfderiv_ends_inr (W : Cobordism Y₀ Y₁) (y : Y₁) (v : TangentSpace (𝓡 n) y) :
    mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim W.inclIn W.inclOut) (Sum.inr y) v =
      mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) W.inclOut y v := by
  have h := mfderiv_comp (I' := 𝓡 n) (I'' := (𝓡 n).prod (𝓡∂ 1)) (g := Sum.elim W.inclIn W.inclOut) y
    (((isImmersionOfComplement_ends W).isImmersion.contMDiff (Sum.inr y)).mdifferentiableAt
      (by simp))
    ((ContMDiff.inr (I := 𝓡 n) (n := ∞) (M := Y₀) y).mdifferentiableAt (by simp))
  rw [mfderiv_sumInr] at h
  exact (congrArg (fun L => L v) h).symm

/-- The bent cobordism: the same manifold as a cobordism from the incoming end together with the
reversed outgoing end to the empty manifold. -/
def bend (W : Cobordism Y₀ Y₁) :
    Cobordism (SmoothCob.SumObject.sum Y₀ (reverse Y₁)) (SmoothCob.EmptyBordism.empty n) where
  W := W.W
  orientation := W.orientation
  inclIn := Sum.elim W.inclIn W.inclOut
  inclOut := PEmpty.elim
  isSmoothEmbedding_inclIn := ⟨(isImmersionOfComplement_ends W).isImmersion, isEmbedding_ends W⟩
  isSmoothEmbedding_inclOut :=
    have := SmoothCob.EmptyBordism.isEmpty_empty.{u} n
    ⟨⟨PUnit, inferInstance, inferInstance, fun y => isEmptyElim y⟩, .of_subsingleton _⟩
  disjoint_range := disjoint_right.2 fun _ ⟨y, _⟩ => y.elim
  range_union := by
    change range (Sum.elim W.inclIn W.inclOut) ∪ range (PEmpty.elim : PEmpty → W.W) = _
    rw [range_eq_empty (PEmpty.elim : PEmpty → W.W), union_empty, Sum.elim_range, W.range_union]
  isBoundaryOrientation_in := by
    rintro (y | y) c e hc hn
    · exact W.isBoundaryOrientation_in y c e (fun i => (hc i).trans (mfderiv_ends_inl W y _)) hn
    · refine (W.isBoundaryOrientation_out y c e (fun i => (hc i).trans (mfderiv_ends_inr W y _))
        hn).trans ?_
      have h : - -Y₁.orientation.toFun y = Y₁.orientation.toFun y :=
        neg_neg (Y₁.orientation.toFun y : Module.Ray ℝ _)
      exact ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  isBoundaryOrientation_out y := y.elim

/-- Every closed manifold has a U-tube: the bent cylinder. -/
theorem exists_isUTube (Y : ClosedOrientedManifold.{u} n) :
    ∃ W : Cobordism (SmoothCob.SumObject.sum Y (reverse Y)) (SmoothCob.EmptyBordism.empty n),
      W.IsUTube Y := by
  obtain ⟨U, ⟨F, h0, h1⟩, -⟩ := SmoothCob.id_eq_cylinder ⟨Y⟩
  exact ⟨bend U, SmoothCob.EmptyBordism.isEmpty_empty n, F, Sum.inl, Sum.inr,
    SmoothCob.SumOrientation.isPreservedBy_inl _ _, SmoothCob.SumOrientation.isPreservedBy_inr _ _,
    fun y => ⟨h0 y, h1 y⟩⟩

/-- An arc with both end points incoming is a cobordism from two points to the empty manifold. -/
theorem exists_arc : ∃ (Y₀ Y₁ : ClosedOrientedManifold.{0} 0) (W : Cobordism Y₀ Y₁),
    Nonempty Y₀ ∧ IsEmpty Y₁ ∧ Nonempty (W.W ≃ₜ unitInterval) := by
  obtain ⟨W, hE, F, -⟩ := exists_isUTube (signedOrientedPoint true)
  have : Unique (signedOrientedPoint true) := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  exact ⟨_, _, W, ⟨Sum.inl default⟩, hE,
    ⟨F.symm.toHomeomorph.trans (Homeomorph.uniqueProd _ _)⟩⟩

end ComplementaryLemmas.CollarGluing
