/-
The oriented frame bundle is a principal bundle.
-/
import Canon.Lemmas.Manifold.FrameBundleTransport

/-!
# Local triviality of the oriented frame bundle

The positively oriented frames of an oriented manifold of positive dimension form a principal
bundle, with the group of matrices of positive determinant: over a small open set they are the
product of this set with the group, which acts by multiplication from the right.

## Main results

* `Checks.OrientedFrames.exists_homeomorph_prod`
-/

open scoped Manifold Topology
open Module Manifold Manifold.OrientedFrameBundle Bundle

namespace Checks.OrientedFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The vectors of a frame at a given point are a basis of the tangent space there. -/
theorem exists_basis {o : Manifold.Orientation I M} (q : OrientedFrameBundle o) {y : M}
    (h : proj q = y) : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y),
      b.orientation = o.toFun y ∧ ∀ i, q.1.2 i = ⟨y, b i⟩ := by
  subst h
  exact q.2

/-- **The oriented frame bundle is a principal bundle.**  Every point has an open neighbourhood
`U` over which the frames are the pairs of a point of `U` and a matrix `A` of positive
determinant, and the frame of `(y, A)` consists of the vectors `∑ j, A j i • v j`, where `v` is
the frame of `(y, 1)`. -/
theorem exists_homeomorph_prod (o : Manifold.Orientation I M) (hE : 0 < finrank ℝ E) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ e : {q : OrientedFrameBundle o // proj q ∈ U} ≃ₜ
        U × {A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ // 0 < A.det},
      (∀ q, ((e q).1 : M) = proj q.1) ∧
        ∀ y A i, (vec (e.symm (y, A)).1 i : E) =
          ∑ j, A.1 j i • (vec (e.symm (y, ⟨1, by simp⟩)).1 j : E) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hE
  obtain ⟨V, hVo, hxV, T, hT, hTp, -⟩ := exists_isOpen_transport o x₀
  obtain ⟨p₀, hp₀⟩ := exists_proj_eq o hE x₀
  let t := trivializationAt E (TangentSpace I) x₀
  let U := V ∩ t.baseSet
  have hs : ∀ y : U, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (y : M)),
      b.orientation = o.toFun y ∧ ∀ i, (T p₀ y).1.2 i = ⟨y, b i⟩ := fun y =>
    exists_basis _ (hTp p₀ y (by rwa [proj_apply, hp₀]) y.2.1)
  choose s hso hsv using hs
  -- the matrix of the coordinates of a frame
  let W : OrientedFrameBundle o → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun q j i => (finBasis ℝ E).repr (t (q.1.2 i)).2 j
  have hW : ∀ (q : OrientedFrameBundle o) (y : U)
      (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (y : M))), (∀ i, q.1.2 i = ⟨y, b i⟩) →
      W q = (finBasis ℝ E).toMatrix (b.map (t.linearEquivAt ℝ (y : M) y.2.2)) := by
    intro q y b hb
    ext j i
    simp only [W, hb, Basis.toMatrix_apply, Basis.map_apply, Trivialization.linearEquivAt_apply]
  -- the matrix of a frame in the frame that is moved along the charts
  have hA : ∀ (q : OrientedFrameBundle o) (y : U)
      (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (y : M))), (∀ i, q.1.2 i = ⟨y, b i⟩) →
      (W (T p₀ y))⁻¹ * W q = (s y).toMatrix b := by
    intro q y b hb
    rw [hW q y b hb, hW _ y (s y) (hsv y)]
    set L := t.linearEquivAt ℝ (y : M) y.2.2
    have h1 : ((s y).map L).toMatrix (b.map L) = (s y).toMatrix b := by
      ext j i
      simp [Basis.toMatrix_apply]
    have h2 := (finBasis ℝ E).toMatrix_mul_toMatrix ((s y).map L) (b.map L)
    have h3 := (finBasis ℝ E).toMatrix_mul_toMatrix_flip ((s y).map L)
    rw [← h2, h1, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h3), Matrix.one_mul]
  have hpos : ∀ q : {q : OrientedFrameBundle o // proj q ∈ U},
      0 < ((W (T p₀ (proj q.1)))⁻¹ * W q.1).det := fun q => by
    obtain ⟨c, hc, hcv⟩ := q.1.2
    rw [hA q.1 ⟨proj q.1, q.2⟩ c hcv, ← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos _ c).1 ((hso _).trans hc.symm)
  let f : U × {A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ // 0 < A.det} →
      {q : OrientedFrameBundle o // proj q ∈ U} := fun z =>
    ⟨⟨(z.1, fun i => ⟨z.1, ∑ j, z.2.1 j i • s z.1 j⟩),
      isOrientedFrame_sum_smul (s z.1) (hso z.1) z.2.2⟩, z.1.2⟩
  -- the vectors of a frame near `x₀` have continuous coordinates
  have ht : ∀ i, ContinuousOn (fun q : OrientedFrameBundle o => (t (q.1.2 i)).2)
      {q | proj q ∈ U} := fun i => by
    refine continuous_snd.comp_continuousOn (t.continuousOn.comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_subtype_val)).continuousOn fun q hq => ?_)
    obtain ⟨b, -, hb⟩ := q.2
    refine (Trivialization.mem_source _).2 ?_
    rw [hb i]
    exact hq.2
  have hWc : ContinuousOn W {q | proj q ∈ U} := continuousOn_pi.2 fun j =>
    continuousOn_pi.2 fun i =>
      ((finBasis ℝ E).coord j).continuous_of_finiteDimensional.comp_continuousOn (ht i)
  -- the moved frame
  have hsc : Continuous fun y : U => T p₀ y := hT.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun y => ⟨by rwa [proj_apply, hp₀], y.2.1⟩
  have hsU : ∀ y : U, proj (T p₀ y) ∈ U := fun y => by
    rw [hTp p₀ y (by rwa [proj_apply, hp₀]) y.2.1]
    exact y.2
  have hWu : ∀ y : U, (W (T p₀ y)).det ≠ 0 := fun y => by
    rw [hW _ y (s y) (hsv y)]
    exact (Matrix.isUnit_det_of_right_inverse ((finBasis ℝ E).toMatrix_mul_toMatrix_flip _)).ne_zero
  have hg : Continuous fun q : {q : OrientedFrameBundle o // proj q ∈ U} =>
      (W (T p₀ (proj q.1)))⁻¹ * W q.1 := by
    have h1 : Continuous fun q : {q : OrientedFrameBundle o // proj q ∈ U} =>
        (⟨proj q.1, q.2⟩ : U) :=
      (proj.continuous.comp continuous_subtype_val).subtype_mk _
    have h2 : Continuous fun y : U => W (T p₀ y) := hWc.comp_continuous hsc hsU
    have h3 : Continuous fun y : U => (W (T p₀ y))⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (h2.matrix_det.inv₀ hWu).smul h2.matrix_adjugate
    exact (h3.comp h1).matrix_mul (hWc.comp_continuous continuous_subtype_val fun q => q.2)
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((continuous_subtype_val.comp
      continuous_fst).prodMk (continuous_pi fun i => ?_)) _) _
    have h1 : Continuous fun z : U ×
        {A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ // 0 < A.det} =>
        t.toOpenPartialHomeomorph.symm ((z.1 : M), ∑ j, z.2.1 j i • (t ((T p₀ z.1).1.2 j)).2) :=
      t.continuousOn_invFun.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_finsetSum _ fun j _ => ((continuous_subtype_val.comp
          continuous_snd).matrix_elem j i).smul (((ht j).comp_continuous hsc hsU).comp
            continuous_fst))) fun z => t.mem_target.2 z.1.2.2
    refine h1.congr fun z => ?_
    rw [← t.mk_symm z.1.2.2]
    congr 1
    rw [← t.linearEquivAt_symm_apply (R := ℝ) _ z.1.2.2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hsv z.1 j, ← t.linearEquivAt_apply (R := ℝ) _ z.1.2.2,
      LinearEquiv.symm_apply_apply]
  refine ⟨U, hVo.inter t.open_baseSet, ⟨hxV, mem_baseSet_trivializationAt E _ x₀⟩,
    ⟨⟨fun q => (⟨proj q.1, q.2⟩, ⟨_, hpos q⟩), f, fun q => ?_, fun z => ?_⟩, ?_, hf⟩,
    fun q => rfl, fun y A i => ?_⟩
  · obtain ⟨⟨⟨y, v⟩, c, hc, hcv⟩, hq⟩ := q
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun i => ?_)))
    change (⟨y, ∑ j, ((W (T p₀ y))⁻¹ * W ⟨(y, v), c, hc, hcv⟩) j i • s ⟨y, hq⟩ j⟩ :
      TangentBundle I M) = v i
    rw [hA _ ⟨y, hq⟩ c hcv, Basis.sum_toMatrix_smul_self]
    exact (hcv i).symm
  · refine Prod.ext rfl (Subtype.ext ?_)
    obtain ⟨c, -, hcv⟩ := (f z).1.2
    change (W (T p₀ z.1))⁻¹ * W (f z).1 = z.2.1
    rw [hA (f z).1 z.1 c hcv]
    ext j i
    have h1 : ∑ j, z.2.1 j i • s z.1 j = c i := by
      simpa [f] using hcv i
    rw [Basis.toMatrix_apply, ← h1]
    simp [Finsupp.single_apply]
  · exact ((proj.continuous.comp continuous_subtype_val).subtype_mk _).prodMk (hg.subtype_mk _)
  · change ∑ j, A.1 j i • s y j = ∑ j, A.1 j i • ∑ k, (1 : Matrix _ _ ℝ) k j • s y k
    simp [Matrix.one_apply]

end Checks.OrientedFrames
