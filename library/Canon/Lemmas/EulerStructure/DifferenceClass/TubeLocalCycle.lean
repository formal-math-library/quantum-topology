/-
The prism over a meridian disc of a solid torus represents the orientation.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.EulerStructure.DifferenceClass.TubePrism
import Canon.Lemmas.FurtherTheory.ChargeChern.SolidTorus
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# The prism of a solid torus represents the orientation

In an oriented three-manifold the prism over a meridian disc of a solid torus, carried once along
the knot, represents the orientation at the points of the solid torus, if the coordinates of the
solid torus are positive.

## Main definitions

* `SpinorCocycle.tubeFrame he V p`: the differential of the coordinates in a frame.

## Main results

* `SpinorCocycle.isLocalCycleAt_tubePrism`: the prism represents the orientation.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex PoleDegree Module
  FloerAnalysis.SpinClass FurtherTheory.IsEulerChernClass
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace SpinorCocycle

/-- The determinant of the images of three vectors. -/
theorem det₃_map (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) (u v w : ℝ × ℂ) :
    det₃ (A u) (A v) (A w) =
      det₃ u v w * det₃ (A (1, 0)) (A (0, 1)) (A (0, Complex.I)) := by
  have h : ∀ p : ℝ × ℂ, A p = p.1 • A (1, 0) + p.2.re • A (0, 1) + p.2.im • A (0, Complex.I) :=
    fun p => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      refine congrArg A (Prod.ext (by simp) (by simp [Complex.re_add_im]))
  rw [h u, h v, h w]
  simp only [det₃, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates of a tangent vector in the frame, linearly. -/
def frameCoordLinear (x : M) : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ × ℂ :=
  (he.coeff 0 x).prod (Complex.equivRealProdLm.symm.toLinearMap ∘ₗ
    (he.coeff 1 x).prod (he.coeff 2 x))

/-- The differential of the coordinates of a solid torus, in a frame. -/
def tubeFrame (V : ℝ × ℂ → M) (p : ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
  (frameCoordLinear he (V p)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V p).toLinearMap

/-- The values of the differential. -/
theorem tubeFrame_apply (V : ℝ × ℂ → M) (p v : ℝ × ℂ) :
    tubeFrame he V p v = frameCoord he (V p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V p v) :=
  rfl

/-- The differential is injective. -/
theorem tubeFrame_injective {V : ℝ × ℂ → M} (hV : IsSolidTorus (𝓡 3) V) (p : ℝ × ℂ) :
    Function.Injective (tubeFrame he V p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => hV.mfderiv_injective p ?_
  refine Eq.trans ?_ (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V p)).symm
  by_contra h
  exact frameCoord_ne_zero he h hv

/-- The centre of the triangle has equal coordinates. -/
theorem eq_third_of_toMap_discTriangle {x : stdSimplex ℝ (Fin 3)} (h : toMap discTriangle x = 0)
    (i : Fin 3) : x i = 1 / 3 := by
  rw [discTriangle, tri, affineSimplex, toMap_ofMap] at h
  replace h : affine ![corner 0, corner 1, corner 2] x = 0 := h
  have hs := stdSimplex.sum_eq_one x
  rw [Fin.sum_univ_three] at hs
  have h3 : √3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [affine_apply, Fin.sum_univ_three, corner] at h1 h2
  have h4 : x 1 = x 2 := by
    have : √3 * (2 * (x 1 - x 2)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h3]
  fin_cases i <;> simp <;> linarith

/-- The vertices of the triangle under the simplices of the prism, listed. -/
theorem predAbove_eq (i : Fin 3) (k : Fin 4) :
    i.predAbove k = ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]] i k := by
  decide +revert

/-- The vertices of the simplices of the prism. -/
def prismVertex (i : Fin 3) (k : Fin 4) : ℝ × ℂ :=
  (if i.castSucc < k then 2 * π else 0, corner (i.predAbove k))

/-- A simplex of the prism in affine coordinates. -/
theorem affine_prismVertex (i : Fin 3) (t : stdSimplex ℝ (Fin 4)) :
    affine (prismVertex i) t = (2 * π * (prismMap i t).2, toMap discTriangle (prismMap i t).1) := by
  have h2 : toMap discTriangle (prismMap i t).1 = affine (corner ∘ i.predAbove) t := by
    rw [discTriangle, tri, affineSimplex, toMap_ofMap]
    refine Eq.trans ?_ (affine_map corner i.predAbove t)
    refine congrArg (fun p => affine p (stdSimplex.map i.predAbove t)) (funext fun k => ?_)
    fin_cases k <;> rfl
  rw [h2]
  show _ = (2 * π * (coordSum (Finset.univ.filter fun k => i.castSucc < k) t : ℝ), _)
  rw [coe_coordSum, Finset.sum_filter]
  refine Prod.ext ?_ ?_
  · simp [affine_apply, prismVertex, Prod.fst_sum, Finset.mul_sum, mul_comm]
  · simp [affine_apply, prismVertex, Prod.snd_sum]

variable {o : Manifold.Orientation (𝓡 3) M} (F : InstantonFloer.Closed.OrientedFrame o)

/-- A basis with a negative determinant has the opposite orientation. -/
theorem _root_.Module.Basis.orientation_eq_neg_of_det_neg {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B b : Basis (Fin 3) ℝ W} (h : B.det b < 0) : b.orientation = -B.orientation :=
  (Basis.orientation_eq_or_eq_neg B b.orientation).resolve_left fun h' =>
    h.not_gt ((Basis.orientation_eq_iff_det_pos B b).1 h'.symm)

/-- Three vectors with a negative determinant in a positive frame are a negative basis. -/
theorem exists_basis_of_det₃_neg {y : M} {w : Fin 3 → TangentSpace (𝓡 3) y}
    (hw : det₃ (frameCoord F.isFrame y (w 0)) (frameCoord F.isFrame y (w 1))
      (frameCoord F.isFrame y (w 2)) < 0) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y),
      (∀ i, b i = w (finCongr finrank_euclideanSpace_fin i)) ∧ b.orientation = -o.toFun y := by
  let B := F.isFrame.toBasisAt (mem_univ y)
  have hdet : B.det w = det₃ (frameCoord F.isFrame y (w 0)) (frameCoord F.isFrame y (w 1))
      (frameCoord F.isFrame y (w 2)) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    have hc : ∀ (i : Fin 3) (v : TangentSpace (𝓡 3) y), F.isFrame.coeff i y v = B.repr v i :=
      fun i v => by simp [IsLocalFrameOn.coeff, B]
    simp only [Basis.toMatrix_apply, det₃, frameCoord, hc]
    ring
  obtain ⟨hli, hsp⟩ := B.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (hdet.trans_ne hw.ne))
  let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) := Basis.mk hli hsp.ge
  have hb : ⇑b = w := Basis.coe_mk _ _
  refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin.symm), fun i => ?_, ?_⟩
  · rw [Basis.reindex_apply, hb]
    rfl
  · rw [← F.positive y, Basis.orientation_reindex, Basis.orientation_reindex]
    rw [Basis.orientation_eq_neg_of_det_neg (B := B) (b := b) (by rw [hb, hdet]; exact hw),
      _root_.Orientation.reindex_neg]

/-- **The prism represents the orientation** at a point of the knot, if the coordinates of the solid
torus are positive there. -/
theorem isLocalCycleAt_tubePrism {V : ℝ × ℂ → M} (hV : IsSolidTorus (𝓡 3) V)
    (hp : 0 < det₃ (tubeFrame F.isFrame V (π, 0) (1, 0)) (tubeFrame F.isFrame V (π, 0) (0, 1))
      (tubeFrame F.isFrame V (π, 0) (0, Complex.I))) :
    Manifold.IsLocalCycleAt o (tubePrism ⟨V, hV.continuous⟩) (V (π, 0)) := by
  have hπ := Real.pi_pos
  set D : Set (ℝ × ℂ) := Icc 0 (2 * π) ×ˢ univ
  have hD : D ∈ 𝓝 ((π, 0) : ℝ × ℂ) :=
    prod_mem_nhds (Icc_mem_nhds hπ (by linarith)) Filter.univ_mem
  have hDV : ∀ q ∈ D, V q = V (π, 0) → q = (π, 0) := fun q hq h => by
    obtain ⟨h2, k, hk⟩ := (hV.2 _ _).1 h
    have h3 := hq.1
    simp only [mem_Icc] at hk h3
    have h4 : (k : ℝ) < 1 := by nlinarith
    have h5 : (-1 : ℝ) < k := by nlinarith
    obtain rfl : k = 0 := by
      have h4' : k < 1 := by exact_mod_cast h4
      have h5' : -1 < k := by exact_mod_cast h5
      omega
    exact Prod.ext (by simpa [sub_eq_zero] using hk) h2
  have hmem : ∀ i t, affine (prismVertex i) t ∈ D := fun i t => by
    rw [affine_prismVertex]
    exact ⟨⟨mul_nonneg (by positivity) (prismMap i t).2.2.1,
      mul_le_of_le_one_right (by positivity) (prismMap i t).2.2.2⟩, mem_univ _⟩
  have hs : ∀ i, prismSimplex (tubeHomotopy ⟨V, hV.continuous⟩) discTriangle i =
      affineSimplexOn (hV.continuous.continuousOn (s := D)) (prismVertex i) (hmem i) := fun i => by
    refine ext_toMap fun t => ?_
    rw [prismSimplex, affineSimplexOn, toMap_ofMap, toMap_ofMap]
    show V _ = V (affine (prismVertex i) t)
    rw [affine_prismVertex]
    rfl
  -- the outer simplices miss the point
  have hout : ∀ i : Fin 3, i ≠ 1 →
      Finsupp.single (prismSimplex (tubeHomotopy ⟨V, hV.continuous⟩) discTriangle i) (1 : ℤ) ∈
        singularChainsIn M {V (π, 0)}ᶜ 3 := fun i hi => by
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t ht => ?_) 1
    rw [hs, affineSimplexOn, toMap_ofMap] at ht
    have h := hDV _ (hmem i t) ht
    rw [affine_prismVertex] at h
    have h1 : 2 * π * ((prismMap i t).2 : ℝ) = π := congrArg Prod.fst h
    have h2 := eq_third_of_toMap_discTriangle (congrArg Prod.snd h)
    have h3 : ((prismMap i t).2 : ℝ) = 1 / 2 := by
      field_simp at h1 ⊢
      linarith
    have h4 := stdSimplex.sum_eq_one t
    have h5 := fun k => stdSimplex.zero_le t k
    rw [Fin.sum_univ_four] at h4
    have h6 : ∀ k : Fin 3, ∑ j : Fin 4, (if i.predAbove j = k then t j else 0) = (1 / 3 : ℝ) :=
      fun k => by rw [← h2 k, ← Finset.sum_filter]; exact (stdSimplex_map_apply _ t k).symm
    have h7 : ∑ j : Fin 4, (if i.castSucc < j then t j else 0) = (1 / 2 : ℝ) := by
      rw [← h3, ← Finset.sum_filter]
      rfl
    obtain rfl | rfl := (by decide : ∀ i : Fin 3, i ≠ 1 → i = 0 ∨ i = 2) i hi
    · have h8 := h6 0
      simp [Fin.sum_univ_four, predAbove_eq] at h7 h8
      linarith [h5 1]
    · have h8 := h6 2
      simp [Fin.sum_univ_four, predAbove_eq] at h7 h8
      linarith [h5 2]
  -- the middle simplex is around the point
  have hmid : Manifold.IsLocalCycleAt o (Finsupp.single (prismSimplex
      (tubeHomotopy ⟨V, hV.continuous⟩) discTriangle 1) (-1)) (V (π, 0)) := by
    let L : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (hV.1 (π, 0)).mfderivToContinuousLinearEquiv (by simp)
    have hL : HasFDerivAt (fun q => extChartAt (𝓡 3) (V (π, 0)) (V q))
        (L : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (π, 0) :=
      ((hV.contMDiff (π, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt (by simp)
    obtain ⟨b, hb, hbo⟩ := exists_basis_of_det₃_neg F (y := V (π, 0))
      (w := fun j => L (prismVertex 1 j.succ - prismVertex 1 0)) (by
        refine (det₃_map (tubeFrame F.isFrame V (π, 0)) _ _ _).trans_lt ?_
        refine mul_neg_of_neg_of_pos ?_ hp
        have h3 : 0 < √3 := by positivity
        simp [det₃, prismVertex, predAbove_eq, corner]
        nlinarith [mul_pos hπ h3])
    rw [hs]
    exact Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq finrank_euclideanSpace_fin
      hV.continuous.continuousOn hD rfl BoundarylessManifold.isInteriorPoint hDV L hL _ (hmem 1)
      ⟨![1 / 3, 1 / 6, 1 / 6, 1 / 3], fun k => by fin_cases k <;> simp,
        by simp [Fin.sum_univ_four]; norm_num⟩
      (fun k => by
        show (0 : ℝ) < ![1 / 3, 1 / 6, 1 / 6, 1 / 3] k
        fin_cases k <;> simp) (by
          rw [affine_apply]
          show ∑ k, ![1 / 3, 1 / 6, 1 / 6, 1 / 3] k • prismVertex 1 k = ((π, 0) : ℝ × ℂ)
          refine Prod.ext ?_ (Complex.ext ?_ ?_)
          · simp [Fin.sum_univ_four, prismVertex]
            ring
          · simp [Fin.sum_univ_four, prismVertex, predAbove_eq, corner]
            ring
          · simp [Fin.sum_univ_four, prismVertex, predAbove_eq, corner]
            ring) b (fun i k hk => by
          rw [hb]
          refine congrArg (fun j => L (prismVertex 1 j - prismVertex 1 0)) (Fin.ext ?_)
          simp [hk]) (-1) (Or.inr ⟨hbo, rfl⟩)
  have hrel := ((HomologousRel.of_mem (hout 0 (by decide))).add (HomologousRel.refl _
    (Finsupp.single (prismSimplex (tubeHomotopy ⟨V, hV.continuous⟩) discTriangle 1)
      (-1 : ℤ)))).add (HomologousRel.of_mem (hout 2 (by decide)))
  rw [zero_add, add_zero] at hrel
  refine hmid.of_homologousRel ?_
  rw [tubePrism, prismOperator_single, one_smul, Fin.sum_univ_three]
  simpa using hrel.symm

end SpinorCocycle
