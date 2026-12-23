import Canon.BraidRep.Homological.Bigelow
import Canon.Lemmas.SingularHomology.ZeroSetDerivDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bigelow's pairing counts intersection points

The pairing of the ball `S̃` over the tine edges of the standard forks with a class of the covering
space is defined by local homology. For a torus that meets the translates `q^a t^b S̃` in finitely
many points, and transversely, it is computed here as the signed count of these points: each one
contributes its monomial `q^a t^b`, with the sign of the frame made of the unit vectors of the ball
and then those of the torus. The coordinates of a configuration of points `x_i + i y_i` are taken in
the order `(x_0, …, x_{n-1}, y_0, …, y_{n-1})`.

## Main results

* `Checks.PlatPairing.standardBallPairing_eq_sum`: the count for the image of a class of an
  arbitrary Hausdorff space that is positive at each point of intersection.
* `Checks.PlatPairing.standardBallPairing_torus`: the count for the torus `ℝ^n / ℤ^n`.
* `Checks.PlatPairing.sign_det_frame`: the sign at a point of a product of curves.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace Topology Braid
open Braid.PlatDisc

noncomputable section

namespace Checks.PlatPairing

variable {n : ℕ} (D : PlatDisc n) (c : D.BaseLift)

/-- The normal coordinates of the ball at a point over a configuration with one point in each strip
are the imaginary parts of these points. -/
theorem normalCoord_eq_im (x : range (D.sheet c)) (w : Config.Tuples D.marked n)
    (hw : ∀ i, w.1 i ∈ D.strip i) (h : LogCover.proj x.1 = mk w) (i : Fin n) :
    D.normalCoord c x i = (Config.point w i).im := by
  show (D.stripEntry i ⟨LogCover.proj x.1, D.proj_mem_of_mem_sheet c x.2⟩).im = _
  rw [show (⟨LogCover.proj x.1, D.proj_mem_of_mem_sheet c x.2⟩ : slots D.strip) =
    ⟨mk w, mem_image_of_mem _ hw⟩ from Subtype.ext h]
  exact congrArg (fun u : UnmarkedPoint D.marked => (u.1 : ℂ).im)
    (slotEntry_mk D.disjoint_strip D.isOpen_strip i w hw)

/-- The ball is the common zero set of its normal coordinates. -/
theorem range_standardBall :
    range (D.standardBall c) = Subtype.val '' (D.normalCoord c ⁻¹' {0}) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨D.standardBall c t, mem_range_self _⟩, funext fun i => ?_, rfl⟩
    refine (normalCoord_eq_im D c _ (D.edgeTuple t) (fun i => ?_) rfl i).trans (Complex.ofReal_im _)
    exact show ((t.1 i : ℝ) : ℂ).re ∈ Ioo _ _ by simpa using t.2 i
  · rintro ⟨⟨_, ⟨_, w, hw, rfl⟩, rfl⟩, h0, rfl⟩
    have him : ∀ i, (Config.point w i).im = 0 := fun i =>
      (normalCoord_eq_im D c ⟨_, mem_range_self _⟩ w hw rfl i).symm.trans (congrFun h0 i)
    refine ⟨⟨fun i => (Config.point w i).re, hw⟩, congrArg (D.sheet c) (Subtype.ext
      (congrArg mk (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))))⟩
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (him i).symm)

variable {X : Type} [TopologicalSpace X] (T : C(X, D.Cover))

/-- The translate `g⁻¹ T` of a map to the covering space, with the normal coordinates of the ball,
as a chart of the source. -/
def pulledChart (g : Multiplicative (ℤ × ℤ)) : ZeroSetChart X (Fin n → ℝ) where
  nhd := (fun x => g⁻¹ • T x) ⁻¹' range (D.sheet c)
  isOpen_nhd := (D.isOpen_range_sheet c).preimage ((continuous_const_smul g⁻¹).comp T.continuous)
  toMap := ⟨fun x => D.normalCoord c ⟨g⁻¹ • T x.1, x.2⟩,
    (D.normalCoord c).continuous.comp (((continuous_const_smul g⁻¹).comp
      (T.continuous.comp continuous_subtype_val)).subtype_mk _)⟩
  isClosed_zeroSet := by
    convert (D.isClosed_zero_normalCoord c).preimage
      ((continuous_const_smul g⁻¹).comp T.continuous) using 1
    ext x
    constructor
    · rintro ⟨x', h, rfl⟩
      exact ⟨⟨_, x'.2⟩, h, rfl⟩
    · rintro ⟨⟨y, hy⟩, h, e⟩
      obtain rfl : y = g⁻¹ • T x := e
      exact ⟨⟨x, hy⟩, h, rfl⟩

/-- The zeros of the chart are the points that the map sends to `g` times the ball. -/
theorem mem_zeroSet_pulledChart {g : Multiplicative (ℤ × ℤ)} {x : X} :
    x ∈ (pulledChart D c T g).zeroSet ↔ g⁻¹ • T x ∈ range (D.standardBall c) := by
  rw [range_standardBall]
  constructor
  · rintro ⟨x', h, rfl⟩
    exact ⟨⟨_, x'.2⟩, h, rfl⟩
  · rintro ⟨⟨y, hy⟩, h, e⟩
    obtain rfl : y = g⁻¹ • T x := e
    exact ⟨⟨x, hy⟩, h, rfl⟩

/-- The coefficients of the pairing are computed on the source of the map. -/
theorem coeff_standardBallPairing (μ : (singularChainComplexB ℤ X).homology n)
    (g : Multiplicative (ℤ × ℤ)) :
    (D.standardBallPairing c
      ((HomologicalComplex.homologyMap (singularChainMap ℤ T) n).hom μ)).coeff g =
        orientationFunctional n (((pulledChart D c T g).localClass ℤ n).hom μ) := by
  have h := ZeroSetChart.localClass_comp_map ℤ (D.sheetData c).chart (pulledChart D c T g)
    ((ZeroSetChart.smulMap g⁻¹ : C(D.Cover, D.Cover)).comp T) (fun x hx => hx)
    (fun x => rfl) (fun x hx => (D.sheetData c).chart.zeroSet_subset hx) n
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc] at h
  rw [← h]
  rfl

/-- The frame at a point of intersection: the unit vectors along the tine edges and then the images
of the unit vectors under the derivative `A` of the points of the other map, written in the
coordinates `(x_0, …, x_{n-1}, y_0, …, y_{n-1})` of the points `x_i + i y_i`. -/
def frame (A : (Fin n → ℝ) →L[ℝ] Fin n → ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 (Matrix.of fun i j => (A (Pi.single j 1) i).re) 0
    (Matrix.of fun i j => (A (Pi.single j 1) i).im)

/-- The imaginary parts of the derivative. -/
def imPart (A : (Fin n → ℝ) →L[ℝ] Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp ((ContinuousLinearMap.proj i).comp A)

/-- The determinant of the frame is that of the imaginary parts. -/
theorem det_frame (A : (Fin n → ℝ) →L[ℝ] Fin n → ℂ) : (frame A).det = (imPart A).det := by
  rw [frame, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix']
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [LinearMap.toMatrix'_apply]
  rfl

/-- The sign at a point of intersection with a product of curves.  Let the `i`-th point run along
the curve number `σ i` with velocity `v i`, transversely to its tine edge.  Then the sign is that of
the permutation `σ` times `(-1)^m`, with `m` the number of negative intersections of a tine edge and
its curve. -/
theorem sign_det_frame (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ) (hv : ∀ i, (v i).im ≠ 0)
    (A : (Fin n → ℝ) →L[ℝ] Fin n → ℂ) (hA : ∀ y i, A y i = y (σ i) * v i) :
    (SignType.sign (frame A).det : ℤ) =
      Equiv.Perm.sign σ * (-1) ^ (Finset.univ.filter fun i => (v i).im < 0).card := by
  have h : (Matrix.of fun i j => (A (Pi.single j 1) i).im) =
      (Matrix.diagonal fun j => (v (σ.symm j)).im).submatrix σ id := Matrix.ext fun i j => by
    rw [Matrix.of_apply, hA, Complex.im_ofReal_mul, Matrix.submatrix_apply, id,
      Matrix.diagonal_apply, Equiv.symm_apply_apply, Pi.single_apply, ite_mul, one_mul, zero_mul]
  have hs : ∀ s : Finset (Fin n), (SignType.sign (∏ i ∈ s, (v i).im) : ℤ) =
      (-1) ^ (s.filter fun i => (v i).im < 0).card := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, sign_mul, SignType.coe_mul, ih, Finset.filter_insert]
      rcases (hv i).lt_or_gt with h | h
      · rw [if_pos h, Finset.card_insert_of_notMem fun h => hi (Finset.mem_filter.1 h).1, pow_succ',
          sign_neg h]
        rfl
      · rw [if_neg h.not_gt, sign_pos h]
        exact one_mul _
  rw [frame, h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_permute,
    Matrix.det_diagonal, Equiv.prod_comp σ.symm fun i => (v i).im, sign_mul, SignType.coe_mul,
    hs]
  congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **The pairing counts intersection points.**  Let `T` be a map to the covering space from a space
with a class `μ` of degree `n`, such as a closed oriented manifold with its fundamental class.  Let
the image of `T` meet the translates of the ball `S̃` in finitely many points: the `k`-th at the
centre of a positive parametrisation `e k`, on the translate by `g k = q^a t^b`.  There `T` is a
tuple of points `z k` with the `i`-th on the `i`-th tine edge, and its derivative `A k` is
transverse to the ball.  Then the pairing is the sum of the `g k`, each with the sign of the frame
of the ball followed by that of `T`. -/
theorem standardBallPairing_eq_sum [T2Space X] (μ : (singularChainComplexB ℤ X).homology n)
    {J : Type} [Fintype J] (e : J → C(Fin n → ℝ, X)) (he : ∀ k, IsOpenEmbedding (e k))
    (hμ : ∀ k, orientationFunctional n
      (((ZeroSetChart.coordChart (e k) (he k)).localClass ℤ n).hom μ) = 1)
    (g : J → Multiplicative (ℤ × ℤ)) (hinj : Injective fun k => (g k, e k 0))
    (hT : ∀ h x, T x ∈ (fun y => h • y) '' range (D.standardBall c) ↔ ∃ k, g k = h ∧ e k 0 = x)
    (z : J → (Fin n → ℝ) → Fin n → ℂ)
    (hz : ∀ k, ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), ∃ w : Config.Tuples D.marked n,
      LogCover.proj (T (e k y)) = mk w ∧ Config.point w = z k y)
    (hz0 : ∀ k i, (z k 0 i).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)))
    (A : J → (Fin n → ℝ) →L[ℝ] Fin n → ℂ) (hA : ∀ k, HasFDerivAt (z k) (A k) 0)
    (hdet : ∀ k, (frame (A k)).det ≠ 0) :
    D.standardBallPairing c ((HomologicalComplex.homologyMap (singularChainMap ℤ T) n).hom μ) =
      ∑ k, MonoidAlgebra.single (g k) (SignType.sign (frame (A k)).det : ℤ) := by
  classical
  have hmem : ∀ h x, h⁻¹ • T x ∈ range (D.standardBall c) ↔ ∃ k, g k = h ∧ e k 0 = x := by
    intro h x
    rw [← hT]
    exact ⟨fun hx => ⟨_, hx, smul_inv_smul h _⟩, fun ⟨y, hy, hyx⟩ => by
      rw [← hyx, inv_smul_smul]
      exact hy⟩
  refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
  have key := ZeroSetChart.localClass_eq_sum_det ℤ (pulledChart D c T h)
    (I := {k // g k = h}) (fun k => e k.1) (fun k => he k.1)
    (fun k l hkl => Subtype.ext (hinj (Prod.ext (k.2.trans l.2.symm) hkl)))
    (fun k => (mem_zeroSet_pulledChart D c T).2 ((hmem h _).2 ⟨k.1, k.2, rfl⟩))
    (fun x hx => by
      obtain ⟨k, hk, hkx⟩ := (hmem h x).1 ((mem_zeroSet_pulledChart D c T).1 hx)
      exact ⟨⟨k, hk⟩, hkx⟩)
    (fun k y i => (z k.1 y i).im) (fun k => ?_) (fun k => imPart (A k.1)) (fun k => ?_)
    (fun k => by rw [← det_frame]; exact hdet k.1) (Fintype.card_fin n).symm
  · rw [coeff_standardBallPairing, key, ModuleCat.hom_sum, LinearMap.sum_apply, map_sum,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun k => g k = h)
      (p := fun k => g k = h) (by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (congrArg (orientationFunctional n) (int_smul_eq_zsmul _ _ _)).trans ?_
    rw [map_zsmul, hμ, smul_eq_mul, mul_one, ← det_frame]
    rcases lt_or_gt_of_ne (hdet k.1) with hk | hk
    · rw [if_neg hk.not_gt, sign_neg hk]
      rfl
    · rw [if_pos hk, sign_pos hk]
      rfl
  · have hre : ∀ i, ∀ᶠ y in 𝓝 (0 : Fin n → ℝ),
        (z k.1 y i).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)) := fun i =>
      (Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp
        (hA k.1).continuousAt)).eventually (isOpen_Ioo.mem_nhds (hz0 k.1 i))
    filter_upwards [hz k.1, Filter.eventually_all.2 hre] with y ⟨w, hw, hwz⟩ hy hmem
    refine funext fun i => (normalCoord_eq_im D c _ w (fun i => ?_) hw i).trans (by rw [hwz])
    have h := hy i
    rw [← hwz] at h
    exact h
  · exact hasFDerivAt_pi'.2 fun i =>
      Complex.imCLM.hasFDerivAt.comp (0 : Fin n → ℝ) (hasFDerivAt_pi'.1 (hA k.1) i)

/-- The parametrisations of the torus `ℝ^n / ℤ^n` by translates of one cube are positive. -/
theorem orientationFunctional_param (a : Manifold.FlatTorus n) :
    orientationFunctional n (((ZeroSetChart.coordChart (Manifold.FlatTorus.param a)
      (Manifold.FlatTorus.isOpenEmbedding_param a)).localClass ℤ n).hom
        (Manifold.FlatTorus.torusClass n)) = 1 := by
  have : PathConnectedSpace (Manifold.FlatTorus n) :=
    Manifold.FlatTorus.proj_surjective.pathConnectedSpace Manifold.FlatTorus.continuous_proj
  let γ := PathConnectedSpace.somePath a 0
  have hh : (⟨fun x => a + x, continuous_const_add a⟩ :
      C(Manifold.FlatTorus n, Manifold.FlatTorus n)).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p => γ p.1 + p.2
       continuous_toFun := (γ.continuous.comp continuous_fst).add continuous_snd
       map_zero_left := fun x => by simp
       map_one_left := fun x => by simp }⟩
  rw [← ZeroSetChart.localClass_coordChart_eq_of_homotopic ℤ (Manifold.FlatTorus.param 0)
    (Manifold.FlatTorus.param a) (Manifold.FlatTorus.isOpenEmbedding_param 0)
    (Manifold.FlatTorus.isOpenEmbedding_param a) _ hh (add_right_injective a)
    (fun y => funext fun j => ?_)]
  · exact Classical.choose_spec (exists_orientationFunctional n)
  · show a j + (0 + Manifold.FlatTorus.arc (y j)) = a j + Manifold.FlatTorus.arc (y j)
    rw [zero_add]

/-- **The pairing with a torus.**  Let the torus `ℝ^n / ℤ^n` meet the translates of the ball `S̃` in
finitely many points, the `k`-th at `θ k` on the translate by `g k = q^a t^b`, and transversely.
Then the pairing of `S̃` with the torus is the sum of the `g k` with the signs of these
intersections. -/
theorem standardBallPairing_torus (T : C(Manifold.FlatTorus n, D.Cover)) {J : Type} [Fintype J]
    (θ : J → Manifold.FlatTorus n) (g : J → Multiplicative (ℤ × ℤ))
    (hinj : Injective fun k => (g k, θ k))
    (hT : ∀ h x, T x ∈ (fun y => h • y) '' range (D.standardBall c) ↔ ∃ k, g k = h ∧ θ k = x)
    (z : J → (Fin n → ℝ) → Fin n → ℂ)
    (hz : ∀ k, ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), ∃ w : Config.Tuples D.marked n,
      LogCover.proj (T (θ k + Manifold.FlatTorus.proj (WithLp.toLp 2 y))) = mk w ∧
        Config.point w = z k y)
    (hz0 : ∀ k i, (z k 0 i).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)))
    (A : J → (Fin n → ℝ) →L[ℝ] Fin n → ℂ) (hA : ∀ k, HasFDerivAt (z k) (A k) 0)
    (hdet : ∀ k, (frame (A k)).det ≠ 0) :
    D.standardBallPairing c ((HomologicalComplex.homologyMap (singularChainMap ℤ T) n).hom
        (Manifold.FlatTorus.torusClass n)) =
      ∑ k, MonoidAlgebra.single (g k) (SignType.sign (frame (A k)).det : ℤ) := by
  let φ : (Fin n → ℝ) → Fin n → ℝ := fun y i => Real.arctan (y i) / Real.pi
  have hφ0 : φ 0 = 0 := funext fun i => by simp [φ]
  have hφ : HasFDerivAt φ ((Real.pi⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    have h := ((Real.hasDerivAt_arctan 0).div_const Real.pi).hasFDerivAt.comp (0 : Fin n → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
    convert! h using 1
    ext y
    simp [div_eq_inv_mul]
    exact mul_comm _ _
  have hscale : ∀ k, (frame ((A k).comp ((Real.pi⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _))).det =
      Real.pi⁻¹ ^ n * (frame (A k)).det := fun k => by
    have h : (imPart ((A k).comp ((Real.pi⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _)) :
        (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) = Real.pi⁻¹ • (imPart (A k) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) :=
      LinearMap.ext fun y => funext fun i => by
        show (A k (Real.pi⁻¹ • y) i).im = Real.pi⁻¹ * (A k y i).im
        rw [map_smul, Pi.smul_apply, Complex.smul_im, smul_eq_mul]
    rw [det_frame, det_frame, ContinuousLinearMap.det, h, LinearMap.det_smul,
      Module.finrank_fin_fun]
  have hpos : 0 < Real.pi⁻¹ ^ n := by positivity
  refine (standardBallPairing_eq_sum D c T _ (fun k => Manifold.FlatTorus.param (θ k))
    (fun k => Manifold.FlatTorus.isOpenEmbedding_param _) (fun k => orientationFunctional_param _)
    g (by simpa using hinj) (by simpa using hT) (fun k y => z k (φ y)) (fun k => ?_)
    (fun k i => by rw [hφ0]; exact hz0 k i) _ (fun k => HasFDerivAt.comp (0 : Fin n → ℝ)
      (by rw [hφ0]; exact hA k) hφ) fun k => by
        rw [hscale]
        exact mul_ne_zero hpos.ne' (hdet k)).trans ?_
  · have h0 : Filter.Tendsto φ (𝓝 0) (𝓝 0) := by
      have := hφ.continuousAt.tendsto
      rwa [hφ0] at this
    exact h0.eventually (hz k)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hscale, sign_mul, sign_pos hpos, one_mul]

end Checks.PlatPairing
