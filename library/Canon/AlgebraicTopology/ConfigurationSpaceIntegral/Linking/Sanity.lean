import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Linking
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary.Line
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary.SignedPoint
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary.TotalSign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Filter Manifold
open scoped Topology ContDiff

noncomputable section

universe u

namespace Manifold.GeometricChain.LinkingSanity

open ComplementaryLemmas ComplementaryLemmas.ChainBoundary

/-- The intersection number is additive in the second chain. -/
theorem intersectionNumber_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {a b : ℕ} (oX : X → _root_.Orientation ℝ E (Fin (a + b)))
    (c : GeometricChain.{u} I X a) (d d' : GeometricChain.{u} I X b) :
    c.intersectionNumber oX (d - d') = c.intersectionNumber oX d - c.intersectionNumber oX d' := by
  rw [intersectionNumber, intersectionNumber, intersectionNumber, ← Finsupp.sum_sub]
  exact Finset.sum_congr rfl fun σ _ ↦ Finsupp.sum_sub_index fun τ r r' ↦ by ring

/-- The points `x` and `y` of the line with the signs `1` and `-1`. -/
abbrev pair (x y : ℝ) : GeometricChain.{0} 𝓘(ℝ, ℝ) ℝ 0 :=
  .single (point 𝓘(ℝ, ℝ) x) 1 - .single (point 𝓘(ℝ, ℝ) y) 1

/-- The points of a pair. -/
theorem mem_support_pair {x y : ℝ} {τ : OrientedCornerMap.{0} 𝓘(ℝ, ℝ) ℝ 0}
    (hτ : τ ∈ (pair x y).support) (q : τ.carrier) : τ.toFun q = x ∨ τ.toFun q = y := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h <;>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  exacts [Or.inl rfl, Or.inr rfl]

/-- The linking datum of two pairs of points `b - a` and `y - x` of the line, all different, with
the segment from `a` to `b`. -/
def pairDatum {a b x y : ℝ} (hab : a ≠ b) (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    LinkingDatum (pair b a) (pair y x) where
  chain := .single (lineSegment a b) 1
  isChainBoundary_chain := isChainBoundary_lineSegment a b
  exists_isChainBoundary := ⟨_, isChainBoundary_lineSegment x y⟩
  disjoint := by
    rw [Set.disjoint_iff]
    rintro z ⟨h1, h2⟩
    obtain ⟨σ, hσ, p, rfl⟩ := mem_iUnion₂.1 h1
    obtain ⟨τ, hτ, q, hq⟩ := mem_iUnion₂.1 h2
    rcases mem_support_pair hσ p with h | h <;> rcases mem_support_pair hτ q with h' | h' <;>
      rw [h, h'] at hq
    exacts [hy.2 hq, hx.2 hq, hy.1 hq, hx.1 hq]
  isStrataTransverse := isStrataTransverse_lineSegment hab fun τ hτ q ↦ by
    rcases mem_support_pair hτ q with h | h <;> rw [h]
    exacts [hy, hx]

/-- The linking number of two pairs of points of the line: the number of the points of the second
pair on the segment of the first one, with signs. -/
theorem linkingNumber_pairDatum {a b x y : ℝ} (hab : a ≠ b) (hx : x ≠ a ∧ x ≠ b)
    (hy : y ≠ a ∧ y ≠ b) : linkingNumber increasing (pairDatum hab hx hy) =
      OrientedCornerMap.intersectionNumber increasing
          (lineSegment a b : OrientedCornerMap 𝓘(ℝ, ℝ) ℝ (0 + 1)) (point 𝓘(ℝ, ℝ) y) -
        OrientedCornerMap.intersectionNumber increasing
          (lineSegment a b : OrientedCornerMap 𝓘(ℝ, ℝ) ℝ (0 + 1)) (point 𝓘(ℝ, ℝ) x) := by
  refine (intersectionNumber_sub _ _ _ _).trans ?_
  simp only [intersectionNumber, pairDatum]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_mul,
    one_mul]

/-- In the line the pairs `2 - 0` and `1 - 3` are linked: their linking number is the classical
one in dimension zero, `1`. -/
theorem linkingNumber_linked : linkingNumber increasing (pairDatum (a := 0) (b := 2) (x := 3)
    (y := 1) (by norm_num) (by norm_num) (by norm_num)) = 1 := by
  rw [linkingNumber_pairDatum, intersectionNumber_lineSegment_of_mem one_pos one_lt_two,
    intersectionNumber_lineSegment_of_notMem fun h ↦ by
      rw [uIcc_of_le zero_le_two] at h; exact absurd h.2 (by norm_num)]
  simp

/-- The pairs `3 - 0` and `1 - 2` are not linked: their linking number is zero. -/
theorem linkingNumber_nested : linkingNumber increasing (pairDatum (a := 0) (b := 3) (x := 2)
    (y := 1) (by norm_num) (by norm_num) (by norm_num)) = 0 := by
  rw [linkingNumber_pairDatum, intersectionNumber_lineSegment_of_mem one_pos (by norm_num),
    intersectionNumber_lineSegment_of_mem two_pos (by norm_num), sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {p q : ℕ}
  {c : GeometricChain.{u} I X p} {c' : GeometricChain.{u} I X q}

/-- A cycle that bounds no chain is not linked with anything. -/
theorem isEmpty_linkingDatum_of_forall_not (h : ∀ d, ¬ IsChainBoundary c d) :
    IsEmpty (LinkingDatum c c') :=
  ⟨fun L ↦ h L.chain L.isChainBoundary_chain⟩

/-- Nothing is linked with a cycle that bounds no chain. -/
theorem isEmpty_linkingDatum_of_forall_not' (h : ∀ d, ¬ IsChainBoundary c' d) :
    IsEmpty (LinkingDatum c c') :=
  ⟨fun L ↦ L.exists_isChainBoundary.elim h⟩

/-- Nothing is linked with a single point, which bounds no chain. So on a closed oriented manifold
the cycle zero and a point have no linking number, although the manifold, which has boundary zero,
meets the point once and the chain zero does not meet it. -/
theorem isEmpty_linkingDatum_point {c : GeometricChain.{0} I X p} (x : X) :
    IsEmpty (LinkingDatum c (.single (point I x) 1 : GeometricChain I X 0)) :=
  isEmpty_linkingDatum_of_forall_not' fun _ h ↦ by
    have := pointSum_one_of_isChainBoundary h
    simp [pointSum_point] at this

/-- Cycles that meet have no linking datum. -/
theorem isEmpty_linkingDatum_of_meet {σ : OrientedCornerMap.{u} I X p}
    {τ : OrientedCornerMap.{u} I X q} (hσ : σ ∈ c.support) (hτ : τ ∈ c'.support)
    (x : σ.carrier) (y : τ.carrier) (h : σ.toFun x = τ.toFun y) :
    IsEmpty (LinkingDatum c c') :=
  ⟨fun L ↦ Set.disjoint_left.1 L.disjoint (mem_iUnion₂.2 ⟨σ, hσ, x, rfl⟩)
    (mem_iUnion₂.2 ⟨τ, hτ, y, h.symm⟩)⟩

end Manifold.GeometricChain.LinkingSanity

namespace ComplementaryLemmas.CoorientationSanity

open ChainBoundary

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc uniqueQuadrant

/-- The end `1` of the interval, as a chain of the boundary, is cooriented by the map to the point
`1` of `S⁰` exactly when its sign is `1`. -/
theorem isCoorientedBy_end_iff (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :
    IsCoorientedBy (I := modelWithCornersEuclideanQuadrant 1) (n := 0) (d := 0) segmentOrientation
      (A := {(1 : Icc (0 : ℝ) 1)}) (fun _ ↦ plus) (fun _ ↦ ()) (.single (signedPoint _ 1 o) 1) ↔
        o = positiveOrientation := by
  constructor
  · intro h
    refine (Orientation.eq_or_eq_neg_of_isEmpty o).resolve_right ?_
    rintro rfl
    have hν := (Bordism.Corners.isOutwardPointing_Icc (z := 1) (Or.inr rfl)
      (EuclideanSpace.single 0 (-1))).2 (by simp)
    have h1 := (h (signedPoint _ 1 (-positiveOrientation)) (by simp) (0 : EuclideanQuadrant 0)
      (mem_interior_zero _) (Function.injective_of_subsingleton _) ⟨1, rfl⟩ rfl _ hν finZeroElim
      (neg_positiveOrientation_neg _).ne finZeroElim finZeroElim finZeroElim finZeroElim).2
      (by rw [sphereOrientationForm_plus]; exact one_pos)
    exact absurd h1 (mul_neg_of_neg_of_pos (neg_positiveOrientation_neg _)
      (segmentOrientation_one_pos hν _ _)).not_gt
  · rintro rfl σ hσ p - D - ⟨_, rfl⟩ - ν hν e - γ w u -
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
    exact iff_of_true (mul_pos (positiveOrientation_pos _) (segmentOrientation_one_pos hν _ _))
      (by rw [sphereOrientationForm_plus]; exact one_pos)

/-- The origin of the half-plane. -/
def origin : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩

/-- The boundary line of the half-plane, wrapped around the circle. -/
def wrap (x : {x : EuclideanHalfSpace 2 | x.1 0 = 0}) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos (x.1.1 1), Real.sin (x.1.1 1)], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- The velocity of a curve in the half-plane. -/
theorem hasDerivAt_of_hasMFDerivAt {γ : ℝ → EuclideanHalfSpace 2} {w : EuclideanSpace ℝ (Fin 2)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0 (ContinuousLinearMap.toSpanSingleton ℝ w)) :
    HasDerivAt (fun t ↦ (γ t).1) w 0 := by
  have h2 := h.2
  rw [ModelWithCorners.range_eq_univ] at h2
  have h3 : HasFDerivWithinAt (fun t ↦ (γ t).1) (ContinuousLinearMap.toSpanSingleton ℝ w)
    univ (0 : ℝ) := h2
  simpa using (hasFDerivWithinAt_univ.1 h3).hasDerivAt

/-- The origin, as a chain of the boundary of the half-plane, is cooriented by the map that wraps
the boundary around the circle exactly when its sign is `-1`: the outward vector `-e_0` and the
direction `e_1` are a negative frame of the plane. -/
theorem isCoorientedBy_origin_iff (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :
    IsCoorientedBy (I := 𝓡∂ 2) (n := 0) (d := 1)
      (fun _ ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) wrap (fun _ ↦ ())
      (.single (signedPoint _ origin o) 1) ↔ o = -positiveOrientation := by
  have hform (u : Fin 1 → EuclideanSpace ℝ (Fin (1 + 1))) :
      EuclideanSpace.sphereOrientationForm 1 (wrap ⟨origin, rfl⟩) u = u 0 1 := by
    simp [EuclideanSpace.sphereOrientationForm, Module.Basis.det_apply, wrap, origin,
      Module.Basis.toMatrix_apply, Matrix.det_fin_two]
  obtain ⟨r, hr, ho⟩ := exists_someVector_eq _
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_ne_zero
  replace ho (ν : EuclideanSpace ℝ (Fin 2)) (e : Fin 0 → EuclideanSpace ℝ (Fin 2))
      (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) (hw : w 0 0 = 0) : Module.Ray.someVector
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
          (Fin.append (Matrix.vecCons ν e) w) = r * (ν 0 * w 0 1) := by
    refine (ho _).trans (congrArg _ ?_)
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, Fin.append, Fin.addCases, hw]
  have hv {γ : ℝ → {x : EuclideanHalfSpace 2 | x.1 0 = 0}} {w : EuclideanSpace ℝ (Fin 2)}
      {u : EuclideanSpace ℝ (Fin (1 + 1))} (h0 : γ 0 = ⟨origin, rfl⟩)
      (hw : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t ↦ (γ t : EuclideanHalfSpace 2)) 0
        (ContinuousLinearMap.toSpanSingleton ℝ w))
      (hu : HasDerivAt (fun t ↦ (wrap (γ t) : EuclideanSpace ℝ (Fin (1 + 1)))) u 0) :
      w 0 = 0 ∧ u 1 = w 1 := by
    have h1 := hasDerivAt_of_hasMFDerivAt hw
    have h2 (i : Fin 2) : HasDerivAt (fun t ↦ (γ t).1.1 i) (w i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun t ↦ Real.sin ((γ t).1.1 1)) (u 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hu
    refine ⟨(h2 0).unique ?_, h3.unique ?_⟩
    · rw [show (fun t ↦ (γ t).1.1 0) = fun _ ↦ 0 from funext fun t ↦ (γ t).2]
      exact hasDerivAt_const _ _
    · simpa [h0, origin] using HasDerivAt.sin (h2 1)
  constructor
  · intro h
    refine (Orientation.eq_or_eq_neg_of_isEmpty o).resolve_left ?_
    rintro rfl
    let γ : ℝ → {x : EuclideanHalfSpace 2 | x.1 0 = 0} := fun t ↦
      ⟨⟨EuclideanSpace.single 1 t, by simp⟩, by simp⟩
    have hγ : HasDerivAt (fun t ↦ (γ t).1.1) (EuclideanSpace.single 1 1) 0 := by
      have : (fun t ↦ (γ t).1.1) = fun t : ℝ ↦ t • EuclideanSpace.single 1 1 :=
        funext fun t ↦ by ext i; simp [γ]
      rw [this]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have h1 := (h (signedPoint _ origin positiveOrientation) (by simp) (0 : EuclideanQuadrant 0)
      (mem_interior_zero _) (Function.injective_of_subsingleton _) ⟨origin, rfl⟩ rfl
      (EuclideanSpace.single 0 (-1)) ?_ finZeroElim (positiveOrientation_pos _).ne' (fun _ ↦ γ)
      (fun _ ↦ EuclideanSpace.single 1 1) (fun _ ↦ EuclideanSpace.single 1 1) fun _ ↦
        ⟨?_, fun _ ↦ rfl, ⟨?_, hγ.hasFDerivAt.hasFDerivWithinAt⟩, ?_⟩).2 ?_
    · rw [ho _ _ _ (by simp)] at h1
      exact absurd h1 (mul_neg_of_pos_of_neg (positiveOrientation_pos _) (by simp [hr])).not_gt
    · refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨?_, by simp⟩
      rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
      rfl
    · exact Subtype.ext (Subtype.ext (by simp [γ, origin]))
    · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 hγ.continuousAt
    · have : (fun t ↦ (wrap (γ t) : EuclideanSpace ℝ (Fin (1 + 1)))) = fun t ↦
          Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1 :=
        funext fun t ↦ by ext i; fin_cases i <;> simp [γ, wrap]
      rw [this]
      have hcos := (Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      have hsin := (Real.hasDerivAt_sin 0).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      refine (hcos.add hsin).congr_deriv ?_
      simp
    · rw [hform]
      simp
  · rintro rfl σ hσ p - D - ⟨_, _⟩ hx ν hν e - γ w u hγ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
    obtain rfl : _ = origin := hx
    obtain ⟨hγ, -, hw, hu⟩ := hγ 0
    obtain ⟨hw0, hu1⟩ := hv hγ hw hu
    have hν0 := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
    have hs := neg_positiveOrientation_neg e
    rw [hform, hu1]
    refine (iff_of_eq (congrArg (fun y ↦ 0 < _ * y) (ho _ _ _ hw0))).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hs hr) hν0)

end ComplementaryLemmas.CoorientationSanity

namespace DiskBundle.FultonMacPhersonBundleCore.LinkingSanity

open SphereConfigurationSpace SphereConfigurationSpace.FultonMacPherson

variable {k d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]
  {Z : DiskBundle (modelWithCornersEuclideanQuadrant k) B (d + 1)}
  {F : Z.FultonMacPhersonBundleCore 2} {EX HX : Type*} [NormedAddCommGroup EX]
  [NormedSpace ℝ EX] [TopologicalSpace HX] {I : ModelWithCorners ℝ EX HX}
  [ChartedSpace HX F.TotalSpace]
  {β : Z.toFiberBundleCore.TotalSpace → EuclideanSpace ℝ (Fin (d + 1))}
  {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
  {θ : GeometricChain.{u} I F.TotalSpace (d + 1 + k)}
  {oE : F.TotalSpace → _root_.Orientation ℝ EX (Fin (d + 1 + k + 1 + d))}

/-- The position `x_i ∈ S^{d+1}` of a point of `EC̄_2(π)`, as in the definition. -/
abbrev fmPos (x : F.TotalSpace) (i : Fin 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  (show FultonMacPherson (d + 1) 2 from x.2).1.1 (some i)

/-- `β` at the point `x_1 ∈ E` (fibre coordinate by stereographic projection). -/
abbrev fieldAt (β : Z.toFiberBundleCore.TotalSpace → EuclideanSpace ℝ (Fin (d + 1)))
    (x : F.TotalSpace) : EuclideanSpace ℝ (Fin (d + 1)) :=
  β ⟨x.proj, EuclideanSpace.stereoEquator (d + 1) (fmPos x 0)⟩

/-- `w = -w` forces `w = 0` in a real vector space. -/
theorem eq_zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {w : V} (h : w = -w) :
    w = 0 := by
  have h2 : (2 : ℝ) • w = w - -w := by rw [two_smul, sub_neg_eq_add]
  rw [← h, sub_self] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Characterisation: a point of `SΔ_E` over `y ∉ Σ(β)` with direction `β_y/‖β_y‖` lies on
`s̄_β`. -/
theorem exists_mem_range_of_gaussMap_eq (hθ : F.IsNormalizedGradientChain oE β a θ)
    (x : F.TotalSpace) (h : (show FultonMacPherson (d + 1) 2 from x.2) ∈ boundary)
    (hdiag : fmPos x 0 = fmPos x 1) (hfin : fmPos x 0 ≠ EuclideanSpace.northPole (d + 1))
    (hdir : (gaussMap ⟨_, h⟩ : EuclideanSpace ℝ (Fin (d + 1))) =
      ‖fieldAt β x‖⁻¹ • fieldAt β x) :
    ∃ σ ∈ θ.support, x ∈ range σ.toFun := by
  have hx : x ∈ F.normalizedGradientLocus β a := ⟨h, Or.inl ⟨hdiag, hfin, Or.inr hdir⟩⟩
  rw [← hθ.1] at hx
  obtain ⟨σ, hσ, hx⟩ := mem_iUnion₂.1 hx
  exact ⟨σ, hσ, hx⟩

/-- Non-instance: a point of `SΔ_E` over `y ∉ Σ(β)` with the opposite direction `-β_y/‖β_y‖` is
not on `s̄_β`. -/
theorem notMem_range_of_gaussMap_eq_neg (hθ : F.IsNormalizedGradientChain oE β a θ)
    (x : F.TotalSpace) (h : (show FultonMacPherson (d + 1) 2 from x.2) ∈ boundary)
    (hdiag : fmPos x 0 = fmPos x 1) (hfin : fmPos x 0 ≠ EuclideanSpace.northPole (d + 1))
    (hv : fieldAt β x ≠ 0)
    (hdir : (gaussMap ⟨_, h⟩ : EuclideanSpace ℝ (Fin (d + 1))) =
      -(‖fieldAt β x‖⁻¹ • fieldAt β x)) :
    ∀ σ ∈ θ.support, x ∉ range σ.toFun := by
  intro σ hσ hx
  have hx' : x ∈ F.normalizedGradientLocus β a := hθ.1 ▸ mem_iUnion₂.2 ⟨σ, hσ, hx⟩
  obtain ⟨h', hcase⟩ := hx'
  rcases hcase with ⟨-, -, h0 | hd⟩ | ⟨hnd, -⟩
  · exact hv h0
  · have hw : ‖fieldAt β x‖⁻¹ • fieldAt β x ≠ 0 :=
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv)) hv
    exact hw (eq_zero_of_eq_neg (hd.symm.trans hdir))
  · exact hnd ⟨hdiag, hfin⟩

/-- Non-instance: off `SΔ_E`, a point with `φ₀(x) = -a` is not on `s̄_β` (`s̄_β` meets
`∂^fib EC̄_2(π) − SΔ_E` in `φ₀⁻¹(a)` only, not in `φ₀⁻¹{a, -a}`). -/
theorem notMem_range_of_gaussMap_eq_neg_a (hθ : F.IsNormalizedGradientChain oE β a θ)
    (x : F.TotalSpace) (h : (show FultonMacPherson (d + 1) 2 from x.2) ∈ boundary)
    (hnd : ¬ (fmPos x 0 = fmPos x 1 ∧ fmPos x 0 ≠ EuclideanSpace.northPole (d + 1)))
    (ha : gaussMap ⟨_, h⟩ = -a) :
    ∀ σ ∈ θ.support, x ∉ range σ.toFun := by
  intro σ hσ hx
  have hx' : x ∈ F.normalizedGradientLocus β a := hθ.1 ▸ mem_iUnion₂.2 ⟨σ, hσ, hx⟩
  obtain ⟨h', hcase⟩ := hx'
  rcases hcase with ⟨hd, hf, -⟩ | ⟨-, hga⟩
  · exact hnd ⟨hd, hf⟩
  · have h1 : (a : EuclideanSpace ℝ (Fin (d + 1))) = -(a : EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [← coe_neg_sphere]
      exact congrArg Subtype.val (hga.symm.trans ha)
    have h3 := norm_eq_of_mem_sphere a
    rw [eq_zero_of_eq_neg h1, norm_zero] at h3
    exact zero_ne_one h3

/-- Multiplicity one: if `θ ≠ 0` is `s̄_β`, then `θ + θ` is not. -/
theorem not_isNormalizedGradientChain_add_self (hθ : F.IsNormalizedGradientChain oE β a θ)
    (hne : θ ≠ 0) : ¬ F.IsNormalizedGradientChain oE β a (θ + θ) := by
  intro h2
  obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.2 hne
  have h1 : θ σ = 1 := (hθ.2.1 σ hσ).1
  have hσ2 : σ ∈ (θ + θ).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, h1]
    norm_num
  have h3 := (h2.2.1 σ hσ2).1
  rw [Finsupp.add_apply, h1] at h3
  norm_num at h3

end DiskBundle.FultonMacPhersonBundleCore.LinkingSanity
