/-
Tests for the signs of rigid holomorphic curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign.Witnesses.NormalOperator
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign.Witnesses.ToricBoundary
import Canon.Lemmas.BareCurves.IndexSigns
import Canon.Lemmas.BareCurves.SignFacts
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.FurtherNotions.MathlibLinks.Submersion
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedSign
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptySign
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Turned
import Canon.Models.AxisCircles
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.SpinTest

/-!
# Tests for signs of holomorphic curves

The linearised equation and its normal part, and the rotations and frames that fix the orientation.
The index of every curve is oriented, and its framings differ by the product of their signs.  A
rigid curve has exactly one sign, which is constant in families, is multiplied for disjoint unions,
follows the spin structure, and is passed on where curves break.

The signs of two curves are computed: the empty one, and the unit disc with boundary on a toric
brane of `ℂ³`, for almost complex structures with a parameter `c`.
-/

noncomputable section

namespace SkeinCount.SignSanity

open Canon.Models.CayleyDisc Manifold SingularInstanton SkeinsOnBranes ToricDisc
open scoped ComplexConjugate ContDiff

/-! ### The structure in a chart -/

/-- In every chart the structure acts on the coordinates of tangent vectors. -/
theorem structureInChart_extChartAt {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) {x₀ x : X}
    (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    structureInChart J x₀ (extChartAt 𝓘(ℝ, E) x₀ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x (J x v) := by
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have h : tangentCoordChange 𝓘(ℝ, E) x₀ x x (tangentCoordChange 𝓘(ℝ, E) x x₀ x v) = v :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx'⟩, mem_extChartAt_source x⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source x))
  rw [mfderiv_extChartAt_eq_tangentCoordChange hx, structureInChart,
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hx']
  exact congrArg (fun w => tangentCoordChange 𝓘(ℝ, E) x x₀ x (J x w)) h

/-! ### The linearised equation -/

section Linearised

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The linearised equation** is the derivative of the Cauchy-Riemann equation. -/
theorem hasDerivAt_linearisedEquation {J : E → E →L[ℝ] E} {u w : S → E} {p : S}
    (hJ : DifferentiableAt ℝ J (u p)) (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u p)
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) w p) :
    HasDerivAt (fun t : ℝ => curveDeriv (E := E) (u + t • w) p +
        (J (u p + t • w p)).comp ((curveDeriv (E := E) (u + t • w) p).comp turn))
      (linearisedEquation (X := E) J u w p) 0 := by
  have h1 : ∀ t : ℝ, curveDeriv (E := E) (u + t • w) p =
      curveDeriv (E := E) u p + t • curveDeriv (E := E) w p := fun t => by
    refine (mfderiv_add hu (hw.const_smul t)).trans ?_
    rw [const_smul_mfderiv hw]
    rfl
  have h2 : structureInChart (X := E) J (u p) = J := funext fun y => by
    simp only [structureInChart, tangentCoordChange_vectorSpace]
    rfl
  have h3 : alongDeriv (X := E) u w p = curveDeriv (E := E) w p := by
    have h : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q)) = w :=
      funext fun q => by rw [tangentCoordChange_vectorSpace]; rfl
    rw [alongDeriv, h]
    rfl
  set A := curveDeriv (E := E) u p
  set B := curveDeriv (E := E) w p
  have h4 : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A
  have h5 : HasDerivAt (fun t : ℝ => J (u p + t • w p)) (fderiv ℝ J (u p) (w p)) 0 := by
    have h : HasDerivAt (fun t : ℝ => u p + t • w p) (w p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w p)).const_add (u p)
    exact hJ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)
  simp only [h1]
  refine (h4.add (h5.clm_comp (h4.clm_comp (hasDerivAt_const 0 turn)))).congr_deriv ?_
  have h6 : linearisedEquation (X := E) J u w p = alongDeriv (X := E) u w p +
      (J (u p)).comp ((alongDeriv (X := E) u w p).comp turn) +
        (fderiv ℝ (structureInChart (X := E) J (u p)) (u p) (w p)).comp (A.comp turn) := rfl
  rw [h6, h2, h3]
  ext v
  simp
  abel

end Linearised

/-! ### The normal operator and its deformation -/

section Normal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- **The beginning of the deformation.** It is the linearised equation, up to tangent vectors. -/
theorem comp_normalOperator_zero (hI : IsNormalRotation J u I) (w : S → E) (p : S) :
    (I p).comp (normalOperator J u I 0 w p) = (I p).comp (linearisedEquation J u w p) :=
  SkeinCount.comp_normalOperator_zero hI w p

/-- **The end of the deformation.** The operator commutes with the rotation. -/
theorem normalOperator_one_comp (hI : IsNormalRotation J u I) {w : S → E}
    (hw : ∀ p, I p (I p (w p)) = -w p) (p : S) :
    normalOperator J u I 1 (fun q => I q (w q)) p = (I p).comp (normalOperator J u I 1 w p) :=
  SkeinCount.normalOperator_one_comp hI hw p

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}

/-- **Closed curves.** On a surface without boundary an adapted rotation is the complex structure of
the normal planes. -/
theorem eq_structure_of_isAdapted (hS : (𝓡∂ 2).boundary S = ∅)
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hI : IsNormalRotation J u I)
    (h : IsAdapted J u i I f) (p : S) (v : E) : I p (I p v) = structureAt J (u p) (I p v) := by
  rw [h.1 p (hS ▸ Set.disjoint_empty _) (I p v), ← (hI.2 p v).2.2, (hI.2 p _).2.1, neg_neg]

/-- The complex structure of the normal planes, with a projection `P` to them, is adapted. -/
theorem isAdapted_structure (hS : (𝓡∂ 2).boundary S = ∅) {P : S → E →L[ℝ] E}
    (hJ : ∀ p v, structureAt J (u p) (structureAt J (u p) v) = -v)
    (hP : ∀ p v, P p (P p v) = P p v ∧ P p (structureAt J (u p) v) = structureAt J (u p) (P p v))
    {e : S → E} (he : IsSmoothAlong u e) (h0 : ∀ p, e p ≠ 0 ∧ P p (e p) = e p)
    (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) :
    IsAdapted J u i (fun p => (structureAt J (u p)).comp (P p)) f := by
  have h : IsEmpty ((𝓡∂ 2).boundary S) := Set.isEmpty_coe_sort.2 hS
  refine ⟨fun p _ v => ?_, fun p => isEmptyElim p, e, he, fun p => ⟨(h0 p).1, ?_⟩,
    fun p => isEmptyElim p⟩
  · simp only [ContinuousLinearMap.comp_apply, hP, hJ, map_neg, neg_neg]
  · rw [ContinuousLinearMap.comp_apply, (h0 p).2]

variable [BorderedRiemannSurface S] [ConnectedSpace M] {p₀ : OrientedFrameBundle o}

/-- **The boundary condition** is totally real: no complex line of `J` is tangent to the
threefold. -/
theorem eq_zero_of_hasSign [FiniteDimensional ℝ E] {s : SpinStructureB o p₀} {σ : ℤˣ}
    (h : HasSign J u i s σ) {m : M} {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : threefoldDeriv (E := E) i m v = structureAt J (i m) (threefoldDeriv (E := E) i m w)) :
    v = 0 := by
  obtain ⟨-, hJ, ⟨η, hη, hi, -, h0⟩, -⟩ := h
  have h1 : threefoldDeriv (E := E) i m w = 0 := by
    by_contra h1
    exact ((hη (i m) _ h1).trans_eq ((congrArg (fun e => η.toFun (i m)
      ![threefoldDeriv (E := E) i m w, e]) hv.symm).trans (h0 m w v))).false
  rw [h1, map_zero] at hv
  exact (injective_iff_map_eq_zero (threefoldDeriv (E := E) i m)).1 (hi.injective_mfderiv m) v hv

/-- **Compactness.** Only compact curves have a sign. -/
theorem compactSpace_of_hasSign [FiniteDimensional ℝ E] {s : SpinStructureB o p₀} {σ : ℤˣ}
    (h : HasSign J u i s σ) : CompactSpace S :=
  h.choose_spec.2.2.1

/-- **At most one sign.** Other rotations, frames and framings give an immersed curve the same
sign. -/
theorem eq_of_hasSign [FiniteDimensional ℝ E]
    (hu : ∀ p, Function.Injective (curveDeriv (E := E) u p)) {s : SpinStructureB o p₀} {σ τ : ℤˣ}
    (h : HasSign J u i s σ) (h' : HasSign J u i s τ) : σ = τ := by
  obtain ⟨hJ, ⟨_, -, hi⟩, _, h1⟩ := (BareCurves.hasSign_iff_hasSignFor J i u s σ).1 h
  obtain ⟨-, -, -, h2⟩ := (BareCurves.hasSign_iff_hasSignFor J i u s τ).1 h'
  obtain ⟨-, -, -, -, hh, -, _, -, -, -, hf, ⟨-, -, e, he, -⟩, -⟩ := id h
  exact BareCurves.eq_of_hasSignFor
    { isAlmostComplexStructure := hJ
      finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
      isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
      isTotallyReal := fun _ _ _ => eq_zero_of_hasSign h
      contMDiff := fun p => (contMDiff_field_iff.1 he p).1
      isHolomorphic := hh
      injective := hu
      mapsTo := fun p hp => ⟨_, (hf.1 ⟨p, hp⟩).1⟩ }
    (BareCurves.isSpinTest_spinStructure s) h1 h2

/-- The normal operator of the curve `u` is bijective and complex linear, for the rotation `I`. -/
structure IsComplexLinear (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (u : S → X) (i : M → X) (I : S → E →L[ℝ] E) : Prop where
  map_rotation : ∀ w ∈ normalSections u i I, normalOperator J u I 0 (fun p => I p (w p)) =
    fun p => (I p).comp (normalOperator J u I 0 w p)
  existsUnique : ∀ g ∈ normalForms J u I, ∃! w, w ∈ normalSections u i I ∧
    normalOperator J u I 0 w = g

/-- **The sign of a closed curve** with a complex linear and bijective normal operator is `1`. -/
theorem hasSign_closed [FiniteDimensional ℝ E] [CompactSpace S] {η : SymplecticForm 𝓘(ℝ, E) X}
    (hJ : IsAlmostComplexStructure J) (hη : η.IsTamed J) (hi : η.IsLagrangianEmbedding (𝓡 3) i)
    (s : SpinStructureB o p₀) (hS : (𝓡∂ 2).boundary S = ∅)
    (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hI : IsNormalRotation J u I) {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hA : IsAdapted J u i I f) (hD : IsComplexLinear J u i I) : HasSign J u i s 1 :=
  hasSign_of_boundary_eq_empty hJ hη hi s hS hu hI hA hD.map_rotation hD.existsUnique

end Normal

/-! ### The disc on the toric brane -/

section Toric

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- **The normal equation.** On the disc it is `∂̄ w₁ = c (1 - r) w₂`, `∂̄ w₂ = 0`, up to a
factor. -/
theorem normalOperator_toricDisc {W₁ W₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ∞ W₁) (h₂ : ContDiff ℝ ∞ W₂)
    (c r : ℝ) : normalOperator (acs c) disc rotation r (onDisc W₁ W₂) =
      formOf (fun z => dbar W₁ z - 2 * (c * (1 - r)) * W₂ z) (dbar W₂) := by
  funext p
  have h := (isNormalEquation_normalOperator c r).onDisc (contMDiff_const.prodMk_space
    ((h₁.contMDiff.comp Disc.contMDiff_val).prodMk_space (h₂.contMDiff.comp Disc.contMDiff_val)))
    (p := p) (h₁.differentiable (by simp) _) (h₂.differentiable (by simp) _)
  push_cast at h
  exact h

/-- **The normal fields** of the disc. -/
theorem normalSections_toricDisc (hU : IsTube U) (w : Surface → ℂ × ℂ × ℂ) :
    w ∈ normalSections disc (brane U) rotation ↔ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w ∧
      (∀ p, (w p).1 = 0) ∧
        ∀ p ∈ (𝓡∂ 2).boundary Surface, (w p).2.2 = conj (val p * (w p).2.1) := by
  rw [normalSections_disc hU]
  rfl

/-- The rotation `(w₁, w₂) ↦ (-conj w₂, conj w₁)` of the normal planes does not commute with `i`. -/
theorem not_isNormalRotation (c : ℝ) : ¬IsNormalRotation (acs c) disc fun _ =>
    (0 : ℂ × ℂ × ℂ →L[ℝ] ℂ).prod ((-(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)))).prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))))) := by
  intro h
  have h1 := congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) (h.2 Disc.middle (0, 1, 0)).2.2
  rw [structureAt_disc, structureAt_disc] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- **The rotation** `(w₁, w₂) ↦ (i w₁, -i w₂)` is adapted to the frames that consist of the
direction of the boundary, the vertical and the radial direction. -/
theorem isAdapted_toricDisc (hU : IsTube U) (c : ℝ) :
    IsAdapted (acs c) disc (brane U) rotation (boundaryFrame hU) :=
  isAdapted_rotation c (fun p => frameVector_boundaryFrame hU p 1)
    fun p => frameVector_boundaryFrame hU p 2

/-- A rotation that is the same on the boundary, but turns once more inside. -/
theorem isNormalRotation_turnedRotation (c : ℝ) :
    IsNormalRotation (acs c) disc turnedRotation := by
  refine ⟨fun w hw => ?_, fun p v => ⟨?_, ?_, ?_⟩⟩
  · rw [isSmoothAlong_iff contMDiff_disc] at hw ⊢
    exact contMDiff_turnedRotation hw
  · rw [turnedRotation_eq_zero_iff, ← ((isNormalRotation_rotation c).2 p v).1,
      ToricDisc.rotation_apply]
    simp [Prod.ext_iff]
  · rw [turnedRotation_turnedRotation, turnedRotation_apply]
    simp
  · rw [structureAt_disc, structureAt_disc, turnedRotation_smul]

/-- **The turned rotation is not adapted** to these frames. -/
theorem not_isAdapted_turnedRotation (hU : IsTube U) (c : ℝ) :
    ¬IsAdapted (acs c) disc (brane U) turnedRotation (boundaryFrame hU) := by
  rintro ⟨-, -, e, he, h1, h2⟩
  have h3 : ∀ p, ‖val p‖ = 1 → e p = (0, 2, 0) := fun p hp => by
    rw [h2 ⟨p, (mem_boundary_iff p).2 hp⟩, turnedRotation_turnedRotation, structureAt_disc,
      frameVector_boundaryFrame, frameVector_boundaryFrame]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [← mul_assoc]
    norm_num
  obtain ⟨p, hp⟩ := exists_eq_zero_turned ((isSmoothAlong_iff contMDiff_disc).1 he).continuous
    (fun p => (h1 p).2.trans (structureAt_disc c p _)) h3
  exact (h1 p).1 hp

/-- The opposite rotation is not adapted to the same frames. -/
theorem not_isAdapted_neg (hU : IsTube U) (c : ℝ) :
    ¬IsAdapted (acs c) disc (brane U) (fun p => -rotation p) (boundaryFrame hU) := by
  rintro ⟨-, h, -⟩
  have h1 := h ⟨pointAt 1 norm_one.le, (mem_boundary_iff _).2 norm_one⟩
  rw [frameVector_boundaryFrame, frameVector_boundaryFrame] at h1
  have h2 := congrArg (fun v : ℂ × ℂ × ℂ => v.2.1.im) h1
  simp [ToricDisc.rotation_apply] at h2
  norm_num at h2

variable [ConnectedSpace U]

/-- **The spin structure.** The frames of the direction of the boundary, the vertical and the radial
direction close up in one of two spin structures of the solid torus. -/
theorem exists_isBoundaryFrame_toricDisc (hU : IsTube U)
    (p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :
    ∃ s t : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀,
      IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) s (boundaryFrame hU) ∧
        ¬IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) t (boundaryFrame hU) :=
  exists_isBoundaryFrame hU p₀

/-- **The sign of the disc** is `1` for `c < 1` and `-1` for `c > 1`, in the spin structure in which
these frames close up. -/
theorem hasSign_toricDisc (hU : IsTube U)
    {p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)}
    {s : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀}
    (hs : IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) s (boundaryFrame hU)) :
    (∀ c, 0 ≤ c → c < 1 → HasSign (tamed c) disc (brane U) s 1) ∧
      ∀ c, 1 < c → HasSign (tamed c) disc (brane U) s (-1) := by
  refine ⟨fun c h0 h1 => hasSign_disc hU h0 ?_ hs (isAdapted_toricDisc hU c),
    fun c h1 => hasSign_disc hU (by linarith) ?_ hs (isAdapted_toricDisc hU c)⟩
  · simp [sign_pos (sub_pos.2 h1)]
  · simp [sign_neg (sub_neg.2 h1)]

/-- **The orientation of the index.** For every `c ≥ 0`, also for `c = 1` where the disc has no
sign, its normal operator is framed by the multiples of one form as unknown and one value of the
fields as equation.  This framing has the sign `-1`. -/
theorem hasIndexSign_toricDisc (hU : IsTube U)
    {p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)}
    {s : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀}
    (hs : IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) s (boundaryFrame hU)) {c : ℝ}
    (hc : 0 ≤ c) : Supplements.HasIndexSign (tamed c) disc (brane U) s
      (fun p => -(rotation p).comp (rotation p))
      ⟨1, 1, fun _ => formOf (dbar pole) 0, fun w _ => (w (ofPlane 0)).2.2.re, 0⟩ (-1) := by
  have h := isNormalEquation_normalOperator c 0
  rw [sub_zero, mul_one] at h
  exact hasIndexSign_disc hU hc ((relSign_self (h.isFraming_border hc) sections.zero_mem
    forms.zero_mem h.isLinearMap.map_zero).trans (by simp)) hs (isAdapted_toricDisc hU c)

/-- **No sign.** For `c = 1` the disc is not cut out transversally. -/
theorem not_hasSign_toricDisc (hU : IsTube U) {o : Orientation (𝓡 3) U} {p₀ : OrientedFrameBundle o}
    (s : SpinStructureB o p₀) (σ : ℤˣ) : ¬HasSign (tamed 1) disc (brane U) s σ :=
  not_hasSign_disc hU σ

/-- **Only holomorphic curves have a sign.** The disc has none when its inner points are moved along
it. -/
theorem not_hasSign_moved {o : Orientation (𝓡 3) U} {p₀ : OrientedFrameBundle o}
    (s : SpinStructureB o p₀) (σ : ℤˣ) : ¬HasSign (tamed 0)
      (fun p => ((val p + depth p / 4, 0, 0) : ℂ × ℂ × ℂ)) (brane U) s σ := by
  rintro ⟨-, -, -, -, h, -⟩
  have h1 : HasFDerivAt (fun z : ℂ => ((z + (1 - z * conj z) / 4, 0, 0) : ℂ × ℂ × ℂ)) _ 1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (1 : ℂ)).add ((((hasFDerivAt_id (1 : ℂ)).mul
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).const_sub 1).mul_const 4⁻¹)).prodMk
        (hasFDerivAt_const 0 1)
  have h2 (v) := (mfderiv_comp_val (p := pointAt 1 norm_one.le) h1.differentiableAt v).trans
    (DFunLike.congr_fun h1.fderiv (velocity _ v))
  have h3 (v) : turn v = !₂[v 1, -v 0] := by ext k; fin_cases k <;> simp [turn]
  have h4 := ((h2 _).symm.trans (h _ (vectorOf (pointAt 1 norm_one.le) 1))).trans
    (congrArg (structureAt (tamed 0) _) (h2 _))
  rw [h3, velocity_turned, velocity_vectorOf] at h4
  have h5 := congrArg (fun v : ℂ × ℂ × ℂ => v.1.im) (h4.trans (structureMap_apply 0 _ _))
  norm_num at h5

end Toric

/-! ### The orientation of the index -/

section Index

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {s : SpinStructureB o p₀}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {σ τ : ℤˣ}

/-- **The index of every curve is oriented.** The normal operator of an immersed compact holomorphic
curve, rigid or not, has a framing, and each of its framings has exactly one sign. -/
theorem existsUnique_hasIndexSign {η : SymplecticForm 𝓘(ℝ, E) X} (hJ : IsAlmostComplexStructure J)
    (hη : η.IsTamed J) (hi : η.IsLagrangianEmbedding (𝓡 3) i) (s : SpinStructureB o p₀)
    {u : BareMap (Set.range i)} (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {I : u.carrier → E →L[ℝ] E}
    (hI : IsNormalRotation J u.toFun I) :
    let IsFraming (b : Border (u.carrier → E) (u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) :=
      b.IsFraming (normalOperator J u.toFun I 0) (normalSections u.toFun i I)
        (normalForms J u.toFun I) (pointForms u.carrier E)
    (∃ b, IsFraming b) ∧ ∀ b, IsFraming b →
      ∃! σ : ℤˣ, Supplements.HasIndexSign J u.toFun i s (fun p => -(I p).comp (I p)) b σ := by
  have h := BareCurves.isBorderedCurve_of_isHolomorphic hi hJ hη hu hu'
  exact ⟨Supplements.exists_isFraming_normalOperator h hI, fun _ hb =>
    Supplements.existsUnique_hasIndexSign h ⟨η, hη, hi⟩ s hI hb⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {u : S → X} {P I : S → E →L[ℝ] E}
  {b b' : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}

/-- **The signs are an orientation.** Two framings of the normal operator differ by the product of
their signs. -/
theorem relSign_of_hasIndexSign (hu : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (h : Supplements.HasIndexSign J u i s P b σ) (h' : Supplements.HasIndexSign J u i s P b' τ)
    (hI : ∀ p, (I p).comp (I p) = -P p) :
    relSign (normalOperator J u I 0) (normalSections u i I) (normalForms J u I) (pointForms S E)
      b b' = σ * τ :=
  Supplements.relSign_of_hasIndexSign hu h h' hI

/-- **Closed curves** with a complex linear normal operator have the complex orientation. -/
theorem hasIndexSign_closed (hS : (𝓡∂ 2).boundary S = ∅)
    (h : Supplements.HasIndexSign J u i s P b' τ)
    (hI : I = fun p => (P p).comp (structureAt J (u p)))
    (hD : ∀ w ∈ normalSections u i I, normalOperator J u I 0 (fun p => I p (w p)) =
      fun p => (I p).comp (normalOperator J u I 0 w p))
    (hb : b.IsComplexFraming (normalOperator J u I 0) (fun w p => I p (w p))
      (fun h p => (I p).comp (h p)) (normalSections u i I) (normalForms J u I) (pointForms S E)) :
    Supplements.HasIndexSign J u i s P b 1 :=
  Supplements.hasIndexSign_one hS h hI hD hb

end Index

/-! ### Signs of rigid curves -/

section Rigid

open BareCurves Filter Set Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {s : SpinStructureB o p₀}
  {J : EndoField E X} {u : BareMap (range i)} {σ τ : ℤˣ}

/-- **Rigid curves have exactly one sign**, if their Maslov class is zero. -/
theorem existsUnique_hasSign {η : SymplecticForm 𝓘(ℝ, E) X} (hJ : IsAlmostComplexStructure J)
    (hη : η.IsTamed J) (hi : η.IsLagrangianEmbedding (𝓡 3) i) (s : SpinStructureB o p₀)
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    {Ω : u.carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u.toFun Ω)
    (hr : IsRigid J i u.toFun) : ∃! σ : ℤˣ, HasSign J u.toFun i s σ :=
  Supplements.existsUnique_hasSign hJ hη hi s hu hu' hΩ hr

/-- **Families.** In a smooth family of immersed holomorphic curves the sign of a rigid curve is
that of the curves near it. -/
theorem eventually_hasSign {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → EndoField E X} {e₀ : P} (hJ : IsSmoothFamily J e₀)
    (hη : ∀ᶠ e in 𝓝 e₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J e) ∧
      η.IsLagrangianEmbedding (𝓡 3) i) {v : P → BareMap (range i)}
    (hv : ∀ᶠ e in 𝓝 e₀, (v e).IsHolomorphic fun _ => J e)
    (φ : ∀ e, (v e₀).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v e).carrier) (hφ : ∀ p, φ e₀ p = p)
    (hy : ∀ p, ∀ᶠ r in 𝓝 (e₀, p), ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : P × (v e₀).carrier => (v q.1).toFun (φ q.1 q.2)) r)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v e₀).toFun p))
    {Ω : (v e₀).carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume (J e₀) i (v e₀).toFun Ω)
    (h : HasSign (J e₀) (v e₀).toFun i s σ) : ∀ᶠ e in 𝓝 e₀, HasSign (J e) (v e).toFun i s σ :=
  Supplements.eventually_hasSign_family hJ hη hv φ hφ hy hi hΩ h

/-- **Breaking.** Two points of the boundary of a rigid curve pass each other with the sign `c`.
The curves that are joined by a band there, on the side `ε` of this time, have the sign
`-σ c ε`. -/
theorem eventually_hasSign_band [T2Space X] {J : ℝ → EndoField E X} {t₀ : ℝ}
    {w : ℝ → u.carrier → X} {c ε : ℤˣ} (hJ : IsSmoothFamily J t₀)
    (hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
      η.IsLagrangianEmbedding (𝓡 3) i)
    (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω) (hu : u.IsHolomorphic fun _ => J t₀)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hσ : HasSign (J t₀) u.toFun i s σ) (hw : IsMotion J t₀ u w) (hn : IsHyperbolic E t₀ u w)
    (hc : HasBandSign E i o t₀ u w c) (B : Band J i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, HasSign (J (B.time r)) (B.curve r).toFun i s (-(σ * c * ε)) :=
  Supplements.eventually_hasSign_band hJ hη hΩ hu hu' hσ hw hn hc B hB hε

/-- **Holes.** An interior point of a rigid curve passes the threefold with the sign `c`.  The
curves with a hole there, on the side `ε` of this time, have the sign `-σ c ε`.  If the point lies on
a closed component of genus `g`, then `c` has the factor `(-1) ^ (g - 1)`. -/
theorem eventually_hasSign_hole [T2Space X] {J : ℝ → EndoField E X} {t₀ : ℝ}
    {w : ℝ → u.carrier → X} {c ε : ℤˣ} (hJ : IsSmoothFamily J t₀)
    (hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
      η.IsLagrangianEmbedding (𝓡 3) i)
    (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω) (hu : u.IsHolomorphic fun _ => J t₀)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hσ : HasSign (J t₀) u.toFun i s σ) (hw : IsMotion J t₀ u w) (hn : IsElliptic E t₀ u w)
    (hc : HasHoleSign (J t₀) i o t₀ u w c) (B : Hole J i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, HasSign (J (B.time r)) (B.curve r).toFun i s (-(σ * c * ε)) :=
  Supplements.eventually_hasSign_hole hJ hη hΩ hu hu' hσ hw hn hc B hB hε

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {u : S → X} {v : T → X}

/-- **Disjoint unions.** Signs multiply. -/
theorem hasSign_sumElim (hu : HasSign J u i s σ) (hv : HasSign J v i s τ) :
    HasSign J (Sum.elim u v) i s (σ * τ) :=
  Supplements.hasSign_sumElim hu hv

/-- **Other spin structures.** If the spin structure is changed by the class `α`, the sign changes
by the values of `α` on the boundary of the curve. -/
theorem hasSign_twist (hu : HasSign J u i s σ)
    (hu' : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsBoundaryLoops γ) {c : Fin n → C(Circle, M)}
    (hc : ∀ j t, i (c j (Circle.exp (2 * Real.pi * t))) = u (γ j t))
    {g : Fin n → FundamentalGroup M (OrientedFrameBundle.proj p₀)}
    (hg : ∀ j, FundamentalGroup.RepresentsLoop (g j) (c j)) :
    HasSign J u i (s.twist α) (σ * ∏ j, α (g j)) :=
  Supplements.hasSign_twist hu hu' α hγ hc hg

end Rigid

/-! ### Frames in three-space -/

section Space

/-- The threefold of the points `(z, x, 0)` with `x` real. -/
def space (x : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ × ℂ := (horizontal x, x 2, 0)

/-- The complement of the vertical axis misses the axis and contains the unit circle. -/
theorem isTube_offAxis : IsTube Clasper.offAxis where
  horizontal_ne_zero x hx h := by
    rw [horizontal_apply] at h
    rcases hx with h' | h'
    exacts [h' (congrArg Complex.re h), h' (congrArg Complex.im h)]
  mem x _ h := by
    by_contra hx
    have h0 : ¬(x 0 ≠ 0 ∨ x 1 ≠ 0) := hx
    rw [not_or, not_not, not_not] at h0
    rw [horizontal_apply, h0.1, h0.2] at h
    exact zero_ne_one (norm_zero.symm.trans h)

/-- The frames of the direction of the unit circle, the vertical and the radial direction. -/
def spaceFrame : C((𝓡∂ 2).boundary Surface, OrientedFrameBundle (Orientation.euclidean 3)) :=
  (OrientedFrameBundle.pushMap (Orientation.restrictOpens_preserves _ Clasper.offAxis)
    contMDiff_subtype_val rfl).comp (boundaryFrame isTube_offAxis)

/-- The vectors of the frames along the unit circle are those around the axis. -/
theorem vec_spaceFrame (p : (𝓡∂ 2).boundary Surface) (k : Fin 3) :
    (spaceFrame p).vec (finCongr finrank_euclideanSpace_fin.symm k) =
      axisVector k (lift (val p.1)) := by
  refine (OrientedFrameBundle.vec_pushMap
    (hf := Orientation.restrictOpens_preserves _ Clasper.offAxis)
    (hc := contMDiff_subtype_val) (h := rfl) (boundaryFrame isTube_offAxis p) _).trans ?_
  rw [mfderiv_opens_subtype_val]
  rfl

/-- **The other spin structure.** In three-space, where the circle bounds a disc, these frames do
not close up, whatever spin structure is taken. -/
theorem not_isBoundaryFrame_space {p₀ : OrientedFrameBundle (Orientation.euclidean 3)}
    (s : SpinStructureB (Orientation.euclidean 3) p₀) :
    ¬IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc space s spaceFrame := by
  intro h
  have h1 : Subsingleton (FundamentalGroup (EuclideanSpace ℝ (Fin 3))
      (OrientedFrameBundle.proj p₀)) := inferInstance
  have h2 : Subsingleton (Abelianization (FundamentalGroup (EuclideanSpace ℝ (Fin 3))
      (OrientedFrameBundle.proj p₀))) := QuotientGroup.mk_surjective.subsingleton
  have : Subsingleton (SpinStructureB (Orientation.euclidean 3) p₀) :=
    SpinStructureB.subsingleton_of_subsingleton_abelianization
  obtain ⟨t, ht⟩ := exists_spinStructure_of_gauge contMDiff_id (Orientation.Preserves.id _) 1 p₀
  obtain rfl := Subsingleton.elim s t
  have : PathConnectedSpace (OrientedFrameBundle (Orientation.euclidean 3)) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  let γ : C(Circle, (𝓡∂ 2).boundary Surface) :=
    ⟨fun z => ⟨pointAt z z.norm_coe.le, (mem_boundary_iff _).2 z.norm_coe⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ (spaceFrame.comp γ)
  have h3 := (ht _ ⟨axisMatrix !₂[1, 0, 0], ?_⟩ g hg).2 2 0 (by decide) fun z => Subtype.ext ?_
  · exact absurd ((h.2 γ g hg).symm.trans h3) (by decide)
  · change 0 < (axisMatrix _).det
    simp [det_axisMatrix]
  · refine (one_mul _).trans (Eq.trans ?_ (axisMatrix_circle z))
    ext l k
    have h4 : OrientedFrameBundle.spaceVec id (spaceFrame (γ z)) k = axisVector k (lift z) :=
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        L ((spaceFrame (γ z)).vec (finCongr finrank_euclideanSpace_fin.symm k))) mfderiv_id).trans
          (vec_spaceFrame (γ z) k)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) h4

end Space

/-! ### The empty curve -/

section Empty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [IsEmpty S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {o : Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}

/-- **The empty curve** has the sign `1`, and no other. -/
theorem hasSign_empty {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {i : M → X} {η : SymplecticForm 𝓘(ℝ, E) X} (hJ : IsAlmostComplexStructure J)
    (hη : η.IsTamed J) (hi : η.IsLagrangianEmbedding (𝓡 3) i) (u : S → X) (s : SpinStructureB o p₀)
    (σ : ℤˣ) : HasSign J u i s σ ↔ σ = 1 :=
  hasSign_iff_of_isEmpty hJ hη hi u s σ

end Empty

end SkeinCount.SignSanity

end
