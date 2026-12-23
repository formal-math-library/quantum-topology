/-
Existence, uniqueness and invariance of the number of hits of a surface and a four-chain.
-/
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Bordism.SlabChartTransition
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.NegativeJacobian
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SignedZeros.Bijective
import Canon.Lemmas.Manifold.SignedZeros.Product

/-!
# The number of hits

The interior of an oriented manifold with boundary has oriented coordinates, and the number of hits
of a surface and a four-chain does not depend on their choice.  It exists if the hits form a compact
set, and it does not change as long as they stay in one.

## Main results

* `BareCurves.exists_isInsideAtlas`: oriented coordinates of the interior.
* `BareCurves.HasHits.unique`, `BareCurves.exists_hasHits`, `BareCurves.HasHits.of_homotopy`.
-/

open Filter Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Charts

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) ∞ W] {o : Manifold.Orientation (𝓡∂ n) W}

/-- An oriented parametrisation in oriented coordinates of the interior. -/
theorem contDiffAt_and_det_pos_of_preservesAt
    {ψ : OpenPartialHomeomorph ((𝓡∂ n).interior W) (EuclideanSpace ℝ (Fin n))}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ (fun x => (ψ.symm x : W)) ψ.target)
    (hψo : ∀ x ∈ ψ.target,
      (Manifold.Orientation.euclidean n).PreservesAt o (fun x => (ψ.symm x : W)) x)
    {T : EuclideanSpace ℝ (Fin n) → (𝓡∂ n).interior W} {x : EuclideanSpace ℝ (Fin n)}
    (hT : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ (fun x => (T x : W)) x)
    (hTo : (Manifold.Orientation.euclidean n).PreservesAt o (fun x => (T x : W)) x)
    (hx : T x ∈ ψ.source) : ContDiffAt ℝ ∞ (ψ ∘ T) x ∧ 0 < (fderiv ℝ (ψ ∘ T) x).det := by
  have hq : ψ (T x) ∈ ψ.target := ψ.map_source hx
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞
      (fun x => (ψ.symm x : W)) ((ψ ∘ T) x) :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (by filter_upwards [ψ.open_target.mem_nhds hq] with y hy using
        hψ.contMDiffAt (ψ.open_target.mem_nhds hy)) (hψo _ hq).bijective_mfderiv
  have hTc : ContinuousAt T x := IsInducing.subtypeVal.continuousAt_iff.2 hT.continuousAt
  have hc : ContinuousAt (ψ ∘ T) x := ContinuousAt.comp (ψ.continuousAt hx) hTc
  have he : ∀ᶠ y in 𝓝 x, (ψ.symm ((ψ ∘ T) y) : W) = T y := by
    filter_upwards [hTc.eventually (ψ.open_source.mem_nhds hx)] with y hy
    rw [Function.comp_apply, ψ.left_inv hy]
  have hd : ContDiffAt ℝ ∞ (ψ ∘ T) x := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hloc.contMDiffAt_comp_iff_left hc).1 (hT.congr_of_eventuallyEq he)
  exact ⟨hd, Manifold.Orientation.det_fderiv_pos_of_preservesAt_comp _
    (Ψ' := fun x => (ψ.symm x : W)) hTo (hψo _ hq)
      ((hψ.contMDiffAt (ψ.open_target.mem_nhds hq)).mdifferentiableAt (by simp))
        (hd.differentiableAt (by simp)) he⟩

/-- Changes between oriented coordinates of the interior. -/
private theorem contDiffAt_and_det_pos
    {φ ψ : OpenPartialHomeomorph ((𝓡∂ n).interior W) (EuclideanSpace ℝ (Fin n))}
    (hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ (fun x => (φ.symm x : W)) φ.target)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ (fun x => (ψ.symm x : W)) ψ.target)
    (hφo : ∀ x ∈ φ.target,
      (Manifold.Orientation.euclidean n).PreservesAt o (fun x => (φ.symm x : W)) x)
    (hψo : ∀ x ∈ ψ.target,
      (Manifold.Orientation.euclidean n).PreservesAt o (fun x => (ψ.symm x : W)) x)
    {z : (𝓡∂ n).interior W} (hz : z ∈ φ.source) (hz' : z ∈ ψ.source) :
    ContDiffAt ℝ ∞ (ψ ∘ φ.symm) (φ z) ∧ 0 < (fderiv ℝ (ψ ∘ φ.symm) (φ z)).det :=
  contDiffAt_and_det_pos_of_preservesAt hψ hψo
    (hφ.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hz))) (hφo _ (φ.map_source hz))
      (by rwa [φ.left_inv hz])

/-- An oriented chart of the interior about a point. -/
private theorem exists_insideChart (o : Manifold.Orientation (𝓡∂ n) W)
    (w : (𝓡∂ n).interior W) :
    ∃ φ : OpenPartialHomeomorph ((𝓡∂ n).interior W) (EuclideanSpace ℝ (Fin n)), w ∈ φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ (fun x => (φ.symm x : W)) φ.target ∧
      ∀ x ∈ φ.target,
        (Manifold.Orientation.euclidean n).PreservesAt o (fun x => (φ.symm x : W)) x := by
  -- a ball about the point
  obtain ⟨T, hT, hTi, hT0, hTint⟩ : ∃ T : EuclideanSpace ℝ (Fin n) → W,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ T ∧ Function.Injective T ∧
        T 0 = w ∧ ∀ x, T x ∈ (𝓡∂ n).interior W := by
    let e := extChartAt (𝓡∂ n) (w : W)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior (e w)
      (ModelWithCorners.isInteriorPoint_iff.1 w.2)
    let φ := OpenPartialHomeomorph.univBall (e w) r
    have hmem : ∀ v, φ v ∈ interior e.target := fun v => hsub (by
      have := φ.map_source (x := v) (by simp [φ])
      rwa [OpenPartialHomeomorph.univBall_target _ hr] at this)
    have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ (e.symm ∘ φ) :=
      fun v => IsLocalDiffeomorphAt.comp _ _
        ((Manifold.partialDiffeomorphUnivBall (e w) hr).isLocalDiffeomorphAt _ _ ∞
          (by simp [Manifold.partialDiffeomorphUnivBall]))
        (isLocalDiffeomorphAt_extChartAt_symm _ (hmem v))
    refine ⟨e.symm ∘ φ, hloc, fun v w h => φ.injOn (by simp [φ]) (by simp [φ])
      (e.symm.injOn (interior_subset (hmem v)) (interior_subset (hmem w)) h), ?_, fun v =>
        ((hloc v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint⟩
    show e.symm (φ 0) = w
    rw [show φ 0 = e w from OpenPartialHomeomorph.univBall_apply_zero _ _,
      e.left_inv (mem_extChartAt_source _)]
  -- it preserves the orientation after a reflection
  obtain ⟨T, hT, hTi, hT0, hTint, hTo⟩ : ∃ T : EuclideanSpace ℝ (Fin n) → W,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ T ∧ Function.Injective T ∧
        T 0 = w ∧ (∀ x, T x ∈ (𝓡∂ n).interior W) ∧
          (Manifold.Orientation.euclidean n).Preserves o T := by
    rcases (Manifold.Orientation.euclidean n).forall_preservesAt_or_forall_neg o
      (n := ∞) (by simp) isPreconnected_univ (fun x _ => hT x) with h | h
    · exact ⟨T, hT, hTi, hT0, hTint, fun x => h x trivial⟩
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    let R := (Submodule.span ℝ {v})ᗮ.reflection
    have hR : (Manifold.Orientation.euclidean n).Preserves (-Manifold.Orientation.euclidean n) R :=
      fun x => Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ (by
        have h1 := Manifold.det_reflection_orthogonal_span_singleton v (by simp [v])
        rw [show fderiv ℝ R x = R.toContinuousLinearEquiv from R.toContinuousLinearEquiv.fderiv]
        exact (h1.trans_lt (by norm_num) : _ < (0 : ℝ)))
    have h' : (-Manifold.Orientation.euclidean n).Preserves o T :=
      Manifold.Orientation.neg_preserves_iff.2 fun x => h x trivial
    refine ⟨T ∘ R, fun x => IsLocalDiffeomorphAt.comp _ _
      (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hT (R x)),
      hTi.comp R.injective, by simp [hT0], fun x => hTint (R x), fun x => (h' (R x)).comp (hR x)
        ((hT (R x)).mdifferentiableAt (by simp))
        (R.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero x)⟩
  have hint : IsOpen ((𝓡∂ n).interior W) := (𝓡∂ n).isOpen_interior (n := ∞) (by simp)
  have hTe : IsOpenEmbedding fun x => (⟨T x, hTint x⟩ : (𝓡∂ n).interior W) :=
    IsOpenEmbedding.of_comp _ hint.isOpenEmbedding_subtypeVal
      (hT.isLocalHomeomorph.isOpenEmbedding_of_injective hTi)
  refine ⟨(hTe.toOpenPartialHomeomorph _).symm, ?_, ?_, ?_⟩
  · exact ⟨0, trivial, Subtype.ext hT0⟩
  · exact hT.contMDiff.contMDiffOn
  · exact fun x _ => hTo x

/-- **Oriented coordinates of the interior** of an oriented manifold with boundary. -/
theorem exists_isInsideAtlas (o : Manifold.Orientation (𝓡∂ n) W) : ∃ κ, IsInsideAtlas o κ := by
  choose κ hκ hκs hκo using exists_insideChart o
  exact ⟨κ, ⟨hκ, fun hz hz' => (contDiffAt_and_det_pos (hκs _) (hκs _) (hκo _) (hκo _) hz hz').1,
    fun hz hz' => (contDiffAt_and_det_pos (hκs _) (hκs _) (hκo _) (hκo _) hz hz').2⟩, hκs, hκo⟩

end Charts

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {K : Set S} {f : S → Room}
  {g : W → Room} {n n' : ℤ}

/-- The number of hits may be read in all oriented coordinates. -/
theorem HasHits.hasZeroNumber (h : HasHits o K f g n) {κ κ'}
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hκ' : IsInsideAtlas o κ') :
    HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g r.2) n := by
  obtain ⟨μ, μ', hμ, hμ', h⟩ := h
  refine HasZeroNumber.of_comp (Φ := id) h (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas)
    (hμ.isOrientedAtlas.prod hμ'.isOrientedAtlas) (bijOn_id _) (fun r _ => map_id) fun r _ => ?_
  obtain ⟨h1, h2⟩ := contDiffAt_and_det_pos (hμ.contMDiffOn r.1) (hκ.contMDiffOn r.1)
    (hμ.preservesAt r.1) (hκ.preservesAt r.1) (hμ.isOrientedAtlas.mem_source r.1)
    (hκ.isOrientedAtlas.mem_source r.1)
  obtain ⟨h1', h2'⟩ := contDiffAt_and_det_pos (hμ'.contMDiffOn r.2) (hκ'.contMDiffOn r.2)
    (hμ'.preservesAt r.2) (hκ'.preservesAt r.2) (hμ'.isOrientedAtlas.mem_source r.2)
    (hκ'.isOrientedAtlas.mem_source r.2)
  refine ⟨h1.prodMap h1', (mul_pos h2 h2').trans_eq ?_⟩
  refine Eq.trans ?_ (congrArg ContinuousLinearMap.det (HasFDerivAt.prodMap
    (p := (μ r.1 r.1, μ' r.2 r.2)) (h1.differentiableAt (by simp)).hasFDerivAt
      (h1'.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
  exact (LinearMap.det_prodMap _ _).symm

variable [T2Space W]

/-- The number of hits is unique. -/
theorem HasHits.unique (hK : IsOpen K) (hf : ContinuousOn f K) (hg : Continuous g)
    (h : HasHits o K f g n) (h' : HasHits o K f g n') : n = n' := by
  obtain ⟨κ, κ', hκ, hκ', h1⟩ := h
  have hc : ContinuousOn (fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => f r.1 - g r.2)
      {r | (r.1 : S) ∈ K} :=
    (hf.comp (f := fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (r.1 : S)) (by fun_prop)
      fun _ hr => hr).sub (by fun_prop)
  exact (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_unique
    (hK.preimage (by fun_prop)) hc h1 (h'.hasZeroNumber hκ hκ')

omit [BorderedRiemannSurface S] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] in
/-- The hits along a homotopy as zeros of a map. -/
private theorem isCompact_zeros {f : ℝ → S → Room} {g : ℝ → W → Room}
    (hc : IsCompact {q : ℝ × S × W | q.1 ∈ Icc 0 1 ∧ q.2 ∈ hitSet K (f q.1) (g q.1)}) :
    IsCompact {q ∈ {q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W | (q.2.1 : S) ∈ K} |
      q.1 ∈ Icc (0 : ℝ) 1 ∧ f q.1 q.2.1 - g q.1 q.2.2 = 0} := by
  convert (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.prodMap
    IsEmbedding.subtypeVal)).isInducing.isCompact_preimage' hc fun q hq =>
      ⟨(q.1, ⟨q.2.1, hq.2.1.2⟩, ⟨q.2.2, hq.2.2.1⟩), rfl⟩ using 1
  ext q
  simp only [hitSet, sub_eq_zero]
  exact ⟨fun h => ⟨h.2.1, ⟨h.1, q.2.1.2⟩, q.2.2.2, h.2.2⟩, fun h => ⟨h.2.1.1, h.1, h.2.2.2⟩⟩

omit [BorderedRiemannSurface S] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] in
private theorem continuousOn_sub {f : ℝ → S → Room} {g : ℝ → W → Room}
    (hf : ContinuousOn (fun q : ℝ × S => f q.1 q.2) (univ ×ˢ K))
    (hg : Continuous fun q : ℝ × W => g q.1 q.2) :
    ContinuousOn (fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W =>
      f q.1 q.2.1 - g q.1 q.2.2) {q | (q.2.1 : S) ∈ K} :=
  (hf.comp (f := fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (q.1, (q.2.1 : S)))
    (by fun_prop) fun _ hq => ⟨trivial, hq⟩).sub
      (hg.comp (f := fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (q.1, (q.2.2 : W)))
        (by fun_prop)).continuousOn

/-- The number of hits does not change as long as the hits stay in a compact set of pairs of
interior points. -/
theorem HasHits.of_homotopy (hK : IsOpen K) {f : ℝ → S → Room} {g : ℝ → W → Room}
    (hf : ContinuousOn (fun q : ℝ × S => f q.1 q.2) (univ ×ˢ K))
    (hg : Continuous fun q : ℝ × W => g q.1 q.2)
    (hc : IsCompact {q : ℝ × S × W | q.1 ∈ Icc 0 1 ∧ q.2 ∈ hitSet K (f q.1) (g q.1)})
    (h : HasHits o K (f 0) (g 0) n) : HasHits o K (f 1) (g 1) n := by
  obtain ⟨κ, κ', hκ, hκ', h1⟩ := h
  exact ⟨κ, κ', hκ, hκ', (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_of_homotopy
    (Ω := {q | (q.2.1 : S) ∈ K}) (F := fun t r => f t r.1 - g t r.2) (hK.preimage (by fun_prop))
      (continuousOn_sub hf hg) (isCompact_zeros hc) h1⟩

/-- The number of hits exists if they form a compact set of pairs of interior points. -/
theorem exists_hasHits (hK : IsOpen K) (hf : ContinuousOn f K) (hg : Continuous g)
    (hc : IsCompact (hitSet K f g)) : ∃ n, HasHits o K f g n := by
  obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
  obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas o
  obtain ⟨n, hn⟩ := (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).exists_eventually_hasZeroNumber
    (Ω := {q | (q.2.1 : S) ∈ K}) (F := fun _ r => f r.1 - g r.2) (hK.preimage (by fun_prop))
    (continuousOn_sub (f := fun _ => f) (g := fun _ => g)
      (hf.comp continuousOn_snd fun _ hq => hq.2) (by fun_prop))
    (isCompact_zeros (f := fun _ => f) (g := fun _ => g) (isCompact_Icc.prod hc))
    (left_mem_Icc.2 zero_le_one)
  exact ⟨n, κ, κ', hκ, hκ', hn.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one)⟩

end BareCurves
