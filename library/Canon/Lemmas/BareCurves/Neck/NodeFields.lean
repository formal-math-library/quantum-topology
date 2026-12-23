/-
Fields, frames and rotations along a curve with a node that are constant near the node.
-/
import Canon.Lemmas.BareCurves.Linear.FramesNear
import Canon.Lemmas.BareCurves.Neck.AdaptedSection
import Canon.Lemmas.BareCurves.Neck.FlatTransport

/-!
# Rotations that are constant near a node

Along a holomorphic curve there are frames of the boundary and rotations of the normal planes that
are adapted to them, and near finitely many points they can be prescribed in flat coordinates.

## Main results

* `BareCurves.IsFlatChart.exists_field`: fields with given constant coordinates near a closed set.
* `BareCurves.IsFlatChart.eventually_exists_frame`: frames of the threefold along the boundary.
* `BareCurves.IsFlatChart.exists_isAdaptedWith`: **adapted rotations** that are constant near given
  points.
-/

open Filter Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J₀ : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {t : ℝ} [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {u : S → X}

/-- Fields along a curve with given constant coordinates near a closed set. -/
theorem IsFlatChart.exists_field (h : IsFlatChart J₀ i φ U) (hu : IsBorderedCurve (J₀ t) i u)
    {Z : Set S} (hZ : IsClosed Z) (hZU : ∀ p ∈ Z, (t, u p) ∈ U) (z : Fin 3 → ℂ) :
    ∃ ξ : S → E, IsSmoothAlong u ξ ∧ (∀ᶠ p in 𝓝ˢ Z, chartVector (φ t) (u p) (ξ p) = z) ∧
      ((∀ k, (z k).im = 0) → ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
        ξ p ∈ range (threefoldDeriv (E := E) i m)) := by
  have hO : IsOpen {p | (t, u p) ∈ U} :=
    h.isOpen.preimage (continuous_const.prodMk hu.contMDiff.continuous)
  obtain ⟨β, hβ, hβU, hβZ⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) hZ hO hZU
  refine ⟨fun p => β p • (chartVector (E := E) (φ t) (u p)).inverse z, fun p => ?_, ?_, ?_⟩
  · refine contMDiffAt_field_iff.2 ⟨hu.contMDiff p, ?_⟩
    simp only [map_smul]
    exact contMDiffAt_smul_of_tsupport (hβ p) fun hp => (contMDiffAt_field_iff.1
      (h.contMDiffAt_inverse (hβU hp) hu.finrank_eq (hu.contMDiff p) contMDiffAt_const)).2
  · filter_upwards [hβZ, hO.mem_nhdsSet.2 hZU] with p hp hpU
    rw [hp, one_smul, (h.isInvertible_chartVector hu.finrank_eq hpU).self_apply_inverse]
  · intro hz p hp m hm
    by_cases hpβ : β p = 0
    · exact ⟨0, by simp [hpβ]⟩
    · have hpU : (t, u p) ∈ U := hβU (subset_tsupport β hpβ)
      obtain ⟨v, hv⟩ := h.exists_threefoldDeriv_eq (hm ▸ hpU)
        ((hu.isSmoothEmbedding.contMDiff m).mdifferentiableAt (by simp))
          (hu.injective_threefoldDeriv m) hz
      refine ⟨β p • v, ?_⟩
      rw [hm] at hv
      simp only [map_smul, ← hv, (h.isInvertible_chartVector hu.finrank_eq hpU).inverse_apply_self]

section Frames

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Frames of the threefold with given coordinates. -/
theorem IsPositiveAt.exists_frame {φ : X → Fin 3 → ℂ} {x : X} (h : IsPositiveAt (E := E) o i φ x)
    {z : Matrix (Fin 3) (Fin 3) ℝ} (hz : 0 < z.det) : ∃ F : OrientedFrameBundle o, i F.1.1 = x ∧
      ∀ k, chartVector (E := E) φ x (frameVector i F k) = fun j => (z k j : ℂ) := by
  obtain ⟨m, a, rfl, ha, b, hb, hab⟩ := h
  rw [Units.val_one, Int.cast_one, one_mul] at hab
  obtain ⟨c, hc, hca⟩ := b.exists_basis_of_det_pos hab
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    c.reindex (finCongr finrank_euclideanSpace_fin)
  have hB (k : Fin 3) : B k = a k := by
    change c.reindex _ k = _
    rw [Basis.reindex_apply, hca]
    fin_cases k <;> rfl
  have hv : 0 < c.det ((fun k => ∑ j, z k j • B j) ∘ finCongr finrank_euclideanSpace_fin) := by
    rw [← Basis.det_reindex, Basis.det_apply, ← Matrix.det_transpose]
    convert hz using 2
    ext k j
    change B.repr (∑ j, z k j • B j) j = _
    rw [B.repr_sum_self]
  obtain ⟨d, hd, hdv⟩ := c.exists_basis_of_det_pos hv
  let F : OrientedFrameBundle o :=
    ⟨(m, fun k => ⟨m, d k⟩), d, (hd.trans hc).trans hb, fun _ => rfl⟩
  refine ⟨F, rfl, fun k => ?_⟩
  have h1 : frameVector (E := E) i F k = threefoldDeriv i m (∑ j, z k j • B j) :=
    congrArg (threefoldDeriv i m) (congrFun hdv _)
  rw [h1]
  simp only [map_sum, map_smul, hB, ha]
  ext j
  simp [Pi.single_apply]

/-- **Frames near a boundary point** that begin with the direction of the boundary. -/
theorem IsFlatChart.eventually_exists_frame (h : IsFlatChart J₀ i φ U)
    (hu : IsBorderedCurve (J₀ t) i u) {p : S} (hpS : p ∈ (𝓡∂ 2).boundary S)
    (ho : IsPositiveAt (E := E) o i (φ t) (u p)) (hp : (t, u p) ∈ U)
    {z : Matrix (Fin 3) (Fin 3) ℝ} (hz : 0 < z.det) (hz0 : ∃ c : ℝ, 0 < c ∧ chartVector (φ t) (u p)
      (curveDeriv (E := E) u p (EuclideanSpace.single 1 1)) = c • fun j => (z 0 j : ℂ))
    {ξ ν : S → E} (hξ : IsSmoothAlong u ξ) (hν : IsSmoothAlong u ν)
    (hT : ∀ q ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u q → ξ q ∈ range (threefoldDeriv (E := E) i m) ∧
      ν q ∈ range (threefoldDeriv (E := E) i m))
    (hξp : chartVector (φ t) (u p) (ξ p) = fun j => (z 1 j : ℂ))
    (hνp : chartVector (φ t) (u p) (ν p) = fun j => (z 2 j : ℂ)) :
    ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ∃ F : OrientedFrameBundle o, i F.1.1 = u q ∧
      (∃ r > 0, frameVector i F 0 = curveDeriv (E := E) u q (EuclideanSpace.single 1 r)) ∧
        frameVector i F 1 = ξ q ∧ frameVector i F 2 = ν q := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  obtain ⟨w, f, hw, hw0, hf⟩ := hu.exists_boundaryFrames o
  refine (hu.eventually_exists_frame (o := o) (w := ![w 0, ξ, ν]) (fun k => ?_) (fun q hq => ?_) hpS
    ?_).mono fun q h1 hq => ?_
  · fin_cases k
    exacts [hw 0, hξ, hν]
  · obtain ⟨h1, h2⟩ := hf ⟨q, hq⟩
    refine ⟨_, h1, fun k => ?_⟩
    fin_cases k
    exacts [⟨_, h2 0⟩, (hT q hq _ h1).1, (hT q hq _ h1).2]
  · obtain ⟨r, hr, h1⟩ := hw0 p hpS
    obtain ⟨c, hc, h2⟩ := hz0
    obtain ⟨F, hF, hFz⟩ := ho.exists_frame (z := z.updateRow 0 ((r * c) • z 0)) (by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact mul_pos (mul_pos hr hc) hz)
    refine ⟨F, hF, fun k => h.injective_mfderiv _ hp ((hFz k).trans ?_)⟩
    have h3 : EuclideanSpace.single (1 : Fin 2) r = r • EuclideanSpace.single 1 (1 : ℝ) := by
      ext j
      fin_cases j <;> simp
    fin_cases k
    · change _ = chartVector (φ t) (u p) (w 0 p)
      rw [h1, h3, map_smul, map_smul, h2]
      ext j
      simp [mul_assoc]
    · refine Eq.trans ?_ hξp.symm
      simp
    · refine Eq.trans ?_ hνp.symm
      simp
  · obtain ⟨F, hF, hFk⟩ := h1 hq
    exact ⟨F, hF, hFk 0 ▸ hw0 q hq, hFk 1, hFk 2⟩

/-- **Adapted rotations that are constant near given points.**  In the coordinates they turn the
vector `x` to `y`. -/
theorem IsFlatChart.exists_isAdaptedWith (h : IsFlatChart J₀ i φ U)
    (hu : IsBorderedCurve (J₀ t) i u) {closes : C(Circle, OrientedFrameBundle o) → Prop}
    (hc : IsSpinTest closes) {Z : Set S} (hZ : Z.Finite) (hZU : ∀ p ∈ Z, (t, u p) ∈ U)
    {x y : Fin 3 → ℂ}
    (hi : ∀ p ∈ Z, ∀ d, ∀ a b : ℂ, chartVector (φ t) (u p) (curveDeriv (E := E) u p d) =
      a • x + b • y → a = 0 ∧ b = 0)
    (hb : ∀ p ∈ Z, p ∈ (𝓡∂ 2).boundary S → IsPositiveAt (E := E) o i (φ t) (u p) ∧
      ∃ z : Matrix (Fin 3) (Fin 3) ℝ, 0 < z.det ∧ (∃ c : ℝ, 0 < c ∧ chartVector (φ t) (u p)
        (curveDeriv (E := E) u p (EuclideanSpace.single 1 1)) = c • fun j => (z 0 j : ℂ)) ∧
          x = (fun j => (z 1 j : ℂ)) ∧ y = fun j => (z 2 j : ℂ)) :
    ∃ (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) (n : S → E),
      IsNormalRotation (J₀ t) u I ∧ IsFrameFor (E := E) i closes u f ∧
      IsAdaptedWith (J₀ t) u i Z I f n ∧ ∀ᶠ p in 𝓝ˢ Z,
        (∀ v d, ∀ a b : ℂ, chartVector (φ t) (u p) v =
          chartVector (φ t) (u p) (curveDeriv (E := E) u p d) + a • x + b • y →
            chartVector (φ t) (u p) (I p v) = a • y - b • x) ∧
        chartVector (φ t) (u p) (n p) = x - Complex.I • y ∧ ∀ hp,
          chartVector (E := E) (φ t) (u p) (frameVector i (f ⟨p, hp⟩) 1) = x ∧
          chartVector (E := E) (φ t) (u p) (frameVector i (f ⟨p, hp⟩) 2) = y := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  obtain ⟨ξ, hξ, hξx, hξT⟩ := h.exists_field hu hZ.isClosed hZU x
  obtain ⟨ν, hν, hνy, hνT⟩ := h.exists_field hu hZ.isClosed hZU y
  have hJ {p : S} (hp : (t, u p) ∈ U) (v : E) :
    chartVector (φ t) (u p) (structureAt (J₀ t) (u p) v) =
      Complex.I • chartVector (φ t) (u p) v := h.mfderiv_structure _ hp v
  have key {p : S} (hpU : (t, u p) ∈ U) (hξp : chartVector (φ t) (u p) (ξ p) = x)
      (hνp : chartVector (φ t) (u p) (ν p) = y) (a b : ℂ) : chartVector (φ t) (u p) (a.re • ξ p +
        b.re • ν p + structureAt (J₀ t) (u p) (a.im • ξ p + b.im • ν p)) = a • x + b • y := by
    rw [map_add, hJ hpU, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hξp, hνp]
    conv_rhs => rw [← Complex.re_add_im a, ← Complex.re_add_im b]
    simp only [← Complex.coe_smul]
    module
  have hxy := (hξx.and hνy).self_of_nhdsSet
  obtain ⟨I, f, n, hI, hf, h1, h2, h3, h4, h5, h6⟩ := hu.exists_adaptedRotation_eq hc hZ hξ hν
    (fun p hp a b c d ⟨v, hv⟩ => by
      have h1 := hi p hp v ⟨a, c⟩ ⟨b, d⟩ (by
        rw [hv]
        exact key (hZU p hp) (hxy p hp).1 (hxy p hp).2 ⟨a, c⟩ ⟨b, d⟩)
      simp only [Complex.ext_iff, Complex.zero_re, Complex.zero_im] at h1
      exact ⟨h1.1.1, h1.2.1, h1.1.2, h1.2.2⟩)
    (eventually_nhdsSet_iff_forall.2 fun p hp => by
      by_cases hpS : p ∈ (𝓡∂ 2).boundary S
      · obtain ⟨ho, z, hz, hz0, hz1, hz2⟩ := hb p hp hpS
        refine h.eventually_exists_frame hu hpS ho (hZU p hp) hz hz0 hξ hν (fun q hq m hm =>
          ⟨hξT (fun k => ?_) q hq m hm, hνT (fun k => ?_) q hq m hm⟩) ((hxy p hp).1.trans hz1)
            ((hxy p hp).2.trans hz2)
        · rw [hz1]
          exact Complex.ofReal_im _
        · rw [hz2]
          exact Complex.ofReal_im _
      · filter_upwards [((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞)
          (by simp)).isOpen_compl.mem_nhds hpS] with q hq h
        exact absurd h hq)
  refine ⟨I, f, n, hI, hf, ⟨h1, h2, h3, h4, h5⟩, ?_⟩
  have hO : IsOpen {p | (t, u p) ∈ U} :=
    h.isOpen.preimage (continuous_const.prodMk hu.contMDiff.continuous)
  filter_upwards [h6, hξx, hνy, hO.mem_nhdsSet.2 hZU] with p ⟨h7, h8, h9, h10⟩ hx hy hpU
  refine ⟨fun v d a b hv => ?_, ?_, fun hp => ?_⟩
  · have hpi : Function.Injective (chartVector (E := E) (φ t) (u p)) := h.injective_mfderiv _ hpU
    have e1 : v = curveDeriv (E := E) u p d + (a.re • ξ p + b.re • ν p +
        structureAt (J₀ t) (u p) (a.im • ξ p + b.im • ν p)) :=
      hpi (by rw [hv, map_add, key hpU hx hy, add_assoc])
    have e2 : I p v = (-b).re • ξ p + a.re • ν p +
        structureAt (J₀ t) (u p) ((-b).im • ξ p + a.im • ν p) := by
      rw [e1, map_add, ((hI.2 p _).1.2 ⟨d, rfl⟩), map_add, (hI.2 p _).2.2]
      simp only [map_add, map_smul, map_neg, h7, h8, Complex.neg_re, Complex.neg_im]
      module
    rw [e2, key hpU hx hy]
    module
  · rw [h9, map_sub, hJ hpU, hx, hy]
  · rw [(h10 hp).1, (h10 hp).2]
    exact ⟨hx, hy⟩

end Frames

end BareCurves

end
