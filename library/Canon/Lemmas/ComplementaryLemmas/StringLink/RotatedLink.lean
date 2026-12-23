/-
Rotated links of disks are isotopic to the given ones.
-/
import Canon.Geometry.Manifold.StringLink.Borromean
import Canon.Lemmas.ComplementaryLemmas.StringLink.Rotation

/-!
# Rotated links of disks

* `ComplementaryLemmas.StringLink.continuous_smoothJetsOn`: on a compact set the jets of `A ∘ g` depend
  continuously on the linear map `A`, for the topology of uniform convergence.
* `ComplementaryLemmas.StringLink.rotate`: the image of a framed link of disks under a linear isometry of
  the ball.
* `ComplementaryLemmas.StringLink.joined_of_rotation`: a framed link of disks and its image under a
  rotation of the ball are joined by a path of framed links of disks.
-/

open Metric Set ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.StringLink

section Jets

variable {V F F' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {T : Type*} [TopologicalSpace T]

/-- On a compact set the jets of `A ∘ g` depend continuously on the continuous linear map `A`,
for the topology of uniform convergence of the jets of every order. -/
theorem continuous_smoothJetsOn {s : Set V} (hs : IsCompact s) (hu : UniqueDiffOn ℝ s)
    {g : V → F} (hg : ContDiffOn ℝ ∞ g s) {A : T → F →L[ℝ] F'} (hA : Continuous A) :
    Continuous fun t => smoothJetsOn s (fun x => A t (g x)) := by
  refine continuous_pi fun k => continuous_iff_continuousAt.2 fun t₀ => ?_
  refine UniformFun.tendsto_iff_tendstoUniformly.2 (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (hg.continuousOn_iteratedFDerivWithin hk hu)
  have hC' : 0 < |C| + 1 := by positivity
  filter_upwards [Metric.continuousAt_iff'.1 hA.continuousAt _ (div_pos hε hC')] with t ht x
  have key : ∀ t, iteratedFDerivWithin ℝ k (fun x => A t (g x)) s x =
      (A t).compContinuousMultilinearMap (iteratedFDerivWithin ℝ k g s x) := fun t =>
    (A t).iteratedFDerivWithin_comp_left (hg x x.2) hu x.2 hk
  change dist (iteratedFDerivWithin ℝ k (fun x => A t₀ (g x)) s x)
    (iteratedFDerivWithin ℝ k (fun x => A t (g x)) s x) < ε
  rw [key, key, dist_comm, dist_eq_norm]
  have hsub : (A t).compContinuousMultilinearMap (iteratedFDerivWithin ℝ k g s x) -
      (A t₀).compContinuousMultilinearMap (iteratedFDerivWithin ℝ k g s x) =
      (A t - A t₀).compContinuousMultilinearMap (iteratedFDerivWithin ℝ k g s x) := by
    ext m
    simp
  rw [hsub]
  refine ((A t - A t₀).norm_compContinuousMultilinearMap_le _).trans_lt ?_
  rw [dist_eq_norm, lt_div_iff₀ hC'] at ht
  refine lt_of_le_of_lt ?_ ht
  exact mul_le_mul_of_nonneg_left ((hC x x.2).trans ((le_abs_self C).trans (by linarith)))
    (norm_nonneg _)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A linear map commutes with the extension by zero. -/
theorem extend_linear {s : Set V} (f : s → F) (A : F →L[ℝ] F') :
    Function.extend Subtype.val (fun x => A (f x)) (0 : V → F') =
      fun y => A (Function.extend Subtype.val f (0 : V → F) y) := by
  funext y
  by_cases hy : ∃ x : s, (x : V) = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy, Function.extend_apply' _ _ _ hy]
    simp

end Jets

/-- The closed unit ball has unique derivatives. -/
theorem uniqueDiffOn_disk (p : ℕ) : UniqueDiffOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩

variable {d : ℕ}

/-- A linear isometry as a continuous linear map. -/
abbrev toCLM (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

/-- The derivative of a map that is followed by a linear isometry. -/
theorem fderivWithin_toCLM (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {p : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin p))} (hs : UniqueDiffOn ℝ s) (f : s → EuclideanSpace ℝ (Fin d))
    (x : s) : fderivWithin ℝ (Function.extend Subtype.val (fun x => toCLM A (f x)) 0) s x =
      (toCLM A).comp (fderivWithin ℝ (Function.extend Subtype.val f 0) s x) := by
  rw [extend_linear]
  exact A.toContinuousLinearEquiv.comp_fderivWithin (hs x x.2)

/-- The image of a framed embedding under a linear isometry. -/
def rotateEmbedding (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {p : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin p))} (hs : UniqueDiffOn ℝ s) (F : FramedEmbedding s d) :
    FramedEmbedding s d where
  toFun x := toCLM A (F.toFun x)
  frame x := (toCLM A).comp (F.frame x)
  contDiffOn_toFun := by
    rw [extend_linear]
    exact F.contDiffOn_toFun.continuousLinearMap_comp _
  contDiffOn_frame := by
    have h := extend_linear F.frame (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (d - p)))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (toCLM A))
    refine (F.contDiffOn_frame.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ
      (EuclideanSpace ℝ (Fin (d - p))) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
        (toCLM A))).congr fun x _ => ?_
    exact congrFun h x
  injective := A.injective.comp F.injective
  bijective x := by
    rw [fderivWithin_toCLM A hs]
    have h : ((toCLM A).comp (fderivWithin ℝ (Function.extend Subtype.val F.toFun 0) s x)).coprod
        ((toCLM A).comp (F.frame x)) = (toCLM A).comp
          ((fderivWithin ℝ (Function.extend Subtype.val F.toFun 0) s x).coprod (F.frame x)) := by
      ext v <;> simp
    rw [h]
    exact A.bijective.comp (F.bijective x)

/-- The image of a neat map of a disk under a linear isometry is neat. -/
theorem isNeat_rotate (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {p : ℕ}
    {f : closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 → EuclideanSpace ℝ (Fin d)}
    (hf : IsNeat f) : IsNeat fun x => toCLM A (f x) := by
  intro x
  have h := hf x
  have hn : ‖toCLM A (f x)‖ = ‖f x‖ := A.norm_map _
  refine ⟨hn.trans_le h.1, by rw [hn]; exact h.2.1, fun hx => ?_⟩
  obtain ⟨v, hv⟩ := h.2.2 hx
  refine ⟨v, ?_⟩
  rw [fderivWithin_toCLM A (uniqueDiffOn_disk p)]
  exact (A.inner_map_map _ _).trans_ne hv

variable {ι : Type*} {p : ι → ℕ}

/-- The image of a framed link of disks under a linear isometry of the ball. -/
def rotate (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (L : FramedDiskLink p d) : FramedDiskLink p d where
  comp i := rotateEmbedding A (uniqueDiffOn_disk (p i)) (L.comp i)
  isNeat i := isNeat_rotate A (L.isNeat i)
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.1 (L.disjoint hij) ⟨x, rfl⟩ ⟨y, A.injective hy⟩

/-- The image of a framed link of disks under a linear isometry depends continuously on the
isometry. -/
theorem continuous_rotate {T : Type*} [TopologicalSpace T]
    {A : T → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : Continuous fun t => toCLM (A t)) (L : FramedDiskLink p d) :
    Continuous fun t => rotate (A t) L := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_induced_rng.2 ?_)
  have hs := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (p i))) 1
  have hu := uniqueDiffOn_disk (p i)
  refine Continuous.prodMk ?_ ?_
  · refine (continuous_smoothJetsOn hs hu (L.comp i).contDiffOn_toFun hA).congr fun t => ?_
    exact congrArg _ (extend_linear (L.comp i).toFun (toCLM (A t))).symm
  · refine (continuous_smoothJetsOn hs hu (L.comp i).contDiffOn_frame
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (d - p i))) (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).continuous.comp hA)).congr fun t => ?_
    exact congrArg _ (extend_linear (L.comp i).frame (ContinuousLinearMap.compL ℝ _ _ _
      (toCLM (A t)))).symm

/-- Framed links of disks with the same maps and frames are equal. -/
theorem link_ext {L L' : FramedDiskLink p d} (h : ∀ i x, (L'.comp i).toFun x = (L.comp i).toFun x)
    (h' : ∀ i x, (L'.comp i).frame x = (L.comp i).frame x) : L = L' := by
  have key : L.comp = L'.comp := by
    funext i
    have h1 : (L'.comp i).toFun = (L.comp i).toFun := funext (h i)
    have h2 : (L'.comp i).frame = (L.comp i).frame := funext (h' i)
    generalize L.comp i = F at h1 h2
    generalize L'.comp i = F' at h1 h2
    cases F
    cases F'
    cases h1
    cases h2
    rfl
  cases L
  cases L'
  cases key
  rfl

/-- A framed link of disks and its image under a rotation of the ball are joined by a path of framed
links of disks. -/
theorem joined_of_rotation {L L' : FramedDiskLink p d}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hO : 0 < LinearMap.det (O.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _))
    (h : ∀ i x, (L'.comp i).toFun x = O ((L.comp i).toFun x))
    (h' : ∀ i x, (L'.comp i).frame x = (toCLM O).comp ((L.comp i).frame x)) : Joined L L' := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_path_rotation O hO
  refine ⟨⟨⟨fun t => rotate (γ t) L, continuous_rotate hγ L⟩, ?_, ?_⟩⟩
  · change rotate (γ 0) L = L
    rw [h0]
    exact link_ext (fun _ _ => rfl) fun _ _ => rfl
  · change rotate (γ 1) L = L'
    rw [h1]
    exact link_ext h h'

end ComplementaryLemmas.StringLink
