/-
The regions left by the traces of a gradient-like field reach the boundary.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Assembly
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Regions left by traces

For a gradient-like field on a manifold in which every boundary component meets an annulus, every
region of the middle level left by the traces of the zeros of either index reaches the boundary,
whatever the heights of the zeros.  So circles that are the traces need no further hypothesis to
be a family of a balanced diagram.

## Main results

* `Sutured.Nice.reaches_of_ascendingTrace`, `Sutured.Nice.reaches_of_descendingTrace`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {X : Type*} [TopologicalSpace X]
  {d : ℕ} {f : M → ℝ} {a b : Fin d → M} {ι : X → M} {c : Fin d → Circle → X}

/-- The regions of the middle level of a height flow left by the circles of the points that come
from the saddles below it reach the boundary. -/
theorem reaches_of_heightFlow {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    (h : IsHeightFlow v f Θ) (hle : ∀ q, -1 ≤ f q)
    (hsad : ∀ i, v (a i) = 0 ∧ f (a i) ∈ Ioo (-1 : ℝ) 0 ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ)
    (hz : ∀ q, v q = 0 → -1 < f q → f q ≤ 0 → q ∈ range a)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M, f x = -1 →
      ∃ y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x, |f y| < 1)
    (hι : Topology.IsEmbedding ι) (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
    (hc : ∀ i, ι '' range (c i) = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
      Tendsto (fun t => Θ t q) atBot (𝓝 (a i))})
    {z : X} (hzc : z ∉ Manifold3.circleSet c) :
    (closure (ι '' connectedComponentIn (Manifold3.circleSet c)ᶜ z) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  have himg : ι '' (Manifold3.circleSet c)ᶜ = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
      ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hιr.subset (mem_range_self x)
      refine ⟨h1, h2, fun i hi => hx ?_⟩
      obtain ⟨y, hy, hyx⟩ := (hc i).symm.subset (show ι x ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 (a i))} from ⟨h1, h2, hi⟩)
      exact mem_iUnion.2 ⟨i, hι.injective hyx ▸ hy⟩
    · rintro ⟨hq, hq0, hn⟩
      obtain ⟨x, rfl⟩ := hιr.symm.subset ⟨hq, hq0⟩
      refine ⟨x, fun hx => ?_, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hn i ((hc i).subset (mem_image_of_mem ι hi)).2.2
  rw [hι.image_connectedComponentIn_eq, himg]
  exact h.closure_component_inter_boundary_nonempty hle hsad hz hbd
    (himg ▸ mem_image_of_mem ι hzc)

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
  (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
  (hι : Topology.IsEmbedding ι) (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})

include hgl hT

/-- The field slowed down with a level beyond all zeros. -/
theorem exists_flow_levels :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M) (s : ℝ), 0 ≤ s ∧ s < 1 ∧
      IsHeightFlow v f Θ ∧ (∀ q, |f q| ≤ s → v q = w q) ∧ (∀ q, w q = 0 → |f q| < s) ∧
      ∀ q, v q = 0 → |f q| < 1 → w q = 0 := by
  obtain ⟨-, -, -, hzero, -⟩ := id hgl
  have hZ : {q | w q = 0}.Finite :=
    ((finite_range a).union (finite_range b)).subset fun q hq => (hzero q).1 hq
  obtain ⟨s, ⟨hs0, hs⟩, hs1⟩ := (((eventually_ge_nhds one_pos).and
    (hZ.eventually_all.2 fun q hq => eventually_gt_nhds
      (hgl.abs_lt_one_of_zero hq))).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin :
        ∀ᶠ x in 𝓝[<] (1 : ℝ), _).exists
  obtain ⟨v, Θ, h, hvw, hv0⟩ :=
    hgl.exists_heightFlow hT hs0 hs1 fun q => hgl.abs_lt_one_of_zero
  exact ⟨v, Θ, s, hs0, hs1, h, hvw, hs,
    fun q hq hlt => ((hv0 q).1 hq).resolve_left (not_le.2 hlt)⟩

include hγ hι hιr

/-- **The regions left by the traces of the zeros of index one reach the boundary.** -/
theorem reaches_of_ascendingTrace (hc : ∀ i, ι '' range (c i) = ascendingTrace w f (a i))
    {z : X} (hzc : z ∉ Manifold3.circleSet c) :
    (closure (ι '' connectedComponentIn (Manifold3.circleSet c)ᶜ z) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  obtain ⟨-, -, -, hzero, hlz, huz, ⟨hb, -⟩, -⟩ := id hgl
  obtain ⟨v, Θ, s, hs0, hs1, h, hvw, hs, hv0⟩ := exists_flow_levels hgl hT
  have ha : ∀ i, |f (a i)| < s := fun i => hs _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))
  refine reaches_of_heightFlow (a := a) h (fun q => (hb q).1) (fun i => ?_) (fun q hq h1 h2 => ?_)
    (fun x hx _ => hgl.exists_abs_lt_mem_component hγ hx) hι hιr (fun i => ?_) hzc
  · refine ⟨(hvw _ (ha i).le).trans ((hzero _).2 (Or.inl ⟨i, rfl⟩)),
      ⟨by linarith [(abs_lt.1 (ha i)).1], (hlz i).2⟩, 0, ?_⟩
    obtain ⟨Φ, hΦ, -⟩ := (hlz i).1.exists_isSaddleChart (v := v)
      (isOpen_Iio.preimage hgl.2.1.continuous.abs) (ha i) fun q (hq : |f q| < s) => hvw q hq.le
    exact ⟨Φ, hΦ⟩
  · rcases (hzero q).1 (hv0 q hq (abs_lt.2 ⟨h1, h2.trans_lt one_pos⟩)) with hqa | ⟨j, rfl⟩
    exacts [hqa, absurd (huz j).2 h2.not_gt]
  · rw [hc i]
    exact h.ascendingTrace_eq hs0 hvw (fun d t hd => hgl.mfderiv_nonneg_of_curve hd) (ha i).le

/-- **The regions left by the traces of the zeros of index two reach the boundary.** -/
theorem reaches_of_descendingTrace
    (hc : ∀ j, ι '' range (c j) = ascendingTrace (fun q => -w q) (fun q => -f q) (b j))
    {z : X} (hzc : z ∉ Manifold3.circleSet c) :
    (closure (ι '' connectedComponentIn (Manifold3.circleSet c)ᶜ z) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  obtain ⟨-, -, -, hzero, hlz, huz, ⟨hb, -⟩, -⟩ := id hgl
  obtain ⟨v, Θ, s, hs0, hs1, h, hvw, hs, hv0⟩ := exists_flow_levels hgl hT
  have ha : ∀ j, |f (b j)| < s := fun j => hs _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))
  refine reaches_of_heightFlow (a := b) (f := fun q => -f q) h.neg (fun q => by linarith [(hb q).2])
    (fun j => ?_) (fun q hq h1 h2 => ?_)
    (fun x hx _ => by simpa only [abs_neg] using hgl.exists_abs_lt_mem_component hγ hx) hι
    (hιr.trans (by simp)) (fun j => ?_) hzc
  · refine ⟨neg_eq_zero.2 ((hvw _ (ha j).le).trans ((hzero _).2 (Or.inr ⟨j, rfl⟩))),
      ⟨by linarith [(abs_lt.1 (ha j)).2], neg_neg_of_pos (huz j).2⟩, 2, ?_⟩
    obtain ⟨Φ, hΦ, -⟩ := (huz j).1.exists_isSaddleChart_neg (v := fun q => -v q)
      (isOpen_Iio.preimage hgl.2.1.continuous.abs) (ha j)
      fun q (hq : |f q| < s) => congrArg Neg.neg (hvw q hq.le)
    exact ⟨Φ, hΦ⟩
  · rcases (hzero q).1 (hv0 q (neg_eq_zero.1 hq) (abs_lt.2 ⟨by linarith, by linarith⟩)) with
      ⟨i, rfl⟩ | hqb
    exacts [absurd (hlz i).2 (by linarith), hqb]
  · rw [hc j]
    exact h.neg.ascendingTrace_eq (w := fun q => -w q) hs0
      (fun q hq => congrArg Neg.neg (hvw q (by simpa using hq)))
      (fun d t hd => hgl.mfderiv_nonneg_of_curve_neg hd) (by simpa using (ha j).le)

end Sutured.Nice
