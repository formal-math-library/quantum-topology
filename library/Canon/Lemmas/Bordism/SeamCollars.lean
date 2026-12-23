/-
The maps along the face of a gluing are collars near the face.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Bordism.FaceCollar

/-!
# The collars of a gluing along a face

`BordismB.IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂` takes collars `c₁ : [0, ∞) × F → A` and
`c₂ : [0, ∞) × F → B` of the face whose two-sided collar is a local diffeomorphism at the points
`(0, y)`.  So each of them is injective near every point `(0, y)`, and their images together fill
a neighbourhood of the seam in the glued manifold.  In particular a map which forgets the collar
coordinate over some point of the face glues nothing.

## Main results

* `BordismB.IsSeamGluing.exists_injOn_collars`: the two maps are injective near the face.
* `BordismB.IsSeamGluing.collars_mem_nhds`: their images fill a neighbourhood of the seam.
* `BordismB.IsSeamGluing.not_forall_collar_eq`: the first map depends on the collar coordinate.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A] [IsManifold I ∞ B] [T2Space B]
      [IsManifold I ∞ X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}

omit [TopologicalSpace F] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] in
/-- On the side of the first piece the two-sided collar is the first collar followed by the
inclusion of the first piece. -/
theorem seamBicollar_neg_coord (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → B) (j₁ : A → X) (j₂ : B → X)
    (q : EuclideanHalfSpace 1 × F) :
    seamBicollar c₁ c₂ j₁ j₂ (-(halfLineCoord q.1), q.2) = j₁ (c₁ q) := by
  show (if -(halfLineCoord q.1) ≤ 0 then j₁ (c₁ (halfLineMk (- -(halfLineCoord q.1)), q.2))
    else j₂ (c₂ (halfLineMk (-(halfLineCoord q.1)), q.2))) = j₁ (c₁ q)
  rw [if_pos (neg_nonpos.2 (halfLineCoord_nonneg q.1)), neg_neg, halfLineMk_coord]

/-- On the side of the second piece, the face included, the two-sided collar of a gluing is the
second collar followed by the inclusion of the second piece. -/
theorem IsSeamGluing.seamBicollar_coord (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (q : EuclideanHalfSpace 1 × F) :
    seamBicollar c₁ c₂ j₁ j₂ (halfLineCoord q.1, q.2) = j₂ (c₂ q) := by
  show (if halfLineCoord q.1 ≤ 0 then j₁ (c₁ (halfLineMk (-(halfLineCoord q.1)), q.2))
    else j₂ (c₂ (halfLineMk (halfLineCoord q.1), q.2))) = j₂ (c₂ q)
  by_cases hq : halfLineCoord q.1 ≤ 0
  · have h0 : halfLineCoord q.1 = 0 := le_antisymm hq (halfLineCoord_nonneg q.1)
    have hq1 : q.1 = halfLineMk 0 := by rw [← h0, halfLineMk_coord]
    rw [if_pos hq, h0, neg_zero]
    refine ((h.2.2.1.2 _ _).2 ⟨q.2, rfl, rfl⟩).trans (congrArg (fun p => j₂ (c₂ p)) ?_)
    exact Prod.ext hq1.symm rfl
  · rw [if_neg hq, halfLineMk_coord]

/-- **The maps of a gluing are injective near the face.**  If `j₁ : A → X` and `j₂ : B → X`
present `X` as `A` and `B` glued along the face `F` through the maps `c₁` and `c₂`, then every
point `(0, y)` of `{0} × F` has a neighbourhood in `[0, ∞) × F` on which `c₁` and `c₂` are both
injective. -/
theorem IsSeamGluing.exists_injOn_collars (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) :
    ∃ V ∈ 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F), InjOn c₁ V ∧ InjOn c₂ V := by
  obtain ⟨U, hU, hinj⟩ := (h.2.2.2.2.2.1 y).exists_injOn
  have hg₁ : Continuous fun q : EuclideanHalfSpace 1 × F => (-(halfLineCoord q.1), q.2) :=
    ((continuous_halfLineCoord.comp continuous_fst).neg).prodMk continuous_snd
  have hg₂ : Continuous fun q : EuclideanHalfSpace 1 × F => (halfLineCoord q.1, q.2) :=
    (continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hV₁ : (fun q : EuclideanHalfSpace 1 × F => (-(halfLineCoord q.1), q.2)) ⁻¹' U ∈
      𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F) :=
    hg₁.continuousAt.preimage_mem_nhds (by
      show U ∈ 𝓝 ((-(halfLineCoord (halfLineMk 0)), y) : ℝ × F)
      rw [h0, neg_zero]
      exact hU)
  have hV₂ : (fun q : EuclideanHalfSpace 1 × F => (halfLineCoord q.1, q.2)) ⁻¹' U ∈
      𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F) :=
    hg₂.continuousAt.preimage_mem_nhds (by
      show U ∈ 𝓝 ((halfLineCoord (halfLineMk 0), y) : ℝ × F)
      rw [h0]
      exact hU)
  refine ⟨_, Filter.inter_mem hV₁ hV₂, fun q hq q' hq' hqq' => ?_, fun q hq q' hq' hqq' => ?_⟩
  · have key := hinj hq.1 hq'.1 (((seamBicollar_neg_coord c₁ c₂ j₁ j₂ q).trans
      (congrArg j₁ hqq')).trans (seamBicollar_neg_coord c₁ c₂ j₁ j₂ q').symm)
    obtain ⟨k₁, k₂⟩ := Prod.mk.inj key
    exact Prod.ext (halfLine_ext (neg_injective k₁)) k₂
  · have key := hinj hq.2 hq'.2 (((h.seamBicollar_coord q).trans
      (congrArg j₂ hqq')).trans (h.seamBicollar_coord q').symm)
    obtain ⟨k₁, k₂⟩ := Prod.mk.inj key
    exact Prod.ext (halfLine_ext k₁) k₂

/-- **The images of the two maps of a gluing fill a neighbourhood of the seam.**  The union of
the image of `c₁` in the first piece and of the image of `c₂` in the second piece is, in the
glued manifold, a neighbourhood of every point `j₁ (c₁ (0, y))` of the seam. -/
theorem IsSeamGluing.collars_mem_nhds (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) :
    j₁ '' range c₁ ∪ j₂ '' range c₂ ∈ 𝓝 (j₁ (c₁ (halfLineMk 0, y))) := by
  have h0 : seamBicollar c₁ c₂ j₁ j₂ (0, y) = j₁ (c₁ (halfLineMk 0, y)) := by
    show (if (0 : ℝ) ≤ 0 then j₁ (c₁ (halfLineMk (-0), y)) else j₂ (c₂ (halfLineMk 0, y))) = _
    rw [if_pos le_rfl, neg_zero]
  have hr := (h.2.2.2.2.2.1 y).range_mem_nhds
  rw [h0] at hr
  refine Filter.mem_of_superset hr ?_
  rintro _ ⟨p, rfl⟩
  by_cases hp : p.1 ≤ 0
  · exact Or.inl ⟨_, ⟨_, rfl⟩, (if_pos hp).symm⟩
  · exact Or.inr ⟨_, ⟨_, rfl⟩, (if_neg hp).symm⟩

/-- **A map which forgets the collar coordinate glues nothing.**  In a gluing along the face `F`
through the maps `c₁` and `c₂`, the value `c₁ (t, y)` depends on `t`, for every point `y` of the
face. -/
theorem IsSeamGluing.not_forall_collar_eq (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) :
    ¬ ∀ t : EuclideanHalfSpace 1, c₁ (t, y) = c₁ (halfLineMk 0, y) := by
  intro hc
  obtain ⟨V, hV, hinj, -⟩ := h.exists_injOn_collars y
  have hcont : Continuous fun s : ℝ => ((halfLineMk s, y) : EuclideanHalfSpace 1 × F) :=
    continuous_halfLineMk.prodMk continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds hV)
  have hs : ((halfLineMk (ε / 2), y) : EuclideanHalfSpace 1 × F) ∈ V :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have key := congrArg (fun q : EuclideanHalfSpace 1 × F => halfLineCoord q.1)
    (hinj hs (mem_of_mem_nhds hV) (hc _))
  simp only [halfLineCoord_mk_of_nonneg (half_pos hε).le, halfLineCoord_mk_of_nonneg le_rfl]
    at key
  linarith

end BordismB
