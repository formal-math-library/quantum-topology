/-
Integral curves of a gradient-like field in a slab about a decomposing surface.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.BoundarySlices
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Slab
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightAlongCurves
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow

/-!
# Curves in a slab

Let a gradient-like field agree with the field of a slab on the closed slab.  Along its integral
curves there the coordinate along the fibres does not fall and the crossing function, the fibre
coordinate plus `c` times the height of the slab, increases strictly away from the zeros.

## Main results

* `Sutured.DecomposingSurface.mdifferentiableAt_fibre`: the coordinate along the fibres.
* `Sutured.DecomposingSurface.IsSlab.crossing_lt`: the crossing function increases.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

/-- The coordinate along the fibres on the product neighbourhood. -/
theorem fibre_apply (S : DecomposingSurface γ) (p : S.Surface × ℝ) :
    extend S.tube Prod.snd (0 : M → ℝ) (S.tube p) = p.2 :=
  S.isDecomposingTube.2.1.injective.extend_apply _ _ _

/-- The coordinate along the fibres is smooth on the product neighbourhood. -/
theorem mdifferentiableAt_fibre (S : DecomposingSurface γ) (p : S.Surface × ℝ) :
    MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ)) (S.tube p) :=
  ((contMDiffAt_snd.comp _ (S.isLocalDiffeomorph_tube p).localInverse_contMDiffAt
    ).congr_of_eventuallyEq (Manifold.extend_eventuallyEq_comp_localInverse
      S.isDecomposingTube.2.1.injective _ _ (S.isLocalDiffeomorph_tube p))).mdifferentiableAt
    (n := ∞) (by simp)

/-- Its differential reads the component along the line. -/
theorem mfderiv_fibre_apply (S : DecomposingSurface γ) (p : S.Surface × ℝ)
    (u : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ)) (S.tube p)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p u)) =
    (show EuclideanSpace ℝ (Fin 2) × ℝ from u).2 := by
  have h := mfderiv_comp_apply p (S.mdifferentiableAt_fibre p)
    ((S.isDecomposingTube.1 p).mdifferentiableAt (by simp)) u
  rw [show extend S.tube Prod.snd (0 : M → ℝ) ∘ S.tube = Prod.snd from funext (S.fibre_apply),
    mfderiv_snd] at h
  exact h.symm

variable {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ} {w w' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}

/-- The slab height is extreme on the edges. -/
theorem IsSlab.abs_eq_one_of_edge (hs : S.IsSlab c g w V a h X U Z) {q : M} (hq : q ∈ γ.edges) :
    |g q| = 1 := by
  obtain ⟨i, z, rfl | rfl⟩ := hq
  · rw [hs.eq_rMinus _ ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl), abs_neg, abs_one]
  · rw [hs.eq_rPlus _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl), abs_one]

/-- A point of the closed slab lies in the open set. -/
theorem IsSlab.mem_open (hs : S.IsSlab c g w V a h X U Z) {q : M}
    (hq : q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) : q ∈ U := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact hs.slab_subset p ((abs_le.2 hp).trans_lt (by linarith [hs.pos]))

/-- The slab height does not fall along a curve. -/
theorem IsSlab.mfderiv_nonneg_of_curve (hs : S.IsSlab c g w V a h X U Z) {cu : ℝ → M} {t : ℝ}
    (hc : IsMIntegralCurveAt cu w' t) (heq : w' (cu t) = w (cu t)) (hU : cu t ∈ U) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (cu t) (w' (cu t))) := by
  have hd := Manifold.hasDerivAt_comp_of_hasMFDerivAt
    ((hs.contMDiff_height (cu t)).mdifferentiableAt (by simp)) hc.hasMFDerivAt
  by_cases he : cu t ∈ γ.edges
  · refine le_of_eq (Eq.symm ?_)
    rcases (abs_eq one_pos.le).1 (hs.abs_eq_one_of_edge he) with h1 | h1
    · exact (show IsLocalMax (fun s => g (cu s)) t from Eventually.of_forall fun s =>
        (hs.mem_Icc (cu s)).2.trans h1.ge).hasDerivAt_eq_zero hd
    · exact (show IsLocalMin (fun s => g (cu s)) t from Eventually.of_forall fun s =>
        h1.le.trans (hs.mem_Icc (cu s)).1).hasDerivAt_eq_zero hd
  · by_cases hw : w (cu t) = 0
    · rw [heq, hw]
      exact le_of_eq (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (cu t)).map_zero.symm
    · rw [heq]
      exact (hs.increases _ hU he hw).le

/-- Along a curve in the slab the coordinate along the fibres has the fibre speed. -/
theorem IsSlab.hasDerivAt_fibre (hs : S.IsSlab c g w V a h X U Z) {cu : ℝ → M} {t : ℝ}
    (hc : IsMIntegralCurveAt cu w' t) {p : S.Surface × ℝ} (hp : |p.2| ≤ c) (hcp : S.tube p = cu t)
    (heq : w' (cu t) = w (cu t)) :
    HasDerivAt (fun r => extend S.tube Prod.snd (0 : M → ℝ) (cu r))
      (a p.1 * Slab.speed c p.2) t := by
  have hp2 : |p.2| ≤ 2 * c := hp.trans (by linarith [hs.pos])
  have hd := Manifold.hasDerivAt_comp_of_hasMFDerivAt (hcp ▸ S.mdifferentiableAt_fibre p)
    hc.hasMFDerivAt
  refine hd.congr_deriv ?_
  rw [← hs.field_snd p hp2, ← S.mfderiv_fibre_apply p, hs.field_eq p hp2, heq, hcp]

variable {f : M → ℝ} {d : ℕ} {al bu : Fin d → M}

/-- **The crossing function increases**: along an integral curve in the slab it increases strictly
away from the zeros, and the coordinate along the fibres does not fall. -/
theorem IsSlab.crossing_lt (hs : S.IsSlab c g w V a h X U Z) (hgl : IsGradientLike γ w' f al bu)
    (hT : γ.tori = ∅) (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, w' q = w q) {cu : ℝ → M}
    {r r' : ℝ} (h : r < r') (hc : IsMIntegralCurveOn cu w' (Icc r r'))
    (hK : ∀ s ∈ Icc r r', cu s ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) (h0 : w' (cu r) ≠ 0) :
    extend S.tube Prod.snd (0 : M → ℝ) (cu r) ≤ extend S.tube Prod.snd (0 : M → ℝ) (cu r') ∧
      extend S.tube Prod.snd (0 : M → ℝ) (cu r) + c * g (cu r) <
        extend S.tube Prod.snd (0 : M → ℝ) (cu r') + c * g (cu r') := by
  set φ := extend S.tube Prod.snd (0 : M → ℝ) with hφ
  have hat : ∀ s ∈ Ioo r r', IsMIntegralCurveAt cu w' s := fun s hs =>
    hc.isMIntegralCurveAt (Icc_mem_nhds hs.1 hs.2)
  choose p hp hpc using fun s (hs : s ∈ Ioo r r') => hK s (Ioo_subset_Icc_self hs)
  have hdF : ∀ s (hs' : s ∈ Ioo r r'), HasDerivAt (fun u => φ (cu u))
      (a (p s hs').1 * Slab.speed c (p s hs').2) s ∧ 0 ≤ a (p s hs').1 * Slab.speed c (p s hs').2 :=
    fun s hs' => ⟨hs.hasDerivAt_fibre (hat s hs') (abs_le.2 (hp s hs')) (hpc s hs')
      (heq _ (hK s (Ioo_subset_Icc_self hs'))), mul_nonneg (hs.factor_nonneg _) (div_nonneg
        (sub_nonneg.2 (sq_le_sq' (hp s hs').1 (hp s hs').2)) (by linarith [hs.pos]))⟩
  have hcF : ContinuousOn (fun u => φ (cu u)) (Icc r r') := fun u hu => by
    obtain ⟨q, -, hq⟩ := hK u hu
    exact ContinuousAt.comp_continuousWithinAt (hq ▸ (S.mdifferentiableAt_fibre q).continuousAt)
      (hc.continuousOn u hu)
  have hdg : ∀ s ∈ Ioo r r', HasDerivAt (fun u => g (cu u))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (cu s) (w' (cu s))) s := fun s hs' =>
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hs.contMDiff_height _).mdifferentiableAt (by simp))
      (hat s hs').hasMFDerivAt
  have hng : ∀ s ∈ Ioo r r', 0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (cu s) (w' (cu s))) :=
    fun s hs' => hs.mfderiv_nonneg_of_curve (hat s hs') (heq _ (hK s (Ioo_subset_Icc_self hs')))
      (hs.mem_open (hK s (Ioo_subset_Icc_self hs')))
  have hcg : ContinuousOn (fun u => g (cu u)) (Icc r r') :=
    hs.contMDiff_height.continuous.comp_continuousOn hc.continuousOn
  have hmF : MonotoneOn (fun u => φ (cu u)) (Icc r r') := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcF (fun s hs' => ?_) fun s hs' => ?_
    all_goals rw [interior_Icc] at hs'
    · exact (hdF s hs').1.differentiableAt.differentiableWithinAt
    · rw [(hdF s hs').1.deriv]
      exact (hdF s hs').2
  have hmg : MonotoneOn (fun u => g (cu u)) (Icc r r') := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcg (fun s hs' => ?_) fun s hs' => ?_
    all_goals rw [interior_Icc] at hs'
    · exact (hdg s hs').differentiableAt.differentiableWithinAt
    · rw [(hdg s hs').deriv]
      exact hng s hs'
  have hl := left_mem_Icc.2 h.le
  have hr := right_mem_Icc.2 h.le
  have hF : φ (cu r) ≤ φ (cu r') := hmF hl hr h.le
  have hG : g (cu r) ≤ g (cu r') := hmg hl hr h.le
  refine ⟨hF, lt_of_le_of_ne (by nlinarith [hs.pos]) fun he => ?_⟩
  have hGe : g (cu r) = g (cu r') := by nlinarith [hs.pos]
  obtain ⟨s₀, hs₀⟩ : (Ioo r r').Nonempty := nonempty_Ioo.2 h
  refine hgl.not_eventually_mem_edges hT (hat s₀ hs₀) ?_
  filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs'
  by_contra hedge
  have hsI := Ioo_subset_Icc_self hs'
  have hw : w' (cu s) ≠ 0 := fun hz => h0 <| by
    rwa [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hc hsI hl hz]
  have hpos := hs.increases _ (hs.mem_open (hK s hsI)) hedge (heq _ (hK s hsI) ▸ hw)
  refine hpos.ne' ?_
  rw [← heq _ (hK s hsI)]
  refine (hdg s hs').unique ((hasDerivAt_const s (g (cu r))).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with u hu
  exact le_antisymm ((hmg (Ioo_subset_Icc_self hu) hr hu.2.le).trans hGe.ge)
    (hmg hl (Ioo_subset_Icc_self hu) hu.1.le)

end DecomposingSurface

end Sutured
