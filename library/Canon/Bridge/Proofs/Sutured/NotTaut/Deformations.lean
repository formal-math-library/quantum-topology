/-
Deformations along the lines of a collar and the Euler characteristics of clopen parts.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Depth
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound

/-!
# Deformations along collar lines

A deformation restricts to each closed and open part, so it keeps the Euler characteristics of
these parts.  Two kinds of deformation are used: along the lines of a collar by a real function,
and in the collar to the graph of a function on the boundary.

## Main results

* `Sutured.NotTaut.deformsTo_inter`: the restriction to a clopen part.
* `Sutured.NotTaut.IsCollar.deformsTo_collarTwist`, `Sutured.NotTaut.deformsTo_graph`: the two
  deformations.
-/

open Set Filter Function Manifold HandleCalculus
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Sutured.NotTaut

/-- A preconnected subset of a set lies in each clopen part of the set that it meets. -/
theorem subset_of_isClopen_preimage {X : Type*} [TopologicalSpace X] {P S Q : Set X}
    (hP : IsPreconnected P) (hPS : P ⊆ S) (hQ : IsClopen (Subtype.val ⁻¹' Q : Set S))
    (hne : (P ∩ Q).Nonempty) : P ⊆ Q := fun y hy => by
  obtain ⟨z, hz, hzQ⟩ := hne
  have := isPreconnected_iff_preconnectedSpace.1 hP
  exact (isPreconnected_range (continuous_inclusion hPS)).subset_isClopen hQ
    ⟨_, mem_range_self (⟨z, hz⟩ : P), hzQ⟩ (mem_range_self (⟨y, hy⟩ : P))

/-- A deformation restricts to every part that is closed and open. -/
theorem deformsTo_inter {X : Type} [TopologicalSpace X] {S T U : Set X} (h : DeformsTo S T)
    (hUS : U ⊆ S) (hU : IsClopen (Subtype.val ⁻¹' U : Set S)) : DeformsTo U (U ∩ T) := by
  obtain ⟨-, H, h0, h1, hfix⟩ := h
  have hmem : ∀ (x : U) (t : I), (H (inclusion hUS x, t) : X) ∈ U := fun x t =>
    (isPreconnected_range (H.continuous.comp (continuous_const (y := inclusion hUS x).prodMk
      continuous_id))).subset_isClopen hU
      ⟨_, mem_range_self 0, show (H (inclusion hUS x, 0) : X) ∈ U by rw [h0]; exact x.2⟩
      (mem_range_self t)
  refine ⟨inter_subset_left, ⟨fun p => ⟨H (inclusion hUS p.1, p.2), hmem p.1 p.2⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (((continuous_inclusion hUS).comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩,
    fun x => Subtype.ext (congrArg Subtype.val (h0 (inclusion hUS x)) :),
    fun x => ⟨hmem x 1, h1 _⟩, fun x hx t => Subtype.ext ?_⟩
  exact (congrArg Subtype.val (hfix (inclusion hUS x) hx.2 t) :)

/-- A set and a set it deforms to have the same Euler characteristics. -/
theorem hasEulerChar_iff_of_deformsTo {X : Type} [TopologicalSpace X] {N C : Set X}
    (h : DeformsTo N C) {a : ℤ} : Canon.HasEulerChar N a ↔ Canon.HasEulerChar C a := by
  obtain ⟨hsub, H, h0, h1, hfix⟩ := h
  let e := AlgebraicTopology.homotopyEquivOfDeformation hsub H h0 h1 hfix
  exact ⟨fun h => h.of_homotopyEquiv e.symm, fun h => h.of_homotopyEquiv e⟩

/-- A part of a collar product that holds the segments to a continuous graph deforms to it. -/
theorem deformsTo_graph {B : Type} [TopologicalSpace B] {S : Set (EuclideanHalfSpace 1 × B)}
    {W : Set B} {r : B → ℝ} (hr : ContinuousOn r W) (hW : ∀ p ∈ S, p.2 ∈ W)
    (hr0 : ∀ y ∈ W, 0 ≤ r y)
    (hseg : ∀ p ∈ S, ∀ t ∈ uIcc (halfLineCoord p.1) (r p.2), (halfLineMk t, p.2) ∈ S) :
    DeformsTo S {p ∈ S | halfLineCoord p.1 = r p.2} := by
  let φ : S × I → ℝ := fun q =>
    (1 - (q.2 : ℝ)) * halfLineCoord q.1.1.1 + (q.2 : ℝ) * r q.1.1.2
  have hφ : Continuous φ := ((continuous_const.sub (continuous_subtype_val.comp
    continuous_snd)).mul (continuous_halfLineCoord.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst)))).add
    ((continuous_subtype_val.comp continuous_snd).mul
      ((hr.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => hW p p.2).comp
        continuous_fst))
  have hmem : ∀ q : S × I, φ q ∈ uIcc (halfLineCoord q.1.1.1) (r q.1.1.2) := fun q => by
    rw [← segment_eq_uIcc]
    exact ⟨_, _, sub_nonneg.2 q.2.2.2, q.2.2.1, sub_add_cancel _ _, rfl⟩
  refine ⟨sep_subset _ _, ⟨fun q => ⟨(halfLineMk (φ q), q.1.1.2), hseg _ q.1.2 _ (hmem q)⟩,
    ((continuous_halfLineMk.comp hφ).prodMk (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩, fun p => ?_,
    fun p => ⟨hseg _ p.2 _ (hmem (p, 1)), ?_⟩, fun p hp t => ?_⟩
  · exact Subtype.ext (Prod.ext (by simp [φ]) rfl)
  · show halfLineCoord (halfLineMk (φ (p, 1))) = r p.1.2
    rw [halfLineCoord_mk_of_nonneg (by simpa [φ] using hr0 _ (hW p p.2))]
    simp [φ]
  · refine Subtype.ext (Prod.ext ?_ rfl)
    show halfLineMk (φ (p, t)) = p.1.1
    rw [show φ (p, t) = halfLineCoord p.1.1 by simp only [φ, ← hp.2]; ring, halfLineMk_coord]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

/-- A set that holds the segments of the collar lines to their images under an idempotent twist
deforms to the fixed points of the twist in it. -/
theorem IsCollar.deformsTo_collarTwist (hc : IsCollar c) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {R : ℝ}
    (hR : ∀ t, R ≤ t → ψ t = t) (h0 : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hψψ : ∀ t, 0 ≤ t → ψ (ψ t) = ψ t) {S : Set M}
    (hseg : ∀ q, c q ∈ S → ∀ t ∈ uIcc (halfLineCoord q.1) (ψ (halfLineCoord q.1)),
      c (halfLineMk t, q.2) ∈ S) :
    DeformsTo S {x ∈ S | collarTwist c ψ x = x} := by
  have := compactSpace_boundary (M := M)
  let φ : I → ℝ → ℝ := fun τ t => (1 - (τ : ℝ)) * t + (τ : ℝ) * ψ t
  have hφR : ∀ τ t, R ≤ t → φ τ t = t := fun τ t ht => by simp only [φ, hR t ht]; ring
  have hφc : Continuous (uncurry φ) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul (hψ.comp continuous_snd))
  have hcont : Continuous fun q : M × I => collarTwist c (φ q.2) q.1 :=
    (continuous_collarTwist_family hc.isOpenEmbedding hφc hφR).comp
      (continuous_snd.prodMk continuous_fst)
  have hmem : ∀ x ∈ S, ∀ τ, collarTwist c (φ τ) x ∈ S := fun x hx τ => by
    by_cases hx' : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx'
      rw [collarTwist_apply hc.isOpenEmbedding.injective]
      refine hseg q hx _ ?_
      rw [← segment_eq_uIcc]
      exact ⟨_, _, sub_nonneg.2 τ.2.2, τ.2.1, sub_add_cancel _ _, rfl⟩
    · rwa [collarTwist_of_notMem_range hx']
  refine ⟨sep_subset _ _, ⟨fun q => ⟨collarTwist c (φ q.2) q.1, hmem _ q.1.2 _⟩,
    (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩, fun x => Subtype.ext ?_,
    fun x => ⟨hmem _ x.2 1, ?_⟩, fun x hx τ => Subtype.ext ?_⟩
  · show collarTwist c (φ 0) (x : M) = x
    rw [show φ 0 = id from funext fun t => by simp [φ], collarTwist_id hc.isOpenEmbedding.injective]
    rfl
  · have he : φ 1 = ψ := funext fun t => by simp [φ]
    show collarTwist c ψ (collarTwist c (φ 1) x) = collarTwist c (φ 1) x
    rw [he, collarTwist_collarTwist hc.isOpenEmbedding.injective h0,
      collarTwist_congr hc.isOpenEmbedding.injective (φ := ψ ∘ ψ) (ψ := ψ) hψψ]
  · show collarTwist c (φ τ) (x : M) = x
    by_cases hx' : (x : M) ∈ range c
    · obtain ⟨q, hq⟩ := hx'
      rw [← hq]
      refine collarTwist_apply_of_eq hc.isOpenEmbedding.injective ?_
      have h := congrArg halfLineCoord (congrArg Prod.fst
        (hc.isOpenEmbedding.injective (((collarTwist_apply hc.isOpenEmbedding.injective ψ
          q).symm.trans
          (hq ▸ hx.2)).trans hq.symm)))
      rw [halfLineCoord_map (h0 _ (halfLineCoord_nonneg _))] at h
      simp only [φ, h]
      ring
    · exact collarTwist_of_notMem_range hx' _

end Sutured.NotTaut
