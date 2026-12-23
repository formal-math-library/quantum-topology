/-
Small collars of the two ends of an oriented bordism, seen in its interior.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientedInterior
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.OrientedStratified.BordOfInterior

/-!
# Small collars of a bordism

A bordism consists of its interior and of two disjoint collars that stay as near to the boundary as
one likes.  Away from the boundary the collars are open parts of the interior, with the product
orientation.  In a bordism the half line is the first factor of a collar, in a stratified bordism
the second, so an object of odd dimension changes its orientation.

## Main definitions

* `Manifold.lowCollar`: a collar cut down to a given height, with the half line as second factor.
* `Manifold.endOrientation`: the orientation of an end, when the half line is the second factor.

## Main results

* `BordismB.compl_range_innerVal`, `BordismB.disjoint_range_lowCollar`: a bordism consists of its
  interior and the ends of two disjoint low collars.
* `BordismB.exists_lift_inCollar`, `BordismB.exists_lift_outCollar`: the low collars in the
  interior.
-/

open Set Topology Module OrientedStratified
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

section LowCollar

variable {N X : Type*} {c : EuclideanHalfSpace 1 × N → X} {δ : ℝ}

/-- The collar `c`, cut down to the height `δ`, with the half line as the second factor.  It is `c`
up to the height `δ / 4`. -/
def lowCollar (c : EuclideanHalfSpace 1 × N → X) (δ : ℝ) (p : N × (Ici 0 : Set ℝ)) : X :=
  c (halfLineMk (SmoothReparam.shrink δ p.2), p.1)

theorem lowCollar_of_le (hδ : 0 < δ) {p : N × (Ici 0 : Set ℝ)} (hp : (p.2 : ℝ) ≤ δ / 4) :
    lowCollar c δ p = c (halfLineMk p.2, p.1) :=
  congrArg (fun t => c (halfLineMk t, p.1)) (SmoothReparam.shrink_of_le hδ hp)

theorem lowCollar_zero (hδ : 0 < δ) (y : N) :
    lowCollar c δ (y, halfLineZero) = c (halfLineMk 0, y) :=
  lowCollar_of_le hδ (by positivity)

theorem lowCollar_eq_shrunkCollar (p : N × (Ici 0 : Set ℝ)) :
    lowCollar c δ p = shrunkCollar c δ (halfLineMk p.2, p.1) := by
  unfold lowCollar shrunkCollar halfLineMap
  rw [halfLineCoord_mk_of_nonneg p.2.2]

theorem range_lowCollar_subset : range (lowCollar c δ) ⊆ range c := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

end LowCollar

variable {m : ℕ} {N X : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {c : EuclideanHalfSpace 1 × N → X} {δ : ℝ}

theorem isOpenEmbedding_lowCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hinj : Function.Injective c) (hδ : 0 < δ) : IsOpenEmbedding (lowCollar c δ) := by
  have h := (isLocalDiffeomorph_shrunkCollar hc hδ).isLocalHomeomorph.isOpenEmbedding_of_injective
    (injective_shrunkCollar hinj hδ)
  exact (funext lowCollar_eq_shrunkCollar : lowCollar c δ = _) ▸ h.comp
    ((Homeomorph.prodComm N NNReal).trans
      (halfLineHomeomorph.prodCongr (Homeomorph.refl N))).isOpenEmbedding

variable [IsManifold (𝓡 m) ∞ N] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- The orientation of the end of a collar, when the half line is the second factor. -/
def endOrientation (o : Orientation (𝓡 m) N) : Orientation (𝓡 m) N :=
  if Even m then o else -o

theorem preserves_swap_endOrientation (o : Orientation (𝓡 m) N) :
    ((endOrientation o).prod lineOrientation).Preserves (lineOrientation.prod o) Prod.swap := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) * finrank ℝ ℝ = m := by simp
  unfold endOrientation
  split_ifs with hm
  · exact Orientation.preserves_prod_swap_of_even _ _ (h.symm ▸ hm)
  · rw [Orientation.neg_prod, Orientation.neg_preserves_iff]
    exact Orientation.reverses_prod_swap_of_odd _ _ (h.symm ▸ Nat.not_even_iff_odd.1 hm)

/-- At positive heights a low collar is an open part of the interior, with the product
orientation. -/
theorem exists_lift_lowCollar {oN : Orientation (𝓡 m) N} {o : Orientation (𝓡∂ (m + 1)) X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (ho : (BordismB.halfLine.prod oN).Preserves o c)
    (hi : ∀ p, 0 < halfLineCoord p.1 → c p ∈ (𝓡∂ (m + 1)).interior X) (hδ : 0 < δ) :
    ∃ ψ : N × ℝ → InnerManifold (m + 1) X, ∀ q, 0 < q.2 →
      innerVal (ψ q) = c (halfLineMk (SmoothReparam.shrink δ q.2), q.1) ∧
      IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ ψ q ∧
      ((endOrientation oN).prod lineOrientation).PreservesAt (innerOrientation o) ψ q := by
  let r (t : ℝ) : ℝ := if 0 < t then t else 1
  have hr (t : ℝ) : 0 < r t := by
    unfold r
    split_ifs with h
    exacts [h, one_pos]
  have hs (t : ℝ) : 0 < SmoothReparam.shrink δ (r t) :=
    (SmoothReparam.shrink_zero hδ).symm.trans_lt (SmoothReparam.strictMono_shrink hδ (hr t))
  let ψ (q : N × ℝ) : InnerManifold (m + 1) X := (innerDiffeomorph (m + 1) X).symm
    ⟨c (halfLineMk (SmoothReparam.shrink δ (r q.2)), q.1),
      hi _ ((hs q.2).trans_eq (halfLineCoord_mk_of_nonneg (hs q.2).le).symm)⟩
  have hψ {q : N × ℝ} (hq : 0 < q.2) :
      innerVal (ψ q) = c (halfLineMk (SmoothReparam.shrink δ q.2), q.1) := by
    unfold innerVal ψ
    rw [Diffeomorph.apply_symm_apply]
    simp only [r, if_pos hq]
  refine ⟨ψ, fun q hq => ⟨hψ hq, ?_⟩⟩
  let k (q : ℝ × N) : EuclideanHalfSpace 1 × N := (halfLineMk (0 + q.1), q.2)
  have he : shrunkCollar c δ ∘ k ∘ Prod.swap =ᶠ[𝓝 q] innerVal ∘ ψ := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hq] with z (hz : 0 < z.2)
    have h := lowCollar_eq_shrunkCollar (c := c) (δ := δ) (z.1, ⟨z.2, hz.le⟩)
    simp only [k, Function.comp_apply, Prod.swap, zero_add, hψ hz]
    exact h.symm
  have h1 : IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 m)) ∞
      (Prod.swap : N × ℝ → ℝ × N) q :=
    (Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) N ℝ ∞).isLocalDiffeomorph q
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ k q.swap :=
    isLocalDiffeomorphAt_prod_halfLineMk_add (neg_zero.trans_lt hq)
  have h3 := isLocalDiffeomorph_shrunkCollar hc hδ (k q.swap)
  have hd := isLocalDiffeomorphAt_of_comp_left (n := ∞) isOpenEmbedding_innerVal.injective
    (isLocalDiffeomorph_innerVal (ψ q))
    (isLocalDiffeomorphAt_congr_of_eventuallyEq (h1.comp _ _ (h2.comp _ _ h3)) he)
  refine ⟨hd, ?_⟩
  have h4 : lineOrientation.PreservesAt BordismB.halfLine (fun t => halfLineMk (0 + t)) q.2 := by
    simp only [zero_add]
    exact FusionFieldTheory.preservesAt_halfLineMk hq
  have h5 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (fun t => halfLineMk (0 + t)) q.2 := by
    simp only [zero_add]
    exact (hasMFDerivAt_halfLineMk hq).mdifferentiableAt
  have h6 := Orientation.PreservesAt.comp (g := k)
    (h4.prodMap (p := q.swap) (Orientation.preservesAt_id oN q.1) h5 mdifferentiableAt_id)
    (preserves_swap_endOrientation oN q) (h2.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))
  have h7 := Orientation.PreservesAt.comp (f := k ∘ Prod.swap) (ho.shrunkCollar hc hδ _) h6
    (h3.mdifferentiableAt (by simp)) ((h1.comp _ _ h2).mdifferentiableAt (by simp))
  exact Orientation.PreservesAt.of_comp_left (preserves_innerVal o (ψ q))
    (h7.congr_of_eventuallyEq he) ((isLocalDiffeomorph_innerVal (ψ q)).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))

end Manifold

namespace BordismB

open Manifold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) {δ : ℝ}

/-- Outside its interior a bordism consists of the ends of the two low collars. -/
theorem compl_range_innerVal (hδ : 0 < δ) :
    (range (innerVal (n := m + 1) (X := W.carrier)))ᶜ =
      range (fun x => lowCollar W.inCollar δ (x, halfLineZero)) ∪
        range fun y => lowCollar W.outCollar δ (y, halfLineZero) := by
  have h {P : ClosedOrientedManifold m} (c : EuclideanHalfSpace 1 × P.carrier → W.carrier) :
      c '' {p | p.1.1 0 = 0} = range fun y => lowCollar c δ (y, halfLineZero) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.2, (lowCollar_zero hδ p.2).trans (congrArg c (Prod.ext (halfLine_ext ?_) rfl))⟩
      exact (halfLineCoord_mk_of_nonneg le_rfl).trans hp.symm
    · rintro ⟨y, rfl⟩
      exact ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, (lowCollar_zero hδ y).symm⟩
  rw [range_innerVal, ModelWithCorners.compl_interior, W.boundary_eq, h, h]

theorem disjoint_range_lowCollar :
    Disjoint (range (lowCollar W.inCollar δ)) (range (lowCollar W.outCollar δ)) :=
  W.disjoint_range.mono range_lowCollar_subset range_lowCollar_subset

/-- At positive heights the low collar of the incoming end is an open part of the interior, with the
product orientation. -/
theorem exists_lift_inCollar (hδ : 0 < δ) :
    ∃ ψ : M.carrier × ℝ → InnerManifold (m + 1) W.carrier, ∀ q, 0 < q.2 →
      innerVal (ψ q) = W.inCollar (halfLineMk (SmoothReparam.shrink δ q.2), q.1) ∧
      IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ ψ q ∧
      ((endOrientation M.orientation).prod lineOrientation).PreservesAt
        (innerOrientation W.orientation) ψ q := by
  refine exists_lift_lowCollar W.isLocalDiffeomorph_inCollar W.preserves_inCollar
    (fun p hp => ?_) hδ
  by_contra h
  rcases W.boundary_eq.le (ModelWithCorners.compl_interior.le h) with ⟨q, hq, he⟩ | ⟨q, -, he⟩
  · rw [W.injective_inCollar he] at hq
    exact hp.ne' hq
  · exact disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ ⟨q, he⟩

/-- At positive heights the low collar of the outgoing end is an open part of the interior, with the
opposite of the product orientation. -/
theorem exists_lift_outCollar (hδ : 0 < δ) :
    ∃ ψ : N.carrier × ℝ → InnerManifold (m + 1) W.carrier, ∀ q, 0 < q.2 →
      innerVal (ψ q) = W.outCollar (halfLineMk (SmoothReparam.shrink δ q.2), q.1) ∧
      IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ ψ q ∧
      ((endOrientation N.orientation).prod lineOrientation).PreservesAt
        (-innerOrientation W.orientation) ψ q := by
  refine exists_lift_lowCollar W.isLocalDiffeomorph_outCollar W.reverses_outCollar
    (fun p hp => ?_) hδ
  by_contra h
  rcases W.boundary_eq.le (ModelWithCorners.compl_interior.le h) with ⟨q, -, he⟩ | ⟨q, hq, he⟩
  · exact disjoint_left.1 W.disjoint_range ⟨q, he⟩ ⟨p, rfl⟩
  · rw [W.injective_outCollar he] at hq
    exact hp.ne' hq

end BordismB
