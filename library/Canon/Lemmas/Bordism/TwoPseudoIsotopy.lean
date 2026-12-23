/-
Replacing the identifications of the sides of an oriented bordism between bordisms by
pseudo-isotopic ones does not change its class.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoPseudoIsotopy
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Pseudo-isotopic identifications of the sides, with orientations

Let `W` and `W'` be oriented bordisms from the bordism `S` to the bordism `T`, both from `M` to
`N`, and let `ψ : W → W'` be an orientation-preserving diffeomorphism which respects the collars
of the source and of the target near the boundary, and which carries the collars of the two
sides of `W` to the collars of the sides of `W'` run through maps `φ` of the cylinder over `M`
and `χ` of the cylinder over `N`.  If `φ` and `χ` are pseudo-isotopic to the identity relative
to the ends of the cylinders, then `W` and `W'` are equivalent.

The diffeomorphism is the one of `Canon.Lemmas.Bordism.Unoriented.TwoPseudoIsotopy`: `ψ` followed
by two diffeomorphisms of `W'` which move only points of the collars of the sides.  These
preserve orientation because they are the identity outside the lower part of a collar
(`Manifold.Orientation.preserves_of_eq_id_off_collar`).

## Main results

* `BordismB.TwoBordism.equiv_of_pseudoIsotopy`: the statement above.
* `BordismB.TwoBordism.equiv_of_cylinderMap`: the class of an oriented bordism between bordisms
  does not depend on the parametrisation of the segments of its sides.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- **Pseudo-isotopic identifications of the sides give equivalent oriented bordisms.**  Let
`ψ : W → W'` be an orientation-preserving diffeomorphism between two oriented bordisms from `S`
to `T` which respects the collars of the source and of the target near the boundary and carries
the collars of the sides of `W` to the collars of the sides of `W'` run through maps `φ` and `χ`
of the cylinders over `M` and over `N`.  If `φ` and `χ` are pseudo-isotopic to the identity
relative to the ends, by diffeomorphisms `F` and `G` of the collar domains which are
`(t, c) ↦ (t, φ c)` and `(t, c) ↦ (t, χ c)` for `t < ε`, the identity for `R ≤ t`, and the
identity on the collars of the ends of the cylinders, then `W` and `W'` are equivalent. -/
theorem equiv_of_pseudoIsotopy {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (F : (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier))
    (G : (EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier))
    (φ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier)
    (χ : (BordismB.cylinder N).carrier → (BordismB.cylinder N).carrier) {ε R : ℝ} (hε : 0 < ε)
    (hF₀ : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, q.1.1 0 < ε →
      F q = (q.1, φ q.2))
    (hFR : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, R ≤ q.1.1 0 → F q = q)
    (hFin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder M).inCollar p) = (t, (BordismB.cylinder M).inCollar p))
    (hFout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder M).outCollar p) = (t, (BordismB.cylinder M).outCollar p))
    (hG₀ : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, q.1.1 0 < ε →
      G q = (q.1, χ q.2))
    (hGR : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, R ≤ q.1.1 0 → G q = q)
    (hGin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
      G (t, (BordismB.cylinder N).inCollar p) = (t, (BordismB.cylinder N).inCollar p))
    (hGout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
      G (t, (BordismB.cylinder N).outCollar p) = (t, (BordismB.cylinder N).outCollar p))
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (W.targetCollar p) = W'.targetCollar p)
    (hi : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar (p.1, φ p.2))
    (ho : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar (p.1, χ p.2)) : W.Equiv W' := by
  obtain ⟨e₁, ε₁, r₁, hε₁, h₁s, h₁t, h₁i, h₁o, h₁off⟩ :=
    W'.forget.exists_diffeomorph_of_pseudoIsotopy_in F φ hε hF₀ hFR hFin hFout
  obtain ⟨e₂, ε₂, r₂, hε₂, h₂s, h₂t, h₂i, h₂o, h₂off⟩ :=
    W'.forget.exists_diffeomorph_of_pseudoIsotopy_out G χ hε hG₀ hGR hGin hGout
  have he₁ : W'.orientation.Preserves W'.orientation e₁ :=
    W'.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) e₁.isLocalDiffeomorph
      W'.forget.continuous_inCollar W'.injective_inCollar h₁off
  have he₂ : W'.orientation.Preserves W'.orientation e₂ :=
    W'.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) e₂.isLocalDiffeomorph
      W'.forget.continuous_outCollar W'.injective_outCollar h₂off
  refine ⟨ψ.trans (e₁.trans e₂), hψ.diffeomorph_trans (he₁.diffeomorph_trans he₂),
    min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;>
  have hpε : p.1.1 0 < ε := lt_of_lt_of_le hp (min_le_left _ _) <;>
  have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)) <;>
  have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
  · change e₂ (e₁ (ψ (W.sourceCollar p))) = _
    rw [hs p hpε]
    exact (congrArg e₂ (h₁s p hp₁)).trans (h₂s p hp₂)
  · change e₂ (e₁ (ψ (W.targetCollar p))) = _
    rw [ht p hpε]
    exact (congrArg e₂ (h₁t p hp₁)).trans (h₂t p hp₂)
  · change e₂ (e₁ (ψ (W.inCollar p))) = _
    rw [hi p hpε]
    exact (congrArg e₂ (h₁i p hp₁)).trans (h₂i p)
  · change e₂ (e₁ (ψ (W.outCollar p))) = _
    rw [ho p hpε]
    exact (congrArg e₂ (h₁o _)).trans (h₂o p hp₂)

/-- **The class of an oriented bordism does not depend on the parametrisation of the segments of
its sides.**  Let `ψ : W → W'` be an orientation-preserving diffeomorphism between two oriented
bordisms from `S` to `T` which respects the collars of the source and of the target near the
boundary, and which carries the collars of the two sides of `W` to the collars of the sides of
`W'` with the segment run through `ℓ` and `κ`: increasing diffeomorphisms of the segment
`[0, 1]`, given by smooth functions `L` and `K` with positive derivative which are the identity
near both ends.  Then `W` and `W'` are equivalent. -/
theorem equiv_of_cylinderMap {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    {L K : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) (hK : ContDiff ℝ ∞ K)
    (hK' : ∀ u, 0 < deriv K u) {δ : ℝ} (hδ : 0 < δ) (hL0 : ∀ u, u ≤ δ → L u = u)
    (hL1 : ∀ u, 1 - δ ≤ u → L u = u) (hK0 : ∀ u, u ≤ δ → K u = u)
    (hK1 : ∀ u, 1 - δ ≤ u → K u = u) {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : ∀ u, (ℓ u : ℝ) = L u) (hκ : ∀ u, (κ u : ℝ) = K u) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (W.targetCollar p) = W'.targetCollar p)
    (hi : ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
      ψ (W.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
        W'.inCollar (t, (cylinderDiffeomorph M).symm (ℓ u, x)))
    (ho : ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N.carrier), t.1 0 < ε →
      ψ (W.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
        W'.outCollar (t, (cylinderDiffeomorph N).symm (κ u, y))) : W.Equiv W' := by
  obtain ⟨F, ε₁, hε₁, hF₀, hFR, hFin, hFout⟩ :=
    Unoriented.BordismB.exists_pseudoIsotopy_cylinderMap M.forget hL hL' hδ hL0 hL1 hℓ
  obtain ⟨G, ε₂, hε₂, hG₀, hGR, hGin, hGout⟩ :=
    Unoriented.BordismB.exists_pseudoIsotopy_cylinderMap N.forget hK hK' hδ hK0 hK1 hκ
  have h₁ : min ε (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : min ε (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine equiv_of_pseudoIsotopy ψ hψ F G (Unoriented.BordismB.cylinderMap M.forget ℓ)
    (Unoriented.BordismB.cylinderMap N.forget κ) (lt_min hε (lt_min hε₁ hε₂))
    (fun q hq => hF₀ q (lt_of_lt_of_le hq h₁)) hFR
    (fun t p hp => hFin t p (lt_of_lt_of_le hp h₁))
    (fun t p hp => hFout t p (lt_of_lt_of_le hp h₁))
    (fun q hq => hG₀ q (lt_of_lt_of_le hq h₂)) hGR
    (fun t p hp => hGin t p (lt_of_lt_of_le hp h₂))
    (fun t p hp => hGout t p (lt_of_lt_of_le hp h₂))
    (fun p hp => hs p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => ht p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => ?_) (fun p hp => ?_)
  · have h := hi p.1 (cylinderDiffeomorph M p.2).1 (cylinderDiffeomorph M p.2).2
      (lt_of_lt_of_le hp (min_le_left _ _))
    rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
    exact h
  · have h := ho p.1 (cylinderDiffeomorph N p.2).1 (cylinderDiffeomorph N p.2).2
      (lt_of_lt_of_le hp (min_le_left _ _))
    rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
    exact h

end TwoBordism

end BordismB
