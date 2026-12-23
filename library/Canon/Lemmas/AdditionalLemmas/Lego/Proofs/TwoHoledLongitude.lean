/-
The twist about the closed seam of the torus with two holes, on three classes of paths.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusPiece
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledIdentity

/-!
# The twist about the closed seam of the torus with two holes

A torus with two holes is glued from two pairs of pants.  It is also glued from a pair of pants with
both holes over one curve and one with the boundary circles as holes.  The left-handed twist about
the closed seam of the first of these keeps the two crossings between the old pairs of pants, and it
multiplies the loop around the curve by their product.

## Main results

* `AdditionalLemmas.Lego.IsGluing.exists_longitudeTwist`: the twist.
-/

open Set Metric Surface Surface.Planar StableMappingClass
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → classOf
open Path.Homotopic.Quotient (trans_assoc symm_trans_eq symm_trans_trans)
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {D : Set (Set S)} {V c : Set S}
  {f : Bool → ℂ → S} {M : Marking X} {φ ψ : ℂ → S}

/-- The other pair of pants does not meet the chart `φ` with both holes over the curve `c`. -/
theorem apply_notMem_piece (hφ : IsPieceChart X M.curves V 2 pantsHoles φ)
    (hψ : IsPieceChart X M.curves V 2 pantsHoles ψ) (hc : c ∈ M.curves) (hφo : φ outerPoint ∉ c)
    (hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    (hb : ∀ z, IsHole z → ψ z ∈ (𝓡∂ 2).boundary S) (ho : ψ outerPoint = φ outerPoint) {z : ℂ}
    (hz : z ∈ holedDisc 2 pantsHoles) : ψ z ∉ φ '' openHoledDisc 2 pantsHoles ∪ c := by
  rintro (h | h) <;> rcases open_or_outer_or_hole hz with h₁ | h₁ | h₁
  · exact disjoint_left.1 hd h (mem_image_of_mem ψ h₁)
  · exact apply_notMem_region hψ outer_mem_circles (mem_sphere_zero_iff_norm.2 h₁)
      (subset_region hφ.2.2.1 h)
  · exact (mem_region.1 (subset_region hφ.2.2.1 h)).1 (hb _ h₁)
  · exact (mem_region.1 (subset_region hψ.2.2.1 (mem_image_of_mem ψ h₁))).2 c hc h
  · have h₂ := mem_image_of_mem ψ (mem_sphere_zero_iff_norm.2 h₁)
    rcases (hψ.2.2.2.2.1 _ outer_mem_circles).2 with h' | ⟨y, -, hy⟩
    · have e : ψ '' sphere 0 2 = c := by_contra fun hne =>
        disjoint_left.1 (M.pairwise_disjoint h' hc hne) h₂ h
      exact hφo (ho ▸ e.subset (mem_image_of_mem ψ (mem_sphere_zero_iff_norm.2 norm_outer)))
    · exact disjoint_left.1 (M.disjoint_boundary c hc) h
        (connectedComponentIn_subset _ _ (hy ▸ h₂))
  · exact disjoint_left.1 (M.disjoint_boundary c hc) h (hb _ h₁)

/-- The outer circles of two charts with a common point there agree. -/
theorem image_outer_eq (hφ : IsPieceChart X M.curves V 2 pantsHoles φ)
    (hψ : IsPieceChart X M.curves V 2 pantsHoles ψ) (ho : ψ outerPoint = φ outerPoint) :
    ψ '' sphere 0 2 = φ '' sphere 0 2 := by
  have h : ∀ χ : ℂ → S, χ outerPoint ∈ χ '' sphere 0 2 := fun χ =>
    mem_image_of_mem χ (mem_sphere_zero_iff_norm.2 norm_outer)
  have h₁ := h φ
  have h₂ := ho ▸ h ψ
  rcases (hφ.2.2.2.2.1 _ outer_mem_circles).2 with a | ⟨x, -, a⟩ <;>
    rcases (hψ.2.2.2.2.1 _ outer_mem_circles).2 with b | ⟨y, -, b⟩
  · exact by_contra fun hne => disjoint_left.1 (M.pairwise_disjoint b a hne) h₂ h₁
  · exact (disjoint_left.1 (M.disjoint_boundary _ a) h₁
      (connectedComponentIn_subset _ _ (b ▸ h₂))).elim
  · exact (disjoint_left.1 (M.disjoint_boundary _ b) h₂
      (connectedComponentIn_subset _ _ (a ▸ h₁))).elim
  · rw [a] at h₁ ⊢
    rw [b] at h₂ ⊢
    rw [connectedComponentIn_eq h₁, connectedComponentIn_eq h₂]

variable [T2Space S]

/-- **The twist about the closed seam** of the chart `φ` with both holes over the curve `c`, on the
three classes of paths of the torus with two holes. -/
theorem IsGluing.exists_longitudeTwist (hf : IsGluing X D V (!·) f) (hφ : M.IsStandardChart φ)
    (hψ : M.IsStandardChart ψ) (hc : c ∈ M.curves) (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c)
    (hφo : ∀ z, ‖z‖ = 2 → φ z ∉ c) (hm : ∀ z, IsHole z → φ (Planar.mirror z) = φ z)
    (hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    (hb : ∀ z, IsHole z → ψ z ∈ (𝓡∂ 2).boundary S) {Φ Ψ : C(closedPants, S)}
    (hΦφ : ∀ z : closedPants, Φ z = φ z) (hΨψ : ∀ z : closedPants, Ψ z = ψ z)
    (hl : Ψ left = hf.map true outer) (hr : Ψ right = hf.map false outer) (ho : Ψ outer = Φ outer)
    (hΦ : Φ left = Φ right)
    (u : hf.there = (mapClass Ψ hl ho (classOf leftOuter)).trans
      ((mapClass Φ rfl rfl (classOf rightOuter)).symm.trans
        ((mapClass Φ hΦ rfl (classOf leftOuter)).trans
          (mapClass Ψ hr ho (classOf rightOuter)).symm)))
    (v : hf.back = (mapClass Ψ hl hr (classOf leftRight)).symm)
    (r : rightTail (hf.map true) = (mapClass Ψ hl ho (classOf leftOuter)).trans
      ((rightTail Φ).trans (mapClass Ψ hl ho (classOf leftOuter)).symm)) :
    ∃ B : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation (φ '' longitude) (HomeoMod.mk B) ∧
      (∀ x ∉ φ '' openHoledDisc 2 pantsHoles ∪ c, (B : S ≃ₜ S) x = x) ∧
      hf.act B hf.there = hf.there ∧ hf.act B hf.back = hf.back ∧
      hf.act B (rightTail (hf.map true)) =
        (rightTail (hf.map true)).trans (hf.there.trans hf.back) := by
  obtain ⟨A, B, -, hB, hfix, -, hBo, -, -, b₁, b₂⟩ :=
    exists_chartTwists hφ.1 hc hh hφo hm hΦφ hΦ.symm
  refine ⟨B, hB, fun x hx => (hfix x hx).2, ?_⟩
  -- the other pair of pants is fixed
  have hΨ : ∀ z, (B : S ≃ₜ S) (Ψ z) = Ψ z := fun z => (hfix _ (by
    rw [hΨψ]
    exact apply_notMem_piece hφ.1 hψ.1 hc (hφo _ norm_outer) hd hb
      ((hΨψ outer).symm.trans (ho.trans (hΦφ outer))) z.2)).2
  have hw : ∀ {p q : closedPants} {x y : S} (hp : Ψ p = x) (hq : Ψ q = y)
      (hx : (B : S ≃ₜ S) x = x) (hy : (B : S ≃ₜ S) y = y) (P : Quotient p q),
      mapClass ((B : S ≃ₜ S) : C(S, S)) hx hy (mapClass Ψ hp hq P) = mapClass Ψ hp hq P := by
    intro p q x y hp hq hx hy P
    induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
    subst hp hq
    exact congrArg classOf (Path.ext (funext fun t => hΨ _))
  have hcr : ∀ {x : S} (hr' : Φ right = x) (hl' : Φ left = x),
      (mapClass Φ hr' rfl (classOf rightOuter)).symm.trans
        (mapClass Φ hl' rfl (classOf leftOuter)) = crossing Φ Φ (hr'.trans hl'.symm) := by
    rintro _ hr' rfl
    rfl
  have k : mapClass Ψ hl ho (classOf leftOuter) =
      (mapClass Ψ hl hr (classOf leftRight)).trans (mapClass Ψ hr ho (classOf rightOuter)) := by
    rw [← mapClass_trans, mk_leftRight_trans]
  have u' : hf.there = (mapClass Ψ hl ho (classOf leftOuter)).trans
      ((crossing Φ Φ hΦ.symm).trans (mapClass Ψ hr ho (classOf rightOuter)).symm) := by
    rw [u, ← hcr rfl hΦ, trans_assoc]
  refine ⟨?_, ?_, ?_⟩
  · show mapClass _ _ _ _ = _
    rw [u', mapClass_trans _ _ hBo, mapClass_trans _ _ hBo, mapClass_symm, hw, hw, b₁]
  · show mapClass _ _ _ _ = _
    rw [v, mapClass_symm, hw]
  · show mapClass _ _ _ _ = _
    rw [r, mapClass_trans _ _ hBo, mapClass_trans _ _ hBo, mapClass_symm, hw, b₂, u', v, k]
    simp only [symm_trans_eq, trans_assoc, symm_trans_trans]

end AdditionalLemmas.Lego
