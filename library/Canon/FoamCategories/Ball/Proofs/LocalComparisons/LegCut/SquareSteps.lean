/-
Square steps between images of webs.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Webs
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionSupport
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamPieces

/-!
# Square steps of images

Let a homeomorphism take two webs of a square step to webs, and let subdivisions of these make a
square step round the image of the quadrilateral.  Then the two images make one already: flows,
meetings and valences are carried by the homeomorphism, and a segment meets the new quadrilateral
through a piece of it, so at a corner of the old one.

## Main results

* `FloerLinks.InnerMoves.isSquareStep_imageWeb`: **the images make a square step.**
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

variable {Γ₀ Γ₁ : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {hφ₀ : ∀ e, φ '' segment ℝ (Γ₀.tail e) (Γ₀.head e) =
    segment ℝ (φ (Γ₀.tail e)) (φ (Γ₀.head e))}
  {hφ₁ : ∀ e, φ '' segment ℝ (Γ₁.tail e) (Γ₁.head e) =
    segment ℝ (φ (Γ₁.tail e)) (φ (Γ₁.head e))}

/-- The ends of the union of two images are the images of the ends of the union. -/
theorem union_imageWeb (x : Fin Γ₀.numEdges ⊕ Fin Γ₁.numEdges) :
    unionTail (imageWeb Γ₀ φ hφ₀) (imageWeb Γ₁ φ hφ₁) x = φ (unionTail Γ₀ Γ₁ x) ∧
      unionHead (imageWeb Γ₀ φ hφ₀) (imageWeb Γ₁ φ hφ₁) x = φ (unionHead Γ₀ Γ₁ x) ∧
      φ '' segment ℝ (unionTail Γ₀ Γ₁ x) (unionHead Γ₀ Γ₁ x) =
        segment ℝ (φ (unionTail Γ₀ Γ₁ x)) (φ (unionHead Γ₀ Γ₁ x)) := by
  cases x with
  | inl e => exact ⟨rfl, rfl, hφ₀ e⟩
  | inr e => exact ⟨rfl, rfl, hφ₁ e⟩

/-- The flow of an image between images is that of the web. -/
theorem netFlow_imageWeb {Γ : PlaneWeb}
    {hφ : ∀ e, φ '' segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ (φ (Γ.tail e)) (φ (Γ.head e))}
    (p q : ℝ × ℝ) : (imageWeb Γ φ hφ).netFlow (φ p) (φ q) = Γ.netFlow p q := by
  simp only [PlaneWeb.netFlow, imageWeb, φ.injective.eq_iff]
  congr!

/-- **The images of a square step make one**, if subdivisions of them do round the image of its
quadrilateral. -/
theorem isSquareStep_imageWeb {Δ₀ Δ₁ : PlaneWeb} (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hφ₀ : ∀ e, φ '' segment ℝ (Γ₀.tail e) (Γ₀.head e) =
      segment ℝ (φ (Γ₀.tail e)) (φ (Γ₀.head e)))
    (hφ₁ : ∀ e, φ '' segment ℝ (Γ₁.tail e) (Γ₁.head e) =
      segment ℝ (φ (Γ₁.tail e)) (φ (Γ₁.head e)))
    (hs : IsSquareStep Γ₀ Γ₁ P)
    {p₀ : Fin Δ₀.numEdges → Fin (imageWeb Γ₀ φ hφ₀).numEdges}
    {p₁ : Fin Δ₁.numEdges → Fin (imageWeb Γ₁ φ hφ₁).numEdges}
    (h₀ : IsSubdivision (imageWeb Γ₀ φ hφ₀) Δ₀ p₀) (h₁ : IsSubdivision (imageWeb Γ₁ φ hφ₁) Δ₁ p₁)
    (hs' : IsSquareStep Δ₀ Δ₁ (φ ∘ P)) :
    IsSquareStep (imageWeb Γ₀ φ hφ₀) (imageWeb Γ₁ φ hφ₁) (φ ∘ P) where
  convex := hs'.convex
  step p q := by
    obtain ⟨p', rfl⟩ := φ.surjective p
    obtain ⟨q', rfl⟩ := φ.surjective q
    simpa only [netFlow_imageWeb, Function.comp_apply, φ.injective.eq_iff] using hs.step p' q'
  meet x y := by
    obtain ⟨xt, xh, xs⟩ := union_imageWeb (φ := φ) (hφ₀ := hφ₀) (hφ₁ := hφ₁) x
    obtain ⟨yt, yh, ys⟩ := union_imageWeb (φ := φ) (hφ₀ := hφ₀) (hφ₁ := hφ₁) y
    rw [xt, xh, yt, yh]
    refine (hs.meet x y).imp (fun h => ⟨congrArg φ h.1, congrArg φ h.2⟩) fun h => ?_
    rw [← xs, ← ys, ← image_inter φ.injective, ← image_pair, ← image_pair,
      ← image_inter φ.injective]
    exact image_mono h
  not_against x y := by
    obtain ⟨xt, xh, -⟩ := union_imageWeb (φ := φ) (hφ₀ := hφ₀) (hφ₁ := hφ₁) x
    obtain ⟨yt, yh, -⟩ := union_imageWeb (φ := φ) (hφ₀ := hφ₀) (hφ₁ := hφ₁) y
    rw [xt, xh, yt, yh, φ.injective.eq_iff, φ.injective.eq_iff]
    exact hs.not_against x y
  quad x := by
    obtain ⟨xt, xh, xs⟩ := union_imageWeb (φ := φ) (hφ₀ := hφ₀) (hφ₁ := hφ₁) x
    rw [xt, xh]
    by_cases hside : ∃ j, ({unionTail Γ₀ Γ₁ x, unionHead Γ₀ Γ₁ x} : Set (ℝ × ℝ)) = {P j, P (j + 1)}
    · obtain ⟨j, hj⟩ := hside
      exact .inl ⟨j, by rw [← image_pair, hj, image_pair]; rfl⟩
    have hq := (hs.quad x).resolve_left hside
    refine .inr fun z ⟨hzP, hzx⟩ => ?_
    -- a corner of the quadrilateral on the segment is an end of it
    have hend : ∀ j, φ (P j) ∈ segment ℝ (φ (unionTail Γ₀ Γ₁ x)) (φ (unionHead Γ₀ Γ₁ x)) →
        P j ∈ ({unionTail Γ₀ Γ₁ x, unionHead Γ₀ Γ₁ x} : Set (ℝ × ℝ)) := fun j hj => by
      rw [← xs, φ.injective.mem_set_image] at hj
      exact (hq ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, hj⟩).2
    obtain ⟨y, hzy, hsub⟩ : ∃ y, z ∈ segment ℝ (unionTail Δ₀ Δ₁ y) (unionHead Δ₀ Δ₁ y) ∧
        segment ℝ (unionTail Δ₀ Δ₁ y) (unionHead Δ₀ Δ₁ y) ⊆
          segment ℝ (φ (unionTail Γ₀ Γ₁ x)) (φ (unionHead Γ₀ Γ₁ x)) := by
      cases x with
      | inl e =>
        obtain ⟨f, hf, hfz⟩ := FloerLinks.exists_piece_mem_segment h₀ hzx
        exact ⟨.inl f, hfz, (h₀.segment_subset f).trans_eq (by rw [hf]; rfl)⟩
      | inr e =>
        obtain ⟨f, hf, hfz⟩ := FloerLinks.exists_piece_mem_segment h₁ hzx
        exact ⟨.inr f, hfz, (h₁.segment_subset f).trans_eq (by rw [hf]; rfl)⟩
    rcases hs'.quad y with ⟨j, hj⟩ | hy
    · refine absurd ⟨j, ?_⟩ hside
      have mem : ∀ k, φ (P k) ∈ ({φ (P j), φ (P (j + 1))} : Set (ℝ × ℝ)) →
          P k ∈ ({unionTail Γ₀ Γ₁ x, unionHead Γ₀ Γ₁ x} : Set (ℝ × ℝ)) := fun k hk => by
        rw [show ({φ (P j), φ (P (j + 1))} : Set (ℝ × ℝ)) =
          {unionTail Δ₀ Δ₁ y, unionHead Δ₀ Δ₁ y} from hj.symm] at hk
        refine hend k (hsub ?_)
        rcases hk with e | e <;> rw [e]
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      have hne : P j ≠ P (j + 1) := fun e => by
        rcases hs.convex with hc | hc <;>
          · have := hc j
            simp [e, det2] at this
      rcases mem j (.inl rfl) with a | a <;> rcases mem (j + 1) (.inr rfl) with b | b
      · exact absurd (a.trans b.symm) hne
      · rw [a, mem_singleton_iff.1 b]
      · rw [mem_singleton_iff.1 a, b, pair_comm]
      · exact absurd (a.trans (mem_singleton_iff.1 b).symm) hne
    · obtain ⟨⟨j, hj⟩, -⟩ := hy ⟨hzP, hzy⟩
      subst hj
      refine ⟨⟨j, rfl⟩, ?_⟩
      rw [Function.comp_apply, ← image_pair, φ.injective.mem_set_image]
      exact hend j hzx
  valence p := by
    obtain ⟨p', rfl⟩ := φ.surjective p
    refine le_of_eq_of_le ((congrArg Set.ncard ?_).trans (ncard_image_of_injective
      {q | ∃ x, (unionTail Γ₀ Γ₁ x = p' ∧ unionHead Γ₀ Γ₁ x = q) ∨
        (unionTail Γ₀ Γ₁ x = q ∧ unionHead Γ₀ Γ₁ x = p')} φ.injective)) (hs.valence p')
    ext q
    obtain ⟨q', rfl⟩ := φ.surjective q
    rw [φ.injective.mem_set_image]
    refine exists_congr fun x => ?_
    obtain ⟨xt, xh, -⟩ := union_imageWeb (φ := φ) (hφ₀ := hφ₀) (hφ₁ := hφ₁) x
    rw [xt, xh]
    simp only [φ.injective.eq_iff]

end FloerLinks.InnerMoves

end
