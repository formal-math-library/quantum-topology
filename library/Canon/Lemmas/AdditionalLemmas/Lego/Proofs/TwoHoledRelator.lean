/-
The nine moves which lead back in a torus with two holes.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionBack
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ImageMoves

/-!
# Nine moves in a torus with two holes

Let `N` and `M` be standard markings of a torus with two holes which differ by a fusion and have a
curve in common, `A` the twist about this curve, `A'` the twist about the other curve of `N`, and
`s` the quarter turn of the torus inside `M`.  A half twist `σ` of the other pair of pants of `M`
and a symmetry `τ` of `N` exchange the boundary circles.  If `σ * s` is isotopic to
`τ * s * A⁻¹ * A'`, then nine moves lead from the image of `M` under `σ` back to it.

## Main results

* `AdditionalLemmas.Lego.spells_twoHoled`: the nine moves.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {φ : ℂ → S} {c c' : Set S} {A B A' s κ : homeoGroup X.orientation (∅ : Set S)}
  {M N M₀ M₁ M₂ M₃ M₄ M₅ M₆ : StandardMarking X} {σ τ : S ≃ₜ S}

/-- The quarter turn of two twists is an S-move backwards. -/
theorem leads_turn (hc : c ∈ M.1.curves) (hφ : M.1.IsStandardChart φ)
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c)
    (hA : IsLeftDehnTwist X.orientation c (HomeoMod.mk A))
    (hB : IsLeftDehnTwist X.orientation (φ '' longitude) (HomeoMod.mk B))
    (hs : HomeoMod.mk s = HomeoMod.mk (A * B * A)) :
    (Letter.fwd .sMove).Leads (cls (imageStd s M)) (cls M) := by
  have h : M.1.IsSMove (imageMarking s⁻¹ M.1) := by
    refine ⟨c, hc, φ, hφ, hh, A, B, s, hA, hB, hs, ?_⟩
    have := isImage_imageMarking s (imageMarking s⁻¹ M.1)
    rwa [← imageMarking_mul, mul_inv_cancel, imageMarking_one] at this
  have := isSMove_imageMarking s h
  rw [← imageMarking_mul, mul_inv_cancel, imageMarking_one] at this
  exact ⟨_, _, rfl, rfl, this⟩

/-- The twist about a curve, after the inverse twist. -/
theorem leads_twist_inv (hc : c ∈ N.1.curves)
    (hA : IsLeftDehnTwist X.orientation c (HomeoMod.mk A)) :
    (Letter.fwd .twist).Leads (cls (imageStd A⁻¹ N)) (cls N) := by
  have h : N.1.IsTwistMove (imageMarking A N.1) := ⟨c, A, .inl hc, hA, isImage_imageMarking A N.1⟩
  have := isTwistMove_imageMarking A⁻¹ h
  rw [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at this
  exact ⟨_, _, rfl, rfl, this⟩

open Letter MoveKind in
/-- **The nine moves** in a torus with two holes. -/
theorem spells_twoHoled (hS : IsOfType S 1 2 0) (hNM : N.1.IsFusionMove M.1) (hN : c ∈ N.1.curves)
    (hM : c ∈ M.1.curves) (hc' : c' ∈ N.1.curves) (hφ : M.1.IsStandardChart φ)
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c)
    (hA : IsLeftDehnTwist X.orientation c (HomeoMod.mk A))
    (hB : IsLeftDehnTwist X.orientation (φ '' longitude) (HomeoMod.mk B))
    (hA' : IsLeftDehnTwist X.orientation c' (HomeoMod.mk A'))
    (hs : HomeoMod.mk s = HomeoMod.mk (A * B * A))
    (hσo : PreservesInside X.orientation X.orientation σ)
    (hσm : σ '' X.markedPoints = X.markedPoints)
    (hτo : PreservesInside X.orientation X.orientation τ)
    (hτm : τ '' X.markedPoints = X.markedPoints)
    (hκ : ∀ x, τ ((κ : S ≃ₜ S) x) = σ x) (he : HomeoMod.mk (κ * s) = HomeoMod.mk (s * A⁻¹ * A'))
    (hσ : ∀ P : Marking X, Marking.IsImage σ M.1 P → P.IsBraidingMove M.1)
    (hτ : Marking.IsImage τ N.1 N.1)
    (h₀ : Marking.IsImage σ M.1 M₀.1) (h₁ : Marking.IsImage (σ * (s : S ≃ₜ S)) M.1 M₁.1)
    (h₂ : Marking.IsImage (σ * (s : S ≃ₜ S)) N.1 M₂.1)
    (h₃ : Marking.IsImage (σ * ((s * A'⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S))
      N.1 M₃.1)
    (h₄ : Marking.IsImage (τ * (s : S ≃ₜ S)) N.1 M₄.1)
    (h₅ : Marking.IsImage (τ * (s : S ≃ₜ S)) M.1 M₅.1) (h₆ : Marking.IsImage τ M.1 M₆.1) :
    Spells [bwd sMove, fwd fusion, bwd twist, fwd twist, fwd fusion, fwd sMove, fwd fusion,
      fwd fusion, bwd braiding] ([M₀, M₁, M₂, M₃, M₄, M₅, M₆, N, M, M₀].map cls) := by
  have hf : (fwd fusion).Leads (cls N) (cls M) := ⟨_, _, rfl, rfl, hNM⟩
  have hb : (fwd fusion).Leads (cls M) (cls N) := by
    obtain ⟨N', h, h'⟩ := exists_isFusionMove_back hNM
    exact ⟨_, _, rfl, h', h⟩
  have hr := leads_turn hM hφ hh hA hB hs
  have hr' : (bwd sMove).Leads (cls M) (cls (imageStd s M)) := by
    obtain ⟨P, Q, hP, hQ, h⟩ := hr
    exact ⟨Q, P, hQ, hP, h⟩
  refine ⟨hr'.of_isImage hS hσo hσm h₀ (isImage_of_mul h₁),
      (hb.image s).of_isImage hS hσo hσm (isImage_of_mul h₁) (isImage_of_mul h₂), ?_, ?_,
      (hf.image s).of_isImage hS hτo hτm (isImage_of_mul h₄) (isImage_of_mul h₅),
      hr.of_isImage hS hτo hτm (isImage_of_mul h₅) h₆, hb.of_isImage hS hτo hτm h₆ hτ, hf,
      ⟨_, _, rfl, rfl, hσ _ h₀⟩, trivial⟩
  · obtain ⟨P, Q, hP, hQ, h⟩ := leads_twist_inv hc' hA'
    have ht : (bwd twist).Leads (cls N) (cls (imageStd A'⁻¹ N)) := ⟨Q, P, hQ, hP, h⟩
    refine (ht.image s).of_isImage hS hσo hσm (isImage_of_mul h₂) ?_
    have := isImage_of_mul h₃
    rwa [show imageStd (s * A'⁻¹) N = imageStd s (imageStd A'⁻¹ N) from
      Subtype.ext (imageMarking_mul A'⁻¹ s N.1)] at this
  · have ht := (leads_twist_inv hN hA).image s
    have e : cls (imageStd s (imageStd A⁻¹ N)) = cls (imageStd (κ * (s * A'⁻¹)) N) := by
      refine Subtype.ext ?_
      show (imageMarking s (imageMarking A⁻¹ N.1)).toClass = _
      rw [← imageMarking_mul]
      refine toClass_imageMarking_of_mk_eq ?_ N.1
      simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at he ⊢
      rw [← mul_assoc, he, mul_inv_cancel_right]
    rw [e] at ht
    refine ht.of_isImage hS hτo hτm (isImage_of_mul ?_) (isImage_of_mul h₄)
    rwa [show σ = τ * (κ : S ≃ₜ S) from Homeomorph.ext fun x => (hκ x).symm, mul_assoc] at h₃

end AdditionalLemmas.Lego
