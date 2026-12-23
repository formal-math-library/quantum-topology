/-
The generators at a pair of circles of a flat split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Tubed

/-!
# The generators at a pair of circles

The surface of a flat split has one genus `g` for all pairs of neighbouring circles: at the pair
`l`, `l + 1` its group off the two circles is free on the handles and the circle `l`, with all
circles capped it is the surface group, and tubed along the annulus it has one more generator and
the one relator.

## Main results

* `CyclicSurgery.Split.exists_pairGenerators`
-/

open Set Topology Surface FundamentalGroup Manifold3.CyclicSurgery

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hsurf : IsPathConnected S.surface)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))

include hor hbd hsurf hflat in
/-- **The generators at a pair of circles**, of the surface and of the tubed surface. -/
theorem exists_pairGenerators :
    ∃ g, IsOfType S.surface g (2 * S.num) 0 ∧ ∀ (l : ℕ) (x : S.surface),
      ∃ (θ₀ : FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* FundamentalGroup S.surface x)
        (θ : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →*
          FundamentalGroup (S.tubedAt l) (S.intoTubed l x)),
        (S.circleKernel x (S.otherCircles l)).comap θ₀ = ⊥ ∧
        θ₀.range ⊔ S.circleKernel x (S.otherCircles l) = ⊤ ∧
        (S.circleKernel x univ).comap (θ₀.comp (FreeGroup.map Sum.inl)) =
          Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} ∧
        (θ₀.comp (FreeGroup.map Sum.inl)).range ⊔ S.circleKernel x univ = ⊤ ∧
        (∃ e : ℤˣ, RepresentsLoop (θ₀ (FreeGroup.of (Sum.inr ())) ^ (e : ℤ))
          (S.surfaceCircle l)) ∧
        θ.comp offCircle = (FundamentalGroup.map (S.intoTubed l) x).comp θ₀ ∧
        (S.circleKernel (S.intoTubed l x) (S.otherCircles l)).comap θ =
          Subgroup.normalClosure {tubedRelator (Port.SurfaceWord.orientableWord g)} ∧
        θ.range ⊔ S.circleKernel (S.intoTubed l x) (S.otherCircles l) = ⊤ := by
  have := hor.1.t2Space
  obtain ⟨g, hg, hb⟩ := S.exists_isOfType_surface hor hbd hsurf hflat
  refine ⟨g, hg, fun l x => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 * S.num = m + 1 := ⟨2 * S.num - 1, by have := S.num_pos; omega⟩
  have hm0 : 0 < m := by have := S.num_pos; omega
  obtain ⟨Φ, hΦ⟩ := S.exists_pairBasis (l := l) hg hb hm x
  obtain ⟨g', hT, hTb⟩ := S.exists_isOfType_tubedAt hor hbd hsurf hflat l
  obtain ⟨θ, h₁, h₂, h₃⟩ := S.exists_tubedGenerators l hsurf hm hm0 hT hTb hΦ
  obtain ⟨a, b, c, d, e⟩ := S.pairBasis_capped hm hm0 hΦ
  exact ⟨_, θ, a, b, c, d, e, h₁, h₂, h₃⟩

end CyclicSurgery.Split

end
