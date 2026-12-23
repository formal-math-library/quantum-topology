/-
Drawings along nets that differ in an open set only, made equal outside it.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents

/-!
# Localising the difference of two drawings

Two carried drawings along nets which are equal outside an open set, with the same small discs
there, are up to equal vectors equal outside the region over that set.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_agreeOn_compl`.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.IsDrawnAlong

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {P : Model D}
  {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

/-- **The second drawing may be made equal to the first outside the open set**, changed in the
common discs only.  The points of `S₀` are the common ones outside; from each inner point of the
net outside the net runs outside to the rim of one of their discs. -/
theorem exists_agreeOn_compl (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G' V' E' disc' K')
    (hK'r : K'.IsInRegion D) (hK'c : ∃ M, IsCarried D K' M) {O S₀ : Set X.carrier}
    (hS₀ : S₀.Finite) (hcov : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ O ∨ q ∈ S₀)
    (hcov' : ∀ q ∈ V' ∪ E', (disc' q).openPart ⊆ O ∨ q ∈ S₀)
    (hside : ∀ q ∈ S₀, (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E'))
    (hdisc : ∀ q ∈ S₀, disc' q = disc q) (hGG' : ∀ x ∉ O, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hrim : ∀ q ∈ S₀, ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hbulk : ∀ b, X.bulkPt b ∈ S₀ →
      G ∩ (disc (X.bulkPt b)).carrier = G' ∩ (disc (X.bulkPt b)).carrier)
    (hspread : ∀ x ∈ G, x ∉ O → x ∈ (𝓡∂ 2).interior X.carrier →
      (∀ q ∈ S₀, x ∉ (disc q).openPart) →
      ∃ S, IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ O ∧ (∀ z ∈ S, ∀ q ∈ S₀, z ∉ (disc q).openPart) ∧
        ∃ q ∈ S₀, ∃ p ∈ S, p ∈ (disc q).rim) :
    ∃ H, IsDrawnAlong P G' V' E' disc' H ∧ H.IsInRegion D ∧ (∃ M, IsCarried D H M) ∧
      (CanExchange Z P → Net.IsNet G' → HaveEqualVectors Z.map Z.unit D H K') ∧
      Network.AgreeOn D.height H K (P.reach O)ᶜ ∧
      Network.AgreeOn D.height H K' (P.reach (⋃ q ∈ S₀, (disc q).openPart))ᶜ := by
  obtain ⟨H, hH, hHr, hHc, hv, hin, hout⟩ := hK.exists_sameContents (Z := Z) hKr hKc hK'
    hK'r hK'c hS₀
    hside hdisc hrim hbulk
  refine ⟨H, hH, hHr, hHc, hv,
    Network.AgreeOn.of_inter_of_sdiff (O := P.reach (⋃ q ∈ S₀, (disc q).openPart))
      (hin.mono inter_subset_right)
      ((hK.agreeOn_outside hH hcov hcov' hside hdisc hGG' hrim hspread).symm.mono
        fun x hx h => ?_), hout⟩
  rcases h with ⟨y, hy, rfl⟩ | ⟨h1, h2, h3⟩
  · rcases hy with hy | hy
    exacts [hx.1 (Or.inl ⟨y, hy, rfl⟩), hx.2 (Or.inl ⟨y, hy, rfl⟩)]
  · rcases h3 with h3 | h3
    exacts [hx.1 (Or.inr ⟨h1, h2, h3⟩), hx.2 (Or.inr ⟨h1, h2, h3⟩)]

end DefectTQFT.FRS.IsDrawnAlong

end
