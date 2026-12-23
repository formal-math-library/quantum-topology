/-
Drawings with the discs of another drawing outside a disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Resize

/-!
# The discs outside a disc

Of two drawings along nets which are equal outside a disc, the one with the smaller discs there is
drawn with the discs of the other there.

## Main results

* `DefectTQFT.Net.IsStar.congr_carrier`: a star depends only on the set in its disc.
* `DefectTQFT.FRS.IsDrawnAlong.resize_outside`: the discs outside are taken from the other drawing.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

/-- A star is one for every set that agrees with the first on its disc. -/
theorem Net.IsStar.congr_carrier {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {n : ℕ} {G G' : Set X} {W : Net.Disc X}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ) (heq : G ∩ W.carrier = G' ∩ W.carrier) :
    Net.IsStar G' W θ :=
  ⟨h.pos, h.continuous, h.smooth, h.separated, heq ▸ h.image_eq⟩

namespace FRS.IsDrawnAlong

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc₀ disc₁ : X.carrier → Net.Disc X.carrier}
  {K₀ K₁ : Network X} {W : Net.Disc X.carrier}

open Classical in
/-- **The discs outside a disc may be taken from another drawing**, if they are at least as large
and miss it. -/
theorem resize_outside (hK₁ : IsDrawnAlong P G' V' E' disc₁ K₁)
    (hK₀ : IsDrawnAlong P G V E disc₀ K₀)
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hmem : ∀ q ∈ V' ∪ E', q ∉ W.carrier → q ∈ V ∪ E)
    (hin : ∀ q ∈ V' ∪ E', q ∈ W.carrier → (disc₁ q).carrier ⊆ W.openPart)
    (hout : ∀ q ∈ V' ∪ E', q ∉ W.carrier → Disjoint (disc₀ q).carrier W.carrier ∧
      ((disc₁ q).carrier ⊆ (disc₀ q).openPart ∨ disc₀ q = disc₁ q))
    (hbulk : ∀ b, X.bulkPt b ∉ W.carrier → disc₀ (X.bulkPt b) = disc₁ (X.bulkPt b)) :
    IsDrawnAlong P G' V' E' (fun q => if q ∈ W.carrier then disc₁ q else disc₀ q) K₁ := by
  have hsameG : ∀ {S : Set X.carrier}, Disjoint S W.carrier → G ∩ S = G' ∩ S := fun {S} hS => by
    ext x
    refine and_congr_left fun hx => (hGG' x fun h => ?_).self_of_nhds
    exact disjoint_left.1 hS hx (W.openPart_subset_carrier h)
  set d := fun q => if q ∈ W.carrier then disc₁ q else disc₀ q
  have hdin : ∀ q ∈ W.carrier, d q = disc₁ q := fun q h => if_pos h
  have hdout : ∀ q ∉ W.carrier, d q = disc₀ q := fun q h => if_neg h
  have hdb : ∀ b, d (X.bulkPt b) = disc₁ (X.bulkPt b) := fun b => by
    by_cases h : X.bulkPt b ∈ W.carrier
    · exact hdin _ h
    · rw [hdout _ h, hbulk b h]
  refine hK₁.resize d (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    (fun q hq q' hq' hne => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    (fun b => hdb b ▸ hK₁.zone_chart b) (fun b => hdb b ▸ hK₁.zone_rest b)
    fun b => hdb b ▸ hK₁.zone_cut b
  · by_cases h : q ∈ W.carrier
    · exact Or.inr (hdin q h)
    · rw [hdout q h]; exact (hout q hq h).2
  · by_cases h : q ∈ W.carrier
    · rw [hdin q h]; exact hK₁.centre q hq
    · rw [hdout q h]; exact hK₀.centre q (hmem q hq h)
  · by_cases h : q ∈ W.carrier
    · rw [hdin q h]; exact hK₁.star q hq
    · rw [hdout q h]
      obtain ⟨m, φ, hφ⟩ := hK₀.star q (hmem q hq h)
      exact ⟨m, φ, hφ.congr_carrier (hsameG (hout q hq h).1)⟩
  · by_cases h : q ∈ W.carrier <;> by_cases h' : q' ∈ W.carrier
    · rw [hdin q h, hdin q' h']; exact hK₁.apart q hq q' hq' hne
    · rw [hdin q h, hdout q' h']
      exact ((hout q' hq' h').1.mono_right
        ((hin q hq h).trans W.openPart_subset_carrier)).symm
    · rw [hdout q h, hdin q' h']
      exact (hout q hq h).1.mono_right ((hin q' hq' h').trans W.openPart_subset_carrier)
    · rw [hdout q h, hdout q' h']
      exact hK₀.apart q (hmem q hq h) q' (hmem q' hq' h') hne
  · by_cases h : q ∈ W.carrier
    · rw [hdin q h]; exact hK₁.cuts q hq
    · rw [hdout q h]
      exact (hK₀.cuts q (hmem q hq h)).congr W.isClosed_carrier.isOpen_compl
        ((disc₀ q).rim_subset_carrier.trans fun x hx => disjoint_left.1 (hout q hq h).1 hx)
        (hsameG disjoint_compl_left)
  · by_cases h : q ∈ W.carrier
    · rw [hdin q h]; exact hK₁.marks_centre q hq
    · rw [hdout q h]; exact hK₀.marks_centre q (hmem q hq h)
  · by_cases h : q ∈ W.carrier
    · rw [hdin q h]; exact hK₁.inner q hq
    · rw [hdout q h]; exact hK₀.inner q (hmem q hq h)

end FRS.IsDrawnAlong

end DefectTQFT

end
