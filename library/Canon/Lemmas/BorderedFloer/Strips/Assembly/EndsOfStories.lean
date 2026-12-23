/-
Glued ends from the two-story ends and the ends at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndOfRay
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsOfKinds
import Canon.Lemmas.BorderedFloer.Strips.Assembly.TwoStoryNhds

/-!
# Glued ends from the stories

The ends of the four kinds are glued ends of an orbit space as soon as the neighbourhoods of each
two-story end have a length, each end at east infinity is an end at its map, and every sequence has
a limit, breaks into the stories of a two-story end, or tends to the map of an end at east infinity.

## Main results

* `BorderedFloer.Strips.exists_isEndAt_of_eastRay`: an end at east infinity from a ray.
* `BorderedFloer.Strips.exists_gluedEnds_of_stories`: the glued ends.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram HeegaardFloer FloerAnalysis

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}

/-- **An end at east infinity from a ray.**  The map of such an end has other chords, so a ray of
orbits near it that covers those very near it makes an end at it. -/
theorem exists_isEndAt_of_eastRay (he : Continuous e) (he' : Function.Injective e)
    (hchart : ∀ p : Orbits.Space (tautMaps H J x y n ρs),
      ∃ Φ : OpenPartialHomeomorph (Orbits.Space (tautMaps H J x y n ρs)) ℝ, p ∈ Φ.source)
    (hindex : H.embeddedIndex x y n ρs ≠ 0) {ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (v : tautMaps H J x y n ρ)
    (hk :
      ((∃ l τ, ρ = ρs.set l τ ∧ ((l, τ, H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
          (l, τ, H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
        ∃ (l : ℕ) (hl : l + 1 < ρs.length),
          ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
          (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs))
    {γ : ℝ → Orbits.Space (tautMaps H J x y n ρs)} {R : ℝ} (hc : ContinuousOn γ (Ici R))
    (hi : InjOn γ (Ici R))
    (hmem : ∀ U ∈ 𝓝 v.1, ∀ᶠ g in atTop, γ g ∈ Orbits.mk _ '' (Subtype.val ⁻¹' U))
    (hsurj : ∃ U ∈ 𝓝 v.1, Orbits.mk _ '' (Subtype.val ⁻¹' U) ⊆ γ '' Ioi R) :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H J x y n ρs) v.1 N L := by
  have hcs : CompactSpace (SymmetricProductSpace H.Surface H.genus) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  let := (he.isClosedEmbedding he').isEmbedding.comapMetricSpace
  have hkind : ρ ≠ ρs ∧ H.embeddedIndex x y n ρ = 1 := by
    rcases hk with ⟨l, τ, rfl, ⟨hl, hs, h1, -⟩ | ⟨hl, hs, h1, -⟩⟩ |
      ⟨l, hl, rfl, hl', -, h1, -⟩
    · exact ⟨fun hh => ne_of_isWeak (.inl hs)
        (by simpa [hl] using congrArg (fun A : List _ => A[l]?) hh), h1⟩
    · exact ⟨fun hh => ne_of_isWeak (.inr hs)
        (by simpa [hl] using congrArg (fun A : List _ => A[l]?) hh), h1⟩
    · exact ⟨fun hh => by
        have := congrArg List.length hh
        simp at this
        omega, h1⟩
  exact Orbits.exists_isEndAt_of_ray translate_mem_tautMaps
    (fun u hu => exists_ne_of_mem_tautMaps hindex hu) hchart
    (exists_ne_of_mem_tautMaps (by rw [hkind.2]; norm_num) v.2)
    (fun hv => hkind.1 (chords_eq_of_mem_moduliSpace ⟨_, graph_mem_curves v.2, rfl⟩
      ⟨_, graph_mem_curves hv, rfl⟩)) hc hi hmem hsurj

/-- **Glued ends from the stories.**  A two-story end owes a length on its neighbourhoods, an end
at east infinity an end at its map. -/
theorem exists_gluedEnds_of_stories (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (he : Continuous e) (he' : Function.Injective e)
    (h₁ : (H.imageStoryEnds J x y n ρs).Finite) (h₂ : (H.imageJoinEnds J x y n ρs).Finite)
    (h₃ : (H.imageShuffleEnds J x y n ρs).Finite) (h₄ : (H.imageCollisionEnds J x y n ρs).Finite)
    (heast : ∀ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ),
      ((∃ l τ, ρ = ρs.set l τ ∧ ((l, τ, H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
          (l, τ, H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
        ∃ (l : ℕ) (hl : l + 1 < ρs.length),
          ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
          (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs) →
      ∃ N L, Orbits.IsEndAt (M := tautMaps H J x y n ρs) v.1 N L)
    (hend : ∀ v N, IsTwoStoryNhds J x y n ρs e v N → ∀ s, ∃ L, Orbits.IsEnd (N s) L)
    (hbreak : ∀ w : ℕ → tautMaps H J x y n ρs,
      (∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs), StrictMono φ ∧
        Tendsto (fun j => FloerAnalysis.translate (τ j) (w (φ j)).1) atTop (𝓝 v.1)) ∨
      (∃ (s : H.imageStoryEnds J x y n ρs) (φ : ℕ → ℕ)
        (v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (n₁ n₂ : H.Surface → ℤ) (ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k))))
        (z z' z'' : H.Generator) (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
        (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
        StrictMono φ ∧ v₁ ∈ tautMaps H J x z n₁ ρ₁ ∧ v₂ ∈ tautMaps H J z' z'' n₂ ρ₂ ∧
        H.translates (graph H v₁) = s.1.2.2.1 ∧ H.translates (graph H v₂) = s.1.2.2.2 ∧
        IsChainLimit (fun j q => e (stripForm (w (φ j)).1 q)) 2 (e ∘ Q)
          (fun i q => e (W i q)) c ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm v₁ q = W 0 q ∧ stripForm v₂ q = W 1 q) ∨
      ∃ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ)
        (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ ∧
        Tendsto (fun j => FloerAnalysis.translate (τ j) (w (φ j)).1) atTop (𝓝 v.1) ∧
        ((∃ l τ', ρ = ρs.set l τ' ∧
            ((l, τ', H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
              (l, τ', H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
          ∃ (l : ℕ) (hl : l + 1 < ρs.length),
            ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
            (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs)) :
    ∃ (N : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
          (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) → ℝ →
            Set (Orbits.Space (tautMaps H J x y n ρs)))
      (L : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
          (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) →
            Orbits.Space (tautMaps H J x y n ρs) → ℝ) (ε₀ : ℝ), GluedEnds N L ε₀ := by
  obtain ⟨v, N, hN⟩ := exists_isTwoStoryNhds (J := J) (x := x) (y := y) (n := n) (ρs := ρs) he he'
  choose L hL using hend v N hN
  refine exists_gluedEnds_of_kinds hm hne h₁ h₂ h₃ h₄ heast N L hL hN.apart
    (fun s _ _ v => hN.apart_map s v.1) fun w => ?_
  rcases hbreak w with h | ⟨s, φ, v₁, v₂, n₁, n₂, ρ₁, ρ₂, z, z', z'', Q, W, c, hφ, hv₁, hv₂,
    he₁, he₂, hch, hW⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨s, φ, hφ, hN.catches s v₁ v₂ n₁ n₂ ρ₁ ρ₂ z z' z'' hv₁ hv₂ he₁ he₂
      (fun j => w (φ j)) Q W c hch hW⟩)
  · exact .inr (.inr h)

end BorderedFloer.Strips
