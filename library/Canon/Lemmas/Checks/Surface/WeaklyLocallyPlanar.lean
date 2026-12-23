/-
Surfaces with an ideal triangulation without self-folded edges and triangles.
-/
import Canon.Lemmas.Surface.LocallyPlanar

/-!
# Locally planar surfaces in the wider sense

In their introduction (p. 3) Moon and Wong describe locally planar surfaces by ideal triangulations
without self-folded edges and triangles.  This is the wider sense of the word,
`Surface.IsWeaklyLocallyPlanar`, for which these lemmas are.

## Main results

* `Checks.LocallyPlanar.isWeaklyLocallyPlanar_of_corners`: a triangulation with known ends.
* `Checks.LocallyPlanar.isWeaklyLocallyPlanar_of_isPuncturedSurface`: the genus and the number of
  punctures decide.
-/

open Set Surface FurtherNotions.LocallyPlanar

namespace Checks.LocallyPlanar

variable {S Sbar S' Sbar' : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [TopologicalSpace S'] [TopologicalSpace Sbar'] {ι : S → Sbar} {ι' : S' → Sbar'} {g n : ℕ}

/-- **A triangulation with known ends.**  There are no self-folded edges and triangles if the side
`k` of the triangle `f` has the ends `c f k` and `c f (k + 1)`, which are different. -/
theorem isWeaklyLocallyPlanar_of_corners (h : IsPuncturedSurface ι g n)
    (hgn : ¬ (g = 0 ∧ n = 3)) {F E : Type} (T : IdealTriangulation S F E) {c : F → Fin 3 → Sbar}
    (hc : ∀ f k, T.ends ι (T.side f k) = {c f k, c f (k + 1)})
    (h1 : ∀ f k, c f k ≠ c f (k + 1)) : IsWeaklyLocallyPlanar ι := by
  have hthird : ∀ k l : Fin 3, k ≠ l → k + 2 = l ∨ k + 2 = l + 1 := by decide
  have hnext : ∀ k : Fin 3, k + 2 + 1 = k ∧ k + 1 + 1 = k + 2 := by decide
  refine ⟨⟨g, n, h, hgn⟩, F, E, T, fun f k l hkl => ?_, fun a => ?_⟩
  · -- the third corner is no end of the side `k`, but it is one of every other side
    by_contra hne
    have hmem : c f (k + 2) ∈ ({c f l, c f (l + 1)} : Set Sbar) :=
      (hthird k l hne).imp (congrArg (c f)) (congrArg (c f))
    rw [← hc, ← hkl, hc] at hmem
    obtain e | e := hmem
    · exact h1 f (k + 2) ((hnext k).1.symm ▸ e)
    · exact h1 f (k + 1) ((hnext k).2.symm ▸ e.symm)
  · obtain ⟨f, k, rfl⟩ := T.side_surjective a
    rw [hc]
    exact fun hs => h1 f k (hs (.inl rfl) (.inr rfl))

/-- Whether a surface is locally planar in the wider sense depends on its genus and the number of
punctures only. -/
theorem isWeaklyLocallyPlanar_of_isPuncturedSurface (h : IsWeaklyLocallyPlanar ι)
    (hS : IsPuncturedSurface ι g n) (hS' : IsPuncturedSurface ι' g n) :
    IsWeaklyLocallyPlanar ι' := by
  obtain ⟨H, e, he⟩ := exists_homeomorph_comp hS hS'
  obtain ⟨⟨g₀, n₀, h₀, hgn⟩, F, E, T, hside, hends⟩ := h
  refine ⟨⟨g, n, hS', fun h => hgn ⟨(h₀.1.genus_unique hS.1).trans h.1,
    (h₀.2.2.2.symm.trans hS.2.2.2).trans h.2⟩⟩, F, E, T.congr e, hside, fun a ha => hends a ?_⟩
  exact H.injective.subsingleton_image_iff.1 (T.ends_congr he a ▸ ha)

end Checks.LocallyPlanar
