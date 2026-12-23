/-
The core curves of a framed link are the core circles of its annuli.
-/
import Canon.Lemmas.Checks.Skein.SmoothAnnuli
import Canon.Skein.Cores

/-!
# Core curves of embedded annuli

In the literature a framed link is a collection of disjoint embedded annuli, and forgetting the
framing leaves the core circle of each annulus.  `Skein.FramedLink.HasCores` reads these circles
off a parametrisation of the link by bands of the plane.  The two agree: the core curves of a
framed link are the circles `z ↦ g i (z, 1 / 2)`, for the families `g` of smooth disjoint
embeddings of the annulus `S¹ × [0, 1]` with union the link.

## Main results

* `Checks.SkeinLinks.hasCores_iff`: the equivalence.
-/

open Set Function Manifold Real
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SkeinLinks

/-- The middle of the interval `[0, 1]`. -/
def middle : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point `(s, 1 / 2)` of the strip is the point `(s, 0)` of the plane. -/
theorem strip_middle (s : ℝ) : strip (s, middle) = (s, 0) := by
  simp [strip, middle]

/-- If the bands `b i`, on the strip, are the annuli `g i` after the covering, then the set of the
bands is the union of the annuli. -/
theorem bandSet_eq_iUnion_range {M : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {g : Fin n → Circle × unitInterval → M} (h : ∀ i p, b i (strip p) = g i (cover p)) :
    Skein.bandSet b = ⋃ i, range (g i) := by
  ext x
  simp only [Skein.bandSet, mem_ofPred_eq, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨p, hp⟩ := exists_strip_eq (s := s) ht
    exact ⟨i, cover p, by rw [← h, hp]⟩
  · rintro ⟨i, y, rfl⟩
    obtain ⟨p, rfl⟩ := cover_surjective y
    exact ⟨i, _, _, abs_strip_snd_le p, h i p⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **Core curves are the core circles of the annuli.**  The closed curves `c i` are the core
curves of the framed link `L` exactly when `L` is the union of `n` disjoint smoothly embedded
annuli `g i` such that `c i` is the circle in the middle of the `i`-th annulus. -/
theorem hasCores_iff [FiniteDimensional ℝ E] (L : Skein.FramedLink J M)
    (c : Fin n → C(Circle, M)) :
    L.HasCores c ↔ ∃ g : Fin n → Circle × unitInterval → M, IsAnnulusFamily J g ∧
      (L : Set M) = ⋃ i, range (g i) ∧ ∀ i z, c i z = g i (z, middle) := by
  have := L.isManifold
  constructor
  · rintro ⟨b, hb, hL, hc⟩
    obtain ⟨g, hg, hgb⟩ := exists_isAnnulusFamily hb
    refine ⟨g, hg, hL.trans (bandSet_eq_iUnion_range fun i p => (hgb i p).symm), fun i z => ?_⟩
    obtain ⟨⟨s, u⟩, hs⟩ := cover_surjective (z, middle)
    have h1 : Circle.exp (2 * π * s) = z := congrArg Prod.fst hs
    have h2 : u = middle := congrArg Prod.snd hs
    rw [← hs, hgb, h2, strip_middle, ← h1, hc]
  · rintro ⟨g, hg, hL, hc⟩
    obtain ⟨b, hb, hbg⟩ := exists_isBandFamily hg
    refine ⟨b, hb, hL.trans (bandSet_eq_iUnion_range hbg).symm, fun i s => ?_⟩
    rw [hc, ← strip_middle, hbg]
    rfl

end Checks.SkeinLinks
