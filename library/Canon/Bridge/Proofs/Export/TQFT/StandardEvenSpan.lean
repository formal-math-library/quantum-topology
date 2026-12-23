/-
Links of even winding span the state spaces of standard handlebodies.
-/
import Canon.Bridge.Proofs.Export.TQFT.StandardHandlebodySpace
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SignReduction
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Links of even winding span

The spanning by links of even class, carried to the state space of standard handlebodies.

## Main results

* `Export.span_even_standardStateSpace`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Canon Canon.BHMVPlanar Skein.OtherBridge

attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- At a root of unity of odd order the links winding evenly round every hole span, if vertical
bands round the holes act by operators. -/
theorem span_even_standardStateSpace (genera : List ℕ) (K : Type*) [Field K] (A : Kˣ) (N : ℕ)
    (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (hT : ∀ (k : Fin genera.length) (j : Fin (genera.get k)),
      ∃ T : Module.End K (StandardStateSpace genera K A),
        ∀ (L C W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) (h w : ℝ),
          0 < w → 2 * (k : ℕ) < h - w → h + w < 2 * (k : ℕ) + 1 →
          Subtype.val '' (C : Set (standardHandlebodies genera)) =
            {p : EuclideanSpace ℝ (Fin 3) | p 2 ∈ Set.Icc (h - w) (h + w) ∧
              ‖(⟨p 0, p 1⟩ : ℂ) - 3 * ((j : ℕ) + 1)‖ = 5 / 4} →
          (∀ x ∈ L, (x : EuclideanSpace ℝ (Fin 3)) 2 ∈
              Set.Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
            (x : EuclideanSpace ℝ (Fin 3)) 2 < h - w) →
          (W : Set (standardHandlebodies genera)) =
            (L : Set (standardHandlebodies genera)) ∪ (C : Set (standardHandlebodies genera)) →
          T (StandardStateSpace.ofLink K A L) = StandardStateSpace.ofLink K A W) :
    Submodule.span K {v : StandardStateSpace genera K A |
        ∃ L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
          (∀ k j, holeSign L k j = 1) ∧ StandardStateSpace.ofLink K A L = v} = ⊤ ∧
      Submodule.span K {v : StandardStateSpace genera K A |
        ∃ L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
          (∀ (n : ℕ) (c : Fin n → C(Circle, standardHandlebodies genera)), L.HasCores c →
            ∀ k j, Even (∑ i, holeWinding k j (c i))) ∧
          StandardStateSpace.ofLink K A L = v} = ⊤ := by
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_standardStateSpace genera K A
  have hspan := Canon.BHMVPlanar.span_vector_even_eq_top hN hN3 hA (fun q => by
    obtain ⟨T, hT⟩ := hT q.1 q.2
    exact ⟨_, adds_longitude hΘ q hT⟩)
  have hsign : ∀ L : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      (∀ q, L.windingSign (holeAngle q) = 1) →
      ∃ W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
        Θ (bhmvStateSpace.vector K A L) = StandardStateSpace.ofLink K A W ∧
        ∀ (n : ℕ) (c : Fin n → C(Circle, standardHandlebodies genera)), W.HasCores c →
          ∀ k j, (-1 : ℤˣ) ^ ∑ i, holeWinding k j (c i) = 1 := by
    intro L hL
    obtain ⟨V, hV⟩ := Quotient.exists_rep (linkClass L)
    obtain ⟨W, hW⟩ := exists_link_standardHandlebodies V
    exact ⟨W, hΘ L V W hV.symm hW, fun n c hc k j =>
      (neg_one_pow_sum_holeWinding ⟨k, j⟩ hV.symm hW hc).trans (hL _)⟩
  constructor
  all_goals
    rw [eq_top_iff, ← LinearMap.range_eq_top.2 Θ.surjective, LinearMap.range_eq_map, ← hspan,
      Submodule.map_span, Submodule.span_le, image_subset_iff]
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨W, hΘW, hc⟩ := hsign L hL
  · exact Submodule.subset_span ⟨W, fun k j =>
      hc _ _ W.exists_hasCores.choose_spec.choose_spec k j, hΘW.symm⟩
  · refine Submodule.subset_span ⟨W, fun n c h k j => ?_, hΘW.symm⟩
    by_contra hodd
    have h1 := hc n c h k j
    rw [← Int.negOnePow_def, Int.negOnePow_odd _ (Int.not_even_iff_odd.1 hodd)] at h1
    exact absurd h1 (by decide)

end Export

end
