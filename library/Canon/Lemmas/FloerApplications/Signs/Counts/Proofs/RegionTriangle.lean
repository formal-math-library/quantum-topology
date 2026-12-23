/-
Lemmas only: one triangle at the regions of small translates in a multi-diagram, with crossed
strands.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionPositive
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# One triangle at regions with crossed strands

Let disjoint regions of small translates meet the second and third family in one circle each.  A
disc of the complex structure at a vertex of their product is seen at points dense outside them.
Hence the triangle at the regions is counted once near the complex structure, also when strands of
the first family cross them and when the test points miss regions of the pairs.

## Main results

* `FarFloer.Signs.eventually_ncard_regionTriangle`: the count.
-/

open Set Filter Metric Function Complex HeegaardFloer Manifold3 SymmetricProductSpace FloerAnalysis
open scoped Manifold Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {M : MultiDiagram n}

/-- **One triangle at the regions of small translates**, crossed or not. -/
theorem eventually_ncard_regionTriangle (Δ : MultiAnalyticData M) {i j l : Fin n} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hadm : M.IsAdmissible) (τ : Equiv.Perm (Fin M.d))
    {K E : Fin M.d → Set M.Surface} {Φ : Fin M.d → M.Surface → ℂ} {Ψ : Fin M.d → ℂ → M.Surface}
    {χ : Fin M.d → OpenPartialHomeomorph M.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (M.curve i)) (M.curve i k) (M.curve j (τ k))
      (M.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hsecond : ∀ k, circleSet (M.curve j) ∩ K k ⊆ range (M.curve j (τ k)))
    (hthird : ∀ k, circleSet (M.curve l) ∩ K k ⊆ range (M.curve l (τ k)))
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k I)
    {P : Set M.Surface} (hw : range M.w ⊆ P) (hdense : (⋃ k, K k)ᶜ ⊆ closure P)
    (hoff : ∀ q ∈ P, q ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l))
    (hPK : ∀ q ∈ P, ∀ k, q ∉ K k)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hJ : ∀ m k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m k))
    (hlim : ∀ k, Tendsto (fun m => J m k) atTop (𝓝 (complexStructurePath _)))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hL : ∀ m, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J m 0) (J m 1) (J m 2) 1 (L m))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d))) :
    ∀ᶠ m in atTop, {u | ∃ ψ : TriangleClass (torus (range ∘ M.curve i))
        (torus (range ∘ M.curve j)) (torus (range ∘ M.curve l)) x.1 y.1 v.1,
      (∀ q ∈ P, IsTriangleMultiplicity q ψ 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ μ ↔
        μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (L m) ψ}.ncard = 1 := by
  obtain ⟨hfred, hindex⟩ :=
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1
  have hmem : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ K k := fun k z hz =>
    (hR k).region.inv_mapsTo hz
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).region.inv_continuousOn
  have hno := fun k => (hR k).hasNoDisc (B := circleSet (M.curve j))
    (C₀ := circleSet (M.curve l)) (subset_iUnion (fun m => range (M.curve i m)) k) (hsecond k)
    (hthird k) ((M.finite_inter hjl).subset (inter_subset_inter
      (subset_iUnion (fun m => range (M.curve j m)) _)
      (subset_iUnion (fun m => range (M.curve l m)) _)))
  exact eventually_ncard_translateTriangle_of_positive Δ hij hjl hil hp hp' hfred hindex τ K E Φ Ψ
    χ x y v P hR hdisj
    (fun k q hq h => h.imp (fun h => hsecond k ⟨h, hq⟩) fun h => hthird k ⟨h, hq⟩) hx hy hv hw
      hdense hoff hPK hadm
    (hasPositiveDiscsAt_of_noDisc hKc hdisj hdense (fun q hq hm => hoff q hq (Or.inl hm))
      (fun k => hmem k _ (by simp)) hx fun k => (hno k).1)
    (hasPositiveDiscsAt_of_noDisc hKc hdisj hdense
      (fun q hq hm => hoff q hq (hm.elim (fun h => Or.inl (Or.inr h)) Or.inr))
      (fun k => hmem k _ (by simp)) hy fun k => (hno k).2.1)
    (hasPositiveDiscsAt_of_noDisc hKc hdisj hdense
      (fun q hq hm => hoff q hq (hm.elim (fun h => Or.inl (Or.inl h)) Or.inr))
      (fun k => hmem k _ (by simp)) hv fun k => (hno k).2.2) J hJ hlim L hL hLlim

end FarFloer.Signs

end
