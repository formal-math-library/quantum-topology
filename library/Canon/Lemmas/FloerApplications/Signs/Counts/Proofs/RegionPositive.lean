/-
Lemmas only: discs at a generator in regions without discs are seen at test points.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionDiscs
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure

/-!
# Discs seen at test points, from regions without discs

A disc of the complex structure that is seen at no point of a set dense outside disjoint compact
sets has one component in each of them.  So at a generator with no disc in these sets about its
entries it is constant, also where strands cross the sets or regions lie within them.

## Main results

* `FarFloer.Signs.hasPositiveDiscsAt_of_noDisc`: such discs are seen.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 SymmetricProductSpace
open FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

/-- **Discs seen from regions without discs.**  Let disjoint compact sets about the entries of a
generator hold no disc at them, and the test points be dense outside.  Then each disc at the
generator is seen at a test point. -/
theorem hasPositiveDiscsAt_of_noDisc {N : ℕ} {M : MultiDiagram N} {p₁ p₂ : Fin N}
    {g : M.Generator p₁ p₂} {K : Fin M.d → Set M.Surface} (hKc : ∀ k, IsCompact (K k))
    (hdisj : Pairwise (onFun Disjoint K)) {D₀ : Set M.Surface}
    (hdense : (⋃ k, K k)ᶜ ⊆ closure D₀)
    (hoff : ∀ p ∈ D₀, p ∉ circleSet (M.curve p₁) ∪ circleSet (M.curve p₂))
    {e : Fin M.d → M.Surface} (he : ∀ k, e k ∈ K k) (hg : g.1 = SymmetricProductSpace.mk e)
    (hno : ∀ k, HasNoDisc (circleSet (M.curve p₁)) (circleSet (M.curve p₂)) (K k) (e k)) :
    M.HasPositiveDiscsAt D₀ g := by
  intro q q' φ hq u hu hne
  by_contra hnone
  push Not at hnone
  have hoff' : ∀ p ∈ D₀, ∀ c, p ∉ (range ∘ M.curve p₁) c ∧ p ∉ (range ∘ M.curve p₂) c :=
    fun p hp c => ⟨fun h => hoff p hp (Or.inl (mem_iUnion.2 ⟨c, h⟩)),
      fun h => hoff p hp (Or.inr (mem_iUnion.2 ⟨c, h⟩))⟩
  have hmult : ∀ p ∈ D₀, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.curve p₁)
      (range ∘ M.curve p₂) p φ 0 := fun p hp => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun c => (hoff' p hp c).1)
      (fun c => (hoff' p hp c).2) φ
    have hle : n ≤ 0 := not_lt.1 fun h => hnone p hp n h hn
    have hnn : 0 ≤ n := MultiAnalyticData.disc_multiplicity_nonneg_complexStructure hu (fun h => by
      obtain ⟨c, hc | hc⟩ := mem_iUnion.1 h
      exacts [(hoff' p hp c).1 hc, (hoff' p hp c).2 hc]) hn
    obtain rfl : n = 0 := le_antisymm hle hnn
    exact hn
  obtain ⟨-, hW, hφ, hhol⟩ := hu
  have havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D₀, p ∉ points (u z) :=
    fun z _ p hp => Stab.notMem_points_of_multiplicity_zero (fun c => (hoff' p hp c).1)
      (fun c => (hoff' p hp c).2) ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩
      hW hhol (hφ.symm ▸ hmult p hp) z
  obtain ⟨z₀, hz₀, hstart⟩ : ∃ z₀ : ℂ, (z₀ = -Complex.I ∨ z₀ = Complex.I) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = z₀ → u z = SymmetricProductSpace.mk e := by
    rcases hq with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun z hz => (hW.1 z hz).trans hg⟩
    · exact ⟨_, Or.inr rfl, fun z hz => (hW.2.1 z hz).trans hg⟩
  have hz₀b : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (by rcases hz₀ with rfl | rfl <;> simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hKc hdisj
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin M.d → ℂ) StandardDisk.smulI u) he hz₀b hstart hdense havoid
  have hedge : ∀ (k : Fin M.d) {c : Fin N} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1),
      u ⟨w, hw⟩ ∈ torus (range ∘ M.curve c) → f k w ∈ circleSet (M.curve c) := fun k c w hw h =>
    Surgery.mem_circleSet_of_mem_torus h (by rw [hfu]; exact mem_points_mk.2 ⟨k, rfl⟩)
  have hconst : ∀ (k : Fin M.d) (z : closedBall (0 : ℂ) 1), f k z = e k := fun k z =>
    hno k (f k) z₀ hz₀ (hfc k) (hfK k) (hfd k) (hfp ⟨z₀, hz₀b⟩ e he (hstart ⟨z₀, hz₀b⟩ rfl) k)
      (fun w hw hre => hedge k (mem_closedBall_zero_iff.2 hw.le) (hW.2.2.1 ⟨w, _⟩ hw hre))
      (fun w hw hre => hedge k (mem_closedBall_zero_iff.2 hw.le) (hW.2.2.2 ⟨w, _⟩ hw hre)) z z.2
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hfu z).trans ((congrArg SymmetricProductSpace.mk
    (funext fun k => (hconst k z).trans (hconst k z').symm)).trans (hfu z').symm))

end FarFloer.Signs

end
