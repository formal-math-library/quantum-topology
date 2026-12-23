import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.LoopComparison
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Path

/-!
# The slices of the bar construction are all loops

For a grouplike special Γ-space `G` with a point as value at `⟨0⟩` and a weak equivalence of its
bar construction to a based Kan complex, the map that sends an element of `G⟨1⟩` to the loop of
its slices is a weak equivalence: the contraction of the path object deforms it to the inclusion
of the fibre of the path fibration.

## Main results

* `CobordismProgram.Segal.IsGrouplikeSpecial.isWeakEquivalence_loopLift_slice`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HigherCat HigherCat.SegalGamma

open SSet (loopLift)

noncomputable section

namespace CobordismProgram.Segal

variable {G : SegalGamma ⥤ SSet.{0}}

/-- **Slices are all loops.** For a grouplike special Γ-space and a weak equivalence of its bar
construction to a based Kan complex, the loops of slices are a weak equivalence. -/
theorem IsGrouplikeSpecial.isWeakEquivalence_loopLift_slice (hG : IsGrouplikeSpecial G)
    (hG₀ : ∀ k, Subsingleton ((G.obj ((0 : ℕ) : SegalGamma)).obj k))
    (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌) {Y : SSet.{0}} [SSet.KanComplex Y]
    {ℓ : 𝟙_ SSet.{0} ⟶ Y} (g : Bisimplicial.diag.obj (bar G) ⟶ Y) (hg : IsWeakEquivalence g)
    (hℓ : barBase z₀ ≫ g = toUnit Δ[0] ≫ ℓ)
    (h : G.obj ((1 : ℕ) : SegalGamma) ◁ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫
      slice G ≫ g = toUnit _ ≫ ℓ) :
    IsWeakEquivalence (loopLift (slice G ≫ g) h) := by
  obtain ⟨P, hPK, i, f, w, hP, w', hc⟩ := hG.exists_path_fibration hG₀ z₀ g hg
  let p₀ : Δ[0] ⟶ P := pathBase z₀ ≫ i
  have hp : p₀ ≫ f = toUnit _ ≫ ℓ := by
    rw [Category.assoc, w, ← Category.assoc, pathBase_proj, hℓ]
  have w'' : SSet.stdSimplex.isTerminalObj₀.from _ ≫ toUnit _ ≫ ℓ = (incl G ≫ i) ≫ f := by
    rw [← w', hℓ]
  have hc' : ∀ ℓ₀ : Δ[0] ⟶ Y, barBase z₀ ≫ g = ℓ₀ →
      ∀ w'' : SSet.stdSimplex.isTerminalObj₀.from _ ≫ ℓ₀ = (incl G ≫ i) ≫ f,
        IsWeakEquivalence (hoPullback.lift w'') := by
    rintro _ rfl _
    exact hc
  refine isWeakEquivalence_loopLift_of_contraction (f := f) hP
    ((incl G ▷ Δ[1]) ≫ contraction G ≫ i) ?_ (p₀ := p₀) ?_ hp w'' (hc' _ hℓ w'') _ ?_ h
  · rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, ι₀_contraction, Category.id_comp]
  · rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, ι₁_contraction hG₀ z₀, Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp only [Category.assoc, w]
    rw [← Category.assoc (contraction G), ← Category.assoc (incl G ▷ _), incl_contraction_proj]

end CobordismProgram.Segal
