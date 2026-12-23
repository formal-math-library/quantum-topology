/-
A functor that forgets the embedding is a bijection on morphisms.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Existence
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.FullyFaithful
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LiddedCobordism
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.OddFamily

/-!
# A functor that forgets the embedding is a bijection on all morphisms

Two curves bound a surface whose components are discs, and the surfaces made of these discs, with at
most one dot on each, and of a sphere with an odd number of dots beside them span the morphisms
between the two curves.  An additive functor that forgets the embedding takes them to a basis, so it
is a bijection on morphisms.

## Main results

* `ComparisonTheorems.WehrliEmbedded.ForgetsEmbedding.bijective_map_of_injective`: the functor on
  morphisms.
-/

open Set Metric Function Topology CategoryTheory BarNatan BarNatan.CylinderCobordism
open KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {p : Fin k → ℂ} {F : EmbeddedCobEll (range p) ⥤ CobEll k}

/-- **A functor that forgets the embedding is a bijection on morphisms.** -/
theorem ForgetsEmbedding.bijective_map_of_injective (hF : ForgetsEmbedding p F)
    [F.Linear (ZMod 2)] (hp : Injective p) (O O' : EmbeddedCobEll (range p)) :
    Bijective (F.map : (O ⟶ O') → (F.obj O ⟶ F.obj O')) := by
  obtain ⟨C, hC, hv⟩ := exists_isCobordism O.isSmoothing_curve O'.isSmoothing_curve
  obtain ⟨τ, hτ, hτ'⟩ := (localTheory O O').exists_oddFamily isConnected_interior_solidCylinder
  obtain ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, h7⟩ :=
    DecoratedCobordism.exists_lidded ⟨C, ∅, hC, hv, finite_empty, empty_subset _⟩ hτ'
  exact hF.bijective_map_of_lids hp h1 h2 h3 h4 h5 h6 (fun s n => hτ (E s) n) h7

end ComparisonTheorems.WehrliEmbedded
