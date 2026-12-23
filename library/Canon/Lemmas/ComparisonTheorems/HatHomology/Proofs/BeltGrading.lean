/-
The gradings of a diagram with belt pairs.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltTower
import Canon.Lemmas.ComparisonTheorems.HatHomology.Partners
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge

/-!
# The gradings of a diagram with belt pairs

Let belt pairs be added to a diagram whose generators are joined by classes that vanish at the
basepoints.  Then a graded part of the larger diagram holds all generators, unless it is empty.  Its
gradings are those of the smaller diagram, less one for every belt with the first of its two common
points.

## Main results

* `ComparisonTheorems.HatHomology.BeltTower.sub_eq`: the gradings along a class.
* `ComparisonTheorems.HatHomology.BeltTower.exists_gradings`: the gradings of all generators.
-/

open Set HeegaardFloer FarFloer.Signs

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

variable {E R : PointedDiagram} {Z : Set R.Surface}

/-- A class of the smaller diagram that vanishes at its basepoints gives the differences of the
gradings on the larger one, for any two choices of common points. -/
theorem BeltTower.sub_eq (T : BeltTower E R Z) {z : Finset R.Surface} (hz : (z : Set R.Surface) ⊆ Z)
    (N : GradedPart (toBasedDiagram R) z) {t t' : E.Generator} {g : E.Surface → ℤ} {μ : ℤ}
    (hg : HasClass E t.1 t'.1 g μ) (hw : ∀ m, g (E.w m) = 0) {e : Finset (Fin T.belts)}
    (ht : T.gen (t, e) ∈ N.gens) (e' : Finset (Fin T.belts)) :
    T.gen (t', e') ∈ N.gens ∧
      N.maslov (T.gen (t, e)) - N.maslov (T.gen (t', e')) = μ - (e.card - e'.card) ∧
      N.alexander (T.gen (t, e)) - N.alexander (T.gen (t', e')) =
        ∑ p ∈ z, g (T.surface.symm p) - (e.card - e'.card) := by
  obtain ⟨⟨φ, hφ, hμ⟩, hw', -⟩ := T.up e hg hw
  obtain ⟨f, ⟨ψ, hψ, hν⟩, hfw, hfz, -⟩ := T.change t' e e'
  have hm := N.mem_of_class φ ht
  obtain ⟨h1, h2⟩ := N.sub_eq ht hμ hφ
  obtain ⟨h3, h4⟩ := N.sub_eq hm hν hψ
  have h5 : ∑ i, (g ∘ T.surface.symm) (R.w i) = 0 := Finset.sum_eq_zero fun i _ => hw' i
  have h6 : ∑ p ∈ z, f p = 0 := Finset.sum_eq_zero fun p hp => hfz p (hz hp)
  rw [h5] at h1 h2
  rw [hfw] at h3 h4
  rw [h6] at h4
  refine ⟨N.mem_of_class ψ hm, by linarith, ?_⟩
  simp only [Function.comp_apply] at h2
  linarith

/-- **The gradings of the larger diagram.**  Let any two generators of the smaller diagram be joined
by a class that vanishes at its basepoints and on which `M` and `A` are the differences of the
gradings.  Then a non-empty graded part of the larger diagram holds all generators and has, up to a
constant, these gradings, less the number of belts with the first point. -/
theorem BeltTower.exists_gradings (T : BeltTower E R Z) {z : Finset R.Surface}
    (hz : (z : Set R.Surface) ⊆ Z) (N : GradedPart (toBasedDiagram R) z) (hN : N.gens.Nonempty)
    {M A : E.Generator → ℤ}
    (h : ∀ t t' : E.Generator, ∃ g, HasClass E t.1 t'.1 g (M t - M t') ∧ (∀ m, g (E.w m) = 0) ∧
      ∑ p ∈ z, g (T.surface.symm p) = A t - A t') :
    N.gens = univ ∧ ∃ c : ℤ × ℤ, ∀ t e, N.maslov (T.gen (t, e)) = M t + (c.1 - e.card) ∧
      N.alexander (T.gen (t, e)) = A t + (c.2 - e.card) := by
  obtain ⟨x, hx⟩ := hN
  obtain ⟨⟨t, e⟩, rfl⟩ := T.gen.surjective x
  refine ⟨eq_univ_of_forall fun y => ?_, (N.maslov (T.gen (t, e)) - M t + e.card,
    N.alexander (T.gen (t, e)) - A t + e.card), fun t' e' => ?_⟩
  · obtain ⟨⟨t', e'⟩, rfl⟩ := T.gen.surjective y
    obtain ⟨g, hg, hw, -⟩ := h t t'
    exact (T.sub_eq hz N hg hw hx e').1
  · obtain ⟨g, hg, hw, hA⟩ := h t t'
    obtain ⟨-, h1, h2⟩ := T.sub_eq hz N hg hw hx e'
    constructor <;> dsimp only <;> linarith

end ComparisonTheorems.HatHomology
