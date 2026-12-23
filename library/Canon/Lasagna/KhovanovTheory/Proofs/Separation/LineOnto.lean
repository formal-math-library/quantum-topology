/-
The dotted annuli map the top lines onto the top lines.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.BareInjective
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.RowMaps
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLine
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DotsThrough

/-!
# Dotted annuli onto the lines

Let `u` be the image of a class of the line under the bare annulus.  The dots on the old strands
kill `u`, as they would take the class above the line, and the dots on the two new strands agree
on it.  So where no class two steps below a line is killed by all dots, `u` and with it the dot on
the new positive strand of `u` is not zero, and lines of dimension one are mapped onto lines.

## Main results

* `Lasagna.Theory.dottedBareMap_ne_zero_of_dots`: the class on the line stays non-zero.
* `Lasagna.Theory.map_dottedBareMap_ge_of_dots`: lines go onto lines.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The dotted annulus of a class of the line is not zero** if the bare annulus is injective and
no class two steps below the next line is killed by the dots on all strands. -/
theorem Theory.dottedBareMap_ne_zero_of_dots {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {j : ℤ}
    (hbare : Function.Injective (A.bareMap T k 0)) (habove : A.cableRow T k (j + 2) = ⊥)
    (hinj : ∀ u ∈ A.cableRow T (addPair k 0) j,
      (∀ a : Strand (addPair k 0), A.strandDot T a x u = 0) → u = 0)
    {l : ⨁ d, A.space (cable T k) d} (hl : l ∈ A.cableRow T k j) (hl0 : l ≠ 0) :
    A.dottedBareMap T x k l ≠ 0 := fun h => by
  refine hl0 (hbare ((hinj _ (Theory.bareMap_mem_cableRow hl) fun a => ?_).trans (map_zero _).symm))
  rcases Strand.old_or_new k 0 a with ⟨b, rfl⟩ | rfl | rfl
  · have hb : A.strandDot T b x l = 0 := by
      have hm := Theory.strandDot_mem_cableRow b x hl
      rwa [habove, Submodule.mem_bot] at hm
    exact (LinearMap.congr_fun (A.bareMap_comp_strandDot 0 b Even.zero x) l).symm.trans
      ((congrArg (A.bareMap T k 0) hb).trans (map_zero _))
  · exact h
  · exact (LinearMap.congr_fun (A.strandDot_newNeg_comp_bareMap T k 0 Even.zero x) l).trans h

/-- **The dotted annuli map the lines onto the lines**: the field `le_map` of `Theory.IsTopLine`
from its first three fields and the joint injectivity of the dots two steps below the lines. -/
theorem Theory.map_dottedBareMap_ge_of_dots {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) {c : ℤ}
    (hI : ∀ K, A.IgnoresFraming K)
    (row_eq_bot : ∀ (k : Multiplicity α) (j : ℤ), cableSize k.1 + c < j →
      A.cableRow T k.1 j = ⊥)
    (exists_smul : ∀ (k : Multiplicity α), ∀ v ∈ A.cableRow T k.1 (cableSize k.1 + c), v ≠ 0 →
      ∀ w ∈ A.cableRow T k.1 (cableSize k.1 + c), ∃ s : F, w = s • v)
    (ne_bot : ∀ k : Multiplicity α, A.cableRow T k.1 (cableSize k.1 + c) ≠ ⊥)
    (hinj : ∀ k : Multiplicity α, ∀ u ∈ A.cableRow T (addPair k.1 0) (cableSize k.1 + c),
      (∀ a : Strand (addPair k.1 0), A.strandDot T a x u = 0) → u = 0)
    (k : Multiplicity α) : A.cableRow T (addPair k.1 0) (cableSize k.1 + 2 + c) ≤
      (A.cableRow T k.1 (cableSize k.1 + c)).map (A.dottedBareMap T x k.1) := by
  obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot k)
  have hk := k.2 0
  have hbare : Function.Injective (A.bareMap T k.1 0) := by
    refine injective_bareMap hI T ?_ (by omega)
    rcases hα with h | h
    · exact Or.inl fun l => by obtain rfl := Fin.fin_one_eq_zero l; omega
    · exact Or.inr fun l => by obtain rfl := Fin.fin_one_eq_zero l; omega
  have h0 := dottedBareMap_ne_zero_of_dots hbare (row_eq_bot k _ (by omega)) (hinj k) hl hl0
  have hrow : cableSize k.1 + 2 + c = cableSize (k.addPair 0).1 + c := by
    rw [← cableSize_addPair]
    rfl
  have hm : A.dottedBareMap T x k.1 l ∈
      A.cableRow T (addPair k.1 0) (cableSize k.1 + 2 + c) := by
    rw [show cableSize k.1 + 2 + c = cableSize k.1 + c + 2 by ring]
    exact Theory.strandDot_mem_cableRow _ x (Theory.bareMap_mem_cableRow hl)
  intro w hw
  rw [hrow] at hw hm
  obtain ⟨s, rfl⟩ := exists_smul (k.addPair 0) _ hm h0 w hw
  exact ⟨s • l, Submodule.smul_mem _ s hl, map_smul _ _ _⟩

end Lasagna

end
