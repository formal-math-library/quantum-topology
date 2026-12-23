/-
The row of clasps as a straight presentation, and as the identity in a composite.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.TopReparametrisation
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnits
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation

/-!
# The clasp in a stack

The tubes of a row of clasps are straight near the faces, at the speed `12/5`.  A cobordism
composed under one which is the product with the bottom parametrised after `H` is composed under
the identity after the same change of its top.

## Main results

* `FiniteTypeFoundations.isStraightPresentation_claspBottomTop`.
* `FiniteTypeFoundations.Cobordism.IsComposite.identity_of_product`.
-/

open Set Topology Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

open Clasp

variable {g f : ℕ}

/-- **The row of clasps is a straight presentation.** -/
theorem isStraightPresentation_claspBottomTop {S : FramedTangleB (g + g) 0}
    (hT : AreTubesOf S (claspTube (g := g)) fun j => j.elim0) (hS : IsClaspTangle S) :
    IsStraightPresentation S (claspBottomTop g) fun _ => 12 / 5 := by
  refine ⟨hS.1, fun _ => by norm_num, _, _, 1 / 6, by norm_num, hT, fun a w t ht => ?_,
    fun i t ht h => ?_, ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩,
    fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a p e => Subtype.ext e, fun q j => j.elim0⟩
  · have hi : inward a = (-Clasp.faceSign a) • vertical := by
      rcases a with a | a <;> ext k <;> fin_cases k <;>
        simp [inward, vertical, Clasp.faceSign, faceHeight, ArcIndex.isTop]
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rw [claspTube_of_le a h2.le w, claspTube_of_ge a (by linarith) w, hi]
    constructor <;> module
  · obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := g) (n := g)).surjective i
    rw [(hS.2.2 a).2]
    have ho : outward (hookParam t) = 1 := by
      rcases h with h | h
      · have hT : hookParam t ≤ -4 := by unfold hookParam; linarith
        refine outward_of_ge ?_
        rw [hookRise, hookSide_of_le (by linarith)]
        linarith
      · have hT : 4 ≤ hookParam t := by unfold hookParam; linarith
        refine outward_of_ge ?_
        rw [hookRise, hookSide_of_ge (by linarith)]
        linarith
    simp [claspFrame, Clasp.angle, discScale, ho, Knot.coords3]
    norm_num
  · exact Set.eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
      ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

namespace Cobordism

/-- **The product in a composite.** A composite under a cobordism which is `F_g × [-1, 1]` with
its bottom read after `H` is a composite under the identity. -/
theorem IsComposite.identity_of_product {C : Cobordism g g} {M U : Cobordism g f}
    {H : standardSurface g ≃ₜ standardSurface g}
    (hH : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x)
    (hU : IsComposite C M U) (Φ : (identity g).carrier ≃ₜ C.carrier)
    (htop : ∀ x, Φ ((identity g).top x) = C.top x)
    (hbot : ∀ x, Φ ((identity g).bottom x) = C.bottom (H x))
    (hside : ∀ p, Φ ((identity g).side p) = C.side p) :
    IsComposite (identity g) (M.reparametrise H hH) U := by
  obtain ⟨i, j, hi, hj, hcov, hmeet, ht, hb, hu, hd⟩ := hU
  refine ⟨i.comp ⟨Φ, Φ.continuous⟩, j, hi.comp Φ.isEmbedding, hj, ?_, fun a b => ?_, fun x => ?_,
    fun x => ?_, fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · rw [ContinuousMap.coe_comp, range_comp]
    show i '' range Φ ∪ _ = _
    rw [Φ.surjective.range_eq, image_univ]
    exact hcov
  · constructor
    · intro e
      obtain ⟨x, hx, hx'⟩ := (hmeet (Φ a) b).1 e
      refine ⟨H.symm x, Φ.injective ?_, ?_⟩
      · rw [hbot, H.apply_symm_apply]; exact hx
      · rw [reparametrise_top, H.apply_symm_apply]; exact hx'
    · rintro ⟨x, rfl, rfl⟩
      exact (hmeet _ _).2 ⟨H x, hbot x, by rw [reparametrise_top]⟩
  · rw [ht x, ContinuousMap.comp_apply]
    exact congrArg i (htop x).symm
  · rw [reparametrise_bottom]; exact hb x
  · rw [hu p q h0 h1 h2]
    exact congrArg i (hside q).symm
  · rw [reparametrise_side]; exact hd p q h0 h1 h2

end Cobordism

end FiniteTypeFoundations

end
