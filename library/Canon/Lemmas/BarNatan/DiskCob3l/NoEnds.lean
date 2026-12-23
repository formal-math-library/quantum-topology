/-
Functors on `Cob³/l(∅)` that are bijective on the morphisms between smoothings with few circles.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Reduction

/-!
# Reduction to smoothings with at most one circle

Without boundary points a smoothing consists of circles.  Modulo the local relations the identity of
a smoothing with two or more circles factors through the smoothing without one of them.  So an
additive functor on `Cob³/l(∅)` is fully faithful as soon as it is so on the smoothings with at most
one circle.

## Main results

* `BarNatan.DiskCob3l.bijective_map_of_hasAtMostOneCircle`
-/

open Set CategoryTheory

namespace BarNatan

variable {B : Set ℂ}

/-- Without boundary points a smoothing without circles is empty. -/
theorem DiskCob3.Smoothing.IsCircleFree.curve_eq_empty {S : DiskCob3 B} (hS : S.IsCircleFree)
    (hB : B = ∅) : S.curve = ∅ := by
  obtain ⟨𝒜, -, -, e, h⟩ := hS
  refine e.trans (sUnion_eq_empty.2 fun A hA => ?_)
  obtain ⟨x, y, hA', hx, -⟩ := h A hA
  exact (hB.subset ((S.mem_curve_of_norm_eq_one hx).1 (e.symm.subset ⟨A, hA, hA'.left_mem⟩))).elim

namespace DiskCob3l

variable {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] (F : DiskCob3l B ⥤ 𝒟) [F.Additive]

/-- The smoothing has at most one circle: it is empty, or the boundary of a disc. -/
def HasAtMostOneCircle (S : DiskCob3 B) : Prop :=
  S.curve = ∅ ∨ ∃ S₀ D, S₀.curve = ∅ ∧ DiskCob3.AddsDisc S₀ S D

/-- **Reduction to smoothings with at most one circle**: an additive functor on `Cob³/l(∅)` that is
bijective on the morphisms between smoothings with at most one circle is bijective on the morphisms
between any two smoothings. -/
theorem bijective_map_of_hasAtMostOneCircle (hB : B = ∅)
    (h : ∀ S T : DiskCob3 B, HasAtMostOneCircle S → HasAtMostOneCircle T →
      Function.Bijective (F.map : ((proj B).obj S ⟶ (proj B).obj T) → _)) (S T : DiskCob3 B) :
    Function.Bijective (F.map : ((proj B).obj S ⟶ (proj B).obj T) → _) := by
  have key : ∀ T, HasAtMostOneCircle T → ∀ S,
      Function.Bijective (F.map : ((proj B).obj S ⟶ (proj B).obj T) → _) := fun T hT S => by
    induction S using DiskCob3.induction_circles with
    | h0 S hS => exact h S T (.inl (hS.curve_eq_empty hB)) hT
    | @h1 S S' D hS ih =>
      rcases S.curve.eq_empty_or_nonempty with h0 | h0
      · exact h S' T (.inr ⟨S, D, h0, hS⟩) hT
      · obtain ⟨f, g, e⟩ := hS.id_eq_add h0
        exact F.bijective_map_of_id_eq_add_left e ih
  induction T using DiskCob3.induction_circles with
  | h0 T hT => exact key T (.inl (hT.curve_eq_empty hB)) S
  | @h1 T T' D hT ih =>
    rcases T.curve.eq_empty_or_nonempty with h0 | h0
    · exact key T' (.inr ⟨T, D, h0, hT⟩) S
    · obtain ⟨f, g, e⟩ := hT.id_eq_add h0
      exact F.bijective_map_of_id_eq_add_right e ih

end DiskCob3l

end BarNatan
