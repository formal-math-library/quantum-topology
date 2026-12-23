/-
The complement of the trivial string link is the punctured disc times the interval.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.LinkHomotopy.Plane.Motion

/-!
# The complement of the trivial string link

The complement of a string link on `n` strings is a cobordism from the disc with `n` holes to
itself.  For the vertical strings it is the cylinder over the disc with `n` punctures, so its bottom
face is a homotopy equivalence and its group is free on the `n` meridians in that face.

## Main results

* `Checks.StringComplement.complement_trivial`: the complement of the vertical strings.
* `Checks.StringComplement.exists_homotopyEquiv_bottom`: the inclusion of the bottom face.
* `Checks.StringComplement.bijective_meridians`: the group is free on the meridians.
-/

open DiscStringLink Set unitInterval

namespace Checks.StringComplement

variable {n : ℕ} (p : Fin n ↪ openDisc)

/-- The complement of the vertical strings is the punctured disc times the interval. -/
theorem complement_trivial :
    complement (trivial p).curve = puncturedDisc (centres p) ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨z, s⟩
  refine ⟨fun h => ⟨⟨h.1.1, ?_⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, fun hz => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact h.2 (mem_iUnion.2 ⟨i, s, h.1.2, rfl⟩)
  · obtain ⟨i, r, -, e⟩ := mem_iUnion.1 hz
    exact h.1.2 ⟨i, congrArg Prod.fst e⟩

/-- The inclusion of the bottom face is a homotopy equivalence. -/
theorem exists_homotopyEquiv_bottom :
    ∃ e : ContinuousMap.HomotopyEquiv (puncturedDisc (centres p)) (complement (trivial p).curve),
      ∀ z, (e z : ℂ × ℝ) = ((z : ℂ), 0) := by
  have hS : ∀ z ∈ puncturedDisc (centres p), ∀ s : I,
      (z, (s : ℝ)) ∈ complement (trivial p).curve := fun z hz s => by
    rw [complement_trivial]
    exact ⟨hz, s.2⟩
  have hC : ∀ x : complement (trivial p).curve,
      (x : ℂ × ℝ).1 ∈ puncturedDisc (centres p) ∧ (x : ℂ × ℝ).2 ∈ Icc (0 : ℝ) 1 := fun x =>
    (complement_trivial p).subset x.2
  let f : C(puncturedDisc (centres p), complement (trivial p).curve) :=
    ⟨fun z => ⟨((z : ℂ), 0), hS z z.2 0⟩, by fun_prop⟩
  let g : C(complement (trivial p).curve, puncturedDisc (centres p)) :=
    ⟨fun x => ⟨(x : ℂ × ℝ).1, (hC x).1⟩, by fun_prop⟩
  refine ⟨⟨f, g, ⟨ContinuousMap.Homotopy.refl _⟩, ⟨⟨⟨fun x => ⟨((x.2 : ℂ × ℝ).1,
    (x.1 : ℝ) * (x.2 : ℂ × ℝ).2), hS _ (hC x.2).1 (x.1 * ⟨_, (hC x.2).2⟩)⟩, by fun_prop⟩,
    fun x => ?_, fun x => ?_⟩⟩⟩, fun z => rfl⟩
  · simp [f, g]
  · simp

/-- The group of the vertical strings is free on the meridians in the bottom face. -/
theorem bijective_meridians {b : puncturedDisc (centres p)} {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem (centres p) b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc (centres p)) b)ᵐᵒᵖ}
    (he : IsMeridianHom a e) (ι : C(puncturedDisc (centres p), complement (trivial p).curve))
    (hι : ∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0)) :
    Function.Bijective ((FundamentalGroup.map ι b).op.comp e) := by
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_bottom p
  obtain rfl : ι = E.toFun := ContinuousMap.ext fun z => Subtype.ext ((hι z).trans (hE z).symm)
  have h : ⇑(FundamentalGroup.map E.toFun b) = FundamentalGroup.mulEquivOfHomotopyEquiv E b :=
    funext fun g => Quotient.inductionOn g fun _ => rfl
  have h' : Function.Bijective (FundamentalGroup.map E.toFun b) :=
    h ▸ (FundamentalGroup.mulEquivOfHomotopyEquiv E b).bijective
  exact ((MulOpposite.opEquiv.bijective.comp h').comp MulOpposite.opEquiv.symm.bijective).comp
    (LinkHomotopy.Plane.bijective_of_isMeridianHom ha he)

end Checks.StringComplement
