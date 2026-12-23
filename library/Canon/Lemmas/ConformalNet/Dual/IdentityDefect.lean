/-
The identity defect of a conformal net is a defect.
-/
import Canon.ConformalNet.Defect
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# The identity defect of a conformal net

Its values are those of the net on bicoloured intervals with the colours forgotten, so each axiom
of a defect is the same axiom of the net, read between oriented segments.

## Main results

* `ConformalNet.Net.IsConformal.isDefect_identity`: the identity defect is a defect.
-/

open VonNeumannAlgebra Set

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BiInterval

variable {I J : BiInterval} {K : Interval}

/-- The passage to the oriented segment maps the interval onto it. -/
theorem image_sign_carrier (I : BiInterval) :
    (fun x => I.sign * x) '' I.toInterval.carrier = I.oriented.carrier := by
  ext y
  refine ⟨?_, fun hy => ⟨I.sign * y, sign_mul_mem_of_oriented hy, I.sign_mul_sign_mul y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact sign_mul_mem_oriented hx

/-- The image of a subinterval read in the oriented segment. -/
theorem range_toOriented_comp (g : Interval.Emb K I.toInterval) :
    (I.toOriented.comp g).range = (fun x => I.sign * x) '' g.range := by
  rw [Interval.Emb.range, Interval.Emb.range, ← range_comp]
  rfl

/-- The image of an embedding read between oriented segments. -/
theorem Emb.range_oriented (f : Emb I J) :
    f.oriented.range = (fun x => J.sign * x) '' f.toEmb.range := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨I.ofOriented t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨I.toOriented u, ?_⟩
    show J.sign * (f.toFun ((I.ofOriented.comp I.toOriented) u) : ℝ) = _
    rw [ofOriented_comp_toOriented]
    rfl

/-- Sets with disjoint interiors keep them when read in the oriented segment. -/
theorem disjoint_interior_sign (I : BiInterval) {s t : Set ℝ}
    (h : Disjoint (interior s) (interior t)) :
    Disjoint (interior ((fun x => I.sign * x) '' s)) (interior ((fun x => I.sign * x) '' t)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ I.sign (left_ne_zero_of_mul_eq_one I.sign_mul_sign)
  show Disjoint (interior (e '' s)) (interior (e '' t))
  rw [← e.image_interior, ← e.image_interior]
  exact (disjoint_image_iff e.injective).2 h

end BiInterval

namespace Net

open BiInterval

/-- A subinterval whose images are negative and one whose images are positive have disjoint
images. -/
theorem disjoint_interior_of_neg_pos {K L : Interval} {J : BiInterval}
    (f : WhiteEmb K J) (g : BlackEmb L J) :
    Disjoint (interior f.toEmb.range) (interior g.toEmb.range) := by
  refine (disjoint_left.2 ?_).mono interior_subset interior_subset
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  exact lt_asymm (f.neg u) (lt_of_lt_of_eq (g.pos v) hv)

/-- **The identity defect of a conformal net is a defect.** -/
theorem IsConformal.isDefect_identity {A : Net} (hA : A.IsConformal) :
    (BicolouredNet.identity A).IsDefect where
  locality_white {_ J _} f g h :=
    hA.locality f.oriented (J.toOriented.comp g.toEmb) <| by
      rw [Emb.range_oriented, range_toOriented_comp]
      exact J.disjoint_interior_sign h
  locality_black {_ J _} f g h :=
    hA.locality f.oriented (J.toOriented.comp g.toEmb) <| by
      rw [Emb.range_oriented, range_toOriented_comp]
      exact J.disjoint_interior_sign h
  locality_white_white {_ _ J} f g h :=
    hA.locality (J.toOriented.comp f.toEmb) (J.toOriented.comp g.toEmb) <| by
      rw [range_toOriented_comp, range_toOriented_comp]
      exact J.disjoint_interior_sign h
  locality_black_black {_ _ J} f g h :=
    hA.locality (J.toOriented.comp f.toEmb) (J.toOriented.comp g.toEmb) <| by
      rw [range_toOriented_comp, range_toOriented_comp]
      exact J.disjoint_interior_sign h
  locality_white_black {_ _ J} f g :=
    hA.locality (J.toOriented.comp f.toEmb) (J.toOriented.comp g.toEmb) <| by
      rw [range_toOriented_comp, range_toOriented_comp]
      exact J.disjoint_interior_sign (disjoint_interior_of_neg_pos f g)
  additivity {_ _ K} f g h :=
    hA.strongAdditivity f.oriented g.oriented <| by
      rw [Emb.range_oriented, Emb.range_oriented, ← image_union, h, image_sign_carrier]
  additivity_white {_ K _} f g h :=
    hA.strongAdditivity f.oriented (K.toOriented.comp g.toEmb) <| by
      rw [Emb.range_oriented, range_toOriented_comp, ← image_union, h, image_sign_carrier]
  additivity_black {_ K _} f g h :=
    hA.strongAdditivity f.oriented (K.toOriented.comp g.toEmb) <| by
      rw [Emb.range_oriented, range_toOriented_comp, ← image_union, h, image_sign_carrier]
  vacuumSectorLo I m h h' hI := by
    obtain ⟨⟨lo, hi, hlt⟩, h₁, h₂, p⟩ := I
    subst hI
    have hm : (m : ℝ) < hi := h'.trans h₂
    have e : (BiInterval.toOriented ⟨⟨lo, hi, hlt⟩, h₁, h₂, true⟩).comp
        (BiInterval.initialWhite ⟨⟨lo, hi, hlt⟩, h₁, h₂, true⟩ h h').toEmb =
        Interval.Emb.incl (I := (⟨lo, hi, hlt⟩ : Interval).initial h) (J := ⟨lo, hi, hlt⟩)
          (le_refl lo) hm.le :=
      Interval.Emb.ext (funext fun t => Subtype.ext (one_mul (t : ℝ)))
    show A.ExtendsToDouble _ (A.map _) _ _
    rw [e]
    exact hA.vacuumSectorLo ⟨lo, hi, hlt⟩ h hm
  vacuumSectorHi I m h h' hI := by
    obtain ⟨⟨lo, hi, hlt⟩, h₁, h₂, p⟩ := I
    subst hI
    have hm : lo < m := h₁.trans h
    have e : (BiInterval.toOriented ⟨⟨lo, hi, hlt⟩, h₁, h₂, true⟩).comp
        (BiInterval.finalBlack ⟨⟨lo, hi, hlt⟩, h₁, h₂, true⟩ h h').toEmb =
        Interval.Emb.incl (I := (⟨lo, hi, hlt⟩ : Interval).final h') (J := ⟨lo, hi, hlt⟩)
          hm.le (le_refl hi) :=
      Interval.Emb.ext (funext fun t => Subtype.ext (one_mul (t : ℝ)))
    show A.ExtendsToDouble _ (A.map _) _ _
    rw [e]
    exact hA.vacuumSectorHi ⟨lo, hi, hlt⟩ h' hm

end Net

end ConformalNet
