/-
Reading unoriented bordisms backwards, and bending their ends: equivalence and gluing.
-/
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Gluing
import Canon.Lemmas.Bordism.Unoriented.GluingSwap

/-!
# Unoriented bordisms read backwards

Reading a collared bordism backwards, by exchanging its two collars, respects the equivalence of
bordisms and exchanges the two factors of a gluing, so it induces a contravariant involution of
the unoriented bordism category which is the identity on objects.  (For oriented bordisms the
same operation also reverses the orientation, `BordismB.reverse`.)

## Main results

* `BordismB.Equiv.mate`: equivalent bordisms have equivalent mates.
* `BordismB.IsGluing.mate`: a gluing of `W₁` and `W₂` is, read backwards, a gluing of `W₂.mate`
  and `W₁.mate`.
* `BordismB.Equiv.bendOut`, `BordismB.Equiv.bendIn`: equivalent bordisms stay equivalent when an
  end is bent to the other side.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedManifold m}

/-- Equivalent bordisms have equivalent mates: the same diffeomorphism serves. -/
theorem Equiv.mate {W W' : BordismB M N} (h : W.Equiv W') : W.mate.Equiv W'.mate := by
  obtain ⟨ψ, hin, hout⟩ := h
  exact ⟨ψ, hout, hin⟩

/-- A gluing of `W₁` and `W₂` along `N`, read backwards, is a gluing of the mates in the
opposite order, by the same two maps. -/
theorem IsGluing.mate {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.mate W₁.mate X.mate j₂ j₁ :=
  IsGluing.mk (W₁ := W₂.mate) (W₂ := W₁.mate) (X := X.mate)
    h.continuous_right h.continuous_left h.injective_right h.injective_left
    ((Set.union_comm _ _).trans h.range_union) h.eq_iff_swap
    (fun w hw => h.isLocalDiffeomorphAt_right w hw)
    (fun w hw => h.isLocalDiffeomorphAt_left w hw)
    h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar h.exists_inCollar

/-- Equivalent bordisms stay equivalent when their outgoing ends are bent to the incoming side:
the same diffeomorphism serves. -/
theorem Equiv.bendOut {W W' : BordismB M N} (h : W.Equiv W') : W.bendOut.Equiv W'.bendOut := by
  obtain ⟨ψ, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ := h
  refine ⟨ψ, ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩
  rintro ⟨t, y | x⟩ hp
  · exact hout (t, y) (lt_of_lt_of_le hp (min_le_right _ _))
  · exact hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _))

/-- Equivalent bordisms stay equivalent when their incoming ends are bent to the outgoing side:
the same diffeomorphism serves. -/
theorem Equiv.bendIn {W W' : BordismB M N} (h : W.Equiv W') : W.bendIn.Equiv W'.bendIn := by
  obtain ⟨ψ, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ := h
  refine ⟨ψ, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩⟩
  rintro ⟨t, y | x⟩ hp
  · exact hout (t, y) (lt_of_lt_of_le hp (min_le_right _ _))
  · exact hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _))

end BordismB

end

end Unoriented
