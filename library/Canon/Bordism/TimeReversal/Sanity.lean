/-
Tests for the time-reversal of an oriented bordism.
-/
import Canon.Bordism.TimeReversal
import Canon.Bordism.Category
import Canon.Bordism.Cylinder
import Canon.Bordism.OneDim.Duality
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Tests for `BordismB.timeReversal`

What the time-reversal is: the same oriented manifold, with the two ends in exchanged roles;
applied twice it gives back the same oriented manifold with the same two collars.  The
orientation which an end carries is reversed: the collar of the new incoming end preserves
orientation for the reversed end and at no point for the end as it was.

Examples: the time-reversal of the cylinder over `M` is the cylinder over `M` with the opposite
orientation; in dimension one, the interval read from the positive point to the positive point
becomes the interval read from the negative point to the negative point.

Properties: equivalent bordisms have equivalent time-reversals; the time-reversal of a gluing
is the gluing of the time-reversals in the opposite order, so that on classes of bordisms it is
a contravariant operation which sends identities to identities; it commutes with the reversal
of the orientation of the bordism.

What it is not: the time-reversal keeps the orientation of the bordism, while the reversal of
the orientation changes it at every point.
-/

namespace BordismB.TimeReversalSanity

open scoped Manifold ContDiff
open Set

/-! ### The same oriented manifold, the ends in exchanged roles -/

/-- The time-reversal has the orientation of the bordism it comes from. -/
theorem timeReversal_orientation {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    W.timeReversal.orientation = W.orientation :=
  rfl

/-- The incoming end of the time-reversal is the outgoing end of the bordism, with its collar. -/
theorem timeReversal_inCollar {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    W.timeReversal.inCollar = W.outCollar :=
  rfl

/-- The outgoing end of the time-reversal is the incoming end of the bordism, with its
collar. -/
theorem timeReversal_outCollar {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    W.timeReversal.outCollar = W.inCollar :=
  rfl

/-- Reversing the arrow of time twice gives back the same oriented manifold with the same
incoming and outgoing collars. -/
theorem timeReversal_timeReversal {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    W.timeReversal.timeReversal.orientation = W.orientation ∧
      W.timeReversal.timeReversal.inCollar = W.inCollar ∧
      W.timeReversal.timeReversal.outCollar = W.outCollar :=
  ⟨rfl, rfl, rfl⟩

/-- The ends of the time-reversal of the time-reversal are the ends of the bordism: reversing
the orientation of a closed manifold twice gives it back. -/
theorem reverse_reverse_ends {m : ℕ} (M N : ClosedOrientedManifold m) :
    BordismB M.reverse.reverse N.reverse.reverse = BordismB M N := by
  rw [ClosedOrientedManifold.reverse_reverse, ClosedOrientedManifold.reverse_reverse]

/-! ### The induced orientation of the ends is reversed -/

/-- The end `N`, outgoing in `W`, is incoming in the time-reversal with the opposite
orientation: its collar preserves orientation for the reversed orientation of `N`. -/
theorem preserves_timeReversal_inCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    (BordismB.halfLine.prod (-N.orientation)).Preserves W.orientation W.timeReversal.inCollar :=
  W.timeReversal.preserves_inCollar

/-- The collar of the new incoming end preserves orientation at no point for the orientation
which `N` had as the outgoing end of `W`: the induced orientation is really the opposite one. -/
theorem not_preservesAt_timeReversal_inCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) (q : EuclideanHalfSpace 1 × N.carrier) :
    ¬ (BordismB.halfLine.prod N.orientation).PreservesAt W.timeReversal.orientation
      W.timeReversal.inCollar q := by
  intro h
  exact h.not_neg (W.reverses_outCollar q)

/-- The end `M`, incoming in `W`, is outgoing in the time-reversal with the opposite
orientation: its collar reverses orientation for the reversed orientation of `M`. -/
theorem reverses_timeReversal_outCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    (BordismB.halfLine.prod (-M.orientation)).Reverses W.orientation W.timeReversal.outCollar :=
  W.timeReversal.reverses_outCollar

/-- The collar of the new outgoing end reverses orientation at no point for the orientation
which `M` had as the incoming end of `W`. -/
theorem not_preservesAt_neg_timeReversal_outCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) (q : EuclideanHalfSpace 1 × M.carrier) :
    ¬ (BordismB.halfLine.prod M.orientation).PreservesAt (-W.timeReversal.orientation)
      W.timeReversal.outCollar q :=
  (W.preserves_inCollar q).not_neg

/-! ### Examples -/

/-- The time-reversal of the cylinder over `M` is, up to equivalence, the cylinder over `M` with
the opposite orientation. -/
theorem timeReversal_cylinder_equiv {m : ℕ} (M : ClosedOrientedManifold m) :
    (cylinder M).timeReversal.Equiv (cylinder M.reverse) :=
  mate_cylinder_equiv M

/-- **The oriented interval.**  The interval read from the positive point to the positive point,
with the arrow of time reversed, is the interval read from the negative point to the negative
point. -/
theorem timeReversal_cylinder_positivePoint_equiv :
    (cylinder positivePoint).timeReversal.Equiv (cylinder negativePoint) :=
  mate_cylinder_equiv positivePoint

/-- On classes of bordisms, the time-reversal of the identity of `M` is the identity of `M` with
the opposite orientation. -/
theorem mk_timeReversal_cylinder {m : ℕ} (M : ClosedOrientedManifold m) :
    Hom.mk (cylinder M).timeReversal = Hom.id M.reverse :=
  Hom.mk_eq_mk (mate_cylinder_equiv M)

/-! ### Equivalence and gluing -/

/-- Equivalent bordisms have equivalent time-reversals: the same diffeomorphism serves. -/
theorem timeReversal_equiv {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    (h : W.Equiv W') : W.timeReversal.Equiv W'.timeReversal := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨ψ, hψ, hout, hin⟩

/-- The time-reversal of a gluing of `W₁` and `W₂` is a gluing of the time-reversals in the
opposite order, by the same two maps. -/
theorem isGluing_timeReversal {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.timeReversal W₁.timeReversal X.timeReversal j₂ j₁ :=
  IsGluing.mk (W₁ := W₂.timeReversal) (W₂ := W₁.timeReversal) (X := X.timeReversal)
    h.continuous_right h.continuous_left h.injective_right h.injective_left
    ((Set.union_comm _ _).trans h.range_union) h.eq_iff_swap
    (fun w hw => h.isLocalDiffeomorphAt_right w hw)
    (fun w hw => h.preservesAt_right w hw)
    (fun w hw => h.isLocalDiffeomorphAt_left w hw)
    (fun w hw => h.preservesAt_left w hw)
    h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar h.exists_inCollar

/-- **The time-reversal is contravariant.**  If the class of `X` is the composite of the classes
of `W₁` and `W₂`, the class of the time-reversal of `X` is the composite of the classes of the
time-reversals of `W₂` and `W₁`. -/
theorem mk_timeReversal_comp {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P}
    (h : (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X) :
    (Hom.mk W₂.timeReversal).comp (Hom.mk W₁.timeReversal) = Hom.mk X.timeReversal := by
  obtain ⟨j₁, j₂, hj⟩ := Hom.mk_comp_mk_eq_mk_iff.1 h
  exact Hom.mk_comp_mk_eq_of_isGluing (isGluing_timeReversal hj)

/-! ### Time-reversal and reversal of the orientation -/

/-- The time-reversal commutes with the reversal of the orientation of the bordism: both
composites are the bordism with the opposite orientation and the same arrow of time, from `M`
with the opposite orientation to `N` with the opposite orientation. -/
theorem timeReversal_reverse {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    W.timeReversal.reverse = W.reverse.timeReversal :=
  rfl

/-- The time-reversal is not the reversal of the orientation: at every point of the bordism the
two orientations differ. -/
theorem timeReversal_orientation_ne_reverse_orientation {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) (x : W.carrier) :
    W.timeReversal.orientation.toFun x ≠ W.reverse.orientation.toFun x := by
  intro h
  have h1 : W.orientation.toFun x = -W.orientation.toFun x := h
  exact (Module.Ray.ne_neg_self (W.orientation.toFun x)) h1

end BordismB.TimeReversalSanity
