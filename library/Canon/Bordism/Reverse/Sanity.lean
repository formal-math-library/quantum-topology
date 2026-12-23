/-
Tests for the orientation reversal of closed oriented manifolds and of bordisms.
-/
import Canon.Bordism.Reverse
import Canon.Bordism.Circle
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Glue
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.GluingSwap
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Tests for `Canon.Bordism.Reverse`

Closed oriented manifolds: the reverse of the positive point is the negative point; the identity
map from a manifold to its reverse reverses orientation, and does not preserve it when the
manifold is nonempty; a manifold equals its reverse only when it is empty; reversal is an
involution and commutes with the disjoint union; complex conjugation is an orientation-preserving
map from the circle to its reverse; in the boundary of a bordism the incoming end appears
reversed and the outgoing end as it is.

Bordisms: the reversed interval has its incoming end at the end point `1` and its outgoing end
at the end point `0`, so neither of its collars is the collar of the interval with the same
role, and the flip of the segment makes it equivalent to the interval; the two ends of a bordism
exchange their roles; the identity map to the reverse reverses orientation, and the reversed
interval does not have the orientation of the interval; reversal is an involution, respects the
equivalence of bordisms, is contravariant for gluing and commutes with the disjoint union; a
bordism and its reverse glue to the double.
-/

namespace BordismB.ReverseSanity

open scoped Manifold ContDiff Topology
open Set Function

variable {m : ℕ}

/-! ### Closed oriented manifolds -/

/-- The reverse of the positive point is the negative point. -/
theorem reverse_point : point.reverse = negPoint :=
  rfl

/-- Reversal does not change the underlying manifold: the identity is a diffeomorphism from
`M` to its reverse, and it reverses orientation. -/
theorem reverses_id (M : ClosedOrientedManifold m) :
    M.orientation.Reverses M.reverse.orientation (id : M.carrier → M.carrier) :=
  Manifold.Orientation.reverses_neg_iff.2
    ((Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun x =>
      Manifold.Orientation.preservesAt_id _ x)

/-- The identity of a nonempty manifold does not preserve orientation from `M` to its reverse. -/
theorem not_preserves_id (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    ¬ M.orientation.Preserves M.reverse.orientation (id : M.carrier → M.carrier) := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  intro h
  exact (h x).not_neg (reverses_id M x)

/-- A nonempty closed oriented manifold differs from its reverse. -/
theorem reverse_ne_self (M : ClosedOrientedManifold m) [Nonempty M.carrier] : M.reverse ≠ M := by
  intro h
  have h1 : ∀ N : ClosedOrientedManifold m, N = M →
      ∀ o : Manifold.Orientation (𝓡 m) M.carrier, HEq N.orientation o →
        M.orientation.Preserves o (id : M.carrier → M.carrier) := by
    rintro N rfl o ho
    cases eq_of_heq ho
    exact (Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun x =>
      Manifold.Orientation.preservesAt_id _ x
  exact not_preserves_id M (h1 M.reverse h M.reverse.orientation HEq.rfl)

/-- A closed oriented manifold is equal to its reverse only when it is empty. -/
theorem reverse_eq_self_iff (M : ClosedOrientedManifold m) :
    M.reverse = M ↔ IsEmpty M.carrier := by
  refine ⟨fun h => not_nonempty_iff.1 fun hM => reverse_ne_self M h, fun h => ?_⟩
  cases M
  dsimp only [ClosedOrientedManifold.reverse]
  congr 1
  exact Manifold.Orientation.ext fun x => isEmptyElim x

/-- The empty manifold is its own reverse. -/
theorem reverse_empty :
    (ClosedOrientedManifold.empty m).reverse = ClosedOrientedManifold.empty m :=
  (reverse_eq_self_iff _).2 inferInstance

/-- Reversing twice gives the manifold back. -/
theorem reverse_reverse (M : ClosedOrientedManifold m) : M.reverse.reverse = M := by
  cases M
  dsimp only [ClosedOrientedManifold.reverse]
  congr 1
  exact Manifold.Orientation.neg_neg _

/-- The reverse of the negative point is the positive point. -/
theorem reverse_negPoint : negPoint.reverse = point :=
  reverse_reverse point

/-- Reversal commutes with the disjoint union. -/
theorem reverse_sum (M N : ClosedOrientedManifold m) :
    (M.sum N).reverse = M.reverse.sum N.reverse := by
  dsimp only [ClosedOrientedManifold.reverse, ClosedOrientedManifold.sum]
  congr 1
  exact Manifold.Orientation.neg_sum _ _

/-- The circle has an orientation-reversing diffeomorphism: complex conjugation preserves
orientation from the circle to its reverse. -/
theorem preserves_circle_reverse_inv :
    circle.orientation.Preserves circle.reverse.orientation
      (show Circle → Circle from fun z => z⁻¹) :=
  Surface.reverses_circleOrientation_inv

/-- In a bordism from `M` to `N`, the incoming end appears in the boundary with the opposite
orientation: the in-collar, which preserves the product orientation of the half-line and `M`,
reverses the product orientation of the half-line and the reverse of `M`. -/
theorem reverses_inCollar_reverse {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    (BordismB.halfLine.prod M.reverse.orientation).Reverses W.orientation W.inCollar := by
  have h : BordismB.halfLine.prod M.reverse.orientation =
      -(BordismB.halfLine.prod M.orientation) := Manifold.Orientation.prod_neg _ _
  rw [h]
  exact Manifold.Orientation.neg_reverses_iff.2 W.preserves_inCollar

/-- In a bordism from `M` to `N`, the outgoing end appears in the boundary with its own
orientation: the out-collar preserves the product orientation of the half-line and the reverse
of `N`. -/
theorem preserves_outCollar_reverse {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    (BordismB.halfLine.prod N.reverse.orientation).Preserves W.orientation W.outCollar := by
  have h : BordismB.halfLine.prod N.reverse.orientation =
      -(BordismB.halfLine.prod N.orientation) := Manifold.Orientation.prod_neg _ _
  rw [h]
  exact Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar

/-! ### Bordisms -/

variable {M N P M' N' : ClosedOrientedManifold m}

/-- The incoming collar of the reversed interval is the collar of the end point `1`: the point
with half-line coordinate `t` goes to `1 - t / (1 + 2 t)`. -/
theorem coe_reverse_interval_inCollar (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.reverse.inCollar p) : ℝ) =
      1 - Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  coe_interval_outCollar p

/-- The outgoing collar of the reversed interval is the collar of the end point `0`: the point
with half-line coordinate `t` goes to `t / (1 + 2 t)`. -/
theorem coe_reverse_interval_outCollar (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.reverse.outCollar p) : ℝ) =
      Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  coe_interval_inCollar p

/-- The incoming collar of the reversed interval is not the incoming collar of the interval: at
the boundary the first has the value `1` and the second the value `0`. -/
theorem reverse_interval_inCollar_ne : interval.reverse.inCollar ≠ interval.inCollar := by
  intro h
  have h0 := congrArg (fun c : EuclideanHalfSpace 1 × point.carrier → Set.Icc (0 : ℝ) 1 =>
    ((c (Manifold.halfLineMk 0, (0 : EuclideanSpace ℝ (Fin 0))) : Set.Icc (0 : ℝ) 1) : ℝ)) h
  simp only [coe_reverse_interval_inCollar, coe_interval_inCollar] at h0
  norm_num at h0

/-- The outgoing collar of the reversed interval is not the outgoing collar of the interval: at
the boundary the first has the value `0` and the second the value `1`. -/
theorem reverse_interval_outCollar_ne : interval.reverse.outCollar ≠ interval.outCollar := by
  intro h
  have h0 := congrArg (fun c : EuclideanHalfSpace 1 × point.carrier → Set.Icc (0 : ℝ) 1 =>
    ((c (Manifold.halfLineMk 0, (0 : EuclideanSpace ℝ (Fin 0))) : Set.Icc (0 : ℝ) 1) : ℝ)) h
  simp only [coe_reverse_interval_outCollar, coe_interval_outCollar] at h0
  norm_num at h0

/-- The reversed interval is equivalent to the interval: the flip `s ↦ 1 - s` exchanges the two
end points with their collars, and it reverses the standard orientation of the segment. -/
theorem reverse_interval_equiv : interval.reverse.Equiv interval :=
  ⟨intervalFlip, Manifold.Orientation.neg_preserves_iff.2 reverses_intervalFlip,
    ⟨1, one_pos, fun p _ => intervalFlip_outCollar p⟩,
    ⟨1, one_pos, fun p _ => intervalFlip_inCollar p⟩⟩

/-- The incoming boundary of the reverse is the outgoing boundary of the bordism. -/
theorem image_reverse_inCollar (W : BordismB M N) :
    W.reverse.inCollar '' {p | p.1.1 0 = 0} = W.outCollar '' {p | p.1.1 0 = 0} :=
  rfl

/-- The outgoing boundary of the reverse is the incoming boundary of the bordism. -/
theorem image_reverse_outCollar (W : BordismB M N) :
    W.reverse.outCollar '' {p | p.1.1 0 = 0} = W.inCollar '' {p | p.1.1 0 = 0} :=
  rfl

/-- The identity is a diffeomorphism from a bordism to its reverse which reverses
orientation. -/
theorem reverses_id_bordism (W : BordismB M N) :
    W.orientation.Reverses W.reverse.orientation (id : W.carrier → W.carrier) :=
  Manifold.Orientation.reverses_neg_iff.2
    ((Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun x =>
      Manifold.Orientation.preservesAt_id _ x)

/-- On a nonempty bordism the identity does not preserve orientation from the bordism to its
reverse. -/
theorem not_preserves_id_bordism (W : BordismB M N) [Nonempty W.carrier] :
    ¬ W.orientation.Preserves W.reverse.orientation (id : W.carrier → W.carrier) := by
  obtain ⟨x⟩ := ‹Nonempty W.carrier›
  intro h
  exact (h x).not_neg (reverses_id_bordism W x)

/-- The reversed interval does not have the orientation of the interval. -/
theorem reverse_interval_orientation_ne :
    interval.reverse.orientation ≠ interval.orientation := by
  intro h
  have : Nonempty interval.carrier := ⟨(show Set.Icc (0 : ℝ) 1 from ⟨0, by simp⟩)⟩
  refine not_preserves_id_bordism interval ?_
  rw [h]
  exact (Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun x =>
    Manifold.Orientation.preservesAt_id _ x

/-- Reversing a bordism twice gives it back. -/
theorem reverse_reverse_bordism (W : BordismB M N) : W.reverse.reverse = W := by
  cases W
  dsimp only [reverse]
  congr 1
  exact Manifold.Orientation.neg_neg _

/-- Equivalent bordisms have equivalent reverses, by the same diffeomorphism. -/
theorem equiv_reverse {W W' : BordismB M N} (h : W.Equiv W') : W.reverse.Equiv W'.reverse := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 hψ, hout, hin⟩

/-- Reversal respects the equivalence of bordisms, so it is defined on bordism classes, and it
is injective there. -/
theorem reverse_equiv_reverse_iff (W W' : BordismB M N) :
    W.reverse.Equiv W'.reverse ↔ W.Equiv W' := by
  refine ⟨fun h => ?_, equiv_reverse⟩
  have h' := equiv_reverse h
  rwa [reverse_reverse_bordism, reverse_reverse_bordism] at h'

/-- Reversal is contravariant for gluing: a gluing of `W₁` and `W₂`, reversed, is a gluing of
the reverse of `W₂` and the reverse of `W₁`, by the same two maps. -/
theorem isGluing_reverse {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.reverse W₁.reverse X.reverse j₂ j₁ :=
  IsGluing.mk (W₁ := W₂.reverse) (W₂ := W₁.reverse) (X := X.reverse)
    h.continuous_right h.continuous_left h.injective_right h.injective_left
    ((Set.union_comm _ _).trans h.range_union) h.eq_iff_swap
    (fun w hw => h.isLocalDiffeomorphAt_right w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_right w hw))
    (fun w hw => h.isLocalDiffeomorphAt_left w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_left w hw))
    h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar h.exists_inCollar

/-- The double of a bordism: a bordism `W` from `M` to `N` and its reverse are composable, and
have a gluing along `N`, a bordism from `M` to `M`; for `M` empty it is a closed manifold. -/
theorem exists_isGluing_reverse (W : BordismB M N) :
    ∃ (X : BordismB M M) (j₁ : W.carrier → X.carrier) (j₂ : W.reverse.carrier → X.carrier),
      IsGluing W W.reverse X j₁ j₂ :=
  exists_isGluing W W.reverse

/-- Reversal commutes with the disjoint union of bordisms. -/
theorem reverse_sum_bordism (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').reverse = W.reverse.sum W'.reverse := by
  dsimp only [reverse, sum]
  congr 1
  exact Manifold.Orientation.neg_sum _ _

end BordismB.ReverseSanity
