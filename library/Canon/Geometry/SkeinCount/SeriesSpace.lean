/-
Formal series in `z` of framed links.
-/
import Canon.Skein.FramedSkeinModule
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Formal series of framed links

Sums `∑_{n ≥ n₀} z^n x_n` in which each `x_n` is a combination of framed oriented links.  The
coefficients are Laurent polynomials in framing variables `a_j`, one for each component of the
three-manifold.

## Main definitions

* `SkeinsOnBranes.FramingRing`: the Laurent polynomials.
* `SkeinsOnBranes.SeriesSpace`: the series, and `SkeinsOnBranes.SeriesSpace.coeff`.
-/

open Skein
open scoped Manifold

noncomputable section

namespace SkeinsOnBranes

/-- The ring `ℤ[a_j^±]` of the framing variables: the Laurent polynomials in one variable `a_j` for
each component of `M`. -/
abbrev FramingRing (M : Type*) [TopologicalSpace M] : Type _ :=
  AddMonoidAlgebra ℤ (ConnectedComponents M →₀ ℤ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ F HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]

/-- The sequences of combinations of framed links which vanish below some index. -/
def seriesSubgroup : AddSubgroup (ℤ → OrientedLinkClass IM M →₀ FramingRing M) where
  carrier := {f | ∃ n₀, ∀ n < n₀, f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨min a b, fun n hn => by
      simp [ha n (lt_of_lt_of_le hn (min_le_left _ _)),
        hb n (lt_of_lt_of_le hn (min_le_right _ _))]⟩
  neg_mem' := by
    rintro f ⟨a, ha⟩
    exact ⟨a, fun n hn => by simp [ha n hn]⟩

/-- The **formal series** `∑_{n ≥ n₀} z^n x_n`, each `x_n` a combination over `ℤ[a_j^±]` of framed
oriented links up to isotopy, with one framing variable `a_j` for each component of `M`: sequences
indexed by `ℤ` which vanish below some index. Up to each degree a series is a finite sum of terms
`z^n x_n`: `SkeinsOnBranes.SeriesSpace.exists_sum_term`.

See more: ekholm-shende-skeins-branes p.40
Convention: integer coefficients, as for integral schemes; declared as a group, on which the Laurent series in z over ℤ[a_j^±] act by multiplication. -/
def SeriesSpace : Type _ :=
  seriesSubgroup IM M
deriving AddCommGroup

variable {IM M} in
/-- The coefficient `x_n` of `z^n`. -/
def SeriesSpace.coeff (f : SeriesSpace IM M) (n : ℤ) : OrientedLinkClass IM M →₀ FramingRing M :=
  Subtype.val (p := (· ∈ seriesSubgroup IM M)) f n

end SkeinsOnBranes
