import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.FareySet.Faces

/-!
# Triangulations of a convex polygon in the plane

The cusps of an ideal triangulation can be drawn as points of the unit circle, and then they are the
vertices of a convex polygon.  Two edges from one vertex are sides of a common face when no edge
from that vertex lies between them.

## Main results

* `FareySet.IdealTriangulation.exists_convexPosition`: the cusps as points of the unit circle.
* `FareySet.IdealTriangulation.isEdge_iff_forall_not_sbtw`: two edges from one cusp with no edge
  between them are sides of a common face, and conversely.
-/

open ComplexConjugate

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The cusps of an ideal triangulation can be drawn as points `z c` of the unit circle in the plane
such that three cusps follow each other in the cyclic order exactly when their points do so
counterclockwise: a negative cross product of the vectors from `z v` to `z x` and from `z v` to
`z y` means that `v`, `y`, `x` are in counterclockwise order. -/
theorem exists_convexPosition (T : IdealTriangulation G p cusp ι) :
    ∃ z : C → ℂ, (∀ c, ‖z c‖ = 1) ∧
      ∀ v x y, (conj (z x - z v) * (z y - z v)).im < 0 ↔ sbtw v y x := by
  obtain ⟨-, θ, -, -, -, -, hθ⟩ := T.exists_disc
  refine ⟨fun c => (θ c).toCircle, fun c => Circle.norm_coe _, fun v x y => ?_⟩
  have hpos : ∀ {a b c : C}, sbtw a b c → 0 < (conj (((θ b).toCircle : ℂ) - (θ a).toCircle) *
      (((θ c).toCircle : ℂ) - (θ a).toCircle)).im := fun h => cross_pos_of_sbtw ((hθ _ _ _).1 h)
  have hswap : ∀ a b : ℂ, (conj a * b).im = -(conj b * a).im := fun a b => by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    rcases eq_or_ne v x with rfl | hvx
    · simp at h
    rcases eq_or_ne v y with rfl | hvy
    · simp at h
    rcases eq_or_ne y x with rfl | hyx
    · linarith [hswap ((θ y).toCircle - (θ v).toCircle) ((θ y).toCircle - (θ v).toCircle)]
    · exact lt_asymm h (hpos ((sbtw_or_sbtw hvy hvx hyx).resolve_left hn))
  · rw [hswap, neg_lt_zero]
    exact hpos h

/-- Two edges from the cusp `v` are sides of a common face exactly when no edge from `v` lies
between them. -/
theorem isEdge_iff_forall_not_sbtw (T : IdealTriangulation G p cusp ι) {v x y : C}
    (h : sbtw v x y) (hx : T.IsEdge s(v, x)) (hy : T.IsEdge s(v, y)) :
    T.IsEdge s(x, y) ↔ ∀ c, T.IsEdge s(v, c) → ¬ (sbtw v x c ∧ sbtw v c y) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hx' := hbot x
  have hy' := hbot y
  constructor
  · rintro hxy c hc ⟨h1, h2⟩
    refine T.not_crosses _ _ hxy hc (crosses_iff.2 (Or.inr ⟨?_, h.cyclic_right⟩))
    have hc' := hbot c
    simp only [hL] at *
    grind
  · intro hn
    obtain ⟨c, hc, hxc, hcv⟩ := T.exists_face (x := x) (y := v) (c := y)
      (by rw [Sym2.eq_swap]; exact hx) h.cyclic_left
    have h1 := hn c (by rw [Sym2.eq_swap]; exact hcv)
    have h2 := T.not_crosses _ _ hxc hy
    rw [crosses_iff] at h2
    have hc' := hbot c
    suffices c = y from this ▸ hxc
    simp only [hL] at *
    grind

end IdealTriangulation

end FareySet
