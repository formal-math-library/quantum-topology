/-
The edges at a cusp over a boundary point.
-/
import Canon.Lemmas.FareySet.LiftedCusp
import Canon.Lemmas.FareySet.PunctureLoop

/-!
# Cusps over boundary points

A cusp whose stabiliser is trivial has finitely many edges of each lifted triangulation, so the
first and the last of them have cusps on one side only: they lie over boundary edges.

* `FareySet.IdealTriangulation.exists_not_isInnerEdge`.
* `FareySet.IdealTriangulation.isPunctureCusp_iff`.
-/

open Set

namespace FareySet.IdealTriangulation

variable {S E G C ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} (T : IdealTriangulation G p cusp ι)

/-- A cusp that only the identity fixes is an end of a lift of an edge that is not inner. -/
theorem exists_not_isInnerEdge {c : C} (hc : ¬ IsPunctureCusp G c) :
    ∃ x i, T.label s(c, x) = some i ∧ ¬ T.IsInnerEdge i := by
  have := T.isFareyAction
  by_contra h
  push Not at h
  obtain ⟨n, T₀, π, hlab, hrot, hsurj, heq, -⟩ := T.exists_surface
  -- the corners at `c` are finitely many
  let K : Set (C × C) := {q | IsCorner T.label c q.1 q.2}
  have hK : K.Finite := by
    refine Finite.of_finite_image (f := fun q => π (c, q.1, q.2)) (toFinite _) ?_
    intro q hq q' hq' e
    obtain ⟨g, hg⟩ := (heq _ _ _ _ _ _ hq hq').1 e
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk.injEq, Prod.mk.injEq] at hg
    have hg1 : g = 1 := by_contra fun hne => hc ⟨g, hne, hg.1⟩
    rw [hg1, one_smul, one_smul, one_smul] at hg
    exact Prod.ext hg.2.1 hg.2.2
  obtain ⟨v, x, y, hv, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three c
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw c
  have hne : (Prod.fst '' K).Nonempty := by
    rcases e with rfl | rfl | rfl
    exacts [⟨_, (x, y), hv, rfl⟩, ⟨_, (y, v), hv.rotate, rfl⟩, ⟨_, (v, x), hv.rotate.rotate, rfl⟩]
  obtain ⟨M₀, hM₀, hmax⟩ := exists_max_image _ id (hK.image _) hne
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hM₀
  have hab' : IsCorner T.label c a b := hab
  obtain ⟨hs, -, -, hbc⟩ := hab'
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hbc
  -- the last side has a cusp beyond it
  have hi' : T.label s(c, b) = some i := by rw [Sym2.eq_swap]; exact hi
  obtain ⟨d, hd⟩ := h b i hi' b c hi
  obtain ⟨z, hz, hbz, hzc⟩ := T.exists_face (show T.IsEdge s(b, c) from hbc) hd
  have hb : IsCorner T.label c b z := ⟨sbtw_cyclic_right hz, by rw [hi']; rfl, hbz, hzc⟩
  have hle := hmax b ⟨(b, z), hb, rfl⟩
  simp only [id] at hle
  have := hbot a
  have := hbot b
  simp only [hL] at hs
  grind

/-- **A cusp lies over a puncture exactly when all the edges at it are inner.** -/
theorem isPunctureCusp_iff {c : C} :
    IsPunctureCusp G c ↔ ∀ x i, T.label s(c, x) = some i → T.IsInnerEdge i := by
  have := T.isFareyAction
  refine ⟨fun h x i hi => (T.isInnerPair_iff hi).1 (h.isInnerPair (T.isEdge_of_label_eq_some hi).ne),
    fun h => by_contra fun hc => ?_⟩
  obtain ⟨x, i, hi, hni⟩ := T.exists_not_isInnerEdge hc
  exact hni (h x i hi)

end FareySet.IdealTriangulation
