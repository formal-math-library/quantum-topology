import Canon.Lemmas.CobordismSingularities.ConeStrata

/-!
# The cone on a link

The closed cone on the link at a label `x` of the greatest codimension `k + 1` is a bordism from
the empty manifold to the link: a `(k + 1)`-morphism with trivial boundary in the first `k`
directions, running in the direction `k`.

In the model the vertex is kept as the stratum of codimension `k + 1`, a point over the height
`1/2` of the first `k + 1` directions, and every other stratum is the link bent along a fixed
curve (`coneRadial s`, `1/2 + coneRise s`), `s ≥ 0`, in the plane of the new radial coordinate
and the time `k`.  For small `s` the time stands still, as the collar at the stratum asks; from
`5/4` on the radial coordinate is `1`, so over `[3/4, 1]` the cone is exactly the link included
among the bordisms with empty top stratum.

## Main definitions

* `CobordismSingularities.SingularityDatum.cone X x`: the cone on the link at `x`.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The strata of the cone: the vertex, labelled `x`, and the strata of the link moved along the
curve. -/
noncomputable def coneGraphs : ∀ j : Fin (k + 2), Fin 1 → Set (X.toShape.Graph j 0) :=
  Fin.lastCases (fun _ => vertexGraph X.length_le (coneIntervals n k) x) fun j _ =>
    bendGraph X.coneDirection (linkGraph k k '' X.link (Fin.last k) x j)

/-- The new top stratum of the cone. -/
theorem coneGraphs_last (β : Fin 1) :
    X.coneGraphs x (Fin.last (k + 1)) β = vertexGraph X.length_le (coneIntervals n k) x := by
  simp [coneGraphs]

/-- The other strata of the cone. -/
theorem coneGraphs_castSucc (j : Fin (k + 1)) (β : Fin 1) :
    X.coneGraphs x j.castSucc β =
      bendGraph X.coneDirection (linkGraph k k '' X.link (Fin.last k) x j) := by
  simp [coneGraphs]
  rfl

/-- The strata of the cone are framed strata with one corner coordinate more than those of the
link. -/
theorem isStratum_coneGraphs (j : Fin (k + 2)) :
    IsStratum (k + 1 - (j : ℕ)) (coneIntervals n k) (X.coneGraphs x j) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have h := isStratum_vertexGraph (L := X.Label (Fin.last (k + 1))) X.length_le
      (coneIntervals n k) x fun d hd q s hqs => by
        rcases coneIntervals_outer (Nat.le_of_lt_succ hd) q s with h | h <;>
          linarith [hqs.1, hqs.2]
    have e : X.coneGraphs x (Fin.last (k + 1)) =
        fun _ => vertexGraph X.length_le (coneIntervals n k) x := funext (X.coneGraphs_last x)
    rw [e, show k + 1 - ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) = 0 by simp]
    exact h
  · rw [show X.coneGraphs x j.castSucc = fun _ =>
        bendGraph X.coneDirection (linkGraph k k '' X.link (Fin.last k) x j) from
          funext (X.coneGraphs_castSucc x j),
      show k + 1 - (j.castSucc : ℕ) = (k - (j : ℕ)) + 1 by simp; omega]
    exact X.isStratum_bendGraph x j

/-- The strata of the cone form a bordism of `X` with the intervals of a cone. -/
theorem isTuple_coneGraphs :
    X.toShape.IsTuple (K := fun d => (morphismIndex n (k + 1) d).len) (m := 1)
      (coneIntervals n k) (X.coneGraphs x) := by
  refine ⟨X.isStratum_coneGraphs x, ⟨fun j β z hz p hp => ?_, fun i j β => ?_⟩, X.isLink, X.length_le⟩
  · revert hp hz z
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro z hz _
      rw [X.coneGraphs_last] at hz
      exact ⟨congrFun hz.1 p, congrFun hz.2.2.2.1 p⟩
    · intro z hz hp
      rw [X.coneGraphs_castSucc] at hz
      obtain ⟨s, -, y, hy, rfl⟩ := hz
      have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := by
        refine ⟨p - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero fun h => hp ?_)).symm⟩
        subst h
        exact Or.inl (by simp; omega)
      exact (X.isTuple_linkObject x).2.1 j 0 y hy p fun h => hp (h.imp
        (fun h => by simp; omega) fun h => ⟨by omega, by
          rw [show p + 1 - (k + 1) + 1 = p - k + 1 by omega]
          exact h.2⟩)
  · revert j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z hz => ?_⟩
      change z ∈ X.coneGraphs x j.castSucc β ↔
        z ∈ X.toShape.coneGraph (Fin.last k) j (X.coneGraphs x (Fin.last (k + 1)) β)
      rw [X.coneGraphs_castSucc, X.coneGraphs_last]
      exact X.mem_bendGraph_iff_top x j hz
    · intro j
      obtain ⟨ε, hc, hpos, hε⟩ := (X.isTuple_linkObject x).2.2 i j 0
      refine ⟨fun q => ε (Function.update q.1 X.coneDirection (7 / 8), q.2),
        hc.comp ((continuous_fst.update _ continuous_const).prodMk continuous_snd).continuousOn
          fun q hq => X.update_mem_box hq,
        fun q hq => hpos _ (X.update_mem_box hq), fun z hz => ?_⟩
      change z ∈ X.coneGraphs x (j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc β ↔
        z ∈ X.toShape.coneGraph i.castSucc j (X.coneGraphs x i.succ.castSucc β)
      rw [X.coneGraphs_castSucc, X.coneGraphs_castSucc]
      exact X.mem_bendGraph_iff_coneGraph x i j hε hz

/-- The closed cone on the link at a label `x` of the greatest codimension `k + 1`, as a cell of
multi-index `(1^(k + 1), 0, …, 0)` of the bordisms of `X`: a bordism from the empty manifold to
the link, with trivial boundary in the first `k` directions.  Its vertex is the
stratum of codimension `k + 1`, a point labelled `x` and thickened by the later directions, and
its other strata are the strata of the link times the half-open segment, the radial direction
being the direction `k` of the link's cylinder.

See more: lurie-classification-tft-cobordism-hypothesis p.97
See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the radial vector is the link's direction k, running from the empty end at small times to the link at large ones; radial coordinate plus time rise is the parameter along the segment, so the frame is the link's; from parameter 5/4 on the cone is the link shifted to radial coordinate 1. -/
noncomputable def cone :
    ((X.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌ :=
  ⟨(coneIntervals n k, X.coneGraphs x), X.isTuple_coneGraphs x⟩

end SingularityDatum

end CobordismSingularities
