import Canon.Lemmas.CobordismSingularities.Structured.LinkValues

/-!
# The strata of structured bordisms and of links are compact over compact sets

A stratum of a bordism with corners is the part in the orthant of a double that is proper over its
box.  So its points over a compact part of the box form a compact set; for the links of a datum,
which are such strata over the box of a link, this says that every stratum of every fibre is
compact.

## Main results

* `StructuredShape.Tuple.isCompact_strataPoints`: the points of a stratum over a compact part of
  the box form a compact set.
* `StructuredSingularityDatum.isCompact_linkPoints`: every stratum of the fibre at a label has
  compact points.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {n k : ℕ}

/-- A tuple is compact over every compact part of its box, stratum by stratum. -/
theorem StructuredShape.Tuple.isCompact_strataPoints {X : StructuredShape n k} {m l : ℕ}
    {K : Fin n → ℕ} (p : X.Tuple m K l) (j : Fin (k + 1)) (β : Fin m)
    {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : T ⊆ boxFamily p.intervals) (hTc : IsCompact T) :
    IsCompact {x : TotalInf n l | x.2 ∈ T ∧ ∃ z ∈ p.strata j β, z.1.1 = x} :=
  (p.2.1 j).isCompact_pointsOver β hT hTc

namespace StructuredSingularityDatum

/-- Every stratum of every fibre of a datum has compact points. -/
theorem isCompact_linkPoints (X : StructuredSingularityDatum n k) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (x : (X.bundle i.succ).Base) :
    IsCompact {e : ℕ → ℝ | ∃ z ∈ X.link i j, z.1.2.2.proj = x ∧ z.1.1.1 = e} := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame x
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  convert (((X.isLink i α).1 j).isCompact_pointsOver (0 : Fin 1) (T := {(t, s)})
    (Set.singleton_subset_iff.2 (ht s)) isCompact_singleton).image continuous_fst using 1
  ext e
  constructor
  · rintro ⟨⟨⟨q, b, ⟨x', w⟩⟩, y⟩, hz, hx, rfl⟩
    obtain rfl : x' = α.proj := hx
    refine ⟨(q.1, (t, s)), ⟨rfl, (((q.1, (t, s)), (q.2, linkDirection n i b (α.basis.repr w))), y),
      (X.mem_frameCylinder_iff i j α (ht s) hh q b _ y).2 ?_, rfl⟩, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hz
  · rintro ⟨_, ⟨-, z, ⟨-, -, b, v, -, hl⟩, rfl⟩, rfl⟩
    exact ⟨_, hl, rfl, rfl⟩

end StructuredSingularityDatum

end CobordismSingularities
