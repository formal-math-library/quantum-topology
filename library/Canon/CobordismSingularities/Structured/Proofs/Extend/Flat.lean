import Canon.CobordismSingularities.Structured.Proofs.Extend.FiniteLabels
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts

/-!
# Flat bordisms

A bordism is flat of width `W` when all its collars and all its nestings of identifications hold
up to the constant radial coordinate `W`.  The widths used along a deformation are minima over
the labels of the strata, so they are the same over every map of simplices.

## Main definitions

* `CobordismSingularities.Extend.IsFlat W p`: flat of width `W`.
* `CobordismSingularities.Extend.tupleWidth c p`: the least of the widths `c` at the labels.

## Main results

* `CobordismSingularities.Extend.tupleWidth_pos`, `tupleWidth_le`, `tupleWidth_spatial`.
-/

open Set HigherBord

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l l' : ℕ} {X : StructuredShape n k} {K : Fin n → ℕ}

/-- All collars and nestings are exact up to the radial coordinate `W`. -/
structure IsFlat (W : ℝ) (p : X.Tuple m K l) : Prop where
  collared : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    X.IsCollared i j (fun _ => W) (p.strata i.succ β)
      (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i j β)
  nested : ∀ (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m),
    X.IsNested i i' j (fun _ => W) (p.strata i.succ β)
      (p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
      (p.walls (i'.castLE i.isLt.le) j β)

/-- A flat bordism is flat of every smaller width. -/
theorem IsFlat.mono {W W' : ℝ} {p : X.Tuple m K l} (h : IsFlat W p) (hle : W' ≤ W) :
    IsFlat W' p :=
  ⟨fun i j β z hz => h.collared i j β z (lt_of_lt_of_le hz hle),
    fun i i' j β zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 =>
      h.nested i i' j β zS hS eS heS y e' q q' a a' b b' ha (lt_of_lt_of_le ha1 hle) ha'
        (lt_of_lt_of_le ha'1 hle)⟩

/-- The widths at the labels of the strata of positive codimension. -/
def labelWidths (c : ∀ i : Fin k, (X.bundle i.succ).Base → ℝ) (p : X.Tuple m K l) : Set ℝ :=
  ⋃ (i : Fin k) (β : Fin m), c i '' ((fun z : X.Graph i.succ l => z.2.proj) '' p.strata i.succ β)

/-- The least of one and the widths at the labels. -/
def tupleWidth (c : ∀ i : Fin k, (X.bundle i.succ).Base → ℝ) (p : X.Tuple m K l) : ℝ :=
  sInf (insert 1 (labelWidths c p))

variable {c : ∀ i : Fin k, (X.bundle i.succ).Base → ℝ}

variable [∀ i : Fin k, DiscreteTopology (X.bundle i.succ).Base]

/-- There are finitely many widths. -/
theorem finite_labelWidths (p : X.Tuple m K l) : (labelWidths c p).Finite :=
  finite_iUnion fun i => finite_iUnion fun β => (finite_labels (p.2.1 i.succ) β).image _

/-- The width is positive. -/
theorem tupleWidth_pos (hc : ∀ i x, 0 < c i x) (p : X.Tuple m K l) : 0 < tupleWidth c p := by
  have h := (insert_nonempty 1 (labelWidths c p)).csInf_mem ((finite_labelWidths p).insert 1)
  rcases h with h | h
  · exact zero_lt_one.trans_eq h.symm
  · obtain ⟨i, β, x, -, hx⟩ := by simpa [labelWidths] using h
    exact (hc i _).trans_eq hx

/-- The width is at most that of every label. -/
theorem tupleWidth_le (p : X.Tuple m K l) {i : Fin k} {β : Fin m} {z : X.Graph i.succ l}
    (hz : z ∈ p.strata i.succ β) : tupleWidth c p ≤ c i z.2.proj :=
  csInf_le ((finite_labelWidths p).insert 1).bddBelow
    (mem_insert_of_mem 1 (mem_iUnion₂.2 ⟨i, β, _, ⟨z, hz, rfl⟩, rfl⟩))

/-- The width is the same over every map of extended simplices. -/
theorem tupleWidth_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    tupleWidth c (p.spatial f) = tupleWidth c p := by
  refine congrArg (fun s => sInf (insert (1 : ℝ) s)) (iUnion₂_congr fun i β => ?_)
  exact congrArg (c i '' ·) (image_proj_map_preimage (p.2.1 i.succ) β f)

end CobordismSingularities.Extend
