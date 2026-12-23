import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.CellularUnion.Relation

/-!
# Chains of related cells and of unions

## Main statements

* `ChainFactorization.respectsRelations_disjointUnion_left`,
  `ChainFactorization.respectsRelations_disjointUnion_right`: the chain of a union respects the
  relations in each summand.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β α' β' : OpenClosedBoundary L}

/-- A list that is no surface has chain zero. -/
theorem chainClass_eq_zero {l : CellList α β} (h : ¬ l.IsNodal) : chainClass K d l = 0 := by
  rw [chainClass, cellClass_eq_zero fun h' => h h'.1, map_zero]

/-- The chain of a list in any degree: its class there. -/
theorem chainClass_eq_lof {l : CellList α β} {m : ℤ} (h : l.degree d = m) :
    chainClass K d l = DirectSum.lof K ℤ (fun m => CellGroup K d α β m) m (cellClass K d m l) := by
  subst h
  rfl

/-- A relation read from a cell of the same degree as the related list. -/
theorem chainClass_eq_smul {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal)
    (hd : l'.degree d = l.degree d) (h : CellRelation d l c l') :
    chainClass K d l = (c : K) • chainClass K d l' := by
  rw [chainClass_eq_lof rfl, chainClass_eq_lof hd, cellClass_eq_of_relation ⟨hl, rfl⟩ h, map_smul]

/-- A cell related to no cell of its degree has chain zero. -/
theorem chainClass_eq_zero_of_relation {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal)
    (hd : ¬ (l'.IsNodal ∧ l'.degree d = l.degree d)) (h : CellRelation d l c l') :
    chainClass K d l = 0 := by
  rw [chainClass_eq_lof rfl, cellClass_eq_of_relation ⟨hl, rfl⟩ h, cellClass_eq_zero hd,
    smul_zero, map_zero]

/-- The chain of a union respects the relations in the first summand. -/
theorem respectsRelations_disjointUnion_left (r : CellList α' β') (hr : r.IsNodal) :
    RespectsRelations K d fun l : CellList α β => chainClass K d (l.disjointUnion r) := by
  intro l c l' hl h
  refine ⟨fun _ hd => chainClass_eq_smul (hl.disjointUnion hr) ?_ (h.disjointUnion_left r),
    fun h' => chainClass_eq_zero_of_relation (hl.disjointUnion hr) ?_ (h.disjointUnion_left r)⟩
  · rw [CellList.degree_disjointUnion, CellList.degree_disjointUnion, hd]
  · rw [CellList.degree_disjointUnion, CellList.degree_disjointUnion, add_left_inj]
    exact fun e => h' ⟨e.1.of_disjointUnion_left, e.2⟩

/-- The chain of a union respects the relations in the second summand. -/
theorem respectsRelations_disjointUnion_right (l : CellList α β) (hl : l.IsNodal) :
    RespectsRelations K d fun r : CellList α' β' => chainClass K d (l.disjointUnion r) := by
  intro r c r' hr h
  refine ⟨fun _ hd => chainClass_eq_smul (hl.disjointUnion hr) ?_ (h.disjointUnion_right l),
    fun h' => chainClass_eq_zero_of_relation (hl.disjointUnion hr) ?_ (h.disjointUnion_right l)⟩
  · rw [CellList.degree_disjointUnion, CellList.degree_disjointUnion, hd]
  · rw [CellList.degree_disjointUnion, CellList.degree_disjointUnion, add_right_inj]
    exact fun e => h' ⟨e.1.of_disjointUnion_right, e.2⟩

end ChainFactorization
