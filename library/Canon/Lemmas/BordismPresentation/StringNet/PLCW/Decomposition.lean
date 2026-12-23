/-
PLCW decompositions are cell decompositions.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Cells
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Unique
import Canon.Lemmas.StringNet.Walk

/-!
# PLCW decompositions and cell decompositions

The cells of a PLCW decomposition of an oriented surface are those of a cell decomposition drawn on
it, with the sides of the polygons as darts. Its combinatorial map is unique up to isomorphism.

## Main definitions

* `BordismPresentation.StringNets.Polygons.toMap`: the combinatorial map of matched polygons.

## Main results

* `BordismPresentation.StringNets.IsPLCWDecomposition.exists_cellDecomposition`: a PLCW
  decomposition is a cell decomposition.
* `BordismPresentation.StringNets.exists_equiv_of_range_eq`: the combinatorial map is unique.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t t'

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {P : Set S}
  {𝒜 𝒞 : Set (Set S)}

namespace Polygons

variable {K : Polygons σ P 𝒜 𝒞}

/-- The first side of a polygon. -/
def first (K : Polygons σ P 𝒜 𝒞) (c : 𝒞) : K.Side := ⟨c, ⟨0, (K.isCellMap c).pos⟩⟩

omit [T2Space S] in
/-- The sides of a polygon follow its first side. -/
theorem next_iterate (c : 𝒞) (k : ℕ) : K.next^[k] (K.first c) =
    ⟨c, ⟨k % K.sides c, Nat.mod_lt _ (K.isCellMap c).pos⟩⟩ := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ((val_finRotate _).trans (Nat.mod_add_mod _ _ _))))

omit [T2Space S] in
/-- Two sides are in one cycle if they are on one polygon. -/
theorem sameCycle_next_iff {s s' : K.Side} : K.next.SameCycle s s' ↔ s.1 = s'.1 := by
  have h : ∀ x : K.Side, K.next.SameCycle (K.first x.1) x := fun ⟨c, j⟩ => by
    refine ⟨(j : ℕ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, next_iterate]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt j.2)))
  refine ⟨fun h' => ?_, fun e => (h s).symm.trans (e ▸ h s')⟩
  obtain ⟨n, rfl⟩ := h'.exists_nat_pow_eq
  clear h'
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih

variable (hK : K.IsMatched)

/-- The combinatorial map of matched polygons: its darts are the sides. -/
noncomputable def toMap : CombinatorialMapB K.Side P 𝒜 𝒞 where
  rot := rot hK
  flip := flipPerm hK
  vert s := ⟨K.path s 0, (K.isEdgePath s).zero_mem⟩
  edge := K.edge
  face := Sigma.fst
  flip_flip := K.flip_flip hK
  flip_ne := K.flip_ne
  vert_surjective p := by
    obtain ⟨c, z, hz, e⟩ := K.exists_map_eq p.1
    obtain ⟨j, rfl⟩ := K.exists_corner_of_map_mem hz (e ▸ p.2)
    exact ⟨⟨c, j⟩, Subtype.ext e⟩
  edge_surjective := K.exists_edge_eq
  face_surjective c := ⟨K.first c, rfl⟩
  vert_eq_iff d d' := Subtype.ext_iff.trans (path_zero_eq_iff hK)
  edge_eq_iff d d' := eq_comm.trans (edge_eq_iff hK)
  face_eq_iff d d' := by
    have : (rot hK)⁻¹ * flipPerm hK = K.next := by simp [rot, mul_assoc]
    rw [this, sameCycle_next_iff]

/-- The walk along a polygon lists its sides. -/
theorem walk_toMap (c : 𝒞) : _root_.StringNet.walk (toMap hK) (K.first c) =
    List.iterate K.next (K.first c) (K.sides c) := by
  have : ⇑((toMap hK).rot⁻¹ * (toMap hK).flip) = K.next := by simp [toMap, rot, mul_assoc]
  rw [← this]
  refine _root_.StringNet.walk_eq_iterate _ (K.isCellMap c).pos ?_ fun m hm hm0 => ?_
  · rw [this, next_iterate]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_self _)))
  · rw [this, next_iterate]
    intro h
    have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 h).2)
    exact hm0.ne' ((Nat.mod_eq_of_lt hm).symm.trans this)

/-- **Matched polygons are a cell decomposition.** -/
noncomputable def toCellDecomposition :
    CellDecomposition σ (toMap hK) ⟨K.first, fun _ => rfl⟩ where
  point := Subtype.val
  arc := K.path
  cell := K.map
  point_injective := Subtype.val_injective
  isPLPath d := (K.isEdgePath d).isPLPath
  arc_flip d t ht := K.path_flip hK d ht
  arc_zero _ := rfl
  arc_injOn d := (K.isEdgePath d).injOn
  arc_notMem d t ht := fun ⟨p, hp⟩ => by
    rcases (K.map_rim_mem d (Ioo_subset_Icc_self ht)).1.1 (hp ▸ p.2) with rfl | rfl
    · exact lt_irrefl _ ht.1
    · exact lt_irrefl _ ht.2
  arc_disjoint d d' hne t ht t' ht' e := hne (Subtype.ext (K.isPLCW.edge_eq (K.edge d).2
    (K.edge d').2 ((K.map_rim_mem d (Ioo_subset_Icc_self ht)).2 ht)
    (e ▸ (K.map_rim_mem d' (Ioo_subset_Icc_self ht')).2 ht')))
  isPLMap_cell f := (K.isCellMap f).isPLMap
  cell_injOn f := (K.isCellMap f).injOn
  cell_positive := K.positive
  cell_rim c j t ht := by
    have hlen : (_root_.StringNet.walk (toMap hK) (K.first c)).length = K.sides c := by
      rw [walk_toMap, List.length_iterate]
    have hget : (_root_.StringNet.walk (toMap hK) (K.first c)).get j = ⟨c, ⟨j, hlen ▸ j.2⟩⟩ := by
      rw [List.get_eq_getElem, List.getElem_of_eq (walk_toMap hK c) j.2, List.getElem_iterate,
        next_iterate]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt (hlen ▸ j.2))))
    exact (congrArg (fun n : ℝ => K.map c (rim ((j.1 + t) / n))) (congrArg Nat.cast hlen)).trans
      (congrArg (fun d => K.path d t) hget.symm)
  cell_notMem f z hz h := by
    rcases h with ⟨p, hp⟩ | h
    · exact disjoint_left.1 (K.isPLCW.disjoint_cell f.2) p.2 (hp ▸ K.map_mem hz)
    · obtain ⟨d, t, ht, e⟩ := mem_iUnion.1 h
      have h1 := rim_mem (K.time_mem d ht)
      exact h1.2 (K.mem_of_map_mem h1.1 (show K.path d t ∈ f.1 from e ▸ K.map_mem hz)).2
  cell_disjoint f f' hne z hz z' hz' e :=
    hne (K.mem_of_map_mem (openUnitSquare_subset hz) (e ▸ K.map_mem hz')).1
  cover x := by
    obtain ⟨c, z, hz, rfl⟩ := K.exists_map_eq x
    by_cases hz' : z ∈ openUnitSquare
    · exact .inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hz'⟩)
    · obtain ⟨j, t, ht, rfl⟩ := K.exists_time c hz hz'
      exact .inl (.inr (mem_iUnion.2 ⟨⟨c, j⟩, t, Ico_subset_Icc_self ht, rfl⟩))

end Polygons

/-- **A PLCW decomposition is a cell decomposition**: there is a combinatorial map with its cells
that is drawn on the surface with these cells. -/
theorem IsPLCWDecomposition.exists_cellDecomposition (h : IsPLCWDecomposition P 𝒜 𝒞)
    (σ : SurfaceOrientation S) : ∃ (D : Type s) (_ : Finite D) (M : CombinatorialMapB D P 𝒜 𝒞)
      (base : {b : 𝒞 → D // ∀ f, M.face (b f) = f}) (Δ : CellDecomposition σ M base),
      (∀ p, Δ.point p = p) ∧ (∀ d, Δ.arc d '' Ioo (0 : ℝ) 1 = M.edge d) ∧
        ∀ c, Δ.cell c '' openUnitSquare = c := by
  obtain ⟨K, hK⟩ := h.exists_isMatched (σ := σ)
  exact ⟨K.Side, inferInstance, Polygons.toMap hK, _, Polygons.toCellDecomposition hK, fun _ => rfl,
    fun d => (K.edge_eq d).symm, fun c => (K.isCellMap c).image_eq⟩

/-- **The combinatorial map of a PLCW decomposition is unique**: cell decompositions with the same
cells have isomorphic maps. -/
theorem exists_equiv_of_range_eq {D V E F : Type t} {D' V' E' F' : Type t'} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (Δ : CellDecomposition σ M base) (Δ' : CellDecomposition σ M' base')
    (hP : range Δ.point = range Δ'.point)
    (h𝒜 : (range fun d => Δ.arc d '' Ioo (0 : ℝ) 1) = range fun d => Δ'.arc d '' Ioo (0 : ℝ) 1)
    (h𝒞 : (range fun f => Δ.cell f '' openUnitSquare) =
      range fun f => Δ'.cell f '' openUnitSquare) :
    ∃ φ : D ≃ D', (∀ d, φ (M.rot d) = M'.rot (φ d)) ∧ (∀ d, φ (M.flip d) = M'.flip (φ d)) ∧
      (∀ d, Δ'.point (M'.vert (φ d)) = Δ.point (M.vert d)) ∧
      (∀ d, Δ'.arc (φ d) '' Ioo (0 : ℝ) 1 = Δ.arc d '' Ioo (0 : ℝ) 1) ∧
      ∀ d, Δ'.cell (M'.face (φ d)) '' openUnitSquare = Δ.cell (M.face d) '' openUnitSquare := by
  obtain ⟨K', δ', hδ', hK', hnext', hflip', hpath', hface'⟩ : ∃ (K' : Polygons σ (range Δ.point)
      (range fun d => Δ.arc d '' Ioo (0 : ℝ) 1) (range fun f => Δ.cell f '' openUnitSquare))
      (δ' : K'.Side → D'), Function.Bijective δ' ∧ K'.IsMatched ∧
        (∀ s, δ' (K'.next s) = nextDart M' (δ' s)) ∧ (∀ s, δ' (K'.flip s) = M'.flip (δ' s)) ∧
        (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, K'.path s t = Δ'.arc (δ' s) t) ∧
        ∀ s, Δ'.cell (M'.face (δ' s)) '' openUnitSquare = s.1 := by
    rw [hP, h𝒜, h𝒞]
    exact ⟨toPolygons Δ', sideDart Δ', bijective_sideDart Δ', isMatched_toPolygons Δ',
      sideDart_next Δ', sideDart_flip Δ', fun s t ht => path_toPolygons Δ' s ht,
      fun s => by rw [face_sideDart]; exact s.1.2.choose_spec⟩
  obtain ⟨e, hnext, hflip, he⟩ := Polygons.exists_equiv (isMatched_toPolygons Δ) hK'
  let δ := Equiv.ofBijective _ (bijective_sideDart Δ)
  let φ : D ≃ D' := δ.symm.trans (e.trans (.ofBijective δ' hδ'))
  have hφ : ∀ s, φ (sideDart Δ s) = δ' (e s) := fun s =>
    congrArg (fun s => δ' (e s)) (δ.symm_apply_apply s)
  have hφflip : ∀ d, φ (M.flip d) = M'.flip (φ d) := fun d => by
    obtain ⟨s, rfl⟩ := (bijective_sideDart Δ).2 d
    rw [← sideDart_flip, hφ, hφ, hflip, hflip']
  refine ⟨φ, fun d => ?_, hφflip, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ := (M.rot⁻¹ * M.flip).surjective d
    have h : φ (nextDart M x) = nextDart M' (φ x) := by
      obtain ⟨s, rfl⟩ := (bijective_sideDart Δ).2 x
      rw [← sideDart_next, hφ, hφ, hnext, hnext']
    change φ (M.rot (nextDart M x)) = M'.rot (φ (nextDart M x))
    rw [h]
    simp [nextDart, hφflip]
  all_goals obtain ⟨s, rfl⟩ := (bijective_sideDart Δ).2 d
  all_goals rw [hφ]
  · obtain ⟨θ, hθ, h⟩ := he s
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [← Δ'.arc_zero, ← Δ.arc_zero, ← hpath' _ _ h0, ← path_toPolygons Δ s h0, h 0 h0, hθ.zero]
  · have h := congrArg Subtype.val (he s).edge_eq
    rw [Polygons.edge_eq, Polygons.edge_eq] at h
    rw [← (show EqOn _ _ _ from fun t ht => hpath' (e s) t (Ioo_subset_Icc_self ht)).image_eq, h]
    exact image_congr fun t ht => path_toPolygons Δ s (Ioo_subset_Icc_self ht)
  · rw [hface', (he s).fst_eq, face_sideDart]
    exact s.1.2.choose_spec.symm

end BordismPresentation.StringNets
