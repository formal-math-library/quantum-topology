import Canon.Bridge.Proofs.ShadowStateSum.Rows.Walk
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.GermFrame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Legs

/-!
# The positive walk covers every link once

At the node of an edge that is not singular exactly one positive triangle follows and one comes
before.  The walk from a positive leg of a singular germ reaches a singular node; these sectors are
disjoint and cover the link of a singular vertex.  The link of any other vertex is one cycle.

## Main results

* `Canon.ShadowRow.nextPoint_eq_iff`, `Canon.ShadowRow.prevPoint_eq_iff`: the neighbours.
* `Canon.ShadowRow.chainPoint_spec`, `Canon.ShadowRow.chainPoint_inj`,
  `Canon.ShadowRow.exists_chainPoint_eq`: the sectors.
* `Canon.ShadowRow.three_le_discLength`, `Canon.ShadowRow.exists_iterate_discStart`: the cycles.
* `Canon.ShadowRow.sameCorner_chain`: the two legs of a corner.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation)

/-- A cyclic change keeps the sign of a listing. -/
theorem toFun_cyclic (a b c : E) : ε.toFun ![b, c, a] = ε.toFun ![a, b, c] := by
  rw [ε.toFun_swap_last b a c, ε.toFun_swap a b c, neg_neg]

/-- A signed listing lists a triangle. -/
theorem isOrderedFace_of_eq_one {a b c : E} (h : ε.toFun ![a, b, c] = 1) :
    T.IsOrderedFace ![a, b, c] := by
  by_contra hf
  simp [ε.toFun_eq_zero _ hf] at h

/-- A side of a triangle is singular or not. -/
theorem isRegularEdge_of_isOrderedFace {v y z : E} (h : T.IsOrderedFace ![v, y, z])
    (hs : ¬T.IsSingularEdge v y) : IsRegularEdge T v y := by
  obtain ⟨hvy, -, -, hf⟩ := isOrderedFace_triple.1 h
  exact ⟨hvy, T.down_closed hf (by simp [Finset.insert_subset_iff]) (by simp), hs⟩

variable (hK : IsSpineComplex T)
include hK

/-- An edge that is not singular is a side of two triangles. -/
theorem exists_two_thirds {v y : E} (h : IsRegularEdge T v y) :
    ∃ a b, a ≠ b ∧ ∀ z, T.IsOrderedFace ![v, y, z] ↔ z = a ∨ z = b := by
  obtain ⟨hvy, he, hs⟩ := h
  have hset := trianglesAt_pair_eq hK.finite v y
  rcases hK.card_trianglesAt hK.finite he (Finset.card_pair hvy) with hc | hc
  · obtain ⟨t, u, htu, hts⟩ := Finset.card_eq_two.1 hc
    obtain ⟨⟨ht, ht3⟩, hvt⟩ := (mem_trianglesAt hK.finite).1
      (show t ∈ trianglesAt hK.finite {v, y} by simp [hts])
    obtain ⟨⟨hu, hu3⟩, hvu⟩ := (mem_trianglesAt hK.finite).1
      (show u ∈ trianglesAt hK.finite {v, y} by simp [hts])
    obtain ⟨a, hav, hay, rfl⟩ := exists_third ht3 (hvt (by simp)) (hvt (by simp)) hvy
    obtain ⟨b, hbv, hby, rfl⟩ := exists_third hu3 (hvu (by simp)) (hvu (by simp)) hvy
    refine ⟨a, b, fun e ↦ htu (by rw [e]), fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
    · obtain ⟨-, hvz, hyz, hf⟩ := isOrderedFace_triple.1 hz
      have hm : ({v, y, z} : Finset E) ∈ trianglesAt hK.finite {v, y} :=
        (mem_trianglesAt hK.finite).2 ⟨⟨hf, by
          rw [Finset.card_eq_three]; exact ⟨v, y, z, hvy, hvz, hyz, rfl⟩⟩,
          by simp [Finset.insert_subset_iff]⟩
      rw [hts, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e | e
      · exact .inl (by
          have : z ∈ ({v, y, a} : Finset E) := e ▸ by simp
          simpa [hvz.symm, hyz.symm] using this)
      · exact .inr (by
          have : z ∈ ({v, y, b} : Finset E) := e ▸ by simp
          simpa [hvz.symm, hyz.symm] using this)
    · rintro (rfl | rfl)
      · exact isOrderedFace_triple.2 ⟨hvy, hav.symm, hay.symm, ht⟩
      · exact isOrderedFace_triple.2 ⟨hvy, hbv.symm, hby.symm, hu⟩
  · refine absurd ⟨hvy, ?_⟩ hs
    rw [hset, Set.encard_coe_eq_coe_finsetCard, hc]
    rfl

/-- Exactly one triangle follows at the node of an edge that is not singular. -/
theorem existsUnique_next {v y : E} (h : IsRegularEdge T v y) :
    ∃! z, ε.toFun ![v, y, z] = 1 := by
  obtain ⟨a, b, hab, hz⟩ := exists_two_thirds hK h
  have ha := (hz a).2 (.inl rfl)
  have hb := (hz b).2 (.inr rfl)
  obtain ⟨hvy, hva, hya, hfa⟩ := isOrderedFace_triple.1 ha
  obtain ⟨-, hvb, hyb, hfb⟩ := isOrderedFace_triple.1 hb
  have o := ε.opposite a b v y hab h.2.2
    (isOrderedFace_triple.2 ⟨hva.symm, hya.symm, hvy, by
      rwa [Finset.insert_comm, Finset.pair_comm a y]⟩)
    (isOrderedFace_triple.2 ⟨hvb.symm, hyb.symm, hvy, by
      rwa [Finset.insert_comm, Finset.pair_comm b y]⟩)
  rw [← toFun_cyclic ε a v y, ← toFun_cyclic ε b v y] at o
  rcases ε.toFun_eq_one_or _ ha with h1 | h1
  · refine ⟨a, h1, fun z (h' : ε.toFun ![v, y, z] = 1) ↦ ?_⟩
    exact ((hz z).1 (isOrderedFace_of_eq_one ε h')).resolve_right fun e ↦ by subst e; omega
  · refine ⟨b, show ε.toFun ![v, y, b] = 1 by omega, fun z (h' : ε.toFun ![v, y, z] = 1) ↦ ?_⟩
    exact ((hz z).1 (isOrderedFace_of_eq_one ε h')).resolve_left fun e ↦ by subst e; omega

/-- Exactly one triangle comes before at the node of an edge that is not singular. -/
theorem existsUnique_prev {v y : E} (h : IsRegularEdge T v y) :
    ∃! z, ε.toFun ![v, z, y] = 1 := by
  obtain ⟨a, b, hab, hz⟩ := exists_two_thirds hK h
  obtain ⟨c, hc, hu⟩ := existsUnique_next ε hK h
  have key : ∀ z, ε.toFun ![v, z, y] = -ε.toFun ![v, y, z] := fun z ↦ ε.toFun_swap_last v y z
  have ha := (hz a).2 (.inl rfl)
  have hb := (hz b).2 (.inr rfl)
  rcases (hz c).1 (isOrderedFace_of_eq_one ε hc) with rfl | rfl
  · have hb' : ε.toFun ![v, y, b] = -1 :=
      (ε.toFun_eq_one_or _ hb).resolve_left fun e ↦ hab (hu b e).symm
    refine ⟨b, show ε.toFun ![v, b, y] = 1 by rw [key, hb']; rfl,
      fun z (h' : ε.toFun ![v, z, y] = 1) ↦ ?_⟩
    rw [key] at h'
    refine ((hz z).1 ?_).resolve_left fun e ↦ by subst e; omega
    by_contra hf
    simp [ε.toFun_eq_zero _ hf] at h'
  · have ha' : ε.toFun ![v, y, a] = -1 :=
      (ε.toFun_eq_one_or _ ha).resolve_left fun e ↦ hab (hu a e)
    refine ⟨a, show ε.toFun ![v, a, y] = 1 by rw [key, ha']; rfl,
      fun z (h' : ε.toFun ![v, z, y] = 1) ↦ ?_⟩
    rw [key] at h'
    refine ((hz z).1 ?_).resolve_right fun e ↦ by subst e; omega
    by_contra hf
    simp [ε.toFun_eq_zero _ hf] at h'

theorem toFun_nextPoint {v y : E} (h : IsRegularEdge T v y) :
    ε.toFun ![v, y, nextPoint ε v y] = 1 := by
  rw [nextPoint, dif_pos (existsUnique_next ε hK h).exists]
  exact (existsUnique_next ε hK h).exists.choose_spec

theorem nextPoint_eq_iff {v y z : E} (h : IsRegularEdge T v y) :
    nextPoint ε v y = z ↔ ε.toFun ![v, y, z] = 1 :=
  ⟨fun e ↦ e ▸ toFun_nextPoint ε hK h,
    fun hz ↦ (existsUnique_next ε hK h).unique (toFun_nextPoint ε hK h) hz⟩

theorem toFun_prevPoint {v y : E} (h : IsRegularEdge T v y) :
    ε.toFun ![v, prevPoint ε v y, y] = 1 := by
  rw [prevPoint, dif_pos (existsUnique_prev ε hK h).exists]
  exact (existsUnique_prev ε hK h).exists.choose_spec

theorem prevPoint_eq_iff {v y z : E} (h : IsRegularEdge T v y) :
    prevPoint ε v y = z ↔ ε.toFun ![v, z, y] = 1 :=
  ⟨fun e ↦ e ▸ toFun_prevPoint ε hK h,
    fun hz ↦ (existsUnique_prev ε hK h).unique (toFun_prevPoint ε hK h) hz⟩

/-- The triangles at the node of an edge that is not singular. -/
theorem eq_next_or_prev {v y z : E} (h : IsRegularEdge T v y) (hz : T.IsOrderedFace ![v, y, z]) :
    z = nextPoint ε v y ∨ z = prevPoint ε v y := by
  rcases ε.toFun_eq_one_or _ hz with e | e
  · exact .inl ((nextPoint_eq_iff ε hK h).2 e).symm
  · exact .inr ((prevPoint_eq_iff ε hK h).2 (by rw [ε.toFun_swap_last v y z, e]; rfl)).symm

theorem prevPoint_ne_nextPoint {v y : E} (h : IsRegularEdge T v y) :
    prevPoint ε v y ≠ nextPoint ε v y := fun e ↦ by
  have h1 := toFun_nextPoint ε hK h
  have h2 := toFun_prevPoint ε hK h
  rw [e, ε.toFun_swap_last v y] at h2
  omega

theorem nextPoint_prevPoint {v y : E} (h : IsRegularEdge T v y)
    (h' : IsRegularEdge T v (prevPoint ε v y)) : nextPoint ε v (prevPoint ε v y) = y :=
  (nextPoint_eq_iff ε hK h').2 (toFun_prevPoint ε hK h)

theorem prevPoint_nextPoint {v y : E} (h : IsRegularEdge T v y)
    (h' : IsRegularEdge T v (nextPoint ε v y)) : prevPoint ε v (nextPoint ε v y) = y :=
  (prevPoint_eq_iff ε hK h').2 (toFun_nextPoint ε hK h)

/-- The node after a node is singular or not. -/
theorem isRegularEdge_nextPoint {v y : E} (h : IsRegularEdge T v y)
    (hs : ¬T.IsSingularEdge v (nextPoint ε v y)) : IsRegularEdge T v (nextPoint ε v y) :=
  isRegularEdge_of_isOrderedFace (z := y) (by
    obtain ⟨hvy, hvn, hyn, hf⟩ :=
      isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK h))
    exact isOrderedFace_triple.2 ⟨hvn, hvy, hyn.symm, by rwa [Finset.pair_comm _ y]⟩) hs

/-- A vertex has finitely many nodes. -/
theorem finite_isRegularEdge (v : E) : {z | IsRegularEdge T v z}.Finite := by
  refine (hK.finite.biUnion fun s _ ↦ s.finite_toSet).subset fun z hz ↦ ?_
  exact Set.mem_biUnion hz.2.1 (by simp)

/-- A walk that meets only nodes of edges that are not singular returns. -/
theorem exists_periodic {v z : E}
    (h : ∀ n, IsRegularEdge T v ((nextPoint ε v)^[n] z)) :
    ∃ q, 0 < q ∧ (nextPoint ε v)^[q] z = z := by
  have hmaps : Set.MapsTo (fun n ↦ (nextPoint ε v)^[n] z) Set.univ {z | IsRegularEdge T v z} :=
    fun n _ ↦ h n
  obtain ⟨i, -, j, -, hij, heq⟩ :=
    Set.infinite_univ.exists_lt_map_eq_of_mapsTo hmaps (finite_isRegularEdge hK v)
  induction i generalizing j with
  | zero => exact ⟨j, hij, heq.symm⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ih j (by omega) ?_
    have e := congrArg (prevPoint ε v) heq
    simp only [Function.iterate_succ_apply'] at e
    rwa [prevPoint_nextPoint ε hK (h i)
        (by simpa only [Function.iterate_succ_apply'] using h (i + 1)),
      prevPoint_nextPoint ε hK (h j)
        (by simpa only [Function.iterate_succ_apply'] using h (j + 1))] at e

section Sector

variable {v x y : E} (hx : T.IsSingularEdge v x) (hy : ε.toFun ![v, x, y] = 1)
include hx hy

/-- The walk from a positive leg of a singular germ meets a singular node. -/
theorem exists_isSingularEdge_iterate :
    ∃ m, T.IsSingularEdge v ((nextPoint ε v)^[m] y) := by
  by_contra hne
  have h : ∀ n, IsRegularEdge T v ((nextPoint ε v)^[n] y) := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨hvx, hvy, hxy, hf⟩ := isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε hy)
      exact isRegularEdge_of_isOrderedFace (z := x)
        (isOrderedFace_triple.2 ⟨hvy, hvx, hxy.symm,
          by simpa [Finset.pair_comm x y] using hf⟩) fun h ↦ hne ⟨0, h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact isRegularEdge_nextPoint ε hK ih fun h ↦
        hne ⟨n + 1, by rwa [Function.iterate_succ_apply']⟩
  obtain ⟨q, hq, e⟩ := exists_periodic ε hK h
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Function.iterate_succ_apply'] at e
  have hy' : IsRegularEdge T v y := h 0
  have e' := congrArg (prevPoint ε v) e
  rw [prevPoint_nextPoint ε hK (h q) (e.symm ▸ hy'), (prevPoint_eq_iff ε hK hy').2 hy] at e'
  exact (h q).2.2 (e'.symm ▸ hx)

theorem chainPoint_singular : T.IsSingularEdge v (chainPoint ε v x y (sectorLength ε v y + 1)) := by
  classical
  have h := exists_isSingularEdge_iterate ε hK hx hy
  simp only [chainPoint, sectorLength, dif_pos h]
  exact Nat.find_spec h

theorem chainPoint_not_singular {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ sectorLength ε v y) :
    ¬T.IsSingularEdge v (chainPoint ε v x y k) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := exists_isSingularEdge_iterate ε hK hx hy
  rw [sectorLength, dif_pos h] at h₂
  exact Nat.find_min h (by omega)

/-- The nodes and the triangles of a sector. -/
theorem chainPoint_spec {k : ℕ} (hk : k ≤ sectorLength ε v y) :
    ε.toFun ![v, chainPoint ε v x y k, chainPoint ε v x y (k + 1)] = 1 ∧
      (1 ≤ k → IsRegularEdge T v (chainPoint ε v x y k)) := by
  induction k with
  | zero => exact ⟨hy, fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
    obtain ⟨hvp, hvq, hpq, hf⟩ :=
      isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (ih (by omega)).1)
    have hr : IsRegularEdge T v (chainPoint ε v x y (k + 1)) :=
      isRegularEdge_of_isOrderedFace (z := chainPoint ε v x y k)
        (isOrderedFace_triple.2 ⟨hvq, hvp, hpq.symm, by rwa [Finset.pair_comm _ (chainPoint ε v x y k)]⟩)
        (chainPoint_not_singular ε hK hx hy (by omega) hk)
    refine ⟨?_, fun _ ↦ hr⟩
    have e := toFun_nextPoint ε hK hr
    simpa [chainPoint, Function.iterate_succ_apply'] using e

theorem prevPoint_chainPoint {k : ℕ} (hk : k + 1 ≤ sectorLength ε v y) :
    prevPoint ε v (chainPoint ε v x y (k + 1)) = chainPoint ε v x y k :=
  (prevPoint_eq_iff ε hK ((chainPoint_spec ε hK hx hy hk).2 (by omega))).2
    (chainPoint_spec ε hK hx hy (by omega)).1

/-- Sectors have no node in common. -/
theorem chainPoint_inj {x' y' : E} (hx' : T.IsSingularEdge v x') (hy' : ε.toFun ![v, x', y'] = 1)
    {k k' : ℕ} (hk : 1 ≤ k ∧ k ≤ sectorLength ε v y) (hk' : 1 ≤ k' ∧ k' ≤ sectorLength ε v y')
    (e : chainPoint ε v x y k = chainPoint ε v x' y' k') : x = x' ∧ y = y' ∧ k = k' := by
  induction k generalizing k' with
  | zero => omega
  | succ k ih =>
    obtain ⟨k', rfl⟩ : ∃ l, k' = l + 1 := ⟨k' - 1, by omega⟩
    have e' := congrArg (prevPoint ε v) e
    rw [prevPoint_chainPoint ε hK hx hy hk.2, prevPoint_chainPoint ε hK hx' hy' hk'.2] at e'
    rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> rcases Nat.eq_zero_or_pos k' with rfl | hk0'
    · exact ⟨e', by simpa [chainPoint] using e, rfl⟩
    · exact absurd (e' ▸ hx : T.IsSingularEdge v (chainPoint ε v x' y' k'))
        (chainPoint_not_singular ε hK hx' hy' hk0' (by omega))
    · exact absurd (e'.symm ▸ hx' : T.IsSingularEdge v (chainPoint ε v x y k))
        (chainPoint_not_singular ε hK hx hy hk0 (by omega))
    · obtain ⟨hxx, hyy, rfl⟩ := ih ⟨hk0, by omega⟩ ⟨hk0', by omega⟩ e'
      exact ⟨hxx, hyy, rfl⟩

/-- The other end of a corner ends the walk. -/
theorem sameCorner_chain {x' y' : E} (hx' : T.IsSingularEdge v x') (hne : x ≠ x')
    (hf : T.IsOrderedFace ![v, x', y']) (hc : T.SameCorner v {v, x, y} {v, x', y'}) :
    x' = chainPoint ε v x y (sectorLength ε v y + 1) ∧
      y' = chainPoint ε v x y (sectorLength ε v y) := by
  have h₀ := isOrderedFace_of_eq_one ε hy
  obtain ⟨p, q, hw, e⟩ := CornerWalk.exists_of_sameCorner hx h₀ hc
  have key : ∃ k ≤ sectorLength ε v y,
      p = chainPoint ε v x y k ∧ q = chainPoint ε v x y (k + 1) := by
    clear e
    induction hw with
    | refl => exact ⟨0, Nat.zero_le _, rfl, rfl⟩
    | @step p q r _ hq hr hrp ih =>
      obtain ⟨k, hk, rfl, rfl⟩ := ih
      have hk' : k + 1 ≤ sectorLength ε v y := by
        rcases hk.eq_or_lt with rfl | h
        · exact absurd (chainPoint_singular ε hK hx hy) hq
        · exact h
      refine ⟨k + 1, hk', rfl, ?_⟩
      have hreg := (chainPoint_spec ε hK hx hy hk').2 (by omega)
      rcases eq_next_or_prev ε hK hreg hr with h | h
      · simpa [chainPoint, Function.iterate_succ_apply'] using h
      · exact absurd (h.trans (prevPoint_chainPoint ε hK hx hy hk')) hrp
  obtain ⟨k, hk, rfl, rfl⟩ := key
  obtain ⟨hvx, hvy, hxy, -⟩ := isOrderedFace_triple.1 hf
  have hmem : x' = chainPoint ε v x y k ∨ x' = chainPoint ε v x y (k + 1) := by
    have : x' ∈ ({v, chainPoint ε v x y k, chainPoint ε v x y (k + 1)} : Finset E) := e ▸ by simp
    simpa [hvx.symm] using this
  have hy'' : y' = chainPoint ε v x y k ∨ y' = chainPoint ε v x y (k + 1) := by
    have : y' ∈ ({v, chainPoint ε v x y k, chainPoint ε v x y (k + 1)} : Finset E) := e ▸ by simp
    simpa [hvy.symm] using this
  rcases hmem with rfl | rfl
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd rfl hne
    · exact absurd hx' (chainPoint_not_singular ε hK hx hy hk0 hk)
  · have hkm : k = sectorLength ε v y := by
      by_contra hkm
      exact chainPoint_not_singular ε hK hx hy (by omega) (by omega) hx'
    exact ⟨by rw [hkm], (hy''.resolve_right hxy.symm).trans (by rw [hkm])⟩

end Sector

/-- A closed walk meets every node of the link. -/
theorem exists_iterate_of_regular {v z : E}
    (h : ∀ n, IsRegularEdge T v ((nextPoint ε v)^[n] z)) {w u : E}
    (hw : T.IsOrderedFace ![v, w, u]) : ∃ n, (nextPoint ε v)^[n] z = w := by
  obtain ⟨q, hq, hper⟩ := exists_periodic ε hK h
  set O : Set E := Set.range fun n ↦ (nextPoint ε v)^[n] z with hO
  have hnext : ∀ a ∈ O, nextPoint ε v a ∈ O := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
  have hprev : ∀ a ∈ O, prevPoint ε v a ∈ O := by
    rintro _ ⟨n, rfl⟩
    refine ⟨n + (q - 1), ?_⟩
    have e : (nextPoint ε v)^[n + (q - 1) + 1] z = (nextPoint ε v)^[n] z := by
      rw [show n + (q - 1) + 1 = n + q by omega, Function.iterate_add_apply, hper]
    change _ = prevPoint ε v ((nextPoint ε v)^[n] z)
    rw [← e, Function.iterate_succ_apply', prevPoint_nextPoint ε hK (h _)
      (by simpa only [Function.iterate_succ_apply'] using h (n + (q - 1) + 1))]
  have hclosed : ∀ a b, T.IsOrderedFace ![v, a, b] → a ∈ O → b ∈ O := by
    rintro a b hab ⟨n, rfl⟩
    rcases eq_next_or_prev ε hK (h n) hab with rfl | rfl
    exacts [hnext _ ⟨n, rfl⟩, hprev _ ⟨n, rfl⟩]
  obtain ⟨hvw, -, -, hf⟩ := isOrderedFace_triple.1 hw
  obtain ⟨n, hlink⟩ := hK.link v
    (T.down_closed hf (by simp) (Finset.singleton_nonempty v))
  have hmem : ∀ a b, T.IsOrderedFace ![v, a, b] → ({a, b} : Finset E) ∈ linkEdges hK.finite v := by
    intro a b hab
    obtain ⟨hva, hvb, hab', hf'⟩ := isOrderedFace_triple.1 hab
    exact (mem_linkEdges hK.finite).2 ⟨by simp [hva, hvb], Finset.card_pair hab', hf'⟩
  have hz : T.IsOrderedFace ![v, z, nextPoint ε v z] :=
    isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK (h 0))
  have hall : ∀ f ∈ linkEdges hK.finite v, ∀ p ∈ f, p ∈ O := by
    intro f hf'
    induction hlink.connected _ (hmem _ _ hz) f hf' with
    | refl =>
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨0, rfl⟩
      · exact Finset.mem_singleton.1 hp ▸ hnext _ ⟨0, rfl⟩
    | @tail e e' _ hee ih =>
      obtain ⟨he, he', c, hc⟩ := hee
      obtain ⟨hce, hce'⟩ := Finset.mem_inter.1 hc
      obtain ⟨hve, hcard, hfe⟩ := (mem_linkEdges hK.finite).1 he'
      obtain ⟨d, hd⟩ := exists_eq_pair hcard hce'
      subst hd
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ih he _ hce
      · have hcd : c ≠ d := fun e ↦ by simp [e] at hcard
        obtain ⟨hvc, hvd⟩ : v ≠ c ∧ v ≠ d := by simpa [not_or] using hve
        exact Finset.mem_singleton.1 hp ▸
          hclosed c d (isOrderedFace_triple.2 ⟨hvc, hvd, hcd, hfe⟩) (ih he _ hce)
  exact hall _ (hmem _ _ hw) w (by simp)

/-- At a singular vertex every node of an edge that is not singular lies in a sector. -/
theorem exists_chainPoint_eq {v z : E} (hv : (T.branches v).Nonempty) (hz : IsRegularEdge T v z) :
    ∃ x y k, T.IsSingularEdge v x ∧ ε.toFun ![v, x, y] = 1 ∧ 1 ≤ k ∧
      k ≤ sectorLength ε v y ∧ chainPoint ε v x y k = z := by
  classical
  have hex : ∃ n, ¬IsRegularEdge T v ((prevPoint ε v)^[n] z) := by
    by_contra! hall
    have hnext : ∀ n, (nextPoint ε v)^[n] ((prevPoint ε v)^[n] z) = z := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have := hall (n + 1)
        rw [Function.iterate_succ_apply'] at this
        rw [Function.iterate_succ_apply (nextPoint ε v), Function.iterate_succ_apply' (prevPoint ε v),
          nextPoint_prevPoint ε hK (hall n) this, ih]
    obtain ⟨i, -, j, -, hij, heq⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo
      (f := fun n ↦ (prevPoint ε v)^[n] z) (t := {z | IsRegularEdge T v z})
      (fun n _ ↦ hall n) (finite_isRegularEdge hK v)
    have hback : ∀ m n, (nextPoint ε v)^[m] ((prevPoint ε v)^[m + n] z) =
        (prevPoint ε v)^[n] z := fun m n ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have := hall (m + n + 1)
        rw [Function.iterate_succ_apply'] at this
        rw [show m + 1 + n = m + n + 1 by omega, Function.iterate_succ_apply (nextPoint ε v),
          Function.iterate_succ_apply' (prevPoint ε v),
          nextPoint_prevPoint ε hK (hall _) this, ih]
    have hper : (prevPoint ε v)^[j - i] z = z := by
      have e := hback i (j - i)
      rw [show i + (j - i) = j by omega] at e
      exact e.symm.trans ((congrArg _ heq.symm).trans (hnext i))
    have hreg : ∀ n, IsRegularEdge T v ((nextPoint ε v)^[n] z) := fun n ↦ by
      have hpm : (prevPoint ε v)^[(j - i) * n] z = z := by
        rw [Function.iterate_mul]
        exact Function.iterate_fixed hper n
      have hle : n ≤ (j - i) * n := Nat.le_mul_of_pos_left n (by omega)
      have e := hback n ((j - i) * n - n)
      rw [show n + ((j - i) * n - n) = (j - i) * n by omega, hpm] at e
      exact e ▸ hall _
    obtain ⟨x, hx⟩ := hv
    obtain ⟨t, ht, htc, hvt, hxt⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) hx.2)
    obtain ⟨u, huv, hux, rfl⟩ := exists_third htc hvt hxt hx.1
    obtain ⟨n, hn⟩ := exists_iterate_of_regular ε hK hreg
      (isOrderedFace_triple.2 ⟨hx.1, huv.symm, hux.symm, ht⟩)
    exact (hn ▸ hreg n).2.2 hx
  have hn := Nat.find_spec hex
  have hlt : ∀ m < Nat.find hex, IsRegularEdge T v ((prevPoint ε v)^[m] z) := fun m hm ↦
    not_not.1 (Nat.find_min hex hm)
  obtain ⟨n, hne⟩ : ∃ n, Nat.find hex = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e ↦ by
      rw [e] at hn
      exact hn hz
  rw [hne] at hn hlt
  set y := (prevPoint ε v)^[n] z with hy
  set x := (prevPoint ε v)^[n + 1] z with hx
  have hxy : ε.toFun ![v, x, y] = 1 := by
    rw [hx, Function.iterate_succ_apply']
    exact toFun_prevPoint ε hK (hlt n (by omega))
  have hxs : T.IsSingularEdge v x := by
    by_contra hs
    exact hn (isRegularEdge_of_isOrderedFace (isOrderedFace_of_eq_one ε hxy) hs)
  have hfwd : ∀ m ≤ n, (nextPoint ε v)^[m] y = (prevPoint ε v)^[n - m] z := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h₁ := hlt (n - m) (by omega)
      rw [show n - m = n - (m + 1) + 1 by omega, Function.iterate_succ_apply'] at h₁
      rw [Function.iterate_succ_apply', ih (by omega), show n - m = n - (m + 1) + 1 by omega,
        Function.iterate_succ_apply', nextPoint_prevPoint ε hK (hlt _ (by omega)) h₁]
  refine ⟨x, y, n + 1, hxs, hxy, by omega, ?_, by simpa [chainPoint] using hfwd n le_rfl⟩
  rw [sectorLength, dif_pos (exists_isSingularEdge_iterate ε hK hxs hxy)]
  refine (Nat.le_find_iff _ _).2 fun m hm hs ↦ ?_
  rw [hfwd m (by omega)] at hs
  exact (hlt (n - m) (by omega)).2.2 hs

section Disc

variable {v : E} (hv : T.branches v = ∅) (he : ∃ x, IsRegularEdge T v x)
include hv he

theorem isRegularEdge_iterate_discStart (n : ℕ) :
    IsRegularEdge T v ((nextPoint ε v)^[n] (discStart T v)) := by
  induction n with
  | zero => simpa [discStart, dif_pos he] using he.choose_spec
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isRegularEdge_nextPoint ε hK ih fun h ↦ by
      have : nextPoint ε v ((nextPoint ε v)^[n] (discStart T v)) ∈ T.branches v := h
      simp [hv] at this

omit hK hv he in
theorem isPeriodicPt_discStart :
    Function.IsPeriodicPt (nextPoint ε v) (discLength ε v) (discStart T v) :=
  Function.isPeriodicPt_minimalPeriod _ _

/-- The cycle of a vertex has at least three nodes. -/
theorem three_le_discLength : 3 ≤ discLength ε v := by
  obtain ⟨q, hq, hper⟩ := exists_periodic ε hK (isRegularEdge_iterate_discStart ε hK hv he)
  have hpos : 0 < discLength ε v :=
    Function.IsPeriodicPt.minimalPeriod_pos hq hper
  have h0 := isRegularEdge_iterate_discStart ε hK hv he 0
  have h1 := isRegularEdge_iterate_discStart ε hK hv he 1
  have e := isPeriodicPt_discStart (v := v) ε
  by_contra hlt
  obtain h | h : discLength ε v = 1 ∨ discLength ε v = 2 := by omega
  · rw [h] at e
    have := toFun_nextPoint ε hK h0
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one] at e
    rw [Function.iterate_zero_apply, e] at this
    exact (isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε this)).2.2.1 rfl
  · rw [h] at e
    have h2 := toFun_nextPoint ε hK h1
    simp only [Function.IsPeriodicPt, Function.IsFixedPt] at e
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply'] at e
    rw [e, Function.iterate_one, ε.toFun_swap_last v (discStart T v)] at h2
    have := toFun_nextPoint ε hK h0
    rw [Function.iterate_zero_apply] at this
    omega

/-- The cycle meets every node. -/
theorem exists_iterate_discStart {z : E} (hz : IsRegularEdge T v z) :
    ∃ n < discLength ε v, (nextPoint ε v)^[n] (discStart T v) = z := by
  obtain ⟨a, b, -, ha⟩ := exists_two_thirds hK hz
  obtain ⟨n, hn⟩ := exists_iterate_of_regular ε hK
    (isRegularEdge_iterate_discStart ε hK hv he) ((ha a).2 (.inl rfl))
  exact ⟨n % discLength ε v, Nat.mod_lt _ (by linarith [three_le_discLength ε hK hv he]),
    ((isPeriodicPt_discStart (v := v) ε).iterate_mod_apply n).trans hn⟩

end Disc

end Canon.ShadowRow
