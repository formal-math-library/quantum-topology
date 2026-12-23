import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# The Euler characteristic and the classes of the boundary

A connected set of triangles, no edge in more than two, whose boundary vertices fall into classes
not joined by boundary edges has Euler characteristic at most two less the number of classes: each
class caps one hole.

## Main results

* `Canon.TriangleSurface.eulerChar_le_two_sub_card`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {ι : Type*} [DecidableEq ι]
  {cls : α → ι}

/-- The boundary vertices of one class. -/
def classVertices (T : Finset (Finset α)) (cls : α → ι) (i : ι) : Finset α :=
  (vertices (boundary T)).filter (cls · = i)

/-- An interior chain joins a vertex to another, with the totals of these two on every class. -/
theorem exists_chain_classes (hT : IsConnected T)
    (hcls : ∀ e ∈ boundary T, ∀ a ∈ e, ∀ b ∈ e, cls a = cls b) {b v : α} (hb : b ∈ vertices T)
    (hv : v ∈ vertices T) :
    ∃ z : Finset α → ZMod 2,
      (∀ u ∈ interiorVertices T,
        edgeSum (interior T) z u = (if u = b then 1 else 0) + if u = v then 1 else 0) ∧
      ∀ i, ∑ u ∈ classVertices T cls i, edgeSum (interior T) z u =
        (if b ∈ classVertices T cls i then 1 else 0) +
          if v ∈ classVertices T cls i then 1 else 0 := by
  refine vertex_induction hT (P := fun v => ∃ z : Finset α → ZMod 2,
    (∀ u ∈ interiorVertices T,
      edgeSum (interior T) z u = (if u = b then 1 else 0) + if u = v then 1 else 0) ∧
    ∀ i, ∑ u ∈ classVertices T cls i, edgeSum (interior T) z u =
      (if b ∈ classVertices T cls i then 1 else 0) +
        if v ∈ classVertices T cls i then 1 else 0) ?_ hb
    ⟨0, fun u _ => by simp [edgeSum, CharTwo.add_self_eq_zero],
      fun i => by simp [edgeSum, CharTwo.add_self_eq_zero]⟩ hv
  rintro e he a ha c hc ⟨z, hz, hzA⟩
  rcases eq_or_ne a c with rfl | hac
  · exact ⟨z, hz, hzA⟩
  by_cases heb : e ∈ boundary T
  · refine ⟨z, fun u hu => ?_, fun i => ?_⟩
    · have hni : ∀ x ∈ e, u ≠ x := fun x hx h =>
        (mem_sdiff.1 hu).2 (mem_vertices.2 ⟨e, heb, h ▸ hx⟩)
      rw [hz u hu, if_neg (hni a ha), if_neg (hni c hc)]
    · have : a ∈ classVertices T cls i ↔ c ∈ classVertices T cls i := by
        simp only [classVertices, mem_filter, hcls e heb a ha c hc, mem_vertices]
        exact ⟨fun h => ⟨⟨e, heb, hc⟩, h.2⟩, fun h => ⟨⟨e, heb, ha⟩, h.2⟩⟩
      simp only [hzA i, this]
  · have hei : e ∈ interior T := mem_sdiff.2 ⟨he, heb⟩
    have hpair : e = {a, c} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hc])
      (by rw [(mem_edges.1 he).1, card_pair hac])).symm
    have hind : ∀ u, (if u ∈ e then (1 : ZMod 2) else 0) =
        (if u = a then 1 else 0) + if u = c then 1 else 0 := by
      intro u
      rcases eq_or_ne u a with rfl | hua
      · simp [hpair, hac]
      · simp [hpair, hua]
    have hadd : ∀ u, edgeSum (interior T) (z + fun e' => if e' = e then 1 else 0) u =
        edgeSum (interior T) z u + ((if u = a then 1 else 0) + if u = c then 1 else 0) := fun u =>
      by
        rw [← hind, ← edgeSum_single hei u]
        simp [edgeSum, sum_add_distrib]
    refine ⟨z + fun e' => if e' = e then 1 else 0, fun u hu => ?_, fun i => ?_⟩
    · rw [hadd, hz u hu]
      grind
    · simp only [hadd, sum_add_distrib, hzA i, sum_ite_eq']
      grind

/-- **The Euler bound by the classes of the boundary.** -/
theorem eulerChar_le_two_sub_card [Fintype ι] (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T)
    (hcls : ∀ e ∈ boundary T, ∀ a ∈ e, ∀ b ∈ e, cls a = cls b)
    (hsurj : ∀ i, ∃ a ∈ vertices (boundary T), cls a = i) :
    eulerChar T ≤ 2 - Fintype.card ι := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Fintype.card_eq_zero, Nat.cast_zero, sub_zero]
    exact (eulerChar_le h3 hd hT).trans (by split_ifs <;> norm_num)
  obtain ⟨b, hb, hbi⟩ := hsurj i₀
  set J := {i : ι // i ≠ i₀}
  let Φ : (interior T → ZMod 2) →ₗ[ZMod 2] (interiorVertices T ⊕ J → ZMod 2) :=
    { toFun := fun z => Sum.elim (edgeSumMap T z) fun i =>
        ∑ u ∈ classVertices T cls i.1, ∑ e : interior T, if u ∈ e.1 then z e else 0
      map_add' := fun R S => by
        funext x
        rcases x with x | x
        · simp
        · simp [← sum_add_distrib, ite_add_ite]
      map_smul' := fun r R => by
        funext x
        rcases x with x | x
        · simp
        · simp [mul_sum] }
  have hΦ : ∀ z : Finset α → ZMod 2, Φ (fun e => z e.1) = Sum.elim
      (fun u => edgeSum (interior T) z u.1)
      (fun i => ∑ u ∈ classVertices T cls i.1, edgeSum (interior T) z u) := fun z => by
    funext x
    rcases x with x | x
    · exact edgeSumMap_apply z x
    · refine sum_congr rfl fun u _ => ?_
      simp only [edgeSum, sum_filter]
      exact (sum_subtype (interior T) (fun _ => Iff.rfl) (fun e => if u ∈ e then z e else 0)).symm
  have hbT : b ∈ vertices T := vertices_boundary_subset hb
  have hb0 : ∀ u : interiorVertices T, u.1 ≠ b := fun u h => (mem_sdiff.1 u.2).2 (h ▸ hb)
  have hmem : ∀ {i : ι} {u : α}, u ∈ classVertices T cls i → cls u = i := fun h =>
    (mem_filter.1 h).2
  have htop : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (interiorVertices T ⊕ J)).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rcases x with v | i
    · obtain ⟨z, hz, hzA⟩ := exists_chain_classes hT hcls hbT (mem_sdiff.1 v.2).1
      refine ⟨fun e => z e.1, ?_⟩
      rw [hΦ, Pi.basisFun_apply]
      funext x
      rcases x with u | j
      · rw [Sum.elim_inl, hz u.1 u.2, if_neg (hb0 u), zero_add, Pi.single_apply]
        simp only [Sum.inl.injEq, Subtype.coe_inj]
      · have h1 : b ∉ classVertices T cls j.1 := fun h => j.2 ((hmem h).symm.trans hbi)
        have h2 : v.1 ∉ classVertices T cls j.1 := fun h =>
          (mem_sdiff.1 v.2).2 (mem_filter.1 h).1
        simp [hzA j.1, h1, h2]
    · obtain ⟨v, hv, hvi⟩ := hsurj i.1
      obtain ⟨z, hz, hzA⟩ := exists_chain_classes hT hcls hbT (vertices_boundary_subset hv)
      refine ⟨fun e => z e.1, ?_⟩
      rw [hΦ, Pi.basisFun_apply]
      funext x
      rcases x with u | j
      · have : u.1 ≠ v := fun h => (mem_sdiff.1 u.2).2 (h ▸ hv)
        simp [hz u.1 u.2, hb0 u, this]
      · have h1 : b ∉ classVertices T cls j.1 := fun h => j.2 ((hmem h).symm.trans hbi)
        have h2 : v ∈ classVertices T cls j.1 ↔ j = i := by
          simp only [classVertices, mem_filter, hv, true_and, hvi]
          exact ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩
        simp [hzA j.1, h1, h2, Pi.single_apply]
  have hker : LinearMap.range (coboundaryMap T) ≤ LinearMap.ker Φ := by
    rintro _ ⟨R, rfl⟩
    let R' : Finset α → ZMod 2 := fun t => if h : t ∈ T then R ⟨t, h⟩ else 0
    have hR : R = fun t : T => R' t.1 := by funext t; simp [R', t.2]
    rw [LinearMap.mem_ker, hR, show coboundaryMap T (fun t : T => R' t.1) =
      fun e => coboundary T R' e.1 from funext (coboundaryMap_apply R'), hΦ]
    have hsplit : ∀ u, edgeSum (interior T) (coboundary T R') u =
        edgeSum (boundary T) (coboundary T R') u := fun u => by
      have h := edgeSum_coboundary h3 R' u
      rw [edgeSum, show edges T = interior T ∪ boundary T from
        (sdiff_union_of_subset boundary_subset_edges).symm, filter_union,
        sum_union (disjoint_filter_filter (by exact sdiff_disjoint))] at h
      exact CharTwo.add_eq_zero.1 h
    funext x
    rcases x with u | j
    · rw [Sum.elim_inl, Pi.zero_apply, hsplit, edgeSum, sum_eq_zero]
      intro e he
      exact absurd (mem_vertices.2 ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩)
        (mem_sdiff.1 u.2).2
    · rw [Sum.elim_inr, Pi.zero_apply, sum_congr rfl fun u _ => hsplit u]
      unfold edgeSum
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_eq_zero fun e he => ?_
      rw [← sum_filter, sum_const]
      obtain ⟨a, c, hac, hpair⟩ := card_eq_two.1 (mem_edges.1 (boundary_subset_edges he)).1
      have hce : cls a = cls c := hcls e he a (by simp [hpair]) c (by simp [hpair])
      have hset : (classVertices T cls j.1).filter (· ∈ e) =
          if cls a = j.1 then e else ∅ := by
        ext u
        simp only [classVertices, mem_filter]
        split_ifs with h
        · refine ⟨fun hu => hu.2, fun hu => ⟨⟨mem_vertices.2 ⟨e, he, hu⟩, ?_⟩, hu⟩⟩
          exact (hcls e he a (by simp [hpair]) u hu).symm.trans h
        · refine ⟨fun hu => ?_, fun hu => absurd hu (notMem_empty u)⟩
          exact absurd ((hcls e he a (by simp [hpair]) u hu.2).trans hu.1.2) h
      rw [hset]
      split_ifs
      · rw [(mem_edges.1 (boundary_subset_edges he)).1, two_nsmul, CharTwo.add_self_eq_zero]
      · rw [card_empty, zero_smul]
  have h2 := Φ.finrank_range_add_finrank_ker
  have h3' := (coboundaryMap T).finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono hker
  have h5 := (card_vertices_boundary_le h3 hd).1
  rw [finrank_ker_coboundaryMap hd hT] at h3'
  rw [htop, finrank_top] at h2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_sum] at h2 h3'
  have : Nonempty ι := ⟨i₀⟩
  have hJ : Fintype.card J + 1 = Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos (α := ι)
    omega
  rw [eulerChar_eq_interior_add]
  omega

end Canon.TriangleSurface
