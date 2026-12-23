/-
Parts of a prime diagram with few ends.
-/
import Canon.Lemmas.Diagram.Sweep

/-!
# Parts of a prime diagram with at most six ends

In a prime diagram at least four arcs lead out of every part.  So a part out of which at most six
arcs lead is connected, and so is the rest: it is cut out by a disc.  If no crossing can be added to
it without more arcs leading out, then these arcs lead to different crossings: the part lies in a
ring of crossings, each joined to it by one arc.

## Main results

* `Diagram.PD.IsPrime.isDiscPart_of_numOut_lt`: parts with at most six ends are cut out by discs.
* `Diagram.PD.IsPrime.nodup_ring`: the ring.
-/

namespace Diagram

namespace PD

variable {D : PD} {S K : Set D.Crossing} {c : D.Crossing}

/-- As many arcs lead out of a set of crossings as out of the rest. -/
theorem numOut_compl (S : Set D.Crossing) : D.numOut Sᶜ = D.numOut S := by
  refine Set.ncard_congr (fun d _ => D.edge d) (fun d hd => ?_) (fun a b _ _ h => ?_) fun d hd => ?_
  · exact ⟨Set.notMem_compl_iff.1 hd.2, by rw [D.edge_edge]; exact hd.1⟩
  · rw [← D.edge_edge a, h, D.edge_edge]
  · exact ⟨D.edge d, ⟨hd.2, by rw [D.edge_edge]; exact fun h => h hd.1⟩, D.edge_edge d⟩

/-- If no arc joins two disjoint sets of crossings, then the arcs out of both together are those out
of one and those out of the other. -/
theorem numOut_union (h : ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∉ K) (hd : Disjoint S K) :
    D.numOut (S ∪ K) = D.numOut S + D.numOut K := by
  rw [numOut, numOut, numOut, ← Set.ncard_union_eq]
  · congr 1
    ext d
    have h1 := h d
    have h2 := h (D.edge d)
    rw [D.edge_edge] at h2
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  · exact Set.disjoint_left.2 fun d h1 h2 => Set.disjoint_left.1 hd h1.1 h2.1

/-- **In a prime diagram at least four arcs lead out of every part.** -/
theorem IsPrime.four_le_numOut (hP : D.IsPrime) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    4 ≤ D.numOut S := by
  classical
  have h1 := D.even_card_filter_edge S
  have h2 : D.numOut S =
      (Finset.univ.filter fun d : D.Dart => d.1 ∈ S ∧ (D.edge d).1 ∉ S).card := by
    rw [numOut, ← Set.ncard_coe_finset]
    simp
  rw [← h2] at h1
  obtain ⟨x, hx, hx'⟩ : ∃ d : D.Dart, d.1 ∈ S ∧ (D.edge d).1 ∉ S := by
    by_contra! hcon
    obtain ⟨a, ha⟩ := hS
    obtain ⟨b, hb⟩ := hS'
    exact hb (mem_of_closed_of_numPieces_le_one hP.1 (fun c hc i => hcon (c, i) hc) ha b)
  by_contra! hlt
  have h3 : D.numOut S ≤ 2 := by
    obtain ⟨k, hk⟩ := h1
    omega
  have h4 : {d : D.Dart | (d.1 ∈ S ∧ (D.edge d).1 ∉ S) ∧ d ≠ x}.ncard ≤ 1 := by
    have h5 := Set.ncard_sdiff_singleton_add_one (s := {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ S})
      (a := x) ⟨hx, hx'⟩ (Set.toFinite _)
    have h6 : {d : D.Dart | (d.1 ∈ S ∧ (D.edge d).1 ∉ S) ∧ d ≠ x} =
        {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ S} \ {x} := by
      ext d
      simp
    rw [h6]
    rw [numOut] at h3
    omega
  have : Nonempty D.Dart := ⟨x⟩
  obtain ⟨y, hy⟩ := (Set.ncard_le_one_iff_subset_singleton (Set.toFinite _)).1 h4
  refine hP.not_forall_eq_or_eq hx hx' y fun d hd hd' => ?_
  by_cases hdx : d = x
  · exact Or.inl hdx
  · exact Or.inr (hy ⟨⟨hd, hd'⟩, hdx⟩)

/-- In a prime diagram a set of crossings out of which fewer than eight arcs lead is connected. -/
theorem IsPrime.preconnected_of_numOut_lt (hP : D.IsPrime) (h : D.numOut S < 8) :
    ((SimpleGraph.fromRel D.Adj).induce S).Preconnected := by
  rw [SimpleGraph.preconnected_iff_closed]
  intro K hK hne hcl
  by_contra hKS
  obtain ⟨y, hyS, hyK⟩ : (S \ K).Nonempty := Set.sdiff_nonempty.2 fun h => hKS (hK.antisymm h)
  obtain ⟨x, hx⟩ := hne
  have h1 := numOut_union (D := D) (S := K) (K := S \ K) (fun d hd hd' => hd'.2 (hcl _ hd _ hd'.1
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hd'.2 (e ▸ hd), Or.inl ⟨d.2, rfl⟩⟩)))
    Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel hK] at h1
  have h2 := hP.four_le_numOut ⟨x, hx⟩ ⟨y, hyK⟩
  have h3 := hP.four_le_numOut (S := S \ K) ⟨y, hyS, hyK⟩ ⟨x, fun h => h.2 hx⟩
  omega

/-- **In a prime diagram every part out of which fewer than eight arcs lead is cut out by a
disc.** -/
theorem IsPrime.isDiscPart_of_numOut_lt (hP : D.IsPrime) (hS : S.Nonempty) (h : D.numOut S < 8) :
    D.IsDiscPart S :=
  ⟨hS, hP.preconnected_of_numOut_lt h, hP.preconnected_of_numOut_lt (by rwa [numOut_compl])⟩

/-- The number of arcs that lead from a crossing to a set of crossings. -/
noncomputable def numTo (D : PD) (c : D.Crossing) (S : Set D.Crossing) : ℕ :=
  {i : ZMod 4 | (D.edge (c, i)).1 ∈ S}.ncard

/-- The number of arcs that lead out of a part when a crossing is added to it. -/
theorem numOut_insert (hc : c ∉ S) (hloop : ∀ i, (D.edge (c, i)).1 ≠ c) :
    D.numOut (insert c S) + 2 * D.numTo c S = D.numOut S + 4 := by
  have hinj : Function.Injective fun i : ZMod 4 => ((c, i) : D.Dart) :=
    fun i j h => congrArg Prod.snd h
  have hinj' : Function.Injective fun i : ZMod 4 => D.edge (c, i) := fun i j h => hinj (by
    simpa only [D.edge_edge] using congrArg D.edge h)
  have h1 : {d : D.Dart | d.1 ∈ insert c S ∧ (D.edge d).1 ∉ insert c S} =
      {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ insert c S} ∪
        (fun i => (c, i)) '' {i | (D.edge (c, i)).1 ∈ S}ᶜ := by
    ext ⟨a, i⟩
    have h2 := hloop i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union, Set.mem_image,
      Set.mem_compl_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inr ⟨i, fun h => h' (Or.inr h), rfl, rfl⟩
      · exact Or.inl ⟨h, h'⟩
    · rintro (⟨h, h'⟩ | ⟨j, h, rfl, rfl⟩)
      · exact ⟨Or.inr h, h'⟩
      · exact ⟨Or.inl rfl, fun h' => h'.elim h2 h⟩
  have h2 : {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ S} =
      {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ insert c S} ∪
        (fun i => D.edge (c, i)) '' {i | (D.edge (c, i)).1 ∈ S} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨h, h'⟩
      by_cases hd : (D.edge d).1 = c
      · have h3 : D.edge (c, (D.edge d).2) = d := by rw [← hd, Prod.mk.eta, D.edge_edge]
        exact Or.inr ⟨_, by rwa [h3], h3⟩
      · exact Or.inl ⟨h, fun h3 => h3.elim hd h'⟩
    · rintro (⟨h, h'⟩ | ⟨i, h, rfl⟩)
      · exact ⟨h, fun h3 => h' (Or.inr h3)⟩
      · exact ⟨h, by rwa [D.edge_edge]⟩
  have h3 : {i : ZMod 4 | (D.edge (c, i)).1 ∈ S}.ncard +
      {i : ZMod 4 | (D.edge (c, i)).1 ∈ S}ᶜ.ncard = 4 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, ZMod.card]
  rw [numTo, numOut, numOut, h1, h2, Set.ncard_union_eq, Set.ncard_union_eq,
    Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj']
  · omega
  · rw [Set.disjoint_left]
    rintro _ ⟨-, h⟩ ⟨i, -, rfl⟩
    exact h (by rw [D.edge_edge]; exact Or.inl rfl)
  · rw [Set.disjoint_left]
    rintro _ ⟨h, -⟩ ⟨i, -, rfl⟩
    exact hc h

/-- **The ring.**  Let at most six arcs lead out of a part of a prime diagram, and more than six as
soon as a disc takes in a further crossing.  Then every crossing outside is joined to the part by at
most one arc. -/
theorem IsPrime.eq_of_edge_mem (hP : D.IsPrime) (hS : D.numOut S ≤ 6)
    (h : ∀ c ∉ S, D.IsDiscPart (insert c S) → 6 < D.numOut (insert c S)) {d e : D.Dart}
    (hd : d.1 ∈ S) (hd' : (D.edge d).1 ∉ S) (he : e.1 ∈ S) (hde : (D.edge d).1 = (D.edge e).1) :
    d = e := by
  by_contra hne
  have hloop := hP.edge_fst_ne (c := (D.edge d).1) (i := (D.edge d).2) (by
    rw [Prod.mk.eta, D.edge_edge]
    exact fun h => hd' (h ▸ hd))
  have h1 := numOut_insert hd' hloop
  rw [numTo] at h1
  have h2 : ({(D.edge d).2, (D.edge e).2} : Set (ZMod 4)) ⊆
      {i | (D.edge ((D.edge d).1, i)).1 ∈ S} := by
    rintro i (rfl | rfl)
    · change (D.edge ((D.edge d).1, (D.edge d).2)).1 ∈ S
      rwa [Prod.mk.eta, D.edge_edge]
    · change (D.edge ((D.edge d).1, (D.edge e).2)).1 ∈ S
      rwa [hde, Prod.mk.eta, D.edge_edge]
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_pair fun h => hne (by rw [← D.edge_edge d, Prod.ext hde h, D.edge_edge])] at h3
  have h4 := h _ hd' (hP.isDiscPart_of_numOut_lt (Set.insert_nonempty _ _) (by omega))
  omega

/-- The crossings of the ring are different. -/
theorem IsPrime.nodup_ring (hP : D.IsPrime) (hS : D.numOut S ≤ 6)
    (h : ∀ c ∉ S, D.IsDiscPart (insert c S) → 6 < D.numOut (insert c S)) {l : List D.Dart}
    (hl : D.IsRim S l) : (l.map fun d => (D.edge d).1).Nodup :=
  hl.nodup.map_on fun d hd e he hde => hP.eq_of_edge_mem hS h ((hl.mem_iff d).1 hd).1
    ((hl.mem_iff d).1 hd).2 ((hl.mem_iff e).1 he).1 hde

end PD

end Diagram
