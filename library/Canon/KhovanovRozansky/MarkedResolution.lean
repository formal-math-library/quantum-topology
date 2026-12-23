import Canon.KhovanovRozansky.LinkResolution
import Canon.Lemmas.CombinatorialMap.QuotientCount

/-!
# Resolutions of a link diagram with several marks on an arc

Khovanov and Rozansky place one or more marks on each oriented edge of a planar graph with wide
edges, and a variable at each mark.  The resolution `KhovanovRozansky.resolution` of a link
diagram carries exactly one mark on each arc of the diagram.  Here further marks are placed on
the arcs: each mark of a closed marked graph is replaced by a chain of consecutive marks.

## Main definitions

* `KhovanovRozansky.markedResolution.subdivide`: the closed graph in which each mark `m` of a
  closed graph is replaced by `r m + 1` consecutive marks.
* `KhovanovRozansky.markedResolution`: the resolution of an oriented link diagram with
  `r e + 1` marks on each arc `e`.
-/

namespace KhovanovRozansky

variable {M : Type}

/-- A list of all pairs `(m, k)`: the pairs `(m, e m)` for the marks `m` of one list without
repetitions that contains every mark, followed by the pairs `(m, f m k)` for the marks `m` of
another such list, when the values `f m k` are pairwise different and are exactly the indices
other than `e m`. -/
theorem nodup_and_mem_chainMarks (r : M → ℕ) (e : ∀ m, Fin (r m + 1))
    (f : ∀ m, Fin (r m) → Fin (r m + 1)) (hf : ∀ m, Function.Injective (f m))
    (hne : ∀ m k, f m k ≠ e m) (hsurj : ∀ m i, i = e m ∨ ∃ k, f m k = i)
    {l l' : List M} (hl : l.Nodup) (hl' : l'.Nodup) (hmem : ∀ m, m ∈ l) (hmem' : ∀ m, m ∈ l') :
    (l'.map (fun m => (⟨m, e m⟩ : Σ m : M, Fin (r m + 1))) ++
        l.flatMap fun m => (List.finRange (r m)).map fun k =>
          (⟨m, f m k⟩ : Σ m : M, Fin (r m + 1))).Nodup ∧
      ∀ x : Σ m : M, Fin (r m + 1),
        x ∈ l'.map (fun m => (⟨m, e m⟩ : Σ m : M, Fin (r m + 1))) ++
          l.flatMap fun m => (List.finRange (r m)).map fun k =>
            (⟨m, f m k⟩ : Σ m : M, Fin (r m + 1)) := by
  refine ⟨List.Nodup.append ?_ ?_ ?_, ?_⟩
  · exact hl'.map fun a b h => congrArg Sigma.fst h
  · rw [List.nodup_flatMap]
    refine ⟨fun m _ => (List.nodup_finRange _).map fun a b h => hf m (eq_of_heq (Sigma.mk.inj h).2),
      hl.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    intro x hxa hxb
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨k', -, h⟩ := List.mem_map.1 hxb
    exact hab (congrArg Sigma.fst h).symm
  · intro x hx hx'
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨m', -, hm'⟩ := List.mem_flatMap.1 hx'
    obtain ⟨k, -, h⟩ := List.mem_map.1 hm'
    obtain rfl : m' = m := congrArg Sigma.fst h
    exact hne _ k (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨m, i⟩
    rcases hsurj m i with rfl | ⟨k, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨m, hmem' m, rfl⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨m, hmem m, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩)

namespace markedResolution

/-- The wide edges of the subdivided graph: the thin edges that leave a wide edge start at the
first marks of their chains, and the thin edges that enter it end at the last marks of
theirs. -/
def subdivideWide (Γ : ClosedGraph M) (r : M → ℕ) : List (Fin 4 → Σ m : M, Fin (r m + 1)) :=
  Γ.wide.map fun t => ![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last _⟩, ⟨t 3, Fin.last _⟩]

/-- The arcs of the subdivided graph: an arc of the graph from the mark `j` to the mark `i` runs
from the last mark of the chain of `j` to the first mark of the chain of `i`, and in the chain
of each mark `m` there is an arc from each mark `(m, k)` to the next mark `(m, k + 1)`. -/
def subdivideArcs (Γ : ClosedGraph M) (r : M → ℕ) :
    List ((Σ m : M, Fin (r m + 1)) × (Σ m : M, Fin (r m + 1))) :=
  Γ.arcs.map (fun a => (⟨a.1, 0⟩, ⟨a.2, Fin.last _⟩)) ++
    (headMarks Γ.wide Γ.arcs).flatMap fun m =>
      (List.finRange (r m)).map fun k => (⟨m, k.succ⟩, ⟨m, k.castSucc⟩)

/-- The pieces of the subdivided graph end at the first marks of the chains and at the marks of
the chains other than the first. -/
theorem perm_headMarks_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    (headMarks (subdivideWide Γ r) (subdivideArcs Γ r)).Perm
      ((headMarks Γ.wide Γ.arcs).map (fun m => (⟨m, 0⟩ : Σ m : M, Fin (r m + 1))) ++
        (headMarks Γ.wide Γ.arcs).flatMap fun m => (List.finRange (r m)).map fun k =>
          (⟨m, k.succ⟩ : Σ m : M, Fin (r m + 1))) := by
  refine List.Perm.of_eq ?_
  simp [headMarks, subdivideWide, subdivideArcs, List.flatMap_map, List.map_flatMap,
    Function.comp_def]

/-- The pieces of the subdivided graph start at the last marks of the chains and at the marks of
the chains other than the last. -/
theorem perm_tailMarks_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    (tailMarks (subdivideWide Γ r) (subdivideArcs Γ r)).Perm
      ((tailMarks Γ.wide Γ.arcs).map (fun m => (⟨m, Fin.last _⟩ : Σ m : M, Fin (r m + 1))) ++
        (headMarks Γ.wide Γ.arcs).flatMap fun m => (List.finRange (r m)).map fun k =>
          (⟨m, k.castSucc⟩ : Σ m : M, Fin (r m + 1))) := by
  refine List.Perm.of_eq ?_
  simp [headMarks, tailMarks, subdivideWide, subdivideArcs, List.flatMap_map, List.map_flatMap,
    Function.comp_def]

/-- The first marks of the chains and the marks other than the first are all the marks of the
subdivided graph, each listed once. -/
theorem nodup_and_mem_headMarks_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    (headMarks (subdivideWide Γ r) (subdivideArcs Γ r)).Nodup ∧
      ∀ x, x ∈ headMarks (subdivideWide Γ r) (subdivideArcs Γ r) := by
  have h := nodup_and_mem_chainMarks r (fun _ => 0) (fun _ => Fin.succ)
    (fun _ => Fin.succ_injective _) (fun _ => Fin.succ_ne_zero)
    (fun _ i => Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i)
    Γ.nodup_headMarks Γ.nodup_headMarks Γ.mem_headMarks Γ.mem_headMarks
  exact ⟨(perm_headMarks_subdivide Γ r).nodup_iff.2 h.1,
    fun x => (perm_headMarks_subdivide Γ r).mem_iff.2 (h.2 x)⟩

/-- The last marks of the chains and the marks other than the last are all the marks of the
subdivided graph, each listed once. -/
theorem nodup_and_mem_tailMarks_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    (tailMarks (subdivideWide Γ r) (subdivideArcs Γ r)).Nodup ∧
      ∀ x, x ∈ tailMarks (subdivideWide Γ r) (subdivideArcs Γ r) := by
  have h := nodup_and_mem_chainMarks r (fun _ => Fin.last _) (fun _ => Fin.castSucc)
    (fun _ => Fin.castSucc_injective _) (fun _ k => (Fin.castSucc_lt_last k).ne)
    (fun _ i => Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i)
    Γ.nodup_headMarks Γ.nodup_tailMarks Γ.mem_headMarks Γ.mem_tailMarks
  exact ⟨(perm_tailMarks_subdivide Γ r).nodup_iff.2 h.1,
    fun x => (perm_tailMarks_subdivide Γ r).mem_iff.2 (h.2 x)⟩

/-- The sides of the marks of one chain of the subdivided graph lie along one face, and the faces
that the marks of the subdivided graph see are those of the graph. -/
theorem natCard_quot_alongFace_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    Nat.card (Quot (AlongFace (subdivideWide Γ r) (subdivideArcs Γ r))) =
      Nat.card (Quot (AlongFace Γ.wide Γ.arcs)) := by
  refine CombinatorialMapB.natCard_quot_eq_of_surjective
    (fun x : (Σ m : M, Fin (r m + 1)) × Bool => (x.1.1, x.2))
    (fun a => ⟨(⟨a.1, 0⟩, a.2), rfl⟩) ?_ ?_ ?_
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ (⟨h2, hmem⟩ | ⟨t', ht', h⟩)
    · rcases List.mem_append.1 hmem with h | h
      · obtain ⟨a, ha, hae⟩ := List.mem_map.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hae
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨h2, ha⟩)
      · obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨k, -, hk⟩ := List.mem_map.1 hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        obtain rfl : x2 = y2 := h2
        exact Relation.EqvGen.refl _
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨t, ht, ?_⟩)
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro ⟨⟨m, k⟩, b⟩ ⟨⟨m', k'⟩, b'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have key : ∀ i : Fin (r m + 1),
        Relation.EqvGen (AlongFace (subdivideWide Γ r) (subdivideArcs Γ r))
          ((⟨m, 0⟩ : Σ m : M, Fin (r m + 1)), b) (⟨m, i⟩, b) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Relation.EqvGen.refl _
      | succ i ih =>
        exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, List.mem_append_right _
          (List.mem_flatMap.2 ⟨m, Γ.mem_headMarks m,
            List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)⟩))
    exact (key k).symm.trans _ _ _ (key k')
  · rintro a b (⟨h2, hmem⟩ | ⟨t, ht, h⟩)
    · exact ⟨(⟨a.1, Fin.last _⟩, a.2), (⟨b.1, 0⟩, b.2), rfl, rfl, Relation.EqvGen.rel _ _
        (Or.inl ⟨h2, List.mem_append_left _ (List.mem_map.2 ⟨(b.1, a.1), hmem, rfl⟩)⟩)⟩
    · have ht' : (![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last _⟩, ⟨t 3, Fin.last _⟩] :
          Fin 4 → Σ m : M, Fin (r m + 1)) ∈ subdivideWide Γ r :=
        List.mem_map.2 ⟨t, ht, rfl⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(⟨t 3, Fin.last _⟩, true), (⟨t 0, 0⟩, true), rfl, rfl,
          Relation.EqvGen.rel _ _ (Or.inr ⟨_, ht', Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨(⟨t 2, Fin.last _⟩, false), (⟨t 1, 0⟩, false), rfl, rfl,
          Relation.EqvGen.rel _ _ (Or.inr ⟨_, ht', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩
      · exact ⟨(⟨t 0, 0⟩, false), (⟨t 1, 0⟩, true), rfl, rfl,
          Relation.EqvGen.rel _ _ (Or.inr ⟨_, ht', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
      · exact ⟨(⟨t 3, Fin.last _⟩, false), (⟨t 2, Fin.last _⟩, true), rfl, rfl,
          Relation.EqvGen.rel _ _ (Or.inr ⟨_, ht', Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)⟩

/-- The marks of one chain of the subdivided graph lie on one connected piece, and the connected
pieces of the subdivided graph are those of the graph. -/
theorem natCard_quot_onPiece_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    Nat.card (Quot (OnPiece (subdivideWide Γ r) (subdivideArcs Γ r))) =
      Nat.card (Quot (OnPiece Γ.wide Γ.arcs)) := by
  have hfst : ∀ (t : Fin 4 → M) (i : Fin 4),
      ((![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last _⟩, ⟨t 3, Fin.last _⟩] :
        Fin 4 → Σ m : M, Fin (r m + 1)) i).1 = t i := by
    intro t i
    fin_cases i <;> rfl
  refine CombinatorialMapB.natCard_quot_eq_of_surjective
    (fun x : Σ m : M, Fin (r m + 1) => x.1) (fun m => ⟨⟨m, 0⟩, rfl⟩) ?_ ?_ ?_
  · rintro x y (hmem | ⟨t', ht', i, j, rfl, rfl⟩)
    · rcases List.mem_append.1 hmem with h | h
      · obtain ⟨a, ha, hae⟩ := List.mem_map.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hae
        exact Relation.EqvGen.rel _ _ (Or.inl ha)
      · obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨k, -, hk⟩ := List.mem_map.1 hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact Relation.EqvGen.refl _
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      show Relation.EqvGen (OnPiece Γ.wide Γ.arcs) _ _
      rw [hfst, hfst]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨t, ht, i, j, rfl, rfl⟩)
  · rintro ⟨m, k⟩ ⟨m', k'⟩ h
    obtain rfl : m = m' := h
    have key : ∀ i : Fin (r m + 1),
        Relation.EqvGen (OnPiece (subdivideWide Γ r) (subdivideArcs Γ r))
          (⟨m, 0⟩ : Σ m : M, Fin (r m + 1)) ⟨m, i⟩ := by
      intro i
      induction i using Fin.induction with
      | zero => exact Relation.EqvGen.refl _
      | succ i ih =>
        exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (List.mem_append_right _
          (List.mem_flatMap.2 ⟨m, Γ.mem_headMarks m,
            List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩))))
    exact (key k).symm.trans _ _ _ (key k')
  · rintro a b (hmem | ⟨t, ht, i, j, rfl, rfl⟩)
    · exact ⟨⟨a, Fin.last _⟩, ⟨b, 0⟩, rfl, rfl, Relation.EqvGen.rel _ _
        (Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨(b, a), hmem, rfl⟩)))⟩
    · exact ⟨_, _, hfst t i, hfst t j, Relation.EqvGen.rel _ _
        (Or.inr ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, i, j, rfl, rfl⟩)⟩

/-- Placing further marks on the thin edges of a planar graph gives a planar graph. -/
theorem isPlanar_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    IsPlanar (subdivideWide Γ r) (subdivideArcs Γ r) := by
  unfold IsPlanar
  rw [natCard_quot_alongFace_subdivide, natCard_quot_onPiece_subdivide, subdivideWide,
    List.length_map]
  exact Γ.isPlanar

/-- The closed graph obtained from the closed graph `Γ` by placing `r m` further marks next to
each mark `m`: the mark `m` is replaced by the chain of `r m + 1` consecutive marks `(m, 0)`,
…, `(m, r m)`, met in this order along the orientation.  The piece that ends at `m` ends at the
first mark `(m, 0)` of the chain, the piece that starts at `m` starts at its last mark
`(m, r m)`, and each mark of the chain is joined to the next by a new arc.  The wide edges and
the loops without marks are those of `Γ`. -/
def subdivide (Γ : ClosedGraph M) (r : M → ℕ) : ClosedGraph (Σ m : M, Fin (r m + 1)) :=
  ClosedGraph.mk (subdivideWide Γ r) (subdivideArcs Γ r) Γ.loops
    (nodup_and_mem_headMarks_subdivide Γ r).1 (nodup_and_mem_headMarks_subdivide Γ r).2
    (nodup_and_mem_tailMarks_subdivide Γ r).1 (nodup_and_mem_tailMarks_subdivide Γ r).2
    (isPlanar_subdivide Γ r)

@[simp]
theorem wide_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    (subdivide Γ r).wide = subdivideWide Γ r :=
  rfl

@[simp]
theorem arcs_subdivide (Γ : ClosedGraph M) (r : M → ℕ) :
    (subdivide Γ r).arcs = subdivideArcs Γ r :=
  rfl

@[simp]
theorem loops_subdivide (Γ : ClosedGraph M) (r : M → ℕ) : (subdivide Γ r).loops = Γ.loops :=
  rfl

end markedResolution

/-- The resolution of an oriented link diagram `D` chosen by `s`, with `r e + 1` marks on each
arc `e` of `D`, the components without crossings included, as a closed marked graph.  Its marks
are the pairs `(e, k)`: the marks `(e, 0)`, …, `(e, r e)` lie on the arc `e` in this order along
the orientation, and two consecutive ones bound an arc of the graph.  A crossing `c` with `s c`
false is replaced by its oriented resolution `Γ⁰`, two arcs, each from the last mark on a strand
that arrives at the crossing to the first mark on the strand that leaves it on the same side,
and a crossing `c` with `s c` true by the resolution `Γ¹`, a wide edge bounded by the first
marks on the two strands that leave it and by the last marks on the two strands that arrive.

See more: khovanov-rozansky-matrix-factorizations-i p.10
See more: khovanov-rozansky-matrix-factorizations-i p.11
Convention: a link diagram has no boundary points: all its arcs are internal, and the marks are the marks on the arcs; every arc `e` of `D`, a component without crossings included, carries `r e + 1` marks, one or more; for `r = 0` this is `KhovanovRozansky.resolution`, the mark on `e` being named `(e, 0)`. -/
def markedResolution (D : Diagram.PD) (o : D.Orientation) (r : D.Edge → ℕ)
    (s : Fin D.numCrossings → Bool) : ClosedGraph (Σ e : D.Edge, Fin (r e + 1)) :=
  markedResolution.subdivide (resolution D o s) r

end KhovanovRozansky
