import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice

/-!
# Branches of trees with loops and bands as leaves

A branch hangs at an oriented edge: at a node the edge is followed by two children, and a leaf is
either a loop or one side of a cycle of two edges, whose other side has one further edge end,
the leg. A branch is simple when every edge between two of its vertices occurs only once and is
not an edge of a leaf. A vector is balanced on a branch when it takes the same value on the two
children of a node, not less than on the edge above them, and the same value on the two edges of
a band, whose double is not less than the sum at its two legs.

## Main definitions

* `Branch`: a branch, with its edge ends.
* `Branch.Hangs`: the branch is found in a graph at an oriented edge.
* `Branch.Simple`, `Branch.Balanced`: the two conditions.
* `Branch.vec`: the coordinates of the curve around a branch.

## Main results

* `Branch.Hangs.congr`, `Branch.Hangs.map`: branches of two graphs that agree on them, and of a
  graph with renamed edges.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- A branch: a loop, a side of a band with the leg of the other side, or a node with two
children. -/
inductive Branch (E : Type*)
  | loop (l : E × Bool)
  | band (a b h : E × Bool)
  | node (p₁ p₂ : E × Bool) (t₁ t₂ : Branch E)

namespace Branch

/-- The edges between the vertices of a branch. -/
def stems : Branch E → List E
  | .loop _ => []
  | .band _ _ _ => []
  | .node p₁ p₂ t₁ t₂ => p₁.1 :: p₂.1 :: (t₁.stems ++ t₂.stems)

/-- The edges of the leaves of a branch. -/
def leafEdges : Branch E → List E
  | .loop l => [l.1]
  | .band a b _ => [a.1, b.1]
  | .node _ _ t₁ t₂ => t₁.leafEdges ++ t₂.leafEdges

/-- All edges of a branch below its oriented edge. -/
def edges (t : Branch E) : List E :=
  t.stems ++ t.leafEdges

/-- The legs at the other sides of the bands. -/
def legs : Branch E → List (E × Bool)
  | .loop _ => []
  | .band _ _ h => [h]
  | .node _ _ t₁ t₂ => t₁.legs ++ t₂.legs

/-- The branch with renamed edge ends. -/
def map (f : E × Bool → E × Bool) : Branch E → Branch E
  | .loop l => .loop (f l)
  | .band a b h => .band (f a) (f b) (f h)
  | .node p₁ p₂ t₁ t₂ => .node (f p₁) (f p₂) (t₁.map f) (t₂.map f)

/-- The branch is found in `Γ` beyond the oriented edge `d`. -/
def Hangs (Γ : TrivalentRibbonGraph E) : E × Bool → Branch E → Prop
  | d, .loop l => Γ.rot (otherEnd d) = l ∧ Γ.rot l = otherEnd l ∧ Γ.rot (otherEnd l) = otherEnd d
  | d, .band a b h => Γ.rot (otherEnd d) = a ∧ Γ.rot a = b ∧ Γ.rot b = otherEnd d ∧
      Γ.rot (otherEnd a) = otherEnd b ∧ Γ.rot (otherEnd b) = h
  | d, .node p₁ p₂ t₁ t₂ => (Γ.rot (otherEnd d) = p₁ ∧ Γ.rot p₁ = p₂ ∧
      Γ.rot p₂ = otherEnd d) ∧ t₁.Hangs Γ p₁ ∧ t₂.Hangs Γ p₂

/-- The edges between the vertices, with the edge above the branch, are different from each
other and from the edges of the leaves. -/
def Simple (d : E × Bool) (t : Branch E) : Prop :=
  (d.1 :: t.stems).Nodup ∧ ∀ e ∈ d.1 :: t.stems, e ∉ t.leafEdges

/-- The vector takes equal values on the children of each node, not less than above them, and
on the edges of each band, at least half the sum at its legs. -/
def Balanced (v : E → ℤ) : E × Bool → Branch E → Prop
  | _, .loop _ => True
  | d, .band a b h => v a.1 = v b.1 ∧ v d.1 + v h.1 ≤ 2 * v a.1
  | d, .node p₁ p₂ t₁ t₂ => (v p₁.1 = v p₂.1 ∧ v d.1 ≤ v p₁.1) ∧ t₁.Balanced v p₁ ∧
      t₂.Balanced v p₂

/-- The coordinates of the curve around a branch: one on each edge of a leaf and two on each
edge between the vertices, with multiplicity. -/
def vec [DecidableEq E] : Branch E → E → ℤ
  | .loop l => Pi.single l.1 1
  | .band a b _ => Pi.single a.1 1 + Pi.single b.1 1
  | .node p₁ p₂ t₁ t₂ => t₁.vec + t₂.vec + 2 • (Pi.single p₁.1 1 + Pi.single p₂.1 1)

variable {Γ Γ' : TrivalentRibbonGraph E} {d p₁ p₂ : E × Bool} {t t₁ t₂ : Branch E}

/-- The edges below a node are its two children and their edges. -/
theorem mem_edges_node {e : E} : e ∈ (Branch.node p₁ p₂ t₁ t₂).edges ↔
    e = p₁.1 ∨ e = p₂.1 ∨ e ∈ t₁.edges ∨ e ∈ t₂.edges := by
  simp only [edges, stems, leafEdges, List.mem_cons, List.mem_append]
  tauto

/-- A loop has one edge. -/
theorem edges_loop {l : E × Bool} : (Branch.loop l).edges = [l.1] := rfl

/-- A band has two edges. -/
theorem edges_band {a b h : E × Bool} : (Branch.band a b h).edges = [a.1, b.1] := rfl

/-- The children of a simple node are simple, with edges apart. -/
theorem Simple.node (h : Simple d (.node p₁ p₂ t₁ t₂)) :
    (Simple p₁ t₁ ∧ Simple p₂ t₂) ∧ (p₁.1 ≠ p₂.1 ∧ d.1 ≠ p₁.1 ∧ d.1 ≠ p₂.1) ∧
      (d.1 ∉ t₁.edges ∧ d.1 ∉ t₂.edges) ∧ (p₁.1 ∉ t₁.edges ∧ p₁.1 ∉ t₂.edges) ∧
      (p₂.1 ∉ t₁.edges ∧ p₂.1 ∉ t₂.edges) := by
  obtain ⟨hn, hl⟩ := h
  simp only [stems, List.nodup_cons, List.mem_cons, List.nodup_append, List.mem_append, not_or]
    at hn
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, hs1, hs2, -⟩ := hn
  simp only [stems, leafEdges, List.mem_cons, List.mem_append, not_or] at hl
  have ld := hl d.1 (Or.inl rfl)
  have l1 := hl p₁.1 (Or.inr (Or.inl rfl))
  have l2 := hl p₂.1 (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨⟨⟨List.nodup_cons.2 ⟨h6, hs1⟩, fun e he => ?_⟩,
    ⟨List.nodup_cons.2 ⟨h9, hs2⟩, fun e he => ?_⟩⟩, ⟨h5, h1, h2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    exacts [l1.1, (hl e (Or.inr (Or.inr (Or.inr (Or.inl he))))).1]
  · rcases List.mem_cons.1 he with rfl | he
    exacts [l2.2, (hl e (Or.inr (Or.inr (Or.inr (Or.inr he))))).2]
  all_goals simp [edges, *]

/-- Two graphs with the same turns at the ends of a branch have it both. -/
theorem Hangs.congr (ht : t.Hangs Γ d) (h0 : Γ'.rot (otherEnd d) = Γ.rot (otherEnd d))
    (h : ∀ x : E × Bool, x.1 ∈ t.edges → Γ'.rot x = Γ.rot x) : t.Hangs Γ' d := by
  induction t generalizing d with
  | loop l =>
    obtain ⟨e1, e2, e3⟩ := ht
    exact ⟨h0.trans e1, (h l (by simp [edges_loop])).trans e2,
      (h (otherEnd l) (by simp [edges_loop, otherEnd])).trans e3⟩
  | band a b hh =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ht
    exact ⟨h0.trans e1, (h a (by simp [edges_band])).trans e2,
      (h b (by simp [edges_band])).trans e3,
      (h (otherEnd a) (by simp [edges_band, otherEnd])).trans e4,
      (h (otherEnd b) (by simp [edges_band, otherEnd])).trans e5⟩
  | node q₁ q₂ s₁ s₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, t1, t2⟩ := ht
    refine ⟨⟨h0.trans e1, (h q₁ (mem_edges_node.2 (Or.inl rfl))).trans e2,
      (h q₂ (mem_edges_node.2 (Or.inr (Or.inl rfl)))).trans e3⟩,
      ih₁ t1 (h _ (mem_edges_node.2 (Or.inl rfl)))
        fun x hx => h x (mem_edges_node.2 (Or.inr (Or.inr (Or.inl hx)))),
      ih₂ t2 (h _ (mem_edges_node.2 (Or.inr (Or.inl rfl))))
        fun x hx => h x (mem_edges_node.2 (Or.inr (Or.inr (Or.inr hx))))⟩

/-- A renaming of the edge ends that comes from one of the edges commutes with the exchange of
the two ends. -/
theorem relabel_otherEnd {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E}
    (hρ : ∀ x, (ρ x).1 = σ x.1) (x : E × Bool) : ρ (otherEnd x) = otherEnd (ρ x) := by
  have h : (ρ (otherEnd x)).1 = (ρ x).1 := by rw [hρ, hρ]; rfl
  have hne : ρ (otherEnd x) ≠ ρ x := fun e => otherEnd_ne x (ρ.injective e)
  generalize ρ (otherEnd x) = u at h hne ⊢
  generalize ρ x = v at h hne ⊢
  obtain ⟨e, b⟩ := u
  obtain ⟨e', b'⟩ := v
  simp only at h
  subst h
  cases b <;> cases b' <;> simp_all [otherEnd]

/-- A branch is found in the graph with renamed edges under the new names. -/
theorem Hangs.map (ht : t.Hangs Γ d) {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E}
    (hρ : ∀ x, (ρ x).1 = σ x.1) : (t.map ρ).Hangs (Γ.conj ρ) (ρ d) := by
  have ho := fun x => (relabel_otherEnd hρ x).symm
  induction t generalizing d with
  | loop l =>
    obtain ⟨e1, e2, e3⟩ := ht
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ho, conj_rot, e1, e2, e3]
  | band a b h =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ho, conj_rot, e1, e2, e3, e4, e5]
  | node q₁ q₂ s₁ s₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, t1, t2⟩ := ht
    refine ⟨⟨?_, ?_, ?_⟩, ih₁ t1, ih₂ t2⟩ <;> simp only [ho, conj_rot, e1, e2, e3]

/-- The edge after a leg is the edge of a band. -/
theorem Hangs.rot_legs (ht : t.Hangs Γ d) {h : E × Bool} (hh : h ∈ t.legs) :
    (Γ.rot h).1 ∈ t.leafEdges := by
  induction t generalizing d with
  | loop l => simp [legs] at hh
  | band a b h' =>
    obtain ⟨-, -, -, e4, e5⟩ := ht
    obtain rfl : h = h' := by simpa [legs] using hh
    have : Γ.rot h = otherEnd a := by rw [← e5, ← e4, Γ.rot_rot_rot]
    simp [leafEdges, this, otherEnd]
  | node q₁ q₂ s₁ s₂ ih₁ ih₂ =>
    obtain ⟨-, t1, t2⟩ := ht
    rcases List.mem_append.1 hh with hh | hh
    exacts [List.mem_append_left _ (ih₁ t1 hh), List.mem_append_right _ (ih₂ t2 hh)]

/-- The renamed edges between the vertices and of the leaves. -/
theorem stems_map {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E} (hρ : ∀ x, (ρ x).1 = σ x.1) :
    (t.map ρ).stems = t.stems.map σ ∧ (t.map ρ).leafEdges = t.leafEdges.map σ := by
  induction t with
  | loop l => simp [Branch.map, stems, leafEdges, hρ]
  | band a b h => simp [Branch.map, stems, leafEdges, hρ]
  | node q₁ q₂ s₁ s₂ ih₁ ih₂ => simp [Branch.map, stems, leafEdges, hρ, ih₁, ih₂]

/-- All renamed edges. -/
theorem edges_map {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E} (hρ : ∀ x, (ρ x).1 = σ x.1) :
    (t.map ρ).edges = t.edges.map σ := by
  simp [edges, stems_map hρ]

/-- A renamed simple branch is simple. -/
theorem Simple.map (h : Simple d t) {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E}
    (hρ : ∀ x, (ρ x).1 = σ x.1) : Simple (ρ d) (t.map ρ) := by
  obtain ⟨hn, hl⟩ := h
  have e : (ρ d).1 :: (t.map ρ).stems = (d.1 :: t.stems).map σ := by simp [hρ, stems_map hρ]
  refine ⟨e ▸ hn.map σ.injective, fun x hx hx' => ?_⟩
  rw [e] at hx
  rw [(stems_map hρ).2] at hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact hl y hy (by simpa using hx')

/-- A vector with renamed edges is balanced on the renamed branch. -/
theorem Balanced.map {v : E → ℤ} (h : t.Balanced v d) {ρ : Equiv.Perm (E × Bool)}
    {σ : Equiv.Perm E} (hρ : ∀ x, (ρ x).1 = σ x.1) :
    (t.map ρ).Balanced (fun e => v (σ.symm e)) (ρ d) := by
  induction t generalizing d with
  | loop l => trivial
  | band a b h' => simpa [Branch.map, Balanced, hρ] using h
  | node q₁ q₂ s₁ s₂ ih₁ ih₂ =>
    obtain ⟨h0, t1, t2⟩ := h
    exact ⟨by simpa [hρ] using h0, ih₁ t1, ih₂ t2⟩

/-- Balance only depends on the values on the branch and at the legs. -/
theorem Balanced.congr {v w : E → ℤ} (h : t.Balanced v d) (h0 : w d.1 = v d.1)
    (he : ∀ e ∈ t.edges, w e = v e) (hl : ∀ x ∈ t.legs, w x.1 = v x.1) : t.Balanced w d := by
  induction t generalizing d with
  | loop l => trivial
  | band a b h' =>
    obtain ⟨e1, e2⟩ := h
    rw [Balanced, h0, he a.1 (by simp [edges_band]), he b.1 (by simp [edges_band]),
      hl h' (by simp [legs])]
    exact ⟨e1, e2⟩
  | node q₁ q₂ s₁ s₂ ih₁ ih₂ =>
    obtain ⟨e, t1, t2⟩ := h
    have a1 := he q₁.1 (mem_edges_node.2 (Or.inl rfl))
    have a2 := he q₂.1 (mem_edges_node.2 (Or.inr (Or.inl rfl)))
    refine ⟨by rw [h0, a1, a2]; exact e,
      ih₁ t1 a1 (fun x hx => he x (mem_edges_node.2 (Or.inr (Or.inr (Or.inl hx)))))
        fun x hx => hl x (List.mem_append_left _ hx),
      ih₂ t2 a2 (fun x hx => he x (mem_edges_node.2 (Or.inr (Or.inr (Or.inr hx)))))
        fun x hx => hl x (List.mem_append_right _ hx)⟩

end Branch

end ConjectureProofs.FGDuality.Cut
