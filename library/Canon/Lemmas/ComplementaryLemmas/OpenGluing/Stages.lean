/-
The stages in the gluing of two nodal surfaces keep distinct special points and matching labels.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Presents
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.ArcLabels

/-!
# Listings of the special points of a gluing stage

The special points of a stage in the gluing of two surfaces are its marked points and the branches
of its nodes.  They are distinct, they lie on components that have not been contracted, and the
labels on both sides of them are those that the boundaries and the nodes prescribe.  Contraction of
an unstable disc keeps all this, because an arc between two special points of the disc carries one
label.

## Main definitions

* `Listing`: a list of the special points of a stage with the labels on their two sides.

## Main results

* `Listing.contract`: a listing survives the contraction of an unstable disc.
* `nonempty_listing`: every stage that is reached from the first one has a listing.
* `exists_last_stage`: some stage that is reached has no disc that can be contracted.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ}

variable (S T) in
/-- The labels of `S` and `T` along one boundary circle. -/
def circleLabel (i : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) : Λ :=
  Sum.elim (fun i => S.label (i, ζ)) (fun i => T.label (i, ζ)) i

/-- A list of the special points of a stage, with the labels just before and just after each. -/
structure Listing (G : GluingStage S T) where
  /-- The nodes. -/
  Node : Type
  [finite : Finite Node]
  /-- The special points: incoming, outgoing, and the two branches of each node. -/
  point : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ Node × Bool → (Fin S.holes ⊕ Fin T.holes) × Circle
  /-- The labels just before the special points. -/
  before : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ Node × Bool → Λ
  /-- The labels just after the special points. -/
  after : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ Node × Bool → Λ
  openIn_eq : G.openIn = fun a => point (.inl (.inl a))
  openOut_eq : G.openOut = fun c => point (.inl (.inr c))
  node_eq : G.node = range fun n => s(point (.inr (n, false)), point (.inr (n, true)))
  injective : Injective point
  mem_special : ∀ u, point u ∈ (nodal S T).special (point u).1
  notMem_contracted : ∀ u, (point u).1 ∉ G.contracted
  before_point : ∀ u, Before (circleLabel S T (point u).1) (point u).2 (before u)
  after_point : ∀ u, After (circleLabel S T (point u).1) (point u).2 (after u)
  openIn_label : ∀ a, before (.inl (.inl a)) = α.src a ∧ after (.inl (.inl a)) = α.tgt a
  openOut_label : ∀ c, before (.inl (.inr c)) = γ.tgt c ∧ after (.inl (.inr c)) = γ.src c
  node_label : ∀ n b, before (.inr (n, b)) = after (.inr (n, !b))
  isDisc : ∀ i ∈ G.contracted, IsDisc S T i
  other : ∀ p : (Fin S.holes ⊕ Fin T.holes) × Circle, p.1 ∉ G.contracted →
    (∀ c, p.1 ≠ .inr (T.closedOut c)) → p ∉ range point →
    ∃ l, Before (circleLabel S T p.1) p.2 l ∧ After (circleLabel S T p.1) p.2 l

namespace Listing

variable {G H : GluingStage S T} (L : Listing G)

instance : Finite L.Node := L.finite

/-- The listing lists the special points of the stage. -/
theorem mem_special_iff (i : Fin S.holes ⊕ Fin T.holes) (p : (Fin S.holes ⊕ Fin T.holes) × Circle) :
    p ∈ G.special i ↔ p.1 = i ∧ p ∈ range L.point := by
  refine and_congr Iff.rfl ?_
  rw [L.openIn_eq, L.openOut_eq, L.node_eq]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨c, rfl⟩ | ⟨_, ⟨n, rfl⟩, hp⟩)
    · exact ⟨.inl (.inl a), rfl⟩
    · exact ⟨.inl (.inr c), rfl⟩
    · rcases Sym2.mem_iff.1 hp with rfl | rfl
      exacts [⟨.inr (n, false), rfl⟩, ⟨.inr (n, true), rfl⟩]
  · rintro ⟨(a | c) | ⟨n, b⟩, rfl⟩
    · exact .inl ⟨a, rfl⟩
    · exact .inr (.inl ⟨c, rfl⟩)
    · refine .inr (.inr ⟨_, mem_range_self n, ?_⟩)
      cases b
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

/-- A circle with a special point is not a closed outgoing boundary. -/
theorem ne_closedOut (u) (c : Fin γ.numClosed) : (L.point u).1 ≠ .inr (T.closedOut c) := by
  intro h
  have h1 := h ▸ L.mem_special u
  have h2 : L.point u = Prod.map .inr id (T.closedOut c, (L.point u).2) := Prod.ext h rfl
  rw [h2, mem_special_nodal_inr] at h1
  obtain ⟨s, hs⟩ := h1.2
  exact T.special_not_closed s ⟨c, (congrArg Prod.fst hs).symm⟩

/-- If a circle has at most two special points, the label just after one of them is the label just
before the other, or just before the same one if there is only one. -/
theorem after_eq_before {u v} (h : (L.point v).1 = (L.point u).1)
    (huv : ∀ w, (L.point w).1 = (L.point u).1 → w = u ∨ w = v) : L.after u = L.before v := by
  refine eq_of_after_of_before (F := circleLabel S T (L.point u).1) (fun ζ h1 h2 => ?_)
    (L.after_point u) (h ▸ L.before_point v)
  refine L.other ((L.point u).1, ζ) (L.notMem_contracted u) (L.ne_closedOut u) ?_
  rintro ⟨w, hw⟩
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hw
  rcases huv w h3 with rfl | rfl
  · exact h1 h4.symm
  · exact h2 h4.symm

/-- At most two special points on a circle: all but one of them agree. -/
theorem eq_of_encard_le {a v w} (h2 : (G.special (L.point a).1).encard ≤ 2)
    (hv : (L.point v).1 = (L.point a).1) (hw : (L.point w).1 = (L.point a).1) (hva : v ≠ a)
    (hwa : w ≠ a) : v = w := by
  by_contra hvw
  have h3 : ({L.point a, L.point v, L.point w} : Set _).encard = 3 :=
    encard_eq_three.2 ⟨_, _, _, L.injective.ne hva.symm, L.injective.ne hwa.symm,
      L.injective.ne hvw, rfl⟩
  have h4 : ({L.point a, L.point v, L.point w} : Set _).encard ≤ 2 := (encard_le_encard ?_).trans h2
  · rw [h3] at h4
    exact absurd h4 (by decide)
  rintro _ (rfl | rfl | rfl)
  exacts [(L.mem_special_iff _ _).2 ⟨rfl, a, rfl⟩, (L.mem_special_iff _ _).2 ⟨hv, v, rfl⟩,
    (L.mem_special_iff _ _).2 ⟨hw, w, rfl⟩]

include L in
/-- **A listing survives the contraction of an unstable disc.** -/
theorem contract (h : G.Contracts H) : Nonempty (Listing H) := by
  classical
  obtain ⟨q, r, hqr, hne, hd, h2, hc, hn, hin, hout⟩ := h
  obtain ⟨n₀, b₀, rfl, rfl⟩ : ∃ n b, L.point (.inr (n, b)) = q ∧ L.point (.inr (n, !b)) = r := by
    rw [L.node_eq] at hqr
    obtain ⟨n, hn⟩ := hqr
    rcases Sym2.eq_iff.1 hn with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨n, false, h, h'⟩, ⟨n, true, h', h⟩]
  set a : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ L.Node × Bool := .inr (n₀, b₀) with ha
  set a' : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ L.Node × Bool := .inr (n₀, !b₀) with ha'
  let ι : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ {n // n ≠ n₀} × Bool →
    (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ L.Node × Bool := Sum.map id (Prod.map Subtype.val id)
  have hι : Injective ι := injective_id.sumMap (Subtype.val_injective.prodMap injective_id)
  have hιb : ∀ u b, ι u ≠ .inr (n₀, b) := by
    rintro (u | ⟨n, b'⟩) b h
    · exact Sum.inl_ne_inr h
    · exact n.2 (congrArg Prod.fst (Sum.inr_injective h))
  have hιs : ∀ v, v ≠ a → v ≠ a' → v ∈ range ι := by
    rintro (v | ⟨n, b⟩) h h'
    · exact ⟨.inl v, rfl⟩
    · refine ⟨.inr (⟨n, ?_⟩, b), rfl⟩
      rintro rfl
      cases b <;> cases b₀ <;> simp_all
  have hab : L.before a' = L.after a := by
    have := L.node_label n₀ !b₀
    rwa [Bool.not_not] at this
  have hba : L.before a = L.after a' := L.node_label n₀ b₀
  set c : (Fin S.holes ⊕ Fin T.holes) × Circle → (Fin S.holes ⊕ Fin T.holes) × Circle :=
    fun p => if p.1 = (L.point a).1 then L.point a' else p with hc'
  have hc1 : ∀ v, (L.point v).1 = (L.point a).1 → c (L.point v) = L.point a' := fun v h => if_pos h
  have hc2 : ∀ v, (L.point v).1 ≠ (L.point a).1 → c (L.point v) = L.point v := fun v h => if_neg h
  have hla : ∀ v, v ≠ a → (L.point v).1 = (L.point a).1 →
      L.before v = L.after a ∧ L.after v = L.before a := fun v hv h => by
    have hw : ∀ w, (L.point w).1 = (L.point a).1 → w = a ∨ w = v := fun w hw =>
      or_iff_not_imp_left.2 fun hwa => L.eq_of_encard_le h2 hw h hwa hv
    exact ⟨(L.after_eq_before h hw).symm,
      L.after_eq_before h.symm fun w hw' => (hw w (hw'.trans h)).symm⟩
  refine ⟨{
    Node := {n // n ≠ n₀}
    point := c ∘ L.point ∘ ι
    before := L.before ∘ ι
    after := L.after ∘ ι
    openIn_eq := hin.trans (congrArg (c ∘ ·) L.openIn_eq)
    openOut_eq := hout.trans (congrArg (c ∘ ·) L.openOut_eq)
    node_eq := ?_
    injective := ?_
    mem_special := ?_
    notMem_contracted := ?_
    before_point := ?_
    after_point := ?_
    openIn_label := L.openIn_label
    openOut_label := L.openOut_label
    node_label := fun n b => L.node_label n b
    isDisc := ?_
    other := ?_ }⟩
  · rw [hn, L.node_eq]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨n, rfl⟩, hz⟩, rfl⟩
      refine ⟨⟨n, ?_⟩, rfl⟩
      rintro rfl
      refine hz ?_
      cases b₀
      exacts [rfl, Sym2.eq_swap]
    · rintro ⟨n, rfl⟩
      refine ⟨_, ⟨⟨n, rfl⟩, fun h => ?_⟩, rfl⟩
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [n.2 (congrArg Prod.fst (Sum.inr_injective (L.injective h))),
        n.2 (congrArg Prod.fst (Sum.inr_injective (L.injective h)))]
  · intro u v huv
    refine hι ?_
    by_cases hu : (L.point (ι u)).1 = (L.point a).1 <;>
      by_cases hv : (L.point (ι v)).1 = (L.point a).1
    · exact L.eq_of_encard_le h2 hu hv (hιb u _) (hιb v _)
    · have := (hc1 _ hu).symm.trans (huv.trans (hc2 _ hv))
      exact absurd (L.injective this).symm (hιb v _)
    · have := (hc1 _ hv).symm.trans (huv.symm.trans (hc2 _ hu))
      exact absurd (L.injective this).symm (hιb u _)
    · exact L.injective ((hc2 _ hu).symm.trans (huv.trans (hc2 _ hv)))
  · intro u
    by_cases hu : (L.point (ι u)).1 = (L.point a).1
    · simp only [comp_apply, hc1 _ hu, L.mem_special]
    · simp only [comp_apply, hc2 _ hu, L.mem_special]
  · intro u
    rw [hc]
    by_cases hu : (L.point (ι u)).1 = (L.point a).1
    · simpa only [comp_apply, hc1 _ hu, mem_insert_iff] using not_or.2 ⟨hne, L.notMem_contracted a'⟩
    · simpa only [comp_apply, hc2 _ hu, mem_insert_iff] using not_or.2 ⟨hu, L.notMem_contracted _⟩
  · intro u
    by_cases hu : (L.point (ι u)).1 = (L.point a).1
    · simpa only [comp_apply, hc1 _ hu, (hla _ (hιb u _) hu).1, ← hab] using L.before_point a'
    · simpa only [comp_apply, hc2 _ hu] using L.before_point _
  · intro u
    by_cases hu : (L.point (ι u)).1 = (L.point a).1
    · simpa only [comp_apply, hc1 _ hu, (hla _ (hιb u _) hu).2, hba] using L.after_point a'
    · simpa only [comp_apply, hc2 _ hu] using L.after_point _
  · rw [hc]
    rintro i (rfl | hi)
    exacts [hd, L.isDisc i hi]
  · intro p hp hp' hp2
    rw [hc] at hp
    obtain ⟨h3, h4⟩ := not_or.1 hp
    by_cases hpr : p ∈ range L.point
    · obtain ⟨v, rfl⟩ := hpr
      have hva : v ≠ a := fun h => h3 (congrArg (fun v => (L.point v).1) h)
      obtain rfl : v = a' := by
        by_contra hva'
        obtain ⟨u, rfl⟩ := hιs v hva hva'
        exact hp2 ⟨u, hc2 _ h3⟩
      refine ⟨L.before a', L.before_point a', ?_⟩
      rw [hab, L.after_eq_before (u := a) (v := a) rfl, hba]
      · exact L.after_point a'
      · refine fun w hw => or_self_iff.2 (by_contra fun hwa => ?_)
        obtain ⟨u, rfl⟩ := hιs w hwa fun h => h3 (h ▸ hw)
        exact hp2 ⟨u, hc1 _ hw⟩
    · exact L.other p h4 hp' hpr

end Listing

/-- Near a special point the labels are locally constant, except at the point itself. -/
theorem eventually_label {α β : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    {i : Fin S.holes} (hi : i ∉ range S.closedOut) (ζ : Circle) :
    ∀ᶠ η in 𝓝[≠] ζ, ∀ᶠ η' in 𝓝 η, S.label (i, η') = S.label (i, η) := by
  have hfin : {η | (i, η) ∈ range (specialPoints S.openIn S.openOut S.node)}.Finite :=
    (finite_range _).preimage (Prod.mk_right_injective i).injOn
  exact (hfin.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite ζ)).mono fun η hη =>
    S.label_locallyConstant i η hi hη

/-- The special points of the first stage as those of `S` and those of `T`. -/
def split {a b c m n : ℕ} : (Fin a ⊕ Fin c) ⊕ (Fin m ⊕ Fin n ⊕ Fin b) × Bool →
    (Fin a ⊕ Fin b ⊕ Fin m × Bool) ⊕ (Fin b ⊕ Fin c ⊕ Fin n × Bool)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr c) => .inr (.inr (.inl c))
  | .inr (.inl k, b) => .inl (.inr (.inr (k, b)))
  | .inr (.inr (.inl k), b) => .inr (.inr (.inr (k, b)))
  | .inr (.inr (.inr o), false) => .inl (.inr (.inl o))
  | .inr (.inr (.inr o), true) => .inr (.inl o)

theorem bijective_split {a b c m n : ℕ} : Bijective (split (a := a) (b := b) (c := c) (m := m)
    (n := n)) := by
  constructor
  · rintro ((u | u) | ⟨u | u | u, _ | _⟩) ((v | v) | ⟨v | v | v, _ | _⟩) h <;>
      simp_all [split]
  · rintro ((u | u | ⟨u, b⟩) | (u | u | ⟨u, b⟩))
    exacts [⟨.inl (.inl u), rfl⟩, ⟨.inr (.inr (.inr u), false), rfl⟩, ⟨.inr (.inl u, b), rfl⟩,
      ⟨.inr (.inr (.inr u), true), rfl⟩, ⟨.inl (.inr u), rfl⟩, ⟨.inr (.inr (.inl u), b), rfl⟩]

variable (S T) in
/-- The special points of the first stage. -/
def nodalPoint : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ (Fin S.nodes ⊕ Fin T.nodes ⊕ Fin β.numOpen) ×
    Bool → (Fin S.holes ⊕ Fin T.holes) × Circle :=
  Sum.elim (Prod.map .inl id ∘ specialPoints S.openIn S.openOut S.node)
    (Prod.map .inr id ∘ specialPoints T.openIn T.openOut T.node) ∘ split

theorem injective_nodalPoint : Injective (nodalPoint S T) := by
  refine Injective.comp ?_ bijective_split.1
  refine ((Sum.inl_injective.prodMap injective_id).comp S.injective_special).sumElim
    ((Sum.inr_injective.prodMap injective_id).comp T.injective_special) fun s t h => ?_
  exact Sum.inl_ne_inr (congrArg Prod.fst h)

theorem nodalPoint_mem_special (u) :
    nodalPoint S T u ∈ (nodal S T).special (nodalPoint S T u).1 := by
  rw [nodalPoint, comp_apply]
  rcases split u with s | s
  exacts [(mem_special_nodal_inl _ _).2 ⟨rfl, s, rfl⟩, (mem_special_nodal_inr _ _).2 ⟨rfl, s, rfl⟩]

/-- There are labels on the two sides of every point on a circle that is not closed. -/
theorem exists_sides (p : (Fin S.holes ⊕ Fin T.holes) × Circle)
    (hp : ∀ c, p.1 ≠ .inr (T.closedOut c)) : ∃ l l', Before (circleLabel S T p.1) p.2 l ∧
      After (circleLabel S T p.1) p.2 l' := by
  have h : ∀ᶠ η in 𝓝[≠] p.2, ∀ᶠ η' in 𝓝 η,
      circleLabel S T p.1 η' = circleLabel S T p.1 η := by
    obtain ⟨i | i, ζ⟩ := p
    · refine eventually_label S (i := i) ?_ ζ
      rintro ⟨c, -⟩
      exact (Fin.cast T.numClosed_in_eq_zero c).elim0
    · refine eventually_label T (i := i) ?_ ζ
      rintro ⟨c, rfl⟩
      exact hp c rfl
  obtain ⟨l, hl⟩ := exists_before h
  obtain ⟨l', hl'⟩ := exists_after h
  exact ⟨l, l', hl, hl'⟩

theorem nodalPoint_ne_closedOut (u) (c : Fin γ.numClosed) :
    (nodalPoint S T u).1 ≠ .inr (T.closedOut c) := by
  rw [nodalPoint, comp_apply]
  rcases split u with s | s
  · exact Sum.inl_ne_inr
  · exact fun h => T.special_not_closed s ⟨c, (Sum.inr_injective h).symm⟩

/-- **The first stage has a listing.** -/
theorem nonempty_listing_nodal : Nonempty (Listing (nodal S T)) := by
  choose l l' hl hl' using fun u => exists_sides (nodalPoint S T u) (nodalPoint_ne_closedOut u)
  refine ⟨{
    Node := Fin S.nodes ⊕ Fin T.nodes ⊕ Fin β.numOpen
    point := nodalPoint S T
    before := l
    after := l'
    openIn_eq := rfl
    openOut_eq := rfl
    node_eq := ?_
    injective := injective_nodalPoint
    mem_special := nodalPoint_mem_special
    notMem_contracted := fun u h => h
    before_point := hl
    after_point := hl'
    openIn_label := fun a => ⟨(hl _).unique ?_, (hl' _).unique ?_⟩
    openOut_label := fun a => ⟨(hl _).unique ?_, (hl' _).unique ?_⟩
    node_label := ?_
    isDisc := fun i h => h.elim
    other := ?_ }⟩
  · ext z
    constructor
    · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨o, rfl⟩)
      exacts [⟨.inl k, rfl⟩, ⟨.inr (.inl k), rfl⟩, ⟨.inr (.inr o), rfl⟩]
    · rintro ⟨k | k | o, rfl⟩
      exacts [.inl (.inl ⟨k, rfl⟩), .inl (.inr ⟨k, rfl⟩), .inr ⟨o, rfl⟩]
  · exact (S.label_openIn a).mono fun t ht => ht.1
  · exact (S.label_openIn a).mono fun t ht => ht.2
  · exact (T.label_openOut a).mono fun t ht => ht.1
  · exact (T.label_openOut a).mono fun t ht => ht.2
  · intro n b
    have h : ∀ {u v}, (∀ᶠ t in 𝓝[>] (0 : ℝ), circleLabel S T (nodalPoint S T u).1
        ((nodalPoint S T u).2 * Circle.exp (-t)) = circleLabel S T (nodalPoint S T v).1
          ((nodalPoint S T v).2 * Circle.exp t)) → l u = l' v := fun {u v} h => by
      obtain ⟨t, h1, h2, h3⟩ := (h.and ((hl u).and (hl' v))).exists
      exact h2.symm.trans (h1.trans h3)
    refine h ?_
    rcases n with k | k | o
    · cases b
      exacts [(S.label_node k).mono fun t ht => ht.1, (S.label_node k).mono fun t ht => ht.2]
    · cases b
      exacts [(T.label_node k).mono fun t ht => ht.1, (T.label_node k).mono fun t ht => ht.2]
    · cases b
      · exact (S.label_openOut o).mp ((T.label_openIn o).mono fun t h1 h2 => h2.1.trans h1.2.symm)
      · exact (S.label_openOut o).mp ((T.label_openIn o).mono fun t h1 h2 => h1.1.trans h2.2.symm)
  · rintro ⟨i | i, ζ⟩ - hp hp'
    · refine ⟨_, before_and_after (S.label_locallyConstant i ζ ?_ ?_)⟩
      · exact fun ⟨c, _⟩ => (Fin.cast T.numClosed_in_eq_zero c).elim0
      · rintro ⟨s, hs⟩
        obtain ⟨u, hu⟩ := bijective_split.2 (.inl s)
        exact hp' ⟨u, by rw [nodalPoint, comp_apply, hu, Sum.elim_inl, comp_apply, hs]; rfl⟩
    · refine ⟨_, before_and_after (T.label_locallyConstant i ζ ?_ ?_)⟩
      · rintro ⟨c, rfl⟩
        exact hp c rfl
      · rintro ⟨s, hs⟩
        obtain ⟨u, hu⟩ := bijective_split.2 (.inr s)
        exact hp' ⟨u, by rw [nodalPoint, comp_apply, hu, Sum.elim_inr, comp_apply, hs]; rfl⟩

/-- **Every stage that is reached has a listing.** -/
theorem nonempty_listing {G : GluingStage S T} (h : Relation.ReflTransGen Contracts (nodal S T) G) :
    Nonempty (Listing G) := by
  induction h with
  | refl => exact nonempty_listing_nodal
  | tail _ h ih => exact ih.some.contract h

/-- Contractions come to an end: from every stage that is reached, a stage can be reached that has
no disc to contract. -/
theorem exists_last {G : GluingStage S T} (h : Relation.ReflTransGen Contracts (nodal S T) G) :
    ∃ H : GluingStage S T, Relation.ReflTransGen Contracts G H ∧ ∀ K, ¬ H.Contracts K := by
  obtain ⟨_, ⟨H, hH, rfl⟩, hmax⟩ := (toFinite {C | ∃ H : GluingStage S T,
    Relation.ReflTransGen Contracts G H ∧ H.contracted = C}).exists_maximal ⟨_, G, .refl, rfl⟩
  refine ⟨H, hH, fun K hK => ?_⟩
  have hle := hmax ⟨K, hH.tail hK, rfl⟩
  obtain ⟨q, r, hqr, -, -, -, hc, -⟩ := hK
  rw [hc] at hle
  obtain ⟨L⟩ := nonempty_listing (h.trans hH)
  obtain ⟨-, u, rfl⟩ := (L.mem_special_iff q.1 q).1
    ⟨rfl, .inr (.inr ⟨_, hqr, Sym2.mem_mk_left q r⟩)⟩
  exact L.notMem_contracted u (hle (subset_insert _ _) (mem_insert _ _))

variable (S T) in
/-- **Some stage that is reached has no disc that can be contracted.** -/
theorem exists_last_stage : ∃ G : GluingStage S T, Relation.ReflTransGen Contracts (nodal S T) G ∧
    ∀ H, ¬ G.Contracts H := exists_last .refl

end ComplementaryLemmas.GluingStage
