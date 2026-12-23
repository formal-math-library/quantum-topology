/-
Caterpillars are tree claspers, and for the vertical lines through the centres of their disk-leaves
they are simple.
-/
import Canon.Lemmas.Clasper.RankedTree
import Canon.Lemmas.Clasper.Caterpillar

/-!
# Caterpillars are tree claspers

The caterpillar with `m` nodes (`Clasper.caterpillar`) is a flat graph clasper on the hexagonal
lattice whose edges are ranked from its root outwards, so its nodes and edges form a simply
connected set, and it is a tree clasper.  A flat graph clasper on the hexagonal lattice is also a
graph clasper for the vertical lines through the centres of its disk-leaves, and each disk-leaf
meets these lines in its centre only.  This gives simple strict tree claspers with any number of
nodes.

## Main definitions and results

* `Clasper.IsHexLayout.four_le`: different constituents of a layout have different centres.
* `Clasper.layoutLines`, `Clasper.layoutLinesClasper`, `Clasper.isSimple_layoutLinesClasper`: the lines
  through the centres of the disk-leaves of a layout, and the simple graph clasper for them.
* `Clasper.isTree_hexLatticeClasper_of_rank`: a flat graph clasper on the hexagonal lattice with
  ranked edges is a tree clasper.
* `Clasper.isTree_caterpillar`: the caterpillars are tree claspers.
* `Clasper.lineCaterpillar`, `Clasper.isTree_lineCaterpillar`, `Clasper.isSimple_lineCaterpillar`:
  the caterpillar with `m` nodes and `m + 2` disk-leaves for the lines through their centres.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The lines through the centres of the disk-leaves of a layout -/

section LayoutLines

variable {nl nd nn ne : ℕ} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ}

/-- Different constituents of a layout on the hexagonal lattice have different centres: the
squared lattice distance of their centres is at least `4`. -/
theorem IsHexLayout.four_le (h : IsHexLayout ends k m n) {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn}
    (hc : c ≠ c') : 4 ≤ (m c - m c') ^ 2 + 3 * (n c - n c') ^ 2 := by
  by_contra hlt
  obtain ⟨x, y, he, rfl, rfl⟩ := h.2 c c' hc (by omega)
  have hxy : x ≠ y := fun e => hc (congrArg endConstituent e)
  obtain ⟨-, h2, h3⟩ := h.1 x y hxy he
  have hm : m (endConstituent x) - m (endConstituent y) =
      hexRe (k (endConstituent y) + 2 * ((endSlot y : ℕ) : ℤ)) := by
    rw [h2]
    ring
  have hn : n (endConstituent x) - n (endConstituent y) =
      hexIm (k (endConstituent y) + 2 * ((endSlot y : ℕ) : ℤ)) := by
    rw [h3]
    ring
  rw [hm, hn] at hlt
  rcases hexRe_hexIm_cases (k (endConstituent y) + 2 * ((endSlot y : ℕ) : ℤ)) with
    ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;>
  · rw [e1, e2] at hlt
    norm_num at hlt

/-- The vertical lines through the centres of the disk-leaves of a layout on the hexagonal
lattice. -/
def layoutLines (m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ) : Set (ℝ × ℂ) :=
  {p | ∃ d : Fin nd, p.2 = hexPoint (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d)))}

/-- The star chart of a constituent of a layout meets the lines through the centres of the
disk-leaves only if the constituent is a disk-leaf, and then in the vertical segment over its
centre. -/
theorem IsHexLayout.hexChart_mem_layoutLines_iff (h : IsHexLayout ends k m n)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    hexChart (k c) (m c) (n c) p ∈ layoutLines m n ↔ (∃ d, c = Sum.inr (Sum.inl d)) ∧ p.2 = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    have hd' : hexDir (k c) * p.2 + hexPoint (m c) (n c) =
        hexPoint (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d))) := hd
    by_cases hcd : c = Sum.inr (Sum.inl d)
    · refine ⟨⟨d, hcd⟩, ?_⟩
      rw [hcd] at hd'
      have h0 : hexDir (k (Sum.inr (Sum.inl d))) * p.2 = 0 := by linear_combination hd'
      rcases mul_eq_zero.1 h0 with h1 | h1
      · have := norm_hexDir (k (Sum.inr (Sum.inl d)))
        rw [h1, norm_zero] at this
        exact absurd this (by norm_num)
      · exact h1
    · exfalso
      refine hexChart_snd_ne_zero (k := k c) (h.four_le hcd) (norm_lt_of_mem_chartDomain c hp) ?_
      show hexDir (k c) * p.2 + hexPoint (m c - m (Sum.inr (Sum.inl d)))
        (n c - n (Sum.inr (Sum.inl d))) = 0
      rw [hexPoint_sub]
      linear_combination hd'
  · rintro ⟨⟨d, rfl⟩, hp0⟩
    refine ⟨d, ?_⟩
    show hexDir _ * p.2 + hexPoint _ _ = hexPoint _ _
    rw [hp0, mul_zero, zero_add]

/-- The flat graph clasper of a layout on the hexagonal lattice, as a graph clasper for the
vertical lines through the centres of its disk-leaves. -/
def layoutLinesClasper (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ) (h : IsHexLayout ends k m n) :
    GraphClasper stdOr (layoutLines m n) :=
  hexLatticeClasper (layoutLines m n) ends k m n h
    (fun l p hp hmem => by
      obtain ⟨⟨d, hd⟩, -⟩ := (h.hexChart_mem_layoutLines_iff (Sum.inl l) hp).1 hmem
      exact absurd hd (by simp))
    (fun v p hp hmem => by
      obtain ⟨⟨d, hd⟩, -⟩ := (h.hexChart_mem_layoutLines_iff (Sum.inr (Sum.inr v)) hp).1 hmem
      exact absurd hd (by simp))
    (fun d => ⟨{0}, by simp, fun p hp => by
      rw [h.hexChart_mem_layoutLines_iff (Sum.inr (Sum.inl d)) hp]
      simp⟩)

/-- Each disk-leaf of the flat graph clasper of a layout meets the lines through the centres of
the disk-leaves in its centre only. -/
theorem layoutLinesClasper_diskLeaf_inter (h : IsHexLayout ends k m n) (d : Fin nd) :
    (layoutLinesClasper ends k m n h).diskLeaf d ∩ layoutLines m n =
      {hexChart (k (Sum.inr (Sum.inl d))) (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d)))
        (0, 0)} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hz⟩
    have h2 := ((h.hexChart_mem_layoutLines_iff (Sum.inr (Sum.inl d))
      (stdDisc_subset_diskLeafDomain hq)).1 hz).2
    exact congrArg _ (Prod.ext hq.1 h2)
  · rintro rfl
    exact ⟨⟨_, zero_mem_stdDisc, rfl⟩, (h.hexChart_mem_layoutLines_iff (Sum.inr (Sum.inl d))
      (stdDisc_subset_diskLeafDomain zero_mem_stdDisc)).2 ⟨⟨d, rfl⟩, rfl⟩⟩

/-- The flat graph clasper of a layout is simple for the lines through the centres of its
disk-leaves. -/
theorem isSimple_layoutLinesClasper (h : IsHexLayout ends k m n) :
    (layoutLinesClasper ends k m n h).IsSimple :=
  fun d => ⟨_, layoutLinesClasper_diskLeaf_inter h d⟩

end LayoutLines

/-! ### Flat graph claspers with ranked edges -/

section Ranked

variable {nl nd nn ne : ℕ} {γ : Set (ℝ × ℂ)}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ}
  {h : IsHexLayout ends k m n}
  {hl : ∀ l, ∀ p ∈ leafDomain,
      hexChart (k (Sum.inl l)) (m (Sum.inl l)) (n (Sum.inl l)) p ∉ γ}
  {hn : ∀ v, ∀ p ∈ nodeDomain, hexChart (k (Sum.inr (Sum.inr v))) (m (Sum.inr (Sum.inr v)))
      (n (Sum.inr (Sum.inr v))) p ∉ γ}
  {hd : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      hexChart (k (Sum.inr (Sum.inl d))) (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d))) p ∈
        γ ↔ p.2 ∈ F}

/-- **Flat graph claspers with ranked edges are tree claspers.**  Call the constituent at the
end `false` of an edge its home and the constituent at its end `true` its partner.  A flat graph
clasper on the hexagonal lattice is a tree clasper if all its constituents are reached from one
of them through constituents joined by edges, its edges have an injective rank `r` such that
every edge has larger rank than the other edges with an end at its partner, the home of one edge
`e₀` is a leaf or a disk-leaf, and the home of every other edge is the partner of another
edge. -/
theorem isTree_hexLatticeClasper_of_rank (c₀ : Fin nl ⊕ Fin nd ⊕ Fin nn)
    (hc : ∀ c, Relation.ReflTransGen (IsJoined ends) c₀ c) (r : Fin ne → ℕ)
    (hr : Function.Injective r)
    (hrank : ∀ x y, (ends y).2 = true → (ends x).1 ≠ (ends y).1 →
      endConstituent x = endConstituent y → r (ends x).1 < r (ends y).1)
    (e₀ : Fin ne) (hroot : ∀ v s, ends (Sum.inr (Sum.inr (v, s))) ≠ (e₀, false))
    (hhome : ∀ e, e ≠ e₀ → ∃ y, (ends y).2 = true ∧ (ends y).1 ≠ e ∧
      endConstituent y = endConstituent (ends.symm (e, false))) :
    (hexLatticeClasper γ ends k m n h hl hn hd).IsTree := by
  have hsc : SimplyConnectedSpace ↥((⋃ v, (hexLatticeClasper γ ends k m n h hl hn hd).node v) ∪
      ⋃ e, (hexLatticeClasper γ ends k m n h hl hn hd).edge e) :=
    (isAtlas_hexLattice γ ends k m n h hl hn hd).simplyConnectedSpace_of_rank r hr hrank e₀ hroot
      hhome
  refine ⟨⟨?_, isPreconnected_carrier_hexLatticeClasper c₀ hc⟩, hsc⟩
  obtain ⟨⟨z, hz⟩⟩ := (inferInstance : Nonempty ↥((⋃ v,
    (hexLatticeClasper γ ends k m n h hl hn hd).node v) ∪
      ⋃ e, (hexLatticeClasper γ ends k m n h hl hn hd).edge e))
  rcases hz with hz | hz
  · exact ⟨z, Or.inl (Or.inr hz)⟩
  · exact ⟨z, Or.inr hz⟩

end Ranked

/-! ### Caterpillars -/

section Caterpillar

variable {nl nr : ℕ} (m : ℕ)

/-- The end `false` of the edge `0` of the caterpillar, the edge at the root, does not lie at a
node. -/
theorem cat_root (h : nl + nr = 1) (v : Fin m) (s : Fin 3) :
    catEnds (nl := nl) m h (Sum.inr (Sum.inr (v, s))) ≠ (⟨0, by omega⟩, false) := by
  intro heq
  have h1 : catEdge (nl := nl) (nr := nr) m (Sum.inr (Sum.inr (v, s))) = 0 :=
    congrArg (fun p : Fin (2 * m + 1) × Bool => (p.1 : ℕ)) heq
  have h2 : catSide (nl := nl) (nr := nr) m (Sum.inr (Sum.inr (v, s))) = false :=
    congrArg Prod.snd heq
  simp only [catEdge, catSide, decide_eq_false_iff_not] at h1 h2
  split_ifs at h1
  omega

/-- The end `false` of every edge of the caterpillar other than the edge `0` lies at a node at
whose slot `0` another edge has its end `true`. -/
theorem cat_home (h : nl + nr = 1) (e : Fin (2 * m + 1)) (he : e ≠ ⟨0, by omega⟩) :
    ∃ y, (catEnds (nl := nl) m h y).2 = true ∧ (catEnds m h y).1 ≠ e ∧
      endConstituent y = endConstituent ((catEnds m h).symm (e, false)) := by
  obtain ⟨x, hxdef⟩ : ∃ x, (catEnds (nl := nl) m h).symm (e, false) = x := ⟨_, rfl⟩
  have hx : catEnds m h x = (e, false) := by rw [← hxdef, Equiv.apply_symm_apply]
  have h1 : catEdge m x = (e : ℕ) := congrArg (fun p : Fin (2 * m + 1) × Bool => (p.1 : ℕ)) hx
  have h2 : catSide m x = false := congrArg Prod.snd hx
  have he' : (e : ℕ) ≠ 0 := fun h0 => he (Fin.ext h0)
  rw [hxdef]
  rcases x with l | d | ⟨j, s⟩
  · simp only [catEdge] at h1
    omega
  · have := d.isLt
    simp only [catEdge, catSide, decide_eq_false_iff_not] at h1 h2
    split_ifs at h1 <;> omega
  · refine ⟨Sum.inr (Sum.inr (j, 0)), ?_, ?_, rfl⟩
    · show catSide (nl := nl) (nr := nr) m (Sum.inr (Sum.inr (j, 0))) = true
      simp [catSide]
    · intro heq
      have h3 : catEdge (nl := nl) (nr := nr) m (Sum.inr (Sum.inr (j, 0))) = (e : ℕ) :=
        congrArg Fin.val heq
      have := j.isLt
      simp only [catEdge, catSide, decide_eq_false_iff_not, Fin.val_zero, if_true] at h1 h2 h3
      split_ifs at h1 <;> omega

/-- **The caterpillars are tree claspers**, with any number of nodes. -/
theorem isTree_caterpillar (h : nl + nr = 1) : (caterpillar m h).IsTree :=
  isTree_hexLatticeClasper_of_rank _ (cat_reach m h) (catRank m) (catRank_injective m)
    (catRank_lt m h) ⟨0, by omega⟩ (cat_root m h) (cat_home m h)

/-- The vertical lines through the centres of the `m + 2` disk-leaves of the caterpillar with `m`
nodes whose root is a disk-leaf. -/
def catLines : Set (ℝ × ℂ) := layoutLines (catRe (nl := 0) (nr := 1) m) (catIm m)

/-- The caterpillar with `m` nodes and `m + 2` disk-leaves, as a graph clasper for the vertical
lines through the centres of its disk-leaves. -/
def lineCaterpillar : GraphClasper stdOr (catLines m) :=
  layoutLinesClasper (catEnds (nl := 0) (nr := 1) m rfl) (catDir m) (catRe m) (catIm m)
    (isHexLayout_caterpillar m rfl)

/-- The caterpillar for the lines through the centres of its disk-leaves is a tree clasper. -/
theorem isTree_lineCaterpillar : (lineCaterpillar m).IsTree := by
  unfold lineCaterpillar layoutLinesClasper
  exact isTree_hexLatticeClasper_of_rank _ (cat_reach m rfl) (catRank m) (catRank_injective m)
    (catRank_lt m rfl) ⟨0, by omega⟩ (cat_root m rfl) (cat_home m rfl)

/-- Each disk-leaf of the caterpillar meets the lines through the centres of the disk-leaves in
one point. -/
theorem isSimple_lineCaterpillar : (lineCaterpillar m).IsSimple :=
  isSimple_layoutLinesClasper _

end Caterpillar

end Clasper
