/-
The linking cocycle and the station cochain of the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.GridCocycle

/-!
# The linking cocycle

The crossings between faces off the arcs add up along inclusions, as the rows pass equally often
over the gaps on both sides of an undecorated point.  So on the exterior they give an integer
cocycle, read on the barycentres.  On the boundary the arcs of the first members give a second
cochain, which counts the passages from a column into its arc at the `O`.

## Main definitions

* `LowDimensionalTopology.GridJoin.linkValue`, `stationValue`.

## Main results

* `LowDimensionalTopology.GridJoin.crossings_add`, `linkValue_add`, `stationValue_add`.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n}

/-- The value of the linking cocycle from a vertex of the exterior to another. -/
noncomputable def linkValue (G : Grid.Diagram n) (v w : Fin (exterior G).numVertices) : ℤ :=
  if (vertexPair G v).2 ⊆ (vertexPair G w).2 then crossings G (vertexPair G v).2 (vertexPair G w).2
  else -crossings G (vertexPair G w).2 (vertexPair G v).2

/-- The linking cocycle vanishes on a vertex. -/
theorem linkValue_self (v : Fin (exterior G).numVertices) : linkValue G v v = 0 := by
  simp [linkValue, crossings]

/-- The passages from the column `c` into its arc at the `O` between two boundary vertices. -/
noncomputable def stationValue (G : Grid.Diagram n) (c : Fin n)
    (v w : Fin (exterior G).numVertices) : ℤ :=
  (if (vertexPair G v).1 = {.inl c} ∧ (vertexPair G w).1 = {.inl c, .inr (G.O c)} then 1 else 0) -
    if (vertexPair G w).1 = {.inl c} ∧ (vertexPair G v).1 = {.inl c, .inr (G.O c)} then 1 else 0

/-- Consecutive pairs are equal only if they start alike. -/
theorem eq_of_pair_eq (hn : 3 ≤ n) {a b : Fin n}
    (h : ({a, a + 1} : Finset (Fin n)) = {b, b + 1}) : a = b := by
  have h₁ := h ▸ mem_insert_self a {a + 1}
  simp only [mem_insert, mem_singleton] at h₁
  refine h₁.resolve_right fun e => ?_
  have h₂ := (Finset.ext_iff.1 h (a + 1)).1 (by simp)
  simp only [mem_insert, mem_singleton, e] at h₂
  rcases h₂ with h₂ | h₂
  · rw [add_assoc, add_eq_left] at h₂
    have h₃ := congrArg Fin.val h₂
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n by omega)] at h₃
  · exact add_one_ne hn _ h₂

/-- The gap of a face with a gap. -/
theorem faceGap_of_gap (hn : 3 ≤ n) {σ : Finset (Vertex n)} {s : Fin n}
    (h : σ.toLeft = {s, s + 1}) : faceGap σ = s := by
  have hex : ∃ s, σ.toLeft = {s, s + 1} := ⟨s, h⟩
  rw [faceGap, dif_pos hex]
  exact eq_of_pair_eq hn (hex.choose_spec.symm.trans h)

/-- The gap of a face with one column is after it. -/
theorem faceGap_of_column (hn : 3 ≤ n) {σ : Finset (Vertex n)} {c : Fin n}
    (h : σ.toLeft = {c}) : faceGap σ = c := by
  have h₁ : ¬ ∃ s, σ.toLeft = {s, s + 1} := fun ⟨s, hs⟩ => by
    have := congrArg Finset.card (h.symm.trans hs)
    rw [card_singleton, card_pair (add_one_ne hn s).symm] at this
    omega
  have h₂ : σ.toLeft.Nonempty := by simp [h]
  rw [faceGap, dif_neg h₁, dif_pos h₂]
  exact mem_singleton.1 (h ▸ h₂.choose_spec)

/-- The slab of a face with a slab. -/
theorem faceSlab_of_slab (hn : 3 ≤ n) {σ : Finset (Vertex n)} {k : Fin n}
    (h : σ.toRight = {k, k + 1}) : faceSlab σ = k := by
  have hex : ∃ k, σ.toRight = {k, k + 1} := ⟨k, h⟩
  rw [faceSlab, dif_pos hex]
  exact eq_of_pair_eq hn (hex.choose_spec.symm.trans h)

/-- The slab of a face with one row is after it. -/
theorem faceSlab_of_row (hn : 3 ≤ n) {σ : Finset (Vertex n)} {k : Fin n}
    (h : σ.toRight = {k}) : faceSlab σ = k := by
  have h₁ : ¬ ∃ j, σ.toRight = {j, j + 1} := fun ⟨j, hj⟩ => by
    have := congrArg Finset.card (h.symm.trans hj)
    rw [card_singleton, card_pair (add_one_ne hn j).symm] at this
    omega
  have h₂ : σ.toRight.Nonempty := by simp [h]
  rw [faceSlab, dif_neg h₁, dif_pos h₂]
  exact mem_singleton.1 (h ▸ h₂.choose_spec)

omit [NeZero n] in
/-- A row passes alike over the gaps on both sides of a column where it has no decoration. -/
theorem rowCross_eq_of_ne {c d r : Fin n} (hd : d.val + 1 = c.val ∨ (c.val = 0 ∧ d.val + 1 = n))
    (h₁ : r ≠ G.O c) (h₂ : r ≠ G.X c) : rowCross G d r = rowCross G c r := by
  have ho : (G.O.symm r).val ≠ c.val := fun e => h₁ (by
    rw [← Fin.ext e, Equiv.apply_symm_apply])
  have hx : (G.X.symm r).val ≠ c.val := fun e => h₂ (by
    rw [← Fin.ext e, Equiv.apply_symm_apply])
  have := (G.O.symm r).isLt
  have := (G.X.symm r).isLt
  simp only [rowCross, Fin.le_def]
  rcases hd with hd | ⟨hc, hd⟩ <;> split_ifs <;> omega

/-- The crossings add up along inclusions of faces off the arcs. -/
theorem crossings_add (hn : 3 ≤ n) {u v w : Finset (Vertex n)} (hu : IsOffArcs G u)
    (hv : IsOffArcs G v) (hw : IsOffArcs G w) (huv : u ⊆ v) (hvw : v ⊆ w) :
    crossings G u w = crossings G u v + crossings G v w := by
  obtain ⟨-, S, K, hwT⟩ := mem_joinFaces.1 hw.1
  have hwl := (toLeft_subset_toLeft hwT).trans (toLeft_squareFace S K).subset
  have hvl := (toLeft_subset_toLeft hvw).trans hwl
  have hvr := (toRight_subset_toRight (hvw.trans hwT)).trans (toRight_squareFace S K).subset
  -- a set between the two ends
  have cases₂ : ∀ {T : Finset (Fin n)} {a : Fin n}, T ⊆ {a, a + 1} →
      T = ∅ ∨ (∃ c, T = {c}) ∨ T = {a, a + 1} := fun {T a} hT => by
    by_cases ha : a ∈ T <;> by_cases hb : a + 1 ∈ T
    · exact .inr (.inr (subset_antisymm hT (insert_subset ha (singleton_subset_iff.2 hb))))
    · refine .inr (.inl ⟨a, subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2 ha)⟩)
      have := hT hx
      simp only [mem_insert, mem_singleton] at this ⊢
      exact this.resolve_right fun e => hb (e ▸ hx)
    · refine .inr (.inl ⟨a + 1, subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2 hb)⟩)
      have := hT hx
      simp only [mem_insert, mem_singleton] at this ⊢
      exact this.resolve_left fun e => ha (e ▸ hx)
    · refine .inl (eq_empty_of_forall_notMem fun x hx => ?_)
      have := hT hx
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
  suffices h : faceGap w = faceGap v ∨ faceSlab v = faceSlab u ∨
      squareWinding G (faceGap w) (faceSlab v) - squareWinding G (faceGap w) (faceSlab u) =
        squareWinding G (faceGap v) (faceSlab v) - squareWinding G (faceGap v) (faceSlab u) by
    simp only [crossings]
    rcases h with h | h | h
    · rw [h]; ring
    · rw [h]; ring
    · linarith
  -- no face off the arcs is one column or one row
  have hone : ∀ {σ : Finset (Vertex n)}, IsOffArcs G σ → σ.toLeft = ∅ →
      σ.toRight.card ≠ 1 := fun {σ} hσ hl h1 => by
    obtain ⟨r, hr⟩ := card_eq_one.1 h1
    refine hσ.2 ?_
    rw [← toLeft_disjSum_toRight (u := σ), hl, hr, empty_disjSum, map_singleton]
    exact singleton_mem_arcFaces G _
  have hone' : ∀ {σ : Finset (Vertex n)}, IsOffArcs G σ → σ.toRight = ∅ →
      σ.toLeft.card ≠ 1 := fun {σ} hσ hr h1 => by
    obtain ⟨r, hl⟩ := card_eq_one.1 h1
    refine hσ.2 ?_
    rw [← toLeft_disjSum_toRight (u := σ), hl, hr, disjSum_empty, map_singleton]
    exact singleton_mem_arcFaces G _
  have hnon : ∀ {σ : Finset (Vertex n)}, IsOffArcs G σ → σ.toLeft = ∅ → σ.toRight ≠ ∅ :=
    fun {σ} hσ hl hr => by
      refine (mem_joinFaces.1 hσ.1).1.ne_empty ?_
      rw [← toLeft_disjSum_toRight (u := σ), hl, hr, empty_disjSum, map_empty]
  have huvl := toLeft_subset_toLeft huv
  have huvr := toRight_subset_toRight huv
  rcases cases₂ hvl with hl | ⟨c, hl⟩ | hl
  · -- rows only: the lower face is the same
    refine .inr (.inl ?_)
    have hul : u.toLeft = ∅ := subset_empty.1 (hl ▸ huvl)
    rcases cases₂ (huvr.trans hvr) with hr | ⟨r, hr⟩ | hr
    · exact absurd hr (hnon hu hul)
    · exact absurd (by simp [hr]) (hone hu hul)
    · rw [faceSlab_of_slab hn hr, faceSlab_of_slab hn (subset_antisymm hvr (hr ▸ huvr))]
  · -- one column
    rcases cases₂ hvr with hr | ⟨r, hr⟩ | hr
    · exact absurd (by simp [hl]) (hone' hv hr)
    · refine .inr (.inl ?_)
      rcases subset_singleton_iff.1 (hr ▸ huvr) with hr' | hr'
      · rcases subset_singleton_iff.1 (hl ▸ huvl) with hl' | hl'
        · exact absurd hr' (hnon hu hl')
        · exact absurd (by simp [hl']) (hone' hu hr')
      · rw [faceSlab_of_row hn hr, faceSlab_of_row hn hr']
    · rcases cases₂ (hr ▸ huvr) with hr' | ⟨r, hr'⟩ | hr'
      · rcases subset_singleton_iff.1 (hl ▸ huvl) with hl' | hl'
        · exact absurd hr' (hnon hu hl')
        · exact absurd (by simp [hl']) (hone' hu hr')
      · have hrK : r ∈ ({K, K + 1} : Finset (Fin n)) := hr ▸ huvr (by simp [hr'])
        simp only [mem_insert, mem_singleton] at hrK
        rcases hrK with rfl | rfl
        · exact .inr (.inl (by rw [faceSlab_of_slab hn hr, faceSlab_of_row hn hr']))
        have hul : u.toLeft = {c} := by
          rcases subset_singleton_iff.1 (hl ▸ huvl) with h | h
          · exact absurd (by simp [hr']) (hone hu h)
          · exact h
        have hnot : ∀ r, r = G.O c ∨ r = G.X c → r ≠ K + 1 := fun r hr₀ e => hu.2 <| by
          refine mem_arcFaces.2 ⟨(mem_joinFaces.1 hu.1).1, c, r, hr₀, ?_⟩
          rw [← toLeft_disjSum_toRight (u := u), hul, hr', e]
          intro x
          rcases x with x | x <;> simp
        have hcS : c ∈ ({S, S + 1} : Finset (Fin n)) :=
          hwl (toLeft_subset_toLeft hvw (by simp [hl]))
        have hgap : faceGap w = c ∨ faceGap w + 1 = c := by
          rcases cases₂ hwl with h | ⟨c', h⟩ | h
          · exact absurd (toLeft_subset_toLeft hvw (by simp [hl] : c ∈ v.toLeft)) (by simp [h])
          · have : c ∈ w.toLeft := toLeft_subset_toLeft hvw (by simp [hl])
            rw [h, mem_singleton] at this
            exact .inl ((faceGap_of_column hn h).trans this.symm)
          · rw [faceGap_of_gap hn h]
            simp only [mem_insert, mem_singleton] at hcS
            exact hcS.imp Eq.symm Eq.symm
        rcases hgap with hgap | hgap
        · exact .inl (hgap.trans (faceGap_of_column hn hl).symm)
        refine .inr (.inr ?_)
        rw [faceGap_of_column hn hl, faceSlab_of_slab hn hr, faceSlab_of_row hn hr',
          squareWinding_succ, squareWinding_succ, rowCross_eq_of_ne (c := c) ?_
            (fun e => hnot _ (.inl e) rfl) (fun e => hnot _ (.inr e) rfl)]
        · ring
        · have h1 : (1 : Fin n).val = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
          have := congrArg Fin.val hgap
          rw [Fin.val_add, h1] at this
          have hlt := (faceGap w).isLt
          by_cases hd : (faceGap w).val + 1 = n
          · rw [hd, Nat.mod_self] at this
            exact .inr ⟨this.symm, hd⟩
          · rw [Nat.mod_eq_of_lt (by omega)] at this
            exact .inl this
      · exact .inr (.inl (by rw [faceSlab_of_slab hn hr, faceSlab_of_slab hn hr']))
  · refine .inl ?_
    rw [faceGap_of_gap hn hl,
      faceGap_of_gap hn (subset_antisymm hwl (hl ▸ toLeft_subset_toLeft hvw))]

/-- Round a face of the exterior the linking cocycle adds up. -/
theorem linkValue_add (hn : 3 ≤ n) {t : Finset (Fin (exterior G).numVertices)}
    (ht : t ∈ (exterior G).complex.faces) {a b c : Fin (exterior G).numVertices} (ha : a ∈ t)
    (hb : b ∈ t) (hc : c ∈ t) : linkValue G a c = linkValue G a b + linkValue G b c := by
  obtain ⟨-, hchain, -⟩ := ht
  have off : ∀ v, IsOffArcs G (vertexPair G v).2 := fun v =>
    ⟨(halvedPair_spec v).2.1, (halvedPair_spec v).2.2.1⟩
  have tot : ∀ {v w}, v ∈ t → w ∈ t → ¬ (vertexPair G v).2 ⊆ (vertexPair G w).2 →
      (vertexPair G w).2 ⊆ (vertexPair G v).2 := fun hv hw h =>
    ((hchain.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw)).resolve_left
      fun e => h e.2).2
  have hadd : ∀ {x y z}, (vertexPair G x).2 ⊆ (vertexPair G y).2 →
      (vertexPair G y).2 ⊆ (vertexPair G z).2 →
      crossings G (vertexPair G x).2 (vertexPair G z).2 =
        crossings G (vertexPair G x).2 (vertexPair G y).2 +
          crossings G (vertexPair G y).2 (vertexPair G z).2 := fun h₁ h₂ =>
    crossings_add hn (off _) (off _) (off _) h₁ h₂
  have hself : ∀ u : Finset (Vertex n), crossings G u u = 0 := fun u => sub_self _
  simp only [linkValue]
  split_ifs with hac hab hbc hbc hab hbc hbc
  · linarith [hadd hab hbc]
  · linarith [hadd hac (tot hb hc hbc)]
  · linarith [hadd (tot ha hb hab) hac]
  · have hcb := tot hb hc hbc
    have hba := tot ha hb hab
    have e₁ := subset_antisymm hac (hcb.trans hba)
    have e₂ := subset_antisymm (hba.trans hac) hcb
    rw [e₁, e₂]
    simp [hself]
  · have hca := tot ha hc hac
    exact absurd (hab.trans hbc) hac
  · linarith [hadd (tot ha hc hac) hab, hadd (tot hb hc hbc) subset_rfl,
      hadd (tot hb hc hbc) (subset_refl (vertexPair G b).2)]
  · linarith [hadd hbc (tot ha hc hac)]
  · linarith [hadd (tot hb hc hbc) (tot ha hb hab)]

/-- On a boundary face the station cochain adds up. -/
theorem stationValue_add (c₀ : Fin n) {t : Finset (Fin (exterior G).numVertices)}
    (ht : t ∈ (exterior G).complex.faces) (hbd : ∀ v ∈ t, (vertexPair G v).1.Nonempty)
    {a b c : Fin (exterior G).numVertices} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) :
    stationValue G c₀ a c = stationValue G c₀ a b + stationValue G c₀ b c := by
  obtain ⟨-, hchain, -⟩ := ht
  have tot : ∀ {v w}, v ∈ t → w ∈ t →
      (vertexPair G v).1 ⊆ (vertexPair G w).1 ∨ (vertexPair G w).1 ⊆ (vertexPair G v).1 :=
    fun hv hw => (hchain.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw)).imp
      (·.1) (·.1)
  -- with the column and its arc no third arc face is comparable
  have key : ∀ {v w x}, v ∈ t → w ∈ t → x ∈ t → (vertexPair G v).1 = {.inl c₀} →
      (vertexPair G w).1 = {.inl c₀, .inr (G.O c₀)} →
      (vertexPair G x).1 = {.inl c₀} ∨ (vertexPair G x).1 = {.inl c₀, .inr (G.O c₀)} := by
    intro v w x hv hw hx hva hwa
    have hxarc : (vertexPair G x).1 ∈ arcFaces G :=
      (halvedPair_spec x).1.resolve_left (hbd x hx).ne_empty
    obtain ⟨-, s, r, -, hsub⟩ := mem_arcFaces.1 hxarc
    rcases tot hv hx with h | h
    · rw [hva, singleton_subset_iff] at h
      rcases tot hw hx with h' | h'
      · right
        rw [hwa] at h'
        refine subset_antisymm (fun y hy => ?_) h'
        have h₁ : c₀ = s := by simpa using hsub (h' (mem_insert_self _ _))
        have h₂ : G.O c₀ = r := by simpa using hsub (h' (mem_insert_of_mem (mem_singleton_self _)))
        rw [h₂, h₁]
        exact hsub hy
      · rw [hwa] at h'
        by_cases hr : (.inr (G.O c₀) : Vertex n) ∈ (vertexPair G x).1
        · exact .inr (subset_antisymm h' (insert_subset h (singleton_subset_iff.2 hr)))
        · refine .inl (subset_antisymm (fun y hy => ?_) (singleton_subset_iff.2 h))
          have := h' hy
          simp only [mem_insert, mem_singleton] at this ⊢
          exact this.resolve_right fun e => hr (e ▸ hy)
    · rw [hva] at h
      exact .inl ((subset_singleton_iff.1 h).resolve_left (hbd x hx).ne_empty)
  have hne : ({.inl c₀} : Finset (Vertex n)) ≠ {.inl c₀, .inr (G.O c₀)} := fun e => by
    simpa using (Finset.ext_iff.1 e (.inr (G.O c₀))).2 (by simp)
  by_cases hex : ∃ v ∈ t, ∃ w ∈ t, (vertexPair G v).1 = {.inl c₀} ∧
      (vertexPair G w).1 = {.inl c₀, .inr (G.O c₀)}
  · -- then the value is the difference of the indicators of the arc
    obtain ⟨v, hv, w, hw, hva, hwa⟩ := hex
    let I : Fin (exterior G).numVertices → ℤ := fun x =>
      if (vertexPair G x).1 = {.inl c₀, .inr (G.O c₀)} then 1 else 0
    have hval : ∀ {x y}, x ∈ t → y ∈ t → stationValue G c₀ x y = I y - I x := fun {x y} hx hy => by
      rcases key hv hw hx hva hwa with h | h <;> rcases key hv hw hy hva hwa with h' | h' <;>
        simp [stationValue, I, h, h', hne, hne.symm]
    rw [hval ha hc, hval ha hb, hval hb hc]
    ring
  · push Not at hex
    have hz : ∀ {x y}, x ∈ t → y ∈ t → stationValue G c₀ x y = 0 := fun {x y} hx hy => by
      rw [stationValue, if_neg fun h => hex x hx y hy h.1 h.2,
        if_neg fun h => hex y hy x hx h.1 h.2, sub_self]
    rw [hz ha hc, hz ha hb, hz hb hc, add_zero]

end LowDimensionalTopology.GridJoin
