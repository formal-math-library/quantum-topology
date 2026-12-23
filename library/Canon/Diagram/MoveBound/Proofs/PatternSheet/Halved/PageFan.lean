/-
Potentials on the page of a row, put together from its sectors.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Pairs

/-!
# Potentials on a page

The page of a row is cut by the gaps of the columns into sectors, one for each gap, with the face
of the gap and the row as its largest.  A cocycle on the pairs of the page has a potential on each
sector, and these fit together as soon as they agree at one vertex between each two neighbouring
sectors that meet off the arcs.

## Main definitions

* `LowDimensionalTopology.GridJoin.pageFace`: the largest face of a sector.

## Main results

* `LowDimensionalTopology.GridJoin.exists_sectorPotential`: a potential on one sector.
* `LowDimensionalTopology.GridJoin.exists_pagePotential`: agreeing potentials make one of the page.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {r g c : Fin n}
  {x y z : Finset (Vertex n) × Finset (Vertex n)}

/-- The largest face of the sector of a gap in the page of a row. -/
def pageFace (r g : Fin n) : Finset (Vertex n) := insert (.inr r) (gapFace g)

/-- A gap has two columns. -/
theorem card_gapFace (hn : 3 ≤ n) (g : Fin n) : (gapFace g).card = 2 := by
  simp [gapFace, (add_one_ne hn g).symm]

/-- The largest face of a sector has three vertices. -/
theorem card_pageFace (hn : 3 ≤ n) (r g : Fin n) : (pageFace r g).card = 3 := by
  rw [pageFace, card_insert_of_notMem (by simp [mem_gapFace]), card_gapFace hn]

/-- The rows of a sector. -/
theorem toRight_subset_of_pageFace {σ : Finset (Vertex n)} (h : σ ⊆ pageFace r g) :
    σ.toRight ⊆ {r} := fun i hi => by
  simpa [pageFace] using h (mem_toRight.1 hi)

/-- The columns of a sector. -/
theorem toLeft_subset_of_pageFace {σ : Finset (Vertex n)} (h : σ ⊆ pageFace r g) :
    σ.toLeft ⊆ {g, g + 1} := fun i hi => by
  simpa [pageFace] using h (mem_toLeft.1 hi)

/-- A pair of a page lies in a sector. -/
theorem exists_subset_pageFace (hz : IsPair G z) (hr : z.2.toRight ⊆ {r}) :
    ∃ g, z.2 ⊆ pageFace r g := by
  obtain ⟨s, -, hL, -⟩ := exists_subset_of_mem_joinFaces hz.2.1
  refine ⟨s, fun v hv => ?_⟩
  cases v with
  | inl v => simpa [pageFace] using hL (mem_toLeft.2 hv)
  | inr v => simpa [pageFace] using hr (mem_toRight.2 hv)

/-- The centre of a sector is a pair. -/
theorem isPair_pageFace (hn : 3 ≤ n) (G : Grid.Diagram n) (r g : Fin n) :
    IsPair G (∅, pageFace r g) := by
  refine ⟨.inl rfl, mem_joinFaces.2 ⟨insert_nonempty _ _, g, r,
    insert_subset (mem_union_right _ (mem_slabFace.2 (.inl rfl))) subset_union_left⟩, fun h => ?_,
    empty_subset _⟩
  have := card_le_two_of_mem_arcFaces h
  rw [card_pageFace hn] at this
  omega

/-- A cocycle on the pairs of a page has a potential on each sector. -/
theorem exists_sectorPotential (hn : 3 ≤ n)
    {μ : Finset (Vertex n) × Finset (Vertex n) → Finset (Vertex n) × Finset (Vertex n) → ZMod 2}
    (hsymm : ∀ x y, μ x y = μ y x) (hself : ∀ x, μ x x = 0)
    (htri : ∀ p q t, IsPair G p → IsPair G q → IsPair G t → p < q → q < t → t.1 ⊆ p.2 →
      t.2.toRight ⊆ {r} → μ p t = μ p q + μ q t) (g : Fin n) (b : ZMod 2) :
    ∃ F : Finset (Vertex n) × Finset (Vertex n) → ZMod 2, F ({.inl g}, gapFace g) = b ∧
      ∀ x y, IsPair G x → IsPair G y → x < y → y.1 ⊆ x.2 → y.2 ⊆ pageFace r g →
        F y = F x + μ x y := by
  set T := pageFace r g
  let W : Finset (Vertex n) × Finset (Vertex n) → ZMod 2 := fun z =>
    if z.2 = T then μ (∅, T) z else μ (∅, T) (∅, z.2) + μ (∅, z.2) z
  refine ⟨fun z => W z + W ({.inl g}, gapFace g) + b, ?_, fun x y hx hy hlt hcr hyT => ?_⟩
  · show W ({.inl g}, gapFace g) + W ({.inl g}, gapFace g) + b = b
    rw [CharTwo.add_self_eq_zero, zero_add]
  suffices h : W y = W x + μ x y by
    show W y + _ + b = W x + _ + b + μ x y
    rw [h]
    ring
  have hC := isPair_pageFace hn G r g
  have hxT := hlt.le.2.trans hyT
  have hyr := toRight_subset_of_pageFace hyT
  have step : ∀ {p q : Finset (Vertex n) × Finset (Vertex n)}, p.1 ⊆ q.1 → p.2 ⊆ q.2 → p ≠ q →
      p < q := fun h₁ h₂ hne => lt_of_le_of_ne ⟨h₁, h₂⟩ hne
  by_cases hx2 : x.2 = T
  · have hy2 : y.2 = T := subset_antisymm hyT (hx2 ▸ hlt.le.2)
    simp only [W, hx2, hy2, if_true]
    by_cases hxC : x = (∅, T)
    · rw [hxC, hself, zero_add]
    · exact htri _ _ _ hC hx hy (step (empty_subset _) hx2.ge (Ne.symm hxC)) hlt
        (hy2 ▸ hy.2.2.2) hyr
  · have hx2c : x.2.card = 2 := by
      have h₁ := hx.card_snd.1
      have h₂ := card_lt_card (hxT.ssubset_of_ne hx2)
      rw [card_pageFace hn] at h₂
      omega
    have hU : IsPair G (∅, x.2) := ⟨.inl rfl, hx.2.1, hx.2.2.1, empty_subset _⟩
    have hUC : ((∅, x.2) : Finset (Vertex n) × Finset (Vertex n)) < (∅, T) :=
      step subset_rfl hxT fun e => hx2 (congrArg Prod.snd e)
    -- from the middle below the lesser pair
    have hUy : ∀ {z}, IsPair G z → x.2 ⊆ z.2 → z.2 ⊆ T → z.1 ⊆ x.2 →
        W z = W (∅, x.2) + μ (∅, x.2) z := by
      intro z hz hxz hzT hzc
      simp only [W, hx2, if_false, hself, add_zero]
      by_cases hz2 : z.2 = T
      · simp only [hz2, if_true]
        by_cases hzC : z = (∅, T)
        · rw [hzC, hself, hsymm (∅, T)]
          exact (CharTwo.add_self_eq_zero _).symm
        · have h := htri _ _ _ hU hC hz hUC (step (empty_subset _) hz2.ge (Ne.symm hzC)) hzc
            (toRight_subset_of_pageFace hzT)
          rw [h, hsymm (∅, T) (∅, x.2)]
          generalize μ (∅, x.2) (∅, T) = A, μ (∅, T) z = B
          revert A B
          decide
      · have : z.2 = x.2 := by
          refine (eq_of_subset_of_card_le hxz ?_).symm
          have h₂ := card_lt_card (hzT.ssubset_of_ne hz2)
          rw [card_pageFace hn] at h₂
          omega
        simp [this, hx2]
    rw [hUy hy hlt.le.2 hyT hcr]
    by_cases hxU : x = (∅, x.2)
    · rw [← hxU]
    · rw [hUy hx subset_rfl hxT hx.2.2.2,
        htri _ _ _ hU hx hy (step (empty_subset _) subset_rfl (Ne.symm hxU)) hlt hcr hyr]
      ring

/-- Potentials of the sectors which agree between neighbours off the arcs make one of the page. -/
theorem exists_pagePotential (hn : 3 ≤ n)
    {μ : Finset (Vertex n) × Finset (Vertex n) → Finset (Vertex n) × Finset (Vertex n) → ZMod 2}
    {F : Fin n → Finset (Vertex n) × Finset (Vertex n) → ZMod 2}
    (hF : ∀ g x y, IsPair G x → IsPair G y → x < y → y.1 ⊆ x.2 → y.2 ⊆ pageFace r g →
      F g y = F g x + μ x y)
    (hagree : ∀ c, ({.inl c, .inr r} : Finset (Vertex n)) ∉ arcFaces G →
      F (c - 1) ({.inl c}, {.inl c, .inr r}) = F c ({.inl c}, {.inl c, .inr r})) :
    ∃ f : Finset (Vertex n) × Finset (Vertex n) → ZMod 2,
      ∀ g z, IsPair G z → z.2 ⊆ pageFace r g → f z = F g z := by
  classical
  refine ⟨fun z => if h : ∃ g, z.2 ⊆ pageFace r g then F h.choose z else 0, fun g z hz hg => ?_⟩
  have h : ∃ g, z.2 ⊆ pageFace r g := ⟨g, hg⟩
  simp only [dif_pos h]
  generalize hg' : h.choose = g'
  have hg'z : z.2 ⊆ pageFace r g' := hg' ▸ h.choose_spec
  by_cases hgg : g' = g
  · rw [hgg]
  -- two sectors share a column and the row
  have h2 : z.2.toLeft.card ≤ 1 := by
    by_contra h2
    have e : ∀ s, z.2 ⊆ pageFace r s → z.2.toLeft = {s, s + 1} := fun s hs =>
      eq_of_subset_of_card_le (toLeft_subset_of_pageFace hs) (card_le_two.trans (by omega))
    exact hgg (eq_of_pair_eq hn ((e g' hg'z).symm.trans (e g hg)))
  have hsum := card_toLeft_add_card_toRight (u := z.2)
  have hR := toRight_subset_of_pageFace hg
  have hR1 := card_le_card hR
  rw [card_singleton] at hR1
  have h3 := hz.card_snd.1
  obtain ⟨c, hc⟩ := card_eq_one.1 (show z.2.toLeft.card = 1 by omega)
  have hl1 : z.2.toLeft.card = 1 := by rw [hc, card_singleton]
  have hr : z.2.toRight = {r} := eq_of_subset_of_card_le hR (by rw [card_singleton]; omega)
  have hU : z.2 = {.inl c, .inr r} := by
    ext v
    cases v with
    | inl v => rw [← mem_toLeft, hc]; simp
    | inr v => rw [← mem_toRight, hr]; simp
  have hna : ({.inl c, .inr r} : Finset (Vertex n)) ∉ arcFaces G := hU ▸ hz.2.2.1
  have hJ : ({.inl c, .inr r} : Finset (Vertex n)) ∈ joinFaces n := hU ▸ hz.2.1
  have hcc : IsPair G ({.inl c}, {.inl c, .inr r}) :=
    ⟨.inr (singleton_mem_arcFaces G _), hJ, hna, by simp⟩
  have h0 : IsPair G (∅, {.inl c, .inr r}) := ⟨.inl rfl, hJ, hna, empty_subset _⟩
  have hlt : ∀ {v : Vertex n}, v ∈ ({.inl c, .inr r} : Finset (Vertex n)) →
      ((∅, {.inl c, .inr r}) : Finset (Vertex n) × Finset (Vertex n)) <
        ({v}, {.inl c, .inr r}) := fun _ => lt_of_le_of_ne ⟨empty_subset _, subset_rfl⟩ fun e => by
    simpa using congrArg Prod.fst e
  have mem : ∀ s, z.2 ⊆ pageFace r s → s = c ∨ s = c - 1 := fun s hs =>
    eq_or_eq_of_mem_gap (toLeft_subset_of_pageFace hs (hc ▸ mem_singleton_self c))
  have hbase : F g' ({.inl c}, {.inl c, .inr r}) = F g ({.inl c}, {.inl c, .inr r}) := by
    rcases mem g' hg'z with rfl | rfl <;> rcases mem g hg with rfl | rfl
    exacts [absurd rfl hgg, (hagree _ hna).symm, hagree _ hna, absurd rfl hgg]
  have hsub : ∀ s, z.2 ⊆ pageFace r s → ({.inl c, .inr r} : Finset (Vertex n)) ⊆ pageFace r s :=
    fun s hs => hU ▸ hs
  have hmid : F g' (∅, {.inl c, .inr r}) = F g (∅, {.inl c, .inr r}) := by
    rw [hF g' _ _ h0 hcc (hlt (by simp)) (by simp) (hsub _ hg'z),
      hF g _ _ h0 hcc (hlt (by simp)) (by simp) (hsub _ hg)] at hbase
    exact add_right_cancel hbase
  obtain ⟨a, u⟩ := z
  obtain rfl : u = {.inl c, .inr r} := hU
  have ha : a ⊆ ({.inl c, .inr r} : Finset (Vertex n)) := hz.2.2.2
  have ha1 : a.card ≤ 1 := by
    by_contra h1
    have e : a = {.inl c, .inr r} := eq_of_subset_of_card_le ha (card_le_two.trans (by omega))
    rcases hz.1 with h0' | h0'
    · simp only at h0'
      simp [h0'] at h1
    · exact hna (e ▸ h0')
  rcases eq_empty_or_nonempty a with rfl | ⟨v, hv⟩
  · exact hmid
  · obtain rfl : a = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.2 hv)
      (ha1.trans (card_singleton v).ge)).symm
    rw [hF g' _ _ h0 hz (hlt (ha hv)) ha hg'z, hF g _ _ h0 hz (hlt (ha hv)) ha hg, hmid]

end LowDimensionalTopology.GridJoin
