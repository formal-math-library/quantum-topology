/-
The neighbours of the punctures of drawn spheres.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallPieces
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique
import Canon.Lemmas.FurtherNotions.RTDefect.RowColours

/-!
# The stars of punctures

The neighbours of a puncture of a drawn sphere in their order from the tangent vector on: where the
equator and the walls are among them, and the regions between them.

## Main definition and results

* `DefectTQFT.RTDefect.IsPunctureStar`
* `DefectTQFT.RTDefect.exists_isPunctureStar`
-/

open CategoryTheory Set ComplementaryLemmas.RTDefect FurtherTheory.RTDefect FurtherNotions.RTDefect
open DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

variable (back) in
/-- The neighbours of the puncture `i` of the row `b` are `s 0, …, s (n - 1)` in their order from
the tangent vector on.  The other neighbour on the equator is `s e`, and the walls run to the
neighbours `s (p m)`. -/
structure IsPunctureStar (b : Bool) (i : Fin (d.marks b).length) (s : ℕ → ℕ) (n e : ℕ)
    (p : ℕ → ℕ) : Prop where
  periodic : s.Periodic n
  injOn : InjOn s (Iio n)
  exists_eq : ∀ u, u ≠ (d.marks b)[i] → {(d.marks b)[i], u} ∈ d.sphere.faces → ∃ j < n, s j = u
  isTri : ∀ j, IsTri d.sphere (if b then 1 else -1) (d.marks b)[i] (s j) (s (j + 1))
  zero : s 0 = d.tangent b i
  pos : 0 < e
  lt : e < n
  strictMono : StrictMono p
  wall : ∀ m u, (d.around b i)[m]? = some u → s (p m) = u ∧ 0 < p m ∧ p m < n ∧ p m ≠ e ∧
    (p m < e ↔ m < back b i)
  region : ∀ j < n, ∀ m ≤ (d.around b i).length, (∀ m' < (d.around b i).length, p m' ≤ j ↔ m' < m) →
    ∀ c, d.sphere.label {(d.marks b)[i], s j} = some ⟨3, c⟩ ∨
      d.sphere.label {(d.marks b)[i], s j, s (j + 1)} = some ⟨3, c⟩ →
        c = strandRegion (d.strand b i) m

/-- **Stars of punctures.**  The neighbours of every puncture have such an order. -/
theorem exists_isPunctureStar (h : IsEquator d left right back) (b : Bool)
    (i : Fin (d.marks b).length) : ∃ s n e p, IsPunctureStar back b i s n e p ∧
      [s e, (d.marks b)[i], d.tangent b i] <:+: left :: d.marks b ++ [right] := by
  obtain ⟨l, hl, -, _, h₀, h₁, h₂, h₃⟩ := h.2.2.2 b i
  obtain ⟨T, hT, hn, hm, hc⟩ := exists_star h₀ h₁ h₂ h₃
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1
    (show ((d.around b i).take (back b i) ++ l :: (d.around b i).drop (back b i)).Sublist T from hT)
  set β := ((d.around b i).take (back b i)).length with hβ
  set L := d.tangent b i :: T with hL
  have hL0 : 0 < L.length := by simp [L]
  let s (j : ℕ) : ℕ := L[j % L.length]'(Nat.mod_lt _ hL0)
  have hs {j : ℕ} (hj : j < L.length) : s j = L[j] := by simp only [s, Nat.mod_eq_of_lt hj]
  have hs' {j u : ℕ} (hj : T[j]? = some u) : s (j + 1) = u ∧ j + 1 < L.length := by
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    have : j + 1 < L.length := by simpa [L] using hj'
    exact ⟨by rw [hs this]; rfl, this⟩
  have hper : s.Periodic L.length := fun j => by simp only [s, Nat.add_mod_right]
  have hLn : L.Nodup := (List.nodup_cons.1 hn).2
  have hinj : InjOn s (Iio L.length) := fun j hj j' hj' hjj => by
    rw [hs hj, hs hj'] at hjj
    exact (hLn.getElem_inj_iff).1 hjj
  -- the vertex of the equator
  have he : T[f β]? = some l := by
    rw [← hf, List.getElem?_append_right le_rfl, ← hβ, Nat.sub_self]
    rfl
  -- the walls
  let g (m : ℕ) : ℕ := if m < β then m else m + 1
  have hg : StrictMono g := fun m m' h => by
    simp only [g]
    split_ifs <;> omega
  have hwall {m u : ℕ} (hu : (d.around b i)[m]? = some u) : T[f (g m)]? = some u := by
    rw [← hf]
    by_cases hmβ : m < β
    · rw [show g m = m from if_pos hmβ, List.getElem?_append_left hmβ]
      rwa [List.getElem?_take_of_lt (hmβ.trans_le (List.length_take_le _ _))]
    · rw [show g m = m + 1 from if_neg hmβ, List.getElem?_append_right (by omega), ← hβ,
        show m + 1 - β = m - β + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
      have : β = back b i := by
        have h1 := (List.getElem?_eq_some_iff.1 hu).1
        rw [hβ, List.length_take] at hmβ ⊢
        omega
      rwa [← this, Nat.add_sub_cancel' (not_lt.1 hmβ)]
  have hsL (j : ℕ) : s j ∈ L := List.getElem_mem _
  have h2L : 2 ≤ L.length := by
    have := (hs' he).2
    omega
  have hne {j : ℕ} (hj : j < L.length) : s j ≠ s (j + 1) := fun e => by
    rw [← hper.map_mod_nat (j + 1)] at e
    have h1 := hinj hj (Nat.mod_lt _ hL0) e
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with h2 | h2
    · rw [show j + 1 = L.length from h2, Nat.mod_self] at h1
      omega
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
  have hedge {j : ℕ} (hj : j < L.length) : IsTri d.sphere (if b then 1 else -1) (d.marks b)[i]
      (s j) (s (j + 1)) := by
    have h1 := List.isChain_iff_getElem.1 ((Cycle.chain_coe_cons _ _ _).1 hc) j
      (by simp [L] at hj ⊢; omega)
    have h2 : (d.tangent b i :: (T ++ [d.tangent b i]))[j]'(by simp [L] at hj ⊢; omega) = s j := by
      rw [hs hj]
      exact List.getElem_append_left (as := L) hj
    have h3 : (d.tangent b i :: (T ++ [d.tangent b i]))[j + 1]'(by simp [L] at hj ⊢; omega) =
        s (j + 1) := by
      rcases (Nat.succ_le_of_lt hj).eq_or_lt with h2 | h2
      · have h3 : j + 1 = L.length := h2
        have h4 : s (j + 1) = d.tangent b i := by
          rw [h3, ← zero_add L.length, hper, hs hL0]
          rfl
        rw [h4]
        simp [L] at h3 ⊢
        simp [h3]
      · rw [hs h2]
        exact List.getElem_append_left (as := L) h2
    rw [h2, h3] at h1
    have hv (j : ℕ) : (d.marks b)[i] ≠ s j := fun e => (List.nodup_cons.1 hn).1 (e ▸ hsL j)
    exact ⟨by simpa using ⟨⟨hv j, hv (j + 1)⟩, hne hj⟩, h1⟩
  refine ⟨s, L.length, f β + 1, fun m => f (g m) + 1, ⟨hper, hinj, fun u hu hu' => ?_,
    fun j => ?_, ?_, by omega, (hs' he).2, fun m m' hm => ?_, fun m u hu => ?_,
    fun j hj m hmk hmj c hcj => ?_⟩, (hs' he).1 ▸ hl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hm u).2 ⟨hu, hu'⟩)
    exact ⟨j, hj, hs hj⟩
  · have h1 := hedge (Nat.mod_lt j hL0)
    rwa [hper.map_mod_nat, ← hper.map_mod_nat (j % L.length + 1), Nat.mod_add_mod,
      hper.map_mod_nat] at h1
  · rw [hs hL0]
    rfl
  · exact Nat.add_lt_add_right (f.strictMono (hg hm)) 1
  · refine ⟨(hs' (hwall hu)).1, by omega, (hs' (hwall hu)).2, fun h => ?_, ?_⟩
    · have := f.injective (Nat.add_right_cancel h)
      simp only [g] at this
      split_ifs at this <;> omega
    rw [Nat.add_lt_add_iff_right, f.lt_iff_lt]
    have h1 := (List.getElem?_eq_some_iff.1 hu).1
    rw [hβ, List.length_take]
    simp only [g, hβ, List.length_take]
    split_ifs <;> omega
  · have hS := isModelledAt_sphere d
    have hp := d.isPuncture b i
    have hdim {t : Finset ℕ} {c} {w : WallLabel P} (h : d.sphere.label t = some ⟨3, c⟩)
        (h' : d.sphere.label t = some ⟨2, w⟩) : False := by
      have := congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
        (Option.some.inj (h.symm.trans h'))
      norm_num at this
    have key (hcj : d.sphere.label {(d.marks b)[i], s j} = some ⟨3, c⟩) :
        c = strandRegion (d.strand b i) m := by
      have hu : s j ∉ d.around b i := fun hu => by
        obtain ⟨-, w, hw⟩ := (mem_ends_iff hp _).1 hu
        exact hdim hcj hw
      have hLj : L = L.take j ++ s j :: L.drop (j + 1) := by
        rw [hs hj, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
      have hsub : (d.around b i).Sublist L := by
        refine (List.take_append_drop (back b i) (d.around b i)).symm ▸ ?_
        exact (((List.Sublist.refl _).append (List.sublist_cons_self _ _)).trans hT).cons _
      rw [hLj] at hsub
      obtain ⟨A, B, hAB, hA, hB⟩ := List.sublist_append_iff.1 hsub
      rcases List.sublist_cons_iff.1 hB with hB | ⟨B, rfl, -⟩
      swap
      · exact (hu (by simp [hAB])).elim
      have hlen : A.length = m := by
        have h1 {m' : ℕ} (hm' : m' < (d.around b i).length) : m' < A.length ↔ m' < m := by
          rw [← hmj m' hm']
          obtain ⟨h2, h3⟩ := hs' (hwall (List.getElem?_eq_getElem hm'))
          have h4 {j' : ℕ} (hj' : j' < L.length) (h : L[j'] = (d.around b i)[m']) :
              j' = f (g m') + 1 := hinj hj' h3 ((hs hj').trans (h.trans h2.symm))
          constructor
          · intro h5
            have h6 : (d.around b i)[m'] ∈ L.take j := hA.subset (by
              simp only [hAB, List.getElem_append_left h5]
              exact List.getElem_mem _)
            obtain ⟨j', hj', h7⟩ := List.mem_take_iff_getElem.1 h6
            have := h4 (by omega) h7
            omega
          · intro h5
            by_contra h6
            have h7 : (d.around b i)[m'] ∈ L.drop (j + 1) := hB.subset (by
              simp only [hAB, List.getElem_append_right (not_lt.1 h6)]
              exact List.getElem_mem _)
            obtain ⟨j', hj', h8⟩ := List.mem_drop_iff_getElem.1 h7
            have := h4 (by omega) h8
            omega
        have hAk : A.length ≤ (d.around b i).length := by simp [hAB]
        rcases lt_trichotomy A.length m with h2 | h2 | h2
        · exact absurd ((h1 (by omega)).2 h2) (lt_irrefl _)
        · exact h2
        · exact absurd ((h1 (by omega)).1 h2) (lt_irrefl _)
      rw [← hlen]
      refine region_of_isPuncture hS (A := A) (B := B) (hAB ▸ hp) ⟨fun u hu => ?_, L, ?_, hLn, hm,
        hc⟩ hcj
      · have := (mem_ends_iff hp u).2 hu
        rw [hAB] at this
        exact ((List.sublist_cons_self (s j) B).append_left A).subset this
      · rw [hLj]
        exact hA.append (hB.cons_cons _)
    rcases hcj with hcj | hcj
    · exact key hcj
    obtain ⟨hn', hf', hε⟩ := hedge hj
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    have hinj' {t : Finset ℕ} {c c' : ι} (h : d.sphere.label t = some ⟨3, c⟩)
        (h' : d.sphere.label t = some ⟨3, c'⟩) : c = c' :=
      eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (h.symm.trans h'))).2
    rcases label_triangle hS hn'.1.1 (by simpa using ⟨Ne.symm hn'.1.2, Ne.symm hn'.2.1⟩) hf' with
      ⟨r, hr, hr'⟩ | ⟨w, hw, hw'⟩
    · exact key (hinj' hcj hr' ▸ hr)
    obtain ⟨m₁, hm₁, hu⟩ := List.mem_iff_getElem.1 ((mem_ends_iff hp _).2 ⟨hn'.1.1, w, hw⟩)
    obtain ⟨h2, h3⟩ := hs' (hwall (List.getElem?_eq_getElem hm₁))
    have h4 : f (g m₁) + 1 = j := hinj h3 hj (h2.trans hu)
    obtain rfl : m = m₁ + 1 := by
      have h5 := (hmj m₁ hm₁).1 h4.le
      by_contra h6
      have h7 := (hmj (m₁ + 1) (by omega)).2 (by omega)
      have h8 := f.strictMono (hg (show m₁ < m₁ + 1 by omega))
      omega
    have hj' : m₁ < (d.strand b i).walls.length := hp.label_ends.length_eq ▸ hm₁
    obtain ⟨hl, hin⟩ := hp.label_ends.get hm₁ hj'
    have hu' : (d.around b i).get ⟨m₁, hm₁⟩ = s j := hu
    rw [hu'] at hl hin
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hl.symm.trans hw))).2
    rw [hinj' hcj hw', (region_of_walls (List.getElem?_eq_getElem hj')).2]
    have aux : ∀ o T a q ε s : ℤˣ, T * a * q = ε → (o = -a ↔ s = ε) → (o * T = q ↔ ¬ s = 1) := by
      decide
    rw [IsInward, shuffleSign_singleton_swap (Ne.symm hn'.1.1)] at hin
    have h5 := aux _ _ _ _ _ _ hε hin
    by_cases h6 : (d.strand b i).walls[m₁].2 = 1
    · rw [if_pos h6]
      exact if_neg fun h => h5.1 h h6
    · rw [if_neg h6]
      exact if_pos (h5.2 h6)

/-- The simplices at a puncture. -/
theorem IsPunctureStar.exists_support {b : Bool} {i : Fin (d.marks b).length} {s : ℕ → ℕ}
    {n e : ℕ} {p : ℕ → ℕ} (h : IsPunctureStar back b i s n e p) {x : d.sphere.Space}
    (hx : 0 < x.1 (d.marks b)[i]) : d.sphere.support x.1 = {(d.marks b)[i]} ∨
      ∃ j < n, d.sphere.support x.1 = {(d.marks b)[i], s j} ∨
        d.sphere.support x.1 = {(d.marks b)[i], s j, s (j + 1)} := by
  set v := (d.marks b)[i]
  have hv : v ∈ d.sphere.support x.1 := (ne_zero_iff_mem_support x v).1 hx.ne'
  have hf : d.sphere.support x.1 ∈ d.sphere.faces := x.2.2.2.1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
  have h1 := d.sphere.card_le hy
  have h2 := y.1.is_le
  have h3 := Finset.card_erase_of_mem hv
  have h4 : ((d.sphere.support x.1).erase v).card ≤ 2 := by omega
  rw [← Finset.insert_erase hv] at hf ⊢
  have hu {u : ℕ} (hu : u ∈ (d.sphere.support x.1).erase v) : ∃ j < n, s j = u := by
    refine h.exists_eq u (Finset.ne_of_mem_erase hu) (d.sphere.isSome_of_subset (t := {v, u}) hf
      ?_ (by simp))
    exact Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 hu)
  interval_cases h5 : ((d.sphere.support x.1).erase v).card
  · exact .inl (by rw [Finset.card_eq_zero.1 h5]; rfl)
  · obtain ⟨u, h6⟩ := Finset.card_eq_one.1 h5
    obtain ⟨j, hj, rfl⟩ := hu (h6 ▸ Finset.mem_singleton_self u)
    exact .inr ⟨j, hj, .inl (by rw [h6])⟩
  · obtain ⟨u, w, huw, h6⟩ := Finset.card_eq_two.1 h5
    obtain ⟨j, hj, hju⟩ := hu (h6 ▸ Finset.mem_insert_self u _)
    obtain ⟨l, hl, hlw⟩ := hu (h6 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hvu : v ≠ u := (Finset.ne_of_mem_erase (h6 ▸ Finset.mem_insert_self u _)).symm
    have hvw : v ≠ w := (Finset.ne_of_mem_erase
      (h6 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).symm
    rw [h6] at hf ⊢
    have hS := isModelledAt_sphere d
    have ht : IsTri d.sphere _ v u w := ⟨by simp [hvu, hvw, huw], hf, rfl⟩
    generalize d.sphere.orient {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = δ at ht
    by_cases hδ : δ = if b then 1 else -1
    · obtain rfl := ht.unique hS (hδ ▸ hju ▸ h.isTri j)
      exact .inr ⟨j, hj, .inr (by rw [hju])⟩
    · have aux : ∀ δ ε : ℤˣ, ¬ δ = ε → -δ = ε := by decide
      obtain rfl := (aux _ _ hδ ▸ ht.swap).unique hS (hlw ▸ h.isTri l)
      exact .inr ⟨l, hl, .inr (by rw [hlw, Finset.pair_comm])⟩

end DefectTQFT.RTDefect

end
