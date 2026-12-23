import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualCells
import Canon.DefectTQFT.TrivialRT.SphericalDatum

/-!
# The markings of the lines of a dual

In a decorated dual of dimension three with the labels of a spherical category every marking of
an edge of a line numbers the sheets by the edges `02`, `01`, `12` of the triangle: the first is
the only negative one, and turning around the line leads from it to the second past the vertex
`0`.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main definitions

* `DefectTQFT.DualCells.slotEdge i j`: the positions in a tetrahedron of the edge of the slot `j`
  of its face opposite to the vertex `i`.

## Main results

* `DefectTQFT.DualCells.exists_sheetEdge`: the sheets at an edge of a line.
* `DefectTQFT.DualCells.number_eq`: their numbers.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.DualCells

/-- The positions in a tetrahedron of the edge of the slot `j` of its face opposite to the vertex
`i`: the edges `02`, `01`, `12` of the face in this order. -/
def slotEdge (i : Fin 4) (j : Fin 3) : Finset (Fin 4) :=
  (univ.erase i).erase (i.succAbove (![1, 2, 0] j))

/-- The edge of a slot in the face. -/
theorem slotEdge_spec : ∀ i j, (slotEdge i j).card = 2 ∧ slotEdge i j ⊂ univ.erase i ∧
    (j ≠ 2 → ({i.succAbove 0} : Finset (Fin 4)) ⊂ slotEdge i j) := by
  decide +kernel

/-- Slots have different edges. -/
theorem slotEdge_injective : ∀ i : Fin 4, Function.Injective (slotEdge i) := by
  unfold Function.Injective
  decide +kernel

/-- The increasing listing of a set of positions. -/
theorem sort_eq_filter (s : Finset (Fin 4)) :
    s.sort (· ≤ ·) = (List.finRange 4).filter (· ∈ s) :=
  List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    (((List.sortedLT_finRange 4).pairwise.imp le_of_lt).filter _)
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_finRange 4).filter _)).2
      fun x => by simp)

/-- A top flag of a tetrahedron, in positions. -/
def IsTopFlag (w : List (Finset (Fin 4))) : Prop :=
  w.Pairwise (· ⊂ ·) ∧ (∀ s ∈ w, s.Nonempty) ∧
    (∃ a ∈ w.head?, w.length + a.card = 5) ∧ (flagList ∅ w).toFinset = univ

/-- The flag at an edge of a line. -/
theorem isTopFlag_line : ∀ i, IsTopFlag [univ.erase i, univ] := by
  simp only [IsTopFlag, List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left',
    flagList, sort_eq_filter]
  decide +kernel

/-- The flag at a sheet. -/
theorem isTopFlag_sheet : ∀ i j, IsTopFlag [slotEdge i j, univ.erase i, univ] := by
  simp only [IsTopFlag, List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left',
    flagList, sort_eq_filter]
  decide +kernel

/-- The flags past the vertex `0` of the face. -/
theorem isTopFlag_turn : ∀ i j, j ≠ 2 →
    IsTopFlag [{i.succAbove 0}, slotEdge i j, univ.erase i, univ] := by
  simp only [IsTopFlag, List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left',
    flagList, sort_eq_filter]
  decide +kernel

/-- The sign of a sheet by its slot. -/
theorem dualOrientation_sheet : ∀ i j,
    dualOrientation (fun _ => 1) [univ.erase i, univ] *
      dualOrientation (fun _ => 1) [slotEdge i j, univ.erase i, univ] =
    if j = 0 then -1 else 1 := by
  simp only [dualOrientation, flagSign, listingSign, flagList, sort_eq_filter]
  decide +kernel

/-- The steps past the vertex `0` of the face. -/
theorem dualOrientation_turn : ∀ i j, j ≠ 2 →
    dualOrientation (fun _ => 1) [univ.erase i, univ] *
      dualOrientation (fun _ => 1) [{i.succAbove 0}, slotEdge i j, univ.erase i, univ] =
    if j = 0 then -1 else 1 := by
  simp only [dualOrientation, flagSign, listingSign, flagList, sort_eq_filter]
  decide +kernel

variable {N : ℕ}

/-- The chains are determined by their simplices. -/
theorem chainCell_injective : Function.Injective (chainCell (N := N)) := fun c d h => by
  rw [← chainOf_chainCell c, h, chainOf_chainCell]

/-- The shuffle sign of two sets of which the second is before the first. -/
theorem shuffleSign_eq_of_lt {s t : Finset ℕ} (h : ∀ a ∈ s, ∀ b ∈ t, b < a) :
    shuffleSign s t = (-1) ^ (s.card * t.card) := by
  rw [shuffleSign, filter_true_of_mem fun p hp => h _ (mem_product.1 hp).1 _ (mem_product.1 hp).2,
    card_product]

/-- A triangle in a tetrahedron in the numbering of the tetrahedron by four positions. -/
theorem exists_face {T σ : Finset (Fin N)} (hT : T.card = 3) (h4 : σ.card = 4) (hsub : T ⊆ σ) :
    ∃ i : Fin 4, T = (univ.erase i).image (σ.orderEmbOfFin h4) ∧
      ∀ j, T.erase (T.orderEmbOfFin hT (![1, 2, 0] j)) =
        (slotEdge i j).image (σ.orderEmbOfFin h4) := by
  set ι := σ.orderEmbOfFin h4
  obtain ⟨x, hx⟩ := card_eq_one.1 (show (σ \ T).card = 1 by
    rw [card_sdiff_of_subset hsub, h4, hT])
  obtain ⟨i, -, rfl⟩ : ∃ i ∈ univ, ι i = x := mem_image.1 (by
    rw [image_orderEmbOfFin_univ σ h4]
    exact (mem_sdiff.1 (hx.symm ▸ mem_singleton_self x : x ∈ σ \ T)).1)
  have he : T = (univ.erase i).image ι := by
    rw [image_erase ι.injective, image_orderEmbOfFin_univ σ h4, ← sdiff_singleton_eq_erase, ← hx,
      Finset.sdiff_sdiff_eq_self hsub]
  refine ⟨i, he, fun j => ?_⟩
  have hemb : ⇑(T.orderEmbOfFin hT) = ι ∘ i.succAbove :=
    (orderEmbOfFin_unique hT (fun j => by
      rw [he]
      exact mem_image_of_mem _ (mem_erase.2 ⟨Fin.succAbove_ne i j, mem_univ _⟩))
      (ι.strictMono.comp (Fin.strictMono_succAbove i))).symm
  rw [hemb, slotEdge, image_erase ι.injective, ← he, Function.comp_apply]

variable {K : PreAbstractSimplicialComplex (Fin N)} {sgn : Finset (Fin N) → ℤˣ}
  {k : Type u} [Field k] {A : OrbifoldLabels (trivialRTData k)} {T σ : Finset (Fin N)}

/-- Top flags of a tetrahedron of the complex span labelled simplices of known orientation. -/
theorem label_and_orient_of_isTopFlag (hσ : σ ∈ K.faces) (h4 : σ.card = 4)
    {w : List (Finset (Fin 4))} (hw : IsTopFlag w) :
    (((A.dualComplex 0 K sgn).label
        (chainCell (w.map (Finset.image (σ.orderEmbOfFin h4))).toFinset)).isSome) ∧
      (A.dualComplex 0 K sgn).orient
        (chainCell (w.map (Finset.image (σ.orderEmbOfFin h4))).toFinset) =
        sgn σ * dualOrientation (fun _ => 1) w := by
  obtain ⟨h₁, h₂, ⟨a, h₃, h₄⟩, h₅⟩ := hw
  refine ⟨?_, orient_chainCell K sgn A hσ h4 w h₁ h₂ h₃ h₄ h₅⟩
  rw [label_chainCell K sgn A]
  · rfl
  · refine mem_subdivision hσ
      ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_of_mem_head? h₃))⟩ ?_ fun s hs => ?_
    · intro x hx y hy hxy
      rw [mem_coe, List.mem_toFinset, List.mem_map] at hx hy
      obtain ⟨x, hx', rfl⟩ := hx
      obtain ⟨y, hy', rfl⟩ := hy
      have h : w.Pairwise fun x y => x ⊆ y ∨ y ⊆ x := h₁.imp fun h => Or.inl h.subset
      have hs : Std.Symm fun x y : Finset (Fin 4) => x ⊆ y ∨ y ⊆ x := ⟨fun _ _ => Or.symm⟩
      exact (h.forall hx' hy' fun e => hxy (e ▸ rfl)).imp image_subset_image image_subset_image
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
      exact ⟨(image_subset_image (subset_univ x)).trans (image_orderEmbOfFin_univ σ h4).subset,
        (h₂ x hx).image _⟩
  · intro s hs
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    exact card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin 4).le)

variable (hT : T.card = 3) (h4 : σ.card = 4) {l : LineCell (A.dualComplex 0 K sgn)}
  (hl : l.cell = chainCell {T, σ})
include h4 hl

/-- A sheet at an edge of a line belongs to an edge of the triangle. -/
theorem exists_sheetEdge (t : SurfaceCell (A.dualComplex 0 K sgn)) (ht : l.cell ⊆ t.cell) :
    ∃ j : Fin 3, t.cell = chainCell {T.erase (T.orderEmbOfFin hT (![1, 2, 0] j)), T, σ} := by
  obtain ⟨e, T', σ', -, he, hT', h4', heT, -, htc, -⟩ := exists_surfaceChain K sgn A t
  rw [hl, htc, chainCell_subset_chainCell] at ht
  obtain rfl : T = T' := by
    rcases (by simpa using ht (mem_insert_self T {σ})) with h | h | h
    exacts [by rw [h, he] at hT; omega, h, by rw [h, h4'] at hT; omega]
  obtain rfl : σ = σ' := by
    rcases (by simpa using ht (mem_insert_of_mem (mem_singleton_self σ))) with h | h | h
    exacts [by rw [h, he] at h4; omega, by rw [h, hT'] at h4; omega, h]
  obtain ⟨x, hx⟩ := card_eq_one.1 (show (T \ e).card = 1 by
    rw [card_sdiff_of_subset heT, he, hT'])
  obtain ⟨i, -, rfl⟩ : ∃ i ∈ univ, T.orderEmbOfFin hT i = x := mem_image.1 (by
    rw [image_orderEmbOfFin_univ T hT]
    exact (mem_sdiff.1 (hx.symm ▸ mem_singleton_self x : x ∈ T \ e)).1)
  have key : ∀ i : Fin 3, ![1, 2, 0] ((![2, 0, 1] : Fin 3 → Fin 3) i) = i := by decide
  refine ⟨![2, 0, 1] i, ?_⟩
  rw [key, ← sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self heT]
  exact htc

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {n : ℕ} {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ}
  (hsub : T ⊆ σ) (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
include hsub hline

/-- **Every marking numbers the sheets by the edges `02`, `01`, `12`.** -/
theorem number_eq (m : Marking l) (j : Fin 3)
    (t : {t : SurfaceCell (A.dualComplex 0 K sgn) // l.cell ⊆ t.cell})
    (ht : t.1.cell = chainCell {T.erase (T.orderEmbOfFin hT (![1, 2, 0] j)), T, σ}) :
    (m.number t : ℕ) = j := by
  obtain ⟨T₀, σ₀, hσ, h3₀, h4₀, -, hl₀, hlab₀⟩ := exists_lineChain K sgn A l
  replace hσ : σ ∈ K.faces := by
    have h := (chainCell_injective (hl.symm.trans hl₀)).subset
      (mem_insert_of_mem (mem_singleton_self σ))
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h
    exacts [by rw [h, h3₀] at h4; omega, h ▸ hσ]
  have hlab : l.label = sphericalLine S ψ φ := hlab₀.trans hline
  obtain ⟨i, hTi, hE⟩ := exists_face hT h4 hsub
  rw [hE] at ht
  have hσi := image_orderEmbOfFin_univ σ h4
  set ι := σ.orderEmbOfFin h4
  -- the simplices at the line, in positions
  have hflag : ∀ {w}, IsTopFlag w →
      (((A.dualComplex 0 K sgn).label (chainCell (w.map (Finset.image ι)).toFinset)).isSome) ∧
      (A.dualComplex 0 K sgn).orient (chainCell (w.map (Finset.image ι)).toFinset) =
        sgn σ * dualOrientation (fun _ => 1) w := fun hw =>
    label_and_orient_of_isTopFlag hσ h4 hw
  have hlist : l.cell = chainCell ([univ.erase i, univ].map (Finset.image ι)).toFinset := by
    simp [hl, hTi, hσi]
  have hcell : ∀ s : Finset (Fin 4), insert (barycentreNumber (s.image ι)) l.cell =
      chainCell {s.image ι, T, σ} := fun s => by
    rw [hl, chainCell, chainCell, image_insert (a := s.image ι)]
  have hlt : ∀ s s' : Finset (Fin 4), s ⊂ s' →
      barycentreNumber (s.image ι) < barycentreNumber (s'.image ι) := fun s s' h =>
    barycentreNumber_lt_of_ssubset ((image_subset_image h.subset).ssubset_of_ne fun e =>
      h.ne (image_injective ι.injective e))
  have hb : ∀ s : Finset (Fin 4), s ⊂ univ.erase i → ∀ a ∈ l.cell,
      barycentreNumber (s.image ι) < a := fun s hs a ha => by
    rw [hlist, chainCell, mem_image] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    exacts [hlt _ _ hs, hlt _ _ (hs.trans_subset (subset_univ _))]
  have hnm : ∀ s : Finset (Fin 4), s ⊂ univ.erase i →
      barycentreNumber (s.image ι) ∉ l.cell := fun s hs h => (hb s hs _ h).false
  -- the signs of the sheets
  have hsign : ∀ j (s : SurfaceCell (A.dualComplex 0 K sgn)),
      s.cell = chainCell {(slotEdge i j).image ι, T, σ} →
      sheetSign l s = if j = 0 then -1 else 1 := fun j s hs => by
    have hlt' := (slotEdge_spec i j).2.1
    have ho : (A.dualComplex 0 K sgn).orient s.cell =
        sgn σ * dualOrientation (fun _ => 1) [slotEdge i j, univ.erase i, univ] := by
      rw [← (hflag (isTopFlag_sheet i j)).2, hs]
      simp [hTi, hσi]
    have hdiff : s.cell \ l.cell = {barycentreNumber ((slotEdge i j).image ι)} := by
      rw [hs, ← hcell, insert_sdiff_of_notMem _ (hnm _ hlt'), Finset.sdiff_self, insert_empty_eq]
    have hcard : l.cell.card = 2 := l.card_eq
    simp only [sheetSign]
    rw [hdiff, shuffleSign_eq_of_lt (by simpa using hb _ hlt'), card_singleton, hcard,
      congrArg (A.dualComplex 0 K sgn).orient hlist, (hflag (isTopFlag_line i)).2, ho,
      ← dualOrientation_sheet i j]
    rcases Int.units_eq_one_or (sgn σ) with h | h <;> simp [h]
  have hsheet : ∀ {s : {t : SurfaceCell (A.dualComplex 0 K sgn) // l.cell ⊆ t.cell}} {j : Fin 3},
      s.1.cell = chainCell {(slotEdge i j).image ι, T, σ} →
        ((m.number s : ℕ) = 0 ↔ j = 0) :=
    fun {s j} hs => by
      have h : ∀ (X : LineMultimodule k) (i : Fin X.size), X = sphericalLine S ψ φ →
          (X.sheet i).2 = if (i : ℕ) = 0 then -1 else 1 := by
        rintro X i rfl
        fin_cases i <;> rfl
      have := (congrArg Prod.snd (m.sheet_eq s)).symm.trans (h _ (m.number s) hlab)
      rw [hsign j s.1 hs] at this
      by_cases hj : j = 0 <;> by_cases hm : (m.number s : ℕ) = 0 <;> simp_all
  have hex : ∀ j, ∃ s : {t : SurfaceCell (A.dualComplex 0 K sgn) // l.cell ⊆ t.cell},
      s.1.cell = chainCell {(slotEdge i j).image ι, T, σ} := fun j => by
    obtain ⟨s, hs⟩ := exists_surfaceCell (sgn := sgn) A hσ
      (e := (slotEdge i j).image ι) (T := T) (σ := σ)
      (by rw [card_image_of_injective _ ι.injective]; exact (slotEdge_spec i j).1) hT h4
      (hTi ▸ image_subset_image (slotEdge_spec i j).2.1.subset) hsub
    exact ⟨⟨s, by rw [hs, hl, chainCell_subset_chainCell]; exact subset_insert _ _⟩, hs⟩
  obtain ⟨s₀, hs₀⟩ := hex 0
  obtain ⟨s₁, hs₁⟩ := hex 1
  -- from `02` one turns past the vertex `0` to `01`
  have hnext : IsNextSheet l s₀.1 s₁.1 := by
    set v : Finset (Fin 4) := {i.succAbove 0}
    have hv : ∀ j : Fin 3, j ≠ 2 → v ⊂ slotEdge i j := fun j => (slotEdge_spec i j).2.2
    have hturn : ∀ j : Fin 3, j ≠ 2 →
        (((A.dualComplex 0 K sgn).label (insert (barycentreNumber (v.image ι))
          (insert (barycentreNumber ((slotEdge i j).image ι)) l.cell))).isSome) ∧
        (A.dualComplex 0 K sgn).orient l.cell *
          (A.dualComplex 0 K sgn).orient (insert (barycentreNumber (v.image ι))
            (insert (barycentreNumber ((slotEdge i j).image ι)) l.cell)) *
          shuffleSign l.cell
            {barycentreNumber (v.image ι), barycentreNumber ((slotEdge i j).image ι)} =
          if j = 0 then -1 else 1 := fun j hj => by
      obtain ⟨hlab4, ho⟩ := hflag (isTopFlag_turn i j hj)
      have hquad : insert (barycentreNumber (v.image ι))
          (insert (barycentreNumber ((slotEdge i j).image ι)) l.cell) =
          chainCell ([v, slotEdge i j, univ.erase i, univ].map (Finset.image ι)).toFinset := by
        rw [hcell, chainCell, chainCell, ← image_insert]
        simp [hTi, hσi]
      refine ⟨hquad ▸ hlab4, ?_⟩
      have h2 : ∀ a ∈ l.cell, ∀ b ∈ ({barycentreNumber (v.image ι),
          barycentreNumber ((slotEdge i j).image ι)} : Finset ℕ), b < a := fun a ha b hb' => by
        rcases mem_insert.1 hb' with rfl | h
        exacts [hb _ ((hv j hj).trans (slotEdge_spec i j).2.1) a ha,
          mem_singleton.1 h ▸ hb _ (slotEdge_spec i j).2.1 a ha]
      have hcard : l.cell.card = 2 := l.card_eq
      rw [shuffleSign_eq_of_lt h2, card_pair (hlt _ _ (hv j hj)).ne, hcard, hquad, ho,
        congrArg (A.dualComplex 0 K sgn).orient hlist, (hflag (isTopFlag_line i)).2,
        ← dualOrientation_turn i j hj]
      rcases Int.units_eq_one_or (sgn σ) with h | h <;>
        simp [h, (show Even 4 from by decide).neg_one_pow]
    have h0 : (0 : Fin 3) ≠ 2 := by decide
    have h1 : (1 : Fin 3) ≠ 2 := by decide
    refine ⟨s₀.2, s₁.2, _, _, barycentreNumber (v.image ι), (hcell _).trans hs₀.symm,
      (hcell _).trans hs₁.symm, .single ⟨⟨(hlt _ _ (hv 0 h0)).ne', hnm _ (slotEdge_spec i 0).2.1,
        hnm _ ((hv 0 h0).trans (slotEdge_spec i 0).2.1), ?_, ?_⟩, fun s hs => ?_⟩,
      (hlt _ _ (hv 1 h1)).ne, hnm _ ((hv 1 h1).trans (slotEdge_spec i 1).2.1),
      hnm _ (slotEdge_spec i 1).2.1, (hturn 1 h1).1, ?_⟩
    · rw [Finset.insert_comm]
      exact (hturn 0 h0).1
    · rw [Finset.insert_comm, pair_comm, (hturn 0 h0).2, if_neg (hlt _ _ (hv 0 h0)).not_gt]
      decide
    · obtain ⟨e', T', σ', -, he, hT', hσ', -, -, hc, -⟩ := exists_surfaceChain K sgn A s
      rw [hc, hcell] at hs
      have hmem := (chainCell_injective hs).symm.subset (mem_insert_self (v.image ι) {T, σ})
      simp only [mem_insert, mem_singleton] at hmem
      have hv1 : (v.image ι).card = 1 := by simp [v]
      rcases hmem with h | h | h <;> rw [h] at hv1 <;> omega
    · rw [(hturn 1 h1).2, if_pos (hlt _ _ (hv 1 h1))]
      decide
  have h₁ : (m.number s₁ : ℕ) = 1 := by
    have rot : ∀ p, p = 3 → ∀ x : Fin p, (finRotate p x : ℕ) = (x + 1) % 3 := by
      rintro p rfl; decide
    rw [m.next_eq s₀ s₁ hnext, rot _ (congrArg LineMultimodule.size hlab), (hsheet hs₀).2 rfl]
  have hlt3 : (m.number t : ℕ) < 3 :=
    lt_of_lt_of_eq (m.number t).isLt (congrArg LineMultimodule.size hlab)
  by_cases hj0 : j = 0
  · subst hj0; exact (hsheet ht).2 rfl
  by_cases hj1 : j = 1
  · subst hj1
    rwa [show t = s₁ from Subtype.ext (SurfaceCell.ext_cell (ht.trans hs₁.symm))]
  have n0 : (m.number t : ℕ) ≠ 0 := fun h => hj0 ((hsheet ht).1 h)
  have n1 : (m.number t : ℕ) ≠ 1 := fun h => by
    rw [m.number.injective (Fin.ext (h.trans h₁.symm)) , hs₁] at ht
    have hmem := (chainCell_injective ht).subset (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton] at hmem
    have hc : ((slotEdge i 1).image ι).card = 2 := by
      rw [card_image_of_injective _ ι.injective]; exact (slotEdge_spec i 1).1
    rcases hmem with e | e | e
    · exact hj1 (slotEdge_injective i (image_injective ι.injective e)).symm
    · rw [e] at hc; omega
    · rw [e] at hc; omega
  have : (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 1 := ⟨fun h => hj0 (Fin.ext h), fun h => hj1 (Fin.ext h)⟩
  omega

end DefectTQFT.DualCells
