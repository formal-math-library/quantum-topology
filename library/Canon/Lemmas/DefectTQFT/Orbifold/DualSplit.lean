/-
Signs and parts of decorated duals.
-/
import Canon.Lemmas.DefectTQFT.Bord.InteriorPiece
import Canon.Lemmas.DefectTQFT.Orbifold.Link

/-!
# Parts of decorated duals

The decorated dual of a complex on `ℕ` depends on the signs of the listings of its top simplices
only, and the dual of a union of two complexes is the union of their duals, which meet along
chains of common faces.

* `DefectTQFT.OrbifoldLabels.natDual_congr`: independence from the signs of other listings.
* `DefectTQFT.OrbifoldLabels.sub_natDual`: the dual of a part is a subcomplex.
* `DefectTQFT.OrbifoldLabels.natDual_union`: the dual of a union.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- The numbers in a chain increase with the sets they stand for. -/
theorem IsNatChain.pairwise_ssubset {K : Set (Finset ℕ)} {u : Finset ℕ} (hu : IsNatChain K u) :
    ((u.sort (· ≤ ·)).map Finset.equivBitIndices).Pairwise (· ⊂ ·) := by
  have h : (u.sort (· ≤ ·)).Pairwise (· < ·) := u.sortedLT_sort.pairwise
  refine List.pairwise_map.2 (h.imp_of_mem fun {x y} hx hy hlt => ?_)
  have hne : Finset.equivBitIndices x ≠ Finset.equivBitIndices y :=
    fun e => hlt.ne (Finset.equivBitIndices.injective e)
  refine (((hu.2.2 (mem_image_of_mem _ ((mem_sort _).1 hx))
    (mem_image_of_mem _ ((mem_sort _).1 hy)) hne).resolve_right fun hh =>
      hlt.not_ge (le_of_equivBitIndices_subset hh))).ssubset_of_ne hne

/-- A chain in a union lies in one of the parts. -/
theorem IsNatChain.of_union {K₁ K₂ : Set (Finset ℕ)} (h₁ : IsFiniteComplex K₁)
    (h₂ : IsFiniteComplex K₂) {u : Finset ℕ} (hu : IsNatChain (K₁ ∪ K₂) u) :
    IsNatChain K₁ u ∨ IsNatChain K₂ u := by
  obtain ⟨U, hU, hmax⟩ := (natChainOf u).exists_max_image Finset.card hu.nonempty_chain
  have hle : ∀ t ∈ natChainOf u, t ⊆ U := fun t ht => by
    rcases hu.2.2.total hU ht with h | h
    · exact (eq_of_subset_of_card_le h (hmax t ht)).ge
    · exact h
  exact (hu.2.1 U hU).1.imp
    (fun h => ⟨hu.1, fun t ht => ⟨h₁.mem_of_subset h (hle t ht), (hu.2.1 t ht).2⟩, hu.2.2⟩)
    fun h => ⟨hu.1, fun t ht => ⟨h₂.mem_of_subset h (hle t ht), (hu.2.1 t ht).2⟩, hu.2.2⟩

/-- A chain in a part is one in the whole. -/
theorem IsNatChain.of_subset {K L : Set (Finset ℕ)} (h : L ⊆ K) {u : Finset ℕ}
    (hu : IsNatChain L u) : IsNatChain K u :=
  ⟨hu.1, fun t ht => ⟨h (hu.2.1 t ht).1, (hu.2.1 t ht).2⟩, hu.2.2⟩

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {c : ℕ} {K L : Set (Finset ℕ)}
  {o o' : List ℕ → ℤˣ}

/-- The simplices of a dual are the chains of faces of dimension at most `n - c`. -/
theorem mem_faces_natDual {hK : IsFiniteComplex K} {u : Finset ℕ} :
    u ∈ (A.natDual c K hK o).faces ↔
      IsNatChain K u ∧ ∀ t ∈ natChainOf u, t.card + c ≤ n + 1 := by
  classical
  change (A.natLabel c K o u).isSome ↔ _
  unfold natLabel
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

/-- The label of a chain, with its sign. -/
theorem natLabel_of_chain {u : Finset ℕ}
    (h : IsNatChain K u ∧ ∀ t ∈ natChainOf u, t.card + c ≤ n + 1) :
    A.natLabel c K o u = some (A.stratum (dualCell (natChainOf u)).card
      (o ((dualCell (natChainOf u)).sort (· ≤ ·)))) := by
  rw [natLabel, if_pos h]

/-- **The dual depends only on the signs of the listings of top simplices.** -/
theorem natDual_congr (hK : IsFiniteComplex K)
    (h : ∀ l : List ℕ, l.Nodup → l.toFinset ∈ K → l.length + c = n + 1 → o l = o' l) :
    A.natDual c K hK o = A.natDual c K hK o' := by
  classical
  have hlab : ∀ u, A.natLabel c K o u = A.natLabel c K o' u := fun u => by
    by_cases hu : IsNatChain K u ∧ ∀ t ∈ natChainOf u, t.card + c ≤ n + 1
    swap
    · simp only [natLabel, if_neg hu]
    rw [natLabel_of_chain A hu, natLabel_of_chain A hu]
    obtain ⟨hmem, -⟩ := dualCell_spec hu.1.2.2 hu.1.nonempty_chain
    have hc := hu.2 _ hmem
    by_cases hp : (dualCell (natChainOf u)).card ≤ n
    · rw [A.stratum_eq hp]
    · rw [h _ (sort_nodup _ _) (by rw [sort_toFinset]; exact (hu.1.2.1 _ hmem).1)
        (by rw [length_sort]; omega)]
  refine StratifiedComplex.ext_of_isTop hlab fun u hu => ?_
  have hu' : (A.natDual c K hK o').IsTop u := by
    obtain ⟨x, hx, hc⟩ := hu
    exact ⟨x, (hlab u).symm.trans hx, hc⟩
  simp only [natDual, StratifiedComplex.topOrient]
  refine (if_pos hu).trans (.trans ?_ (if_pos hu').symm)
  congr 1
  obtain ⟨x, hx, htop⟩ := hu
  have hchain := (mem_faces_natDual A).1 (StratifiedComplex.mem_faces.2 (by rw [hx]; rfl))
  change A.natLabel c K o u = some x at hx
  rw [natLabel_of_chain A hchain] at hx
  obtain rfl := Option.some.inj hx
  obtain ⟨hmem, hle⟩ := dualCell_spec hchain.1.2.2 hchain.1.nonempty_chain
  have hp0 := (hchain.1.2.1 _ hmem).2.card_pos
  have hpc := hchain.2 _ hmem
  rw [A.stratum_fst_val hp0 (by omega)] at htop
  have hpw := hchain.1.pairwise_ssubset
  have hlen : ((u.sort (· ≤ ·)).map Finset.equivBitIndices).length = u.card := by simp
  have hmem' : ∀ t ∈ (u.sort (· ≤ ·)).map Finset.equivBitIndices, t ∈ natChainOf u := fun t ht => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    exact mem_image_of_mem _ ((mem_sort _).1 hy)
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (l := (u.sort (· ≤ ·)).map Finset.equivBitIndices)
    (by simpa [← List.length_eq_zero_iff, length_sort] using hchain.1.1.card_pos.ne')
  rw [hl] at hpw hlen hmem' ⊢
  have ha : dualCell (natChainOf u) = a := by
    refine subset_antisymm (hle a (hmem' a (List.mem_cons_self ..))) ?_
    have := mem_image.1 hmem
    obtain ⟨y, hy, e⟩ := this
    have hd : dualCell (natChainOf u) ∈ a :: l :=
      hl ▸ List.mem_map.2 ⟨y, (mem_sort _).2 hy, e⟩
    rcases List.mem_cons.1 hd with e | e
    · exact e.ge
    · exact ((List.pairwise_cons.1 hpw).1 _ e).subset
  rw [List.length_cons] at hlen
  obtain ⟨-, hlast⟩ := isChain_grow hpw (b := n + 1 - c)
    (fun t ht => by have := hchain.2 t (hmem' t ht); omega) (by rw [← ha]; omega)
  have hflag := flagList_mono (t := ∅) (l := a :: l)
    (List.pairwise_cons.2 ⟨fun t _ => empty_subset t, hpw.imp fun h => h.subset⟩)
  have hgl : (a :: l).getLastD ∅ = (a :: l).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast_eq_getLastD, List.getLastD_cons]
  rw [sdiff_empty, hgl] at hflag
  simp only [flagSign]
  congr 1
  refine h _ hflag.1 ?_ ?_
  · rw [hflag.2]
    exact (hchain.1.2.1 _ (hmem' _ (List.getLast_mem _))).1
  · rw [← List.toFinset_card_of_nodup hflag.1, hflag.2, hlast]
    omega

/-- The dual of a part is a subcomplex of the dual. -/
theorem sub_natDual (hK : IsFiniteComplex K) (hL : IsFiniteComplex L) (hLK : L ⊆ K) :
    StratifiedComplex.Sub (A.natDual c L hL o) (A.natDual c K hK o) := by
  classical
  have hlab : ∀ u ∈ (A.natDual c L hL o).faces,
      (A.natDual c K hK o).label u = (A.natDual c L hL o).label u := fun u hu => by
    obtain ⟨h1, h2⟩ := (mem_faces_natDual A).1 hu
    exact (natLabel_of_chain A ⟨h1.of_subset hLK, h2⟩).trans (natLabel_of_chain A ⟨h1, h2⟩).symm
  refine ⟨hlab, fun u hu => ?_⟩
  have hu' : (A.natDual c K hK o).IsTop u := by
    obtain ⟨x, hx, hc⟩ := hu
    exact ⟨x, (hlab u (StratifiedComplex.mem_faces.2 (by rw [hx]; rfl))).trans hx, hc⟩
  simp only [natDual, StratifiedComplex.topOrient]
  exact (if_pos hu').trans (if_pos hu).symm

/-- **The dual of a union of two complexes is the union of their duals.** -/
theorem natDual_union {K₁ K₂ : Set (Finset ℕ)} (hK : IsFiniteComplex K) (h₁ : IsFiniteComplex K₁)
    (h₂ : IsFiniteComplex K₂) (h : K = K₁ ∪ K₂) :
    A.natDual c K hK o = (A.natDual c K₁ h₁ o).union (A.natDual c K₂ h₂ o) := by
  subst h
  refine StratifiedComplex.eq_union_of_subs (sub_natDual A hK h₁ Set.subset_union_left)
    (sub_natDual A hK h₂ Set.subset_union_right) fun u hu => ?_
  obtain ⟨hu, hc⟩ := (mem_faces_natDual A).1 hu
  exact (hu.of_union h₁ h₂).imp (fun hh => (mem_faces_natDual A).2 ⟨hh, hc⟩)
    fun hh => (mem_faces_natDual A).2 ⟨hh, hc⟩

end OrbifoldLabels

end DefectTQFT

end
