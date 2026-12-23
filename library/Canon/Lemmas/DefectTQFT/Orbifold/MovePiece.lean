/-
The side of a move as a piece of a decorated dual.
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Orbifold.DualSplit

/-!
# Sides of moves in decorated duals

When a complex on `ℕ` consists of a part and of a renamed side of a move inside the boundary of
the simplex on `n + 2` vertices, with the signs of that side, the bordism on its decorated dual
has the decorated dual of the side as a piece.

* `DefectTQFT.ballFaces n S`: the side `S` of a move, on the first `n + 2` numbers.
* `DefectTQFT.OrbifoldLabels.isPiece_natDual`: the piece.
-/

noncomputable section

open Finset Pachner CategoryTheory

namespace DefectTQFT

universe u

/-- The side `S` of a move in the boundary of the simplex on the first `n + 2` numbers. -/
def ballFaces (n : ℕ) (S : Finset (Fin (n + 2))) : Set (Finset ℕ) :=
  natFaces (simplexBoundaryBall n S)

theorem isFiniteComplex_ballFaces (n : ℕ) (S : Finset (Fin (n + 2))) :
    IsFiniteComplex (ballFaces n S) :=
  (isFiniteComplex_augment (Set.toFinite _)).rename _

theorem mem_ballFaces {n : ℕ} {S : Finset (Fin (n + 2))} {t : Finset ℕ} :
    t ∈ ballFaces n S ↔ t ⊆ range (n + 2) ∧ (t = ∅ ∨ ∃ i ∈ S, (i : ℕ) ∉ t) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 i.isLt
    · rcases hs with rfl | ⟨-, i, hi, his⟩
      · exact Or.inl (image_empty _)
      · exact Or.inr ⟨i, hi, fun h => his (Fin.val_injective.mem_finset_image.1 h)⟩
  · rintro ⟨ht, h⟩
    refine ⟨univ.filter fun i : Fin (n + 2) => (i : ℕ) ∈ t, ?_, ?_⟩
    · rcases h with rfl | ⟨i, hi, hit⟩
      · exact Or.inl (by simp)
      · by_cases he : (univ.filter fun i : Fin (n + 2) => (i : ℕ) ∈ t) = ∅
        · exact Or.inl he
        · exact Or.inr ⟨nonempty_iff_ne_empty.2 he, i, hi, fun hh => hit (mem_filter.1 hh).2⟩
    · ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hx => ⟨⟨x, mem_range.1 (ht hx)⟩, hx, rfl⟩⟩

/-- A side of a move has no face with `n + 2` vertices. -/
theorem card_le_of_mem_ballFaces {n : ℕ} {S : Finset (Fin (n + 2))} {t : Finset ℕ}
    (h : t ∈ ballFaces n S) : t.card ≤ n + 1 := by
  obtain ⟨ht, rfl | ⟨i, -, hit⟩⟩ := mem_ballFaces.1 h
  · simp
  · refine (card_le_card (show t ⊆ (range (n + 2)).erase i from fun x hx =>
      mem_erase.2 ⟨fun e => hit (e ▸ hx), ht hx⟩)).trans ?_
    rw [card_erase_of_mem (mem_range.2 i.isLt), card_range]
    omega

/-- A face of two opposite sides omits two of the vertices. -/
theorem card_le_of_mem_inter {n : ℕ} {S : Finset (Fin (n + 2))} {t : Finset ℕ}
    (h : t ∈ ballFaces n S) (h' : t ∈ ballFaces n Sᶜ) : t.card ≤ n := by
  obtain ⟨ht, rfl | ⟨i, hi, hit⟩⟩ := mem_ballFaces.1 h
  · simp
  obtain ⟨-, rfl | ⟨j, hj, hjt⟩⟩ := mem_ballFaces.1 h'
  · simp
  have hij : (j : ℕ) ≠ i := fun e => mem_compl.1 hj (Fin.ext e ▸ hi)
  refine (card_le_card (show t ⊆ ((range (n + 2)).erase i).erase j from fun x hx =>
    mem_erase.2 ⟨fun e => hjt (e ▸ hx), mem_erase.2 ⟨fun e => hit (e ▸ hx), ht hx⟩⟩)).trans ?_
  rw [card_erase_of_mem (mem_erase.2 ⟨hij, mem_range.2 j.isLt⟩),
    card_erase_of_mem (mem_range.2 i.isLt), card_range]
  omega

/-- The renumbering of the barycentres by an injective renaming is injective. -/
theorem barycentreMap_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (barycentreMap f) :=
  Finset.equivBitIndices.symm.injective.comp
    ((image_injective hf).comp Finset.equivBitIndices.injective)

/-- A renamed chain is a chain in the renamed complex. -/
theorem IsNatChain.image {K : Set (Finset ℕ)} {u : Finset ℕ} (h : IsNatChain K u) (f : ℕ → ℕ) :
    IsNatChain (Pachner.rename f K) (u.image (barycentreMap f)) := by
  refine ⟨h.1.image _, fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 (natChainOf_image f u ▸ ht)
    exact ⟨⟨s, (h.2.1 s hs).1, rfl⟩, (h.2.1 s hs).2.image f⟩
  · rw [natChainOf_image, coe_image]
    exact IsChain.image_of_map_rel _ _ _ (fun a b hab => image_subset_image hab) h.2.2

/-- A chain in a complex renamed by a permutation comes from one in the complex. -/
theorem IsNatChain.exists_of_rename {K : Set (Finset ℕ)} {u : Finset ℕ} {π : Equiv.Perm ℕ}
    (h : IsNatChain (Pachner.rename π K) u) :
    ∃ v, IsNatChain K v ∧ v.image (barycentreMap π) = u := by
  refine ⟨u.image (barycentreMap π.symm), ?_, ?_⟩
  · have := h.image π.symm
    rwa [Pachner.rename_rename, π.symm_comp_self, Pachner.rename_id] at this
  · rw [image_image]
    refine (image_congr fun x _ => ?_).trans image_id
    apply Finset.equivBitIndices.injective
    rw [Function.comp_apply, equivBitIndices_barycentreMap, equivBitIndices_barycentreMap,
      image_image, π.self_comp_symm, image_id, id]

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The common boundary of two opposite sides has as simplices the chains of their common
faces. -/
theorem mem_faces_seamComplex {S : Finset (Fin (n + 2))} {ε : ℤˣ} {u : Finset ℕ} :
    u ∈ (A.seamComplex S ε).faces ↔ IsNatChain (ballFaces n S ∩ ballFaces n Sᶜ) u := by
  have hK : IsFiniteComplex (natFaces (simplexBoundarySeam n S)) :=
    (isFiniteComplex_augment (Set.toFinite _)).rename _
  rw [seamComplex, A.dualComplex_eq_natDual _ _ hK
    (fun l => listingSign (seamSign n S ε) (l.map (Fin.ofNat (n + 2)))) fun l => by
      rw [List.map_map, show (Fin.ofNat (n + 2)) ∘ Fin.val = id from funext fun i => by simp,
        List.map_id],
    mem_faces_natDual]
  have hmem : ∀ t : Finset ℕ, t ∈ natFaces (simplexBoundarySeam n S) →
      t ∈ ballFaces n S ∩ ballFaces n Sᶜ := by
    rintro _ ⟨s, rfl | hs, rfl⟩
    · exact ⟨⟨∅, Or.inl rfl, rfl⟩, ∅, Or.inl rfl, rfl⟩
    · exact ⟨⟨s, Or.inr hs.1, rfl⟩, s, Or.inr hs.2, rfl⟩
  constructor
  · exact fun h => h.1.of_subset hmem
  · refine fun h => ⟨⟨h.1, fun t ht => ?_, h.2.2⟩,
      fun t ht => Nat.succ_le_succ (card_le_of_mem_inter (h.2.1 t ht).1.1 (h.2.1 t ht).1.2)⟩
    obtain ⟨⟨⟨s, hs, rfl⟩, ⟨s', hs', e⟩⟩, hne⟩ := h.2.1 t ht
    rw [show s' = s from natFace_injective _ e] at hs'
    have hs0 : s.Nonempty := image_nonempty.1 hne
    exact ⟨⟨s, Or.inr ⟨(mem_augment_iff_of_nonempty hs0).1 hs,
      (mem_augment_iff_of_nonempty hs0).1 hs'⟩, rfl⟩, hne⟩

/-- The dual of a side of a move, with the signs of a complex that holds it, renamed. -/
theorem natDual_ball (S : Finset (Fin (n + 2))) (ε : ℤˣ) (π : Equiv.Perm ℕ)
    (hπ : StrictMonoOn π (range (n + 2) : Set ℕ)) {σ : Finset ℕ → ℤˣ}
    (hσ : ∀ i ∈ S, σ (((range (n + 2)).erase (i : ℕ)).image π) = ε * (-1) ^ (i : ℕ))
    {L : Set (Finset ℕ)} (hL : IsFiniteComplex L) (e : L = Pachner.rename π (ballFaces n S)) :
    A.natDual 0 L hL (natSign σ) = (A.ballComplex S ε).map (barycentreMap π) := by
  subst e
  have hB := isFiniteComplex_ballFaces n S
  rw [(A.natDual_rename hB π.injective.injOn (fun t ht => hπ.mono
    (coe_subset.2 (mem_ballFaces.1 ht).1)) (o := fun l => natSign σ (l.map π))
    fun l _ => rfl).2]
  congr 1
  set sign : Finset (Fin (n + 2)) → ℤˣ := fun s => simplexBoundaryOrientation n ε (s.sort (· ≤ ·))
  rw [ballComplex, A.dualComplex_eq_natDual (simplexBoundaryBall n S) sign hB
    (fun l => listingSign sign (l.map (Fin.ofNat (n + 2)))) fun l => by
      rw [List.map_map, show (Fin.ofNat (n + 2)) ∘ Fin.val = id from funext fun i => by simp,
        List.map_id]]
  refine A.natDual_congr hB fun l hnd hl hlen => ?_
  obtain ⟨hsub, he⟩ := mem_ballFaces.1 hl
  have hc : l.toFinset.card = n + 1 := by rw [List.toFinset_card_of_nodup hnd]; omega
  obtain ⟨i, hi, hil⟩ := he.resolve_left fun h => by simp [h] at hc
  obtain ⟨m, rfl⟩ : ∃ m : List (Fin (n + 2)), m.map Fin.val = l := by
    refine ⟨l.map (Fin.ofNat (n + 2)), ?_⟩
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    simpa using Nat.mod_eq_of_lt (mem_range.1 (hsub (List.mem_toFinset.2 hx)))
  have himg : (m.map Fin.val).toFinset = (range (n + 2)).erase (i : ℕ) :=
    eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun e => hil (e ▸ hx), hsub hx⟩)
      (by rw [card_erase_of_mem (mem_range.2 i.isLt), card_range, hc]; omega)
  have hm : m.toFinset = univ.erase i := by
    ext x
    have := Finset.ext_iff.1 himg x
    simp only [List.mem_toFinset, List.mem_map, mem_erase, mem_range, x.isLt, and_true,
      Fin.val_injective.ne_iff] at this
    simp only [List.mem_toFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun hx => this.1 ⟨x, hx, rfl⟩,
      fun hx => (this.2 hx).elim fun y hy => Fin.val_injective hy.2 ▸ hy.1⟩
  have hmono : StrictMonoOn π {a | a ∈ m.map Fin.val} :=
    hπ.mono fun a ha => hsub (List.mem_toFinset.2 ha)
  show natSign σ _ = listingSign sign _
  rw [List.map_map (g := Fin.ofNat _), show (Fin.ofNat (n + 2)) ∘ Fin.val = id from
    funext fun j => by simp, List.map_id, natSign, inversions_map hmono, inversions_map_val,
    show ((m.map Fin.val).map π).toFinset = ((m.map Fin.val).toFinset).image π by ext x; simp,
    himg, hσ i hi, listingSign, hm]
  simp only [sign, simplexBoundaryOrientation, sort_toFinset,
    inversions_eq_zero (pairwise_sort _ _), add_zero]
  rw [show univ \ univ.erase i = {i} by ext x; simp, sum_singleton]

variable {M N E : DefectObj D} {K R : Set (Finset ℕ)}

/-- **The side of a move is a piece.** -/
theorem isPiece_natDual (W : DefectBordism M N) (B : DefectBordism (DefectObj.empty D) E)
    {S : Finset (Fin (n + 2))} {ε : ℤˣ} (hB : B.complex = A.ballComplex S ε)
    (hBo : Set.EqOn B.outMap id E.complex.vertices)
    (hE : ∀ u, u ∈ E.complex.faces ↔ IsNatChain (ballFaces n S ∩ ballFaces n Sᶜ) u)
    (π : Equiv.Perm ℕ) (hπ : StrictMonoOn π (range (n + 2) : Set ℕ)) {σ : Finset ℕ → ℤˣ}
    (hσ : ∀ i ∈ S, σ (((range (n + 2)).erase (i : ℕ)).image π) = ε * (-1) ^ (i : ℕ))
    (hK : IsFiniteComplex K) (hR : IsFiniteComplex R)
    (hKR : K = R ∪ Pachner.rename π (ballFaces n S))
    (hinter : ∀ t ∈ ballFaces n S, t.image π ∈ R → t ∈ ballFaces n Sᶜ)
    (hseam : ∀ t ∈ ballFaces n S, t ∈ ballFaces n Sᶜ → t.image π ∈ R)
    (hW : W.complex = A.natDual 0 K hK (natSign σ))
    (hin : ∀ t ∈ M.complex.faces, t.image W.inMap ∈ (A.natDual 0 R hR (natSign σ)).faces)
    (hout : ∀ t ∈ N.complex.faces, t.image W.outMap ∈ (A.natDual 0 R hR (natSign σ)).faces) :
    DefectBordism.IsPiece W B (barycentreMap π) (A.natDual 0 R hR (natSign σ)) := by
  have hL := (isFiniteComplex_ballFaces n S).rename π
  have hmap : A.natDual 0 _ hL (natSign σ) = B.complex.map (barycentreMap π) :=
    hB.symm ▸ A.natDual_ball S ε π hπ hσ hL rfl
  have hinj := barycentreMap_injective π.injective
  have sR := A.sub_natDual (c := 0) (o := natSign σ) hK hR (hKR ▸ Set.subset_union_left)
  have sB := A.sub_natDual (c := 0) (o := natSign σ) hK hL (hKR ▸ Set.subset_union_right)
  refine ⟨hBo, hinj.injOn, by rw [hW, A.natDual_union hK hR hL hKR, hmap], ?_, fun u hu => ?_,
    hin, hout⟩
  · refine hmap ▸ StratifiedComplex.MeetAlong.of_subs sR sB fun u hu hu' => ?_
    obtain ⟨v, hv, rfl⟩ := ((A.mem_faces_natDual).1 hu').1.exists_of_rename
    refine ⟨v, (hE v).2 ⟨hv.1, fun t ht => ⟨⟨(hv.2.1 t ht).1, hinter t (hv.2.1 t ht).1 ?_⟩,
      (hv.2.1 t ht).2⟩, hv.2.2⟩, rfl, hinj.injOn⟩
    exact (((A.mem_faces_natDual).1 hu).1.2.1 _
      (natChainOf_image π v ▸ mem_image_of_mem _ ht)).1
  · have hv := (hE u).1 hu
    refine (A.mem_faces_natDual).2 ⟨(hv.image π).of_subset ?_, fun t ht => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hseam t ht.1 ht.2
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 (natChainOf_image π u ▸ ht)
      rw [card_image_of_injective _ π.injective]
      have := card_le_of_mem_ballFaces (hv.2.1 s hs).1.1
      omega

end OrbifoldLabels

end DefectTQFT

end
