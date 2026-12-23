/-
Gluing a closed boundary keeps the symmetries.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleSign
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Order
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.State

/-!
# Gluing a closed boundary keeps the symmetries

A function of lists of items with the symmetries of chains of cells, summed over the ways of
gluing a closed boundary in a list that reads its circle in itself, has these symmetries again.
The exchanges, rotations and reversals are carried along by the insertions, and moving the glued
annulus past an item changes the exponent of taking it out by the sign of the exchange.

* `ChainFactorization.ReorderRel.remove_annulus`: a move without the glued annulus.
* `ChainFactorization.CellList.glueClosed_eq_insertAnnulus`: the exponent of taking out the annulus.
* `ChainFactorization.CellItem.IsGlueInvariant.signedSum_selfGlue`: the symmetries after one gluing.
* `ChainFactorization.CellItem.IsGlueInvariant.glueValue`: after a series of gluings.
-/

universe u v w

namespace ChainFactorization

variable {L : Type u} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M]
  {W CI OI OO : Type}

/-- A list split at an item of a list with two parts. -/
theorem exists_split_of_append_eq {A : Type*} {a b P C : List A} {z : A}
    (h : a ++ b = P ++ z :: C) :
    (∃ Q, a = P ++ z :: Q ∧ C = Q ++ b) ∨ ∃ Q, P = a ++ Q ∧ b = Q ++ z :: C := by
  rcases List.append_eq_append_iff.1 h with ⟨Q, hP, hb⟩ | ⟨Q, ha, hC⟩
  · exact .inr ⟨Q, hP, hb⟩
  · cases Q with
    | nil => exact .inr ⟨[], by simpa using ha.symm, by simpa using hC.symm⟩
    | cons y Q =>
      simp only [List.cons_append, List.cons.injEq] at hC
      exact .inl ⟨Q, by rw [ha, hC.1], hC.2⟩

/-- A function with the symmetries of chains sees a reordering through its exponent. -/
theorem CellItem.IsLocalInvariant.of_reorder {d : ℤ} {G : List (CellItem L W CI OI OO) → M}
    (hG : CellItem.IsLocalInvariant (K := K) d G) {g g' : List (CellItem L W CI OI OO)} {k : ℤ}
    (h : ReorderRel d g k g') : G g = sign K k • G g' := by
  induction h with
  | refl g => simp [sign]
  | swap pre post x y => exact hG.exchange pre x y post
  | turn pre post z t => exact hG.rotate pre z t post
  | flip pre post a b => exact hG.reverse pre a b post
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂, ← mul_smul, ← sign_add]

namespace ReorderRel

variable {d k : ℤ} {g g' : List (CellItem L W CI OI OO)}

/-- **A move, an annulus taken out**: a move past the annulus is paid by the degrees in front. -/
theorem remove_annulus (h : ReorderRel d g k g') {i : W} {w : List (ℕ × Option L)}
    {A C : List (CellItem L W CI OI OO)} (hg : g = A ++ .annulus i w :: C) :
    ∃ A' C' k', g' = A' ++ .annulus i w :: C' ∧ ReorderRel d (A ++ C) k' (A' ++ C') ∧
      Even (k + k' + ((w.length : ℤ) - 1) * (itemsDegree d A + itemsDegree d A')) := by
  induction h generalizing A C with
  | refl g => exact ⟨A, C, 0, hg, .refl _, ((w.length : ℤ) - 1) * itemsDegree d A, by ring⟩
  | swap pre post x y =>
    rcases exists_split_of_append_eq hg with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, hQ⟩
    · exact ⟨A, Q ++ y :: x :: post, _, by simp, by simpa using swap (A ++ Q) post x y,
        x.degree d * y.degree d + ((w.length : ℤ) - 1) * itemsDegree d A, by ring⟩
    rcases Q with _ | ⟨z, _ | ⟨z', R⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
      refine ⟨pre ++ [y], post, 0, by simp, by simpa using refl _,
        ((w.length : ℤ) - 1) * (itemsDegree d pre + y.degree d), ?_⟩
      simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
      ring
    · obtain ⟨rfl, hQ'⟩ := List.cons.inj hQ
      obtain ⟨rfl, rfl⟩ := List.cons.inj hQ'
      refine ⟨pre, x :: post, 0, rfl, by simpa using refl _,
        ((w.length : ℤ) - 1) * (itemsDegree d pre + x.degree d), ?_⟩
      simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
      ring
    · obtain ⟨rfl, hQ'⟩ := List.cons.inj hQ
      obtain ⟨rfl, rfl⟩ := List.cons.inj hQ'
      refine ⟨pre ++ y :: x :: R, C, _, by simp, by simpa using swap pre (R ++ C) x y,
        x.degree d * y.degree d +
          ((w.length : ℤ) - 1) * itemsDegree d (pre ++ x :: y :: R), ?_⟩
      simp [itemsDegree]
      ring
  | turn pre post z t =>
    rcases exists_split_of_append_eq hg with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, hQ⟩
    · exact ⟨A, Q ++ .disc (t ++ [z]) :: post, (((z :: t).length - 3 : ℕ) : ℤ), by simp,
        by simpa using turn (A ++ Q) post z t,
        (((z :: t).length - 3 : ℕ) : ℤ) + ((w.length : ℤ) - 1) * itemsDegree d A, by ring⟩
    rcases Q with _ | ⟨z', R⟩
    · exact nomatch (List.cons.inj hQ).1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
      refine ⟨pre ++ .disc (t ++ [z]) :: R, C, (((z :: t).length - 3 : ℕ) : ℤ), by simp,
        by simpa using turn pre (R ++ C) z t,
        (((z :: t).length - 3 : ℕ) : ℤ) +
          ((w.length : ℤ) - 1) * itemsDegree d (pre ++ .disc (z :: t) :: R), ?_⟩
      simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
      ring
  | flip pre post a b =>
    rcases exists_split_of_append_eq hg with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, hQ⟩
    · exact ⟨A, Q ++ .edge b a :: post, d, by simp, by simpa using flip (A ++ Q) post a b,
        d + ((w.length : ℤ) - 1) * itemsDegree d A, by ring⟩
    rcases Q with _ | ⟨z', R⟩
    · exact nomatch (List.cons.inj hQ).1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
      refine ⟨pre ++ .edge b a :: R, C, _, by simp, by simpa using flip pre (R ++ C) a b,
        d + ((w.length : ℤ) - 1) * itemsDegree d (pre ++ .edge a b :: R), ?_⟩
      simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
      ring
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨A₁, C₁, k₁, e₁, r₁, j₁, p₁⟩ := ih₁ hg
    obtain ⟨A₂, C₂, k₂, e₂, r₂, j₂, p₂⟩ := ih₂ e₁
    exact ⟨A₂, C₂, _, e₂, r₁.trans r₂, j₁ + j₂ - ((w.length : ℤ) - 1) * itemsDegree d A₁,
      by linear_combination p₁ + p₂⟩

end ReorderRel

namespace CellList

open CellItem

variable {α β γ : OpenClosedBoundary L} {c : Fin β.numClosed}

/-- **Gluing is inserting into the list without the annulus.** -/
theorem glueClosed_eq_insertAnnulus (d : ℤ) (g₀ : List (PairItem α β γ))
    {A C : List (PairItem α β γ)} {w : List (ℕ × Option L)}
    (hA : ∀ y ∈ A, y.annulusIndex ≠ some (.inr c)) (e : ℤ) :
    glueClosed d g₀ c (e, A ++ .annulus (.inr c) w :: C) =
      (insertAnnulus d g₀ c w (A ++ C)).map fun t =>
        (e + ((w.length : ℤ) - 1) * (itemsDegree d A + 1) + t.1, t.2) := by
  have htake : (A ++ CellItem.annulus (.inr c) w :: C).takeWhile
      (fun x => x.annulusIndex != some (.inr c)) = A := by
    rw [List.takeWhile_append_of_pos fun y hy => (bne_some_inr _ _).2 (hA y hy),
      List.takeWhile_cons_of_neg, List.append_nil]
    simp [(bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) w :
      PairItem α β γ).annulusIndex = some (.inr c))]
  have hdrop : (A ++ CellItem.annulus (.inr c) w :: C).drop A.length =
      CellItem.annulus (.inr c) w :: C := List.drop_left' rfl
  unfold glueClosed insertAnnulus
  simp only [htake, hdrop]
  cases hl : (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) with
  | none => rfl
  | some s =>
    cases w with
    | nil => rfl
    | cons first rest =>
      simp only [List.map_map, Function.comp_def, List.length_cons]
      refine List.map_congr_left fun pieces _ => ?_
      rw [foldr_insertAfter_add]
      refine Prod.ext ?_ rfl
      push_cast
      ring

/-- Without the annulus of the boundary nothing is glued. -/
theorem glueClosed_eq_nil (d : ℤ) (g₀ : List (PairItem α β γ)) {g : List (PairItem α β γ)}
    (h : ∀ y ∈ g, y.annulusIndex ≠ some (.inr c)) (e : ℤ) : glueClosed d g₀ c (e, g) = [] := by
  have htake : g.takeWhile (fun x => x.annulusIndex != some (.inr c)) = g :=
    List.takeWhile_eq_self_iff.2 fun y hy => (bne_some_inr _ _).2 (h y hy)
  unfold glueClosed
  simp only [htake, List.drop_length]
  split
  · rename_i heq
    cases heq
  · rfl

/-- A list with the annulus of a boundary is split at the only one. -/
theorem exists_eq_append_annulus {g : List (PairItem α β γ)}
    (hn : (g.filterMap CellItem.annulusIndex).Nodup)
    (h : ¬ ∀ y ∈ g, y.annulusIndex ≠ some (.inr c)) :
    ∃ A w C, g = A ++ .annulus (.inr c) w :: C ∧
      ∀ y ∈ A ++ C, y.annulusIndex ≠ some (.inr c) := by
  simp only [ne_eq, not_forall, not_not, exists_prop] at h
  obtain ⟨y, hy, hyc⟩ := h
  obtain ⟨A, x, C, rfl, hx, hAC⟩ :=
    exists_split_index CellItem.annulusIndex hn (List.mem_filterMap.2 ⟨y, hy, hyc⟩)
  cases x <;> simp [CellItem.annulusIndex] at hx
  subst hx
  exact ⟨A, _, C, rfl, hAC⟩

namespace IsGlueReady

variable {g : List (PairItem α β γ)}

/-- A reordering keeps the slot at which the closed boundary is found. -/
theorem lookup_eq {d k : ℤ} {g' : List (PairItem α β γ)} (h : IsGlueReady c g)
    (hr : ReorderRel d g k g') :
    (g'.filterMap CellItem.closedInIndex).lookup (.inr c) =
      (g.filterMap CellItem.closedInIndex).lookup (.inr c) := by
  have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
  exact (lookup_eq_of_perm (hr.filterMap_perm _ (fun _ => rfl) fun _ _ => rfl) h.nodup_closedIn
    _).symm

/-- Being ready does not depend on the order of the items, the first slots and the directions. -/
theorem of_reorder {d k : ℤ} {g' : List (PairItem α β γ)} (h : IsGlueReady c g)
    (hr : ReorderRel d g k g') : IsGlueReady c g' := by
  have hperm : (itemSlots g).Perm (itemSlots g') := by
    simpa [itemSlots, List.map_flatMap] using hr.slots_perm
  refine ⟨hperm.nodup_iff.1 h.nodup_slots, (hr.ends_perm.symm.trans h.ends_perm).trans hperm,
    (hr.filterMap_perm _ (fun _ => rfl) fun _ _ => rfl).nodup_iff.1 h.nodup_annulus,
    ((hr.filterMap_perm _ (fun _ => rfl) fun _ _ => rfl).map _).nodup_iff.1 h.nodup_closedIn,
    fun s w hs hw x hx => ?_⟩
  have hann := hr.filterMap_perm (fun y => match y with | .annulus i w => some (i, w) | _ => none)
    (fun _ => rfl) fun _ _ => rfl
  obtain ⟨y, hy, hyw⟩ := List.mem_filterMap.1
    (hann.mem_iff.2 (List.mem_filterMap.2 ⟨_, hw, rfl⟩))
  cases y <;> simp at hyw
  obtain ⟨rfl, rfl⟩ := hyw
  refine h.disjoint s _ ?_ hy x ?_
  · rwa [← h.lookup_eq hr]
  · rwa [hr.circleCorners_eq h.nodup_slots (h.ends_perm.nodup_iff.2 h.nodup_slots)] at hx

/-- Being ready does not depend on the names of the slots. -/
theorem map (h : IsGlueReady c g) (τ : Equiv.Perm ℕ) :
    IsGlueReady c (g.map (CellItem.mapSlots τ)) := by
  have hclosed : (g.map (CellItem.mapSlots τ)).filterMap CellItem.closedInIndex =
      (g.filterMap CellItem.closedInIndex).map (Prod.map id τ) := by
    rw [List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun y _ => by cases y <;> rfl
  have hslots : itemSlots (g.map (CellItem.mapSlots τ)) = (itemSlots g).map τ := by
    simp only [itemSlots, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun y _ => by
      cases y <;> simp [CellItem.word, CellItem.mapSlots, Function.comp_def]
  have hends : (g.map (CellItem.mapSlots τ)).flatMap CellItem.ends =
      (g.flatMap CellItem.ends).map τ := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun y _ => by cases y <;> rfl
  refine ⟨hslots ▸ h.nodup_slots.map τ.injective, by rw [hends, hslots]; exact h.ends_perm.map _,
    ?_, by rw [hclosed, List.map_map]; exact h.nodup_closedIn, fun s w hs hw x hx hxw => ?_⟩
  · rw [List.filterMap_map]
    convert h.nodup_annulus using 1
    exact List.filterMap_congr fun y _ => by cases y <;> rfl
  obtain ⟨y, hy, hyw⟩ := List.mem_map.1 hw
  cases y <;> simp [CellItem.mapSlots] at hyw
  obtain ⟨rfl, rfl⟩ := hyw
  rw [hclosed] at hs
  replace hs := (lookup_map_of_beq (f := id) (fun _ _ => rfl) τ _
    (Sum.inr c : Fin α.numClosed ⊕ Fin β.numClosed)).symm.trans hs
  rw [Option.map_eq_some_iff] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [circleCorners_mapSlots] at hx
  obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
  refine h.disjoint t _ ht hy x hx' ?_
  simp only [List.map_map, List.mem_map] at hxw ⊢
  obtain ⟨p, hp, hpx⟩ := hxw
  exact ⟨p, hp, τ.injective hpx⟩

end IsGlueReady

/-- Renaming the slots renames the ways of gluing. -/
theorem selfGlue_map (d : ℤ) (τ : Equiv.Perm ℕ) (g : List (PairItem α β γ)) :
    selfGlue d c (g.map (CellItem.mapSlots τ)) =
      (selfGlue d c g).map fun t => (t.1, t.2.map (CellItem.mapSlots τ)) := by
  unfold selfGlue
  by_cases h : IsGlueReady c g
  · rw [if_pos h, if_pos (h.map τ)]
    by_cases hc : ∀ y ∈ g, y.annulusIndex ≠ some (.inr c)
    · rw [glueClosed_eq_nil d g hc, glueClosed_eq_nil, List.map_nil]
      rw [List.forall_mem_map]
      intro y hy
      have hcy := hc _ hy
      cases y <;> exact hcy
    obtain ⟨A, w, C, rfl, hAC⟩ := exists_eq_append_annulus h.nodup_annulus hc
    have hA : ∀ y ∈ A, y.annulusIndex ≠ some (.inr c) := fun y hy =>
      hAC y (List.mem_append_left _ hy)
    have hA' : ∀ y ∈ A.map (CellItem.mapSlots τ), y.annulusIndex ≠ some (.inr c) := by
      rw [List.forall_mem_map]
      intro y hy
      have hAy := hA _ hy
      cases y <;> exact hAy
    rw [glueClosed_eq_insertAnnulus d _ hA]
    conv_lhs => arg 4; rw [List.map_append, List.map_cons]
    simp only [CellItem.mapSlots]
    rw [glueClosed_eq_insertAnnulus d _ hA', ← List.map_append, insertAnnulus_mapSlots]
    simp [List.map_map, Function.comp_def, itemsDegree, CellItem.degree_mapSlots]
  · rw [if_neg h, if_neg fun hm => h ?_, List.map_nil]
    have e : (g.map (CellItem.mapSlots τ)).map (CellItem.mapSlots τ.symm) = g := by
      rw [List.map_map]
      refine (List.map_congr_left fun y _ => ?_).trans (List.map_id g)
      cases y <;> simp [CellItem.mapSlots, Function.comp_def, Prod.map]
    exact e ▸ hm.map τ.symm

variable {F : List (PairItem α β γ) → M} {d : ℤ}

/-- **Gluing a closed boundary sees a reordering through its exponent.** -/
theorem signedSum_selfGlue_reorder (hF : IsLocalInvariant (K := K) d F)
    {g g' : List (PairItem α β γ)} {k : ℤ} (hr : ReorderRel d g k g') :
    signedSum K F (selfGlue d c g) = sign K k • signedSum K F (selfGlue d c g') := by
  unfold selfGlue
  by_cases h : IsGlueReady c g
  swap
  · rw [if_neg h, if_neg fun h' => h (h'.of_reorder hr.exists_symm.choose_spec)]
    simp
  rw [if_pos h, if_pos (h.of_reorder hr)]
  by_cases hc : ∀ y ∈ g, y.annulusIndex ≠ some (.inr c)
  · rw [glueClosed_eq_nil d g hc, glueClosed_eq_nil]
    · simp
    intro y hy e
    obtain ⟨z, hz, hze⟩ := List.mem_filterMap.1 ((hr.filterMap_perm CellItem.annulusIndex
      (fun _ => rfl) fun _ _ => rfl).mem_iff.2 (List.mem_filterMap.2 ⟨y, hy, e⟩))
    exact hc z hz hze
  obtain ⟨A, w, C, rfl, hAC⟩ := exists_eq_append_annulus h.nodup_annulus hc
  obtain ⟨A', C', k', rfl, hrel, j, hj⟩ := hr.remove_annulus rfl
  have hA' : ∀ y ∈ A', y.annulusIndex ≠ some (.inr c) := fun y hy e => by
    have hn := (h.of_reorder hr).nodup_annulus
    rw [List.filterMap_append, List.nodup_append] at hn
    exact hn.2.2 _ (List.mem_filterMap.2 ⟨y, hy, e⟩) _ (by simp [CellItem.annulusIndex]) rfl
  rw [glueClosed_eq_insertAnnulus d _ (fun y hy => hAC y (List.mem_append_left _ hy)),
    glueClosed_eq_insertAnnulus d _ hA',
    ReorderRel.insertAnnulus_congr (h.lookup_eq hr)
      (hr.circleCorners_eq h.nodup_slots (h.ends_perm.nodup_iff.2 h.nodup_slots))
      hr.any_isStable_eq]
  refine signedSum_forall₂ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    ((hrel.insertAnnulus fun s hs x hx => ?_).imp fun u u' ⟨k'', hu, i, hi⟩ => ?_)))
  · have hn : ((A ++ .annulus (.inr c) w :: C).flatMap fun y : PairItem α β γ =>
        y.word.map Prod.fst).Nodup := by
      simpa [itemSlots, List.map_flatMap] using h.nodup_slots
    have hxw : x ∉ w.map Prod.fst := h.disjoint s w hs (by simp) x hx
    have hsub : (A ++ C).Sublist (A ++ .annulus (.inr c) w :: C) :=
      (List.sublist_cons_self _ _).append_left A
    refine ⟨fun hroom => ?_, ?_, fun hxt => hxw ?_⟩
    · obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 hroom
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hyx
      obtain ⟨hst, z, hz, rfl⟩ := hyx
      have hzy : z.1 ∈ y.word.map Prod.fst := List.mem_map_of_mem hz
      refine ⟨⟨y, ?_, hzy⟩, fun y' hy' hzy' => eq_of_mem_word hn (hsub.mem hy') hy hzy' hzy ▸ hst⟩
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | rfl | hy
      exacts [.inl hy, absurd hzy hxw, .inr hy]
    · exact List.nodup_iff_count_le_one.1 (hn.sublist (hsub.flatMap _)) x
    · rw [List.map_tail] at hxt
      exact List.mem_of_mem_tail hxt
  · dsimp only
    rw [hF.of_reorder hu, ← mul_smul, ← mul_smul]
    congr 1
    simp only [← Units.val_mul, ← Int.cast_mul, ← Int.negOnePow_add]
    refine congrArg (fun e : ℤˣ => ((e : ℤ) : K)) ((Int.negOnePow_eq_iff _ _).2
      ⟨j + i - k - k' - u'.1 - ((w.length : ℤ) - 1) * itemsDegree d A', ?_⟩)
    linear_combination hj + hi

end CellList

namespace CellItem.IsGlueInvariant

open CellList

variable {α β γ : OpenClosedBoundary L} {d : ℤ} {F : List (PairItem α β γ) → M}

/-- **Gluing a closed boundary keeps the symmetries.** -/
theorem signedSum_selfGlue (hF : IsGlueInvariant (K := K) d F) (c : Fin β.numClosed) :
    IsGlueInvariant (K := K) d (fun g => signedSum K F (selfGlue d c g)) := by
  have hrename : ∀ (f : Equiv.Perm ℕ) (l : List (PairItem α β γ)),
      signedSum K F (selfGlue d c (l.map (mapSlots f))) = signedSum K F (selfGlue d c l) :=
    fun f l => by
      rw [selfGlue_map, signedSum_map_snd]
      exact congrArg (fun G => signedSum K G (selfGlue d c l)) (funext (hF.renameAll f))
  exact ⟨⟨fun f _ => hrename f,
    fun A x y B => signedSum_selfGlue_reorder hF.toIsLocalInvariant (.swap A B x y),
    fun A h t B => signedSum_selfGlue_reorder hF.toIsLocalInvariant (.turn A B h t),
    fun A a b B => signedSum_selfGlue_reorder hF.toIsLocalInvariant (.flip A B a b)⟩, hrename⟩

/-- **A series of gluings keeps the symmetries.** -/
theorem glueValue (hF : IsGlueInvariant (K := K) d F) (cs : List (Fin β.numClosed)) :
    IsGlueInvariant (K := K) d (glueValue K d F cs) := by
  induction cs with
  | nil => exact hF
  | cons c cs ih => exact ih.signedSum_selfGlue c

end CellItem.IsGlueInvariant

end ChainFactorization
