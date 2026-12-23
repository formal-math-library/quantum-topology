/-
The value of a cell does not depend on the names of its slots.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.Reorder

/-!
# Renaming the slots of a cell

An injective renaming of the slots carries the phases of a cell to those of the renamed cell.

## Main results

* `CellList.IsNodal.value_rename`: renaming the slots keeps the value.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

/-- Related options give related lists of their values. -/
theorem forall₂_filterMap {A B C : Type*} {R : B → C → Prop} {f : A → Option B} {g : A → Option C}
    {l : List A} (h : ∀ x ∈ l, Option.Rel R (f x) (g x)) :
    List.Forall₂ R (l.filterMap f) (l.filterMap g) :=
  List.rel_filterMap (R := fun x y => x = y ∧ x ∈ l)
    (fun _ _ ⟨he, hx⟩ => he ▸ h _ hx) (List.forall₂_same.2 fun _ hx => ⟨rfl, hx⟩)

variable {L : Type u}

/-- A renaming of the slots, on tags. -/
abbrev renameTag (f : ℕ → ℕ) : CornerTag L → CornerTag L := Prod.map (Sum.map f id) id

/-- An injective renaming of slots renames tags injectively. -/
theorem renameTag_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (renameTag (L := L) f) :=
  (hf.sumMap Function.injective_id).prodMap Function.injective_id

/-- Corners of a renamed word. -/
theorem corners_map (f : ℕ → ℕ) (w : List (ℕ × Option L)) :
    corners (w.map (Prod.map f id)) = (corners w).map (Prod.map f id) := by
  simp [corners, List.filterMap_map, List.map_filterMap, Function.comp_def, Option.map_map]

/-- A renaming of tags that moves the slots by `f` renames the tags of a cyclic word. -/
theorem cornerTags_map_eq {f : ℕ → ℕ} {j : CornerTag L → CornerTag L}
    (hjf : ∀ a i, j (Sum.inl a, i) = (Sum.inl (f a), i)) (v : List (ℕ × L)) :
    cornerTags (v.map (Prod.map f id)) = (cornerTags v).map j := by
  rw [cornerTags_map]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨q, -, hq⟩ := List.mem_map.1
    (map_fst_cornerTags v ▸ List.mem_map_of_mem (f := Prod.fst) ht)
  obtain ⟨n, i⟩ := t
  subst hq
  exact (hjf q.1 i).symm

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The value of a renamed disc is the renamed value, for any renaming `j` of tags that moves
the slots by `f`. -/
theorem retags_disc {f : ℕ → ℕ} {j : CornerTag L → CornerTag L} (hj : ∀ i, (j i).2 = i.2)
    (hjf : ∀ a i, j (Sum.inl a, i) = (Sum.inl (f a), i)) {v : List (ℕ × L)} (hv : v ≠ []) :
    Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) hj ((discValues Φ).disc v)
      ((discValues Φ).disc (v.map (Prod.map f id))) := by
  have hv' : v.map (Prod.map f id) ≠ [] := by simpa using hv
  simp only [discValues, wordAbsorber, dif_neg hv, dif_neg hv']
  have hb : branePath (v.map (Prod.map f id)) = branePath v := by
    simp [branePath, ← List.map_rotate, List.map_map, Function.comp_def]
  have gen : ∀ (A : List L) (_ : A = branePath v) (hA : A ≠ []) {p : ℤ} (ep : _ = p)
      (_ : p = ((v.length - 3 : ℕ) : ℤ) + dim) (T : List (CornerTag L))
      (_ : T = (cornerTags v).map j) (hT : T.map Prod.snd = closedArcs A),
      Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) hj
        (Absorber.ofOperator ((Φ.discFunctional (branePath v) (branePath_ne_nil hv)).castDeg
          (show _ = (((v.length - 3 : ℕ) : ℤ) + dim) by rw [length_branePath]))
          (cornerTags v) (map_snd_cornerTags v))
        (Absorber.ofOperator ((Φ.discFunctional A hA).castDeg ep) T hT) := by
    rintro _ rfl hA p ep rfl T rfl hT
    exact retags_ofOperator _ _ _ _
  exact gen _ hb _ _ (by simp) _ (cornerTags_map_eq hjf v) _

/-- The value of a disc without slots is its own renaming. -/
theorem retags_free {j : CornerTag L → CornerTag L} (hj : ∀ i, (j i).2 = i.2) (a : L) :
    Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) hj ((discValues Φ).free a)
      ((discValues Φ).free a) :=
  retags_ofOperator hj (freeFunctional Φ a) [] rfl

namespace CellList

variable {Φ} {α β : OpenClosedBoundary L} {l l' : CellList α β}

/-- Lists with renamed phases have the same value. -/
theorem IsNodal.value_eq_of_retag (hl : l.IsNodal) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) {j : CornerTag L → CornerTag L} (hj : ∀ i, (j i).2 = i.2)
    (hinj : Function.Injective j) (hin : l'.inTags = l.inTags.map j)
    (hout : (outTags β).map j = outTags β)
    (hc : List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) hj) (l.emitters Φ)
      (l'.emitters Φ))
    (hf : List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) hj)
      (l.absorbers (discValues Φ)) (l'.absorbers (discValues Φ)))
    (he : phaseExp dim l' = phaseExp dim l) :
    l'.value (discValues Φ) = l.value (discValues Φ) := by
  rw [value, value, he]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply]
  have gen : ∀ (S' T' : List (CornerTag L)) (_ : S' = l.inTags.map j)
      (_ : T' = (outTags β).map j) (p : openIntervals α = S'.map Prod.snd)
      (q : T'.map Prod.snd = openIntervals β),
      Φ.perm (IntervalPerm.ofEq q) (phaseMap (l'.emitters Φ) (l'.absorbers (discValues Φ)) S' T'
          (Φ.perm (IntervalPerm.ofEq p) x)) =
        Φ.perm (IntervalPerm.ofEq map_snd_outTags)
          (phaseMap (l.emitters Φ) (l.absorbers (discValues Φ)) l.inTags (outTags β)
            (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x)) := by
    rintro _ _ rfl rfl p q
    have h := phaseMap_retag hj hinj hc hf (hl.perm_phase (discValues Φ) hα hβ)
      (hl.nodup_phase hα) (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x)
    rw [retag, Φ.perm_ofEq_trans] at h
    rw [h, retag, Φ.perm_ofEq_trans]
  exact gen _ _ hin hout.symm _ _

/-- Renaming the slots keeps the value. -/
theorem IsNodal.value_rename (hl : l.IsNodal) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (f : Equiv.Perm ℕ) :
    CellList.value (discValues Φ) (l.map (CellItem.mapSlots f)) = l.value (discValues Φ) := by
  have hl' := hl.map_slots f
  have hmem : ∀ x ∈ l, x.mapSlots f ∈ l.map (CellItem.mapSlots f) := fun x hx =>
    List.mem_map_of_mem hx
  have hT : ∀ a,
      intervalAt (l.map (CellItem.mapSlots f) : CellList α β) (f a) = l.intervalAt a := by
    intro a
    have hs : CellList.slotTags (l.map (CellItem.mapSlots f) : CellList α β) =
        l.slotTags.map (renameTag f) := by
      simp only [CellList.slotTags, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x _ => ?_
      rw [CellItem.slotTags, CellItem.slotTags, CellItem.word_mapSlots, corners_map,
        cornerTags_map]
    rw [intervalAt, intervalAt, hs, List.find?_map, Option.map_map]
    refine congrArg₂ _ (funext fun t => rfl)
      (congrArg (fun g => List.find? g _) (funext fun t => ?_))
    rcases t with ⟨n | n, i⟩ <;> simp [f.injective.eq_iff]
  refine hl.value_eq_of_retag hα hβ (j := renameTag f) (fun _ => rfl)
    (renameTag_injective f.injective) ?_ ?_ ?_ ?_ ?_
  · rw [inTags, inTags, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    obtain ⟨⟨o', a⟩, ha, rfl⟩ := List.mem_map.1 (hl.openIn_perm.mem_iff.2 (List.mem_finRange o))
    obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.1 ha
    cases x <;> simp [CellItem.openInIndex] at hxa
    obtain ⟨rfl, rfl⟩ := hxa
    rw [hl'.lookup_openIn (hmem _ hx), Function.comp_apply, hl.lookup_openIn hx]
    rfl
  · rw [outTags, List.map_map]
    rfl
  · rw [emitters, emitters, List.filterMap_map]
    refine forall₂_filterMap fun x hx => ?_
    cases x with
    | edge a b =>
      obtain ⟨p, q, hb, -⟩ := hl.exists_intervalAt hα
        (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [Function.comp_apply, CellItem.mapSlots, CellItem.emitter, hT, hb, Option.map_some]
      exact Option.Rel.some (Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd)
        (j := renameTag f) (g := .copairing p q) (fun _ => rfl) (renameTag_injective f.injective)
        rfl
        [(Sum.inl b, (p, q)), (Sum.inl a, (q, p))] rfl)
    | openOut o b =>
      obtain ⟨p, q, hb, -⟩ := hl.exists_intervalAt hα
        (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [Function.comp_apply, CellItem.mapSlots, CellItem.emitter, hT, hb, Option.map_some]
      exact Option.Rel.some (Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd)
        (j := renameTag f) (g := .copairing p q) (fun _ => rfl) (renameTag_injective f.injective)
        rfl
        [(Sum.inl b, (p, q)), (Sum.inr o.val, (q, p))] rfl)
    | _ => exact Option.Rel.none
  · rw [absorbers, absorbers, List.filterMap_map]
    refine forall₂_filterMap fun x hx => ?_
    cases x with
    | disc w =>
      obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
      simp only [CellItem.word] at hv hw
      simp only [Function.comp_apply, CellItem.mapSlots, CellItem.absorber, corners_map, hv]
      exact Option.Rel.some (retags_disc Φ (j := renameTag f)
        (fun _ => rfl) (fun _ _ => rfl) fun e => hl.disc_ne_nil _ hx (by simp [hw, e]))
    | freeDisc a => exact Option.Rel.some (retags_free Φ (j := renameTag f) (fun _ => rfl) a)
    | _ => exact Option.Rel.none
  · have hd : ∀ u : CellList α β,
        discDegree dim (u.map (CellItem.mapSlots f)) = discDegree dim u := by
      intro u
      induction u with
      | nil => rfl
      | cons z u ih =>
        rw [List.map_cons, discDegree_cons, discDegree_cons, ih]
        cases z <;> simp [CellItem.mapSlots, CellItem.absorbDegree, CellItem.degree,
          CellItem.cellDim, CellItem.detCount]
    clear hl hl' hmem hT
    induction l with
    | nil => rfl
    | cons z u ih =>
      rw [List.map_cons, phaseExp_cons, phaseExp_cons, hd u, ih]
      cases z <;> rfl

end CellList

end ChainFactorization
