/-
The value of the composite of two cells is the composite of their values.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscAbsorbers
import Canon.Lemmas.ChainFactorization.OpenPresentation.NormalForm
import Canon.Lemmas.ChainFactorization.OpenPresentation.Renaming

/-!
# The value of a composite

In the composite along open boundaries the slots of the second cell are the odd ones, those of the
first the even ones, and the outgoing boundaries of the first carry the names of the slots of the
incoming boundaries of the second.  So renaming the tags of the two values makes them composable
two-phase maps, whose Koszul sign is the change of the sign of the value.

## Main results

* `CellList.IsNodal.value_openGlue`: the value of the composite is the composite of the values.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {L : Type u} {α β γ : OpenClosedBoundary L}

namespace CellList

/-- The slot in `r` of an incoming boundary, and an unused one for a number that is none. -/
def glueSlot (r : CellList β γ) (n : ℕ) : ℕ :=
  if h : n < β.numOpen then (inSlot r ⟨n, h⟩).getD 0 else r.slots.sum + 1 + n

/-- The names in the composite of the tags of the first cell. -/
def glueTag (r : CellList β γ) (t : CornerTag L) : CornerTag L :=
  (t.1.elim (fun a => Sum.inl (2 * a)) (fun n => Sum.inl (2 * glueSlot r n + 1)), t.2)

variable {r : CellList β γ}

/-- Gluing moves the slots injectively. -/
theorem IsNodal.glueSlot_injective (hr : r.IsNodal) : Function.Injective (glueSlot r) := by
  intro m n h
  have hlt : ∀ o, (inSlot r o).getD 0 < r.slots.sum + 1 := fun o => by
    obtain ⟨a, ha, hm⟩ := hr.exists_inSlot o
    rw [ha]
    exact Nat.lt_succ_of_le (List.le_sum_of_mem (hr.end_mem_slots hm (by simp [CellItem.ends])))
  simp only [glueSlot] at h
  split_ifs at h with hm hn hn
  · obtain ⟨a, ha, ham⟩ := hr.exists_inSlot ⟨m, hm⟩
    obtain ⟨b, hb, hbn⟩ := hr.exists_inSlot ⟨n, hn⟩
    rw [ha, hb] at h
    obtain rfl : a = b := h
    have e := hr.eq_of_mem_ends ham hbn (a := a) (by simp [CellItem.ends]) (by simp [CellItem.ends])
    simpa using e
  · have := hlt ⟨m, hm⟩; omega
  · have := hlt ⟨n, hn⟩; omega
  · omega

/-- Gluing renames the tags injectively. -/
theorem IsNodal.glueTag_injective (hr : r.IsNodal) :
    Function.Injective (glueTag (L := L) r) := by
  rintro ⟨a | m, i⟩ ⟨b | n, k⟩ h <;>
    simp only [glueTag, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq] at h
  · simp only [h.2, Prod.mk.injEq, Sum.inl.injEq, and_true]; omega
  · omega
  · omega
  · simp only [h.2, Prod.mk.injEq, Sum.inr.injEq, and_true]
    exact hr.glueSlot_injective (by omega)

/-- A slot of the first cell is doubled. -/
theorem glueTag_inl (r : CellList β γ) (a : ℕ) (i : L × L) :
    glueTag r (Sum.inl a, i) = (Sum.inl (2 * a), i) := rfl

/-- A partial map of items that carries the words along `f` carries the tags of the slots. -/
theorem flatMap_slotTags_filterMap {W CI OI OO W' CI' OI' OO' : Type} {f : ℕ → ℕ}
    {j : CornerTag L → CornerTag L} (hjf : ∀ a i, j (Sum.inl a, i) = (Sum.inl (f a), i))
    (φ : CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO'))
    (hφ : ∀ x, (φ x).elim [] CellItem.word = x.word.map (Prod.map f id))
    (l : List (CellItem L W CI OI OO)) :
    (l.filterMap φ).flatMap CellItem.slotTags = (l.flatMap CellItem.slotTags).map j := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : cornerTags (corners ((φ x).elim [] CellItem.word)) = x.slotTags.map j := by
      rw [hφ, corners_map, cornerTags_map_eq hjf]
      rfl
    cases hx : φ x with
    | none =>
      rw [hx] at h
      rw [List.filterMap_cons_none hx, List.flatMap_cons, List.map_append, ← h, ih]
      rfl
    | some y =>
      rw [hx] at h
      rw [List.filterMap_cons_some hx, List.flatMap_cons, List.flatMap_cons, List.map_append,
        ← h, ih]
      rfl

variable {l : CellList α β}

/-- The tags of the slots of the composite. -/
theorem slotTags_openGlue (hβ : β.numClosed = 0) (l : CellList α β) (r : CellList β γ) :
    (openGlue l r).slotTags =
      r.slotTags.map (renameTag (2 * · + 1)) ++ l.slotTags.map (glueTag r) := by
  rw [CellList.slotTags, openGlue, List.flatMap_append,
    flatMap_slotTags_filterMap (j := renameTag (2 * · + 1)) (fun _ _ => rfl) glueRightItem
      word_glueRightItem,
    flatMap_slotTags_filterMap (glueTag_inl r) (glueLeftItem _) (word_glueLeftItem hβ _)]
  rfl

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

namespace IsNodal

variable (hl : l.IsNodal) (hr : r.IsNodal) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)

include hl hr hα hβ

/-- The interval in the composite at a slot of the second cell. -/
theorem intervalAt_openGlue_odd {a : ℕ} (ha : a ∈ r.slots) :
    (CellList.openGlue l r).intervalAt (2 * a + 1) = r.intervalAt a := by
  obtain ⟨p, q, h, -⟩ := hr.exists_intervalAt hβ ha
  have h' := h
  rw [intervalAt, Option.map_eq_some_iff] at h'
  obtain ⟨t, ht, he⟩ := h'
  have hn := List.find?_some ht
  simp only [decide_eq_true_eq] at hn
  refine ((hl.openGlue hβ hr).intervalAt_of_mem hα ?_).trans h.symm
  rw [slotTags_openGlue hβ]
  refine List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some ht, ?_⟩)
  rw [← he]
  exact Prod.ext (congrArg (Sum.map (2 * · + 1) id) hn) rfl

/-- The interval in the composite at a slot of the first cell. -/
theorem intervalAt_openGlue_even {a : ℕ} (ha : a ∈ l.slots) :
    (CellList.openGlue l r).intervalAt (2 * a) = l.intervalAt a := by
  obtain ⟨p, q, h, -⟩ := hl.exists_intervalAt hα ha
  have h' := h
  rw [intervalAt, Option.map_eq_some_iff] at h'
  obtain ⟨t, ht, he⟩ := h'
  have hn := List.find?_some ht
  simp only [decide_eq_true_eq] at hn
  refine ((hl.openGlue hβ hr).intervalAt_of_mem hα ?_).trans h.symm
  rw [slotTags_openGlue hβ]
  refine List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some ht, ?_⟩)
  rw [← he, show t = ((Sum.inl a : ℕ ⊕ ℕ), t.2) from Prod.ext hn rfl]
  rfl

omit hα in
/-- The incoming boundaries of the composite are those of the first cell. -/
theorem inTags_openGlue : (CellList.openGlue l r).inTags = l.inTags.map (glueTag r) := by
  rw [inTags, inTags, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  obtain ⟨a, ha, hm⟩ := hl.exists_inSlot o
  have hg : CellItem.openIn o (2 * a) ∈ CellList.openGlue l r :=
    mem_openGlue.2 (Or.inr ⟨_, hm, rfl⟩)
  rw [(hl.openGlue hβ hr).lookup_openIn hg, Function.comp_apply, hl.lookup_openIn hm]
  rfl

omit hl hr hα hβ in
/-- The glued boundaries have the same tags from both sides. -/
theorem map_glueTag_outTags (r : CellList β γ) :
    (outTags β).map (glueTag r) = r.inTags.map (renameTag (2 * · + 1)) := by
  rw [inTags, outTags, List.map_map, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  simp [glueTag, glueSlot, inSlot, renameTag]

omit hl hα in
/-- The phases of the second cell in the composite. -/
theorem retags_glueRight (T : ℕ → Option (L × L))
    (hT : ∀ a ∈ r.slots, T (2 * a + 1) = r.intervalAt a) :
    List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd)
        (j := renameTag (2 * · + 1)) fun _ => rfl)
      (r.emitters Φ) ((r.filterMap (glueRightItem (α := α))).filterMap (CellItem.emitter Φ T)) ∧
    List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd)
        (j := renameTag (2 * · + 1)) fun _ => rfl)
      (r.absorbers (discValues Φ))
      ((r.filterMap (glueRightItem (α := α))).filterMap
        (CellItem.absorber (discValues Φ))) := by
  have hinj : Function.Injective (renameTag (L := L) (2 * · + 1)) :=
    renameTag_injective fun x y (h : 2 * x + 1 = 2 * y + 1) => by omega
  rw [emitters, absorbers, List.filterMap_filterMap, List.filterMap_filterMap]
  refine ⟨forall₂_filterMap fun x hx => ?_, forall₂_filterMap fun x hx => ?_⟩
  · cases x with
    | edge a b =>
      obtain ⟨p, q, hb, -⟩ := hr.exists_intervalAt hβ
        (hr.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [glueRightItem, Option.bind_some, CellItem.emitter,
        hT b (hr.end_mem_slots hx (by simp [CellItem.ends])), hb, Option.map_some]
      exact Option.Rel.some (Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd)
        (j := renameTag (2 * · + 1)) (g := .copairing p q) (fun _ => rfl) hinj rfl
        [(Sum.inl b, (p, q)), (Sum.inl a, (q, p))] rfl)
    | openOut o b =>
      obtain ⟨p, q, hb, -⟩ := hr.exists_intervalAt hβ
        (hr.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [glueRightItem, Option.bind_some, CellItem.emitter,
        hT b (hr.end_mem_slots hx (by simp [CellItem.ends])), hb, Option.map_some]
      exact Option.Rel.some (Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd)
        (j := renameTag (2 * · + 1)) (g := .copairing p q) (fun _ => rfl) hinj rfl
        [(Sum.inl b, (p, q)), (Sum.inr o.val, (q, p))] rfl)
    | _ => exact Option.Rel.none
  · cases x with
    | disc w =>
      obtain ⟨v, hv, hw⟩ := hr.exists_corners hβ hx
      simp only [CellItem.word] at hv hw
      simp only [glueRightItem, Option.bind_some, CellItem.absorber, corners_map, hv]
      exact Option.Rel.some (retags_disc Φ (j := renameTag (2 * · + 1)) (fun _ => rfl)
        (fun _ _ => rfl) fun e => hr.disc_ne_nil _ hx (by simp [hw, e]))
    | freeDisc a =>
      exact Option.Rel.some (retags_free Φ (j := renameTag (2 * · + 1)) (fun _ => rfl) a)
    | _ => exact Option.Rel.none

/-- The phases of the first cell in the composite. -/
theorem retags_glueLeft (T : ℕ → Option (L × L))
    (hT : ∀ a ∈ l.slots, T (2 * a) = l.intervalAt a) :
    List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd)
        (j := glueTag r) fun _ => rfl)
      (l.emitters Φ)
      ((l.filterMap (glueLeftItem (γ := γ) (inSlot r))).filterMap (CellItem.emitter Φ T)) ∧
    List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd)
        (j := glueTag r) fun _ => rfl)
      (l.absorbers (discValues Φ))
      ((l.filterMap (glueLeftItem (γ := γ) (inSlot r))).filterMap
        (CellItem.absorber (discValues Φ))) := by
  rw [emitters, absorbers, List.filterMap_filterMap, List.filterMap_filterMap]
  refine ⟨forall₂_filterMap fun x hx => ?_, forall₂_filterMap fun x hx => ?_⟩
  · cases x with
    | edge a b =>
      obtain ⟨p, q, hb, -⟩ := hl.exists_intervalAt hα
        (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [glueLeftItem, Option.bind_some, CellItem.emitter,
        hT b (hl.end_mem_slots hx (by simp [CellItem.ends])), hb, Option.map_some]
      exact Option.Rel.some (Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd)
        (j := glueTag r) (g := .copairing p q) (fun _ => rfl) hr.glueTag_injective rfl
        [(Sum.inl b, (p, q)), (Sum.inl a, (q, p))] rfl)
    | openOut o b =>
      obtain ⟨p, q, hb, -⟩ := hl.exists_intervalAt hα
        (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      obtain ⟨a, ha, -⟩ := hr.exists_inSlot o
      simp only [glueLeftItem, ha, Option.map_some, Option.bind_some, CellItem.emitter,
        hT b (hl.end_mem_slots hx (by simp [CellItem.ends])), hb]
      have h := Emitter.retags_ofDisc (Φ := Φ) (lab := Prod.snd) (lab' := Prod.snd)
        (j := glueTag r) (g := .copairing p q) (fun _ => rfl) hr.glueTag_injective rfl
        [(Sum.inl b, (p, q)), (Sum.inr o.val, (q, p))] rfl
      refine Option.Rel.some ?_
      simpa [copair, glueTag, glueSlot, ha] using h
    | annulus c w => exact (Fin.cast hβ c).elim0
    | _ => exact Option.Rel.none
  · cases x with
    | disc w =>
      obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
      simp only [CellItem.word] at hv hw
      simp only [glueLeftItem, Option.bind_some, CellItem.absorber, corners_map, hv]
      exact Option.Rel.some (retags_disc Φ (j := glueTag r) (fun _ => rfl)
        (glueTag_inl r) fun e => hl.disc_ne_nil _ hx (by simp [hw, e]))
    | freeDisc a => exact Option.Rel.some (retags_free Φ (j := glueTag r) (fun _ => rfl) a)
    | annulus c w => exact (Fin.cast hβ c).elim0
    | openOut o b =>
      obtain ⟨a, ha, -⟩ := hr.exists_inSlot o
      simp only [glueLeftItem, ha, Option.map_some, Option.bind_some, CellItem.absorber]
      exact Option.Rel.none
    | _ => exact Option.Rel.none

/-- The value of the composite is the composite of the values. -/
theorem value_openGlue (hγ : γ.numClosed = 0) (x : Φ.obj (openIntervals α)) :
    (CellList.openGlue l r).value (discValues Φ) x =
      r.value (discValues Φ) (l.value (discValues Φ) x) := by
  set g := CellList.openGlue l r with hg
  have hgs : g.IsNodal := hl.openGlue hβ hr
  set T := g.intervalAt with hT
  set R' : CellList α γ := r.filterMap glueRightItem with hR'
  set L' : CellList α γ := l.filterMap (glueLeftItem (inSlot r)) with hL'
  have hgRL : g = R' ++ L' := rfl
  obtain ⟨hcr, hfr⟩ := hr.retags_glueRight (α := α) Φ hβ T fun a ha =>
    hl.intervalAt_openGlue_odd hr hα hβ ha
  obtain ⟨hcl, hfl⟩ := hl.retags_glueLeft Φ hr hα hβ T fun a ha =>
    hl.intervalAt_openGlue_even hr hα hβ ha
  set Er := R'.filterMap (CellItem.emitter Φ T) with hEr
  set El := L'.filterMap (CellItem.emitter Φ T) with hEl
  set Ar := R'.filterMap (CellItem.absorber (discValues Φ)) with hAr
  set Al := L'.filterMap (CellItem.absorber (discValues Φ)) with hAl
  have heg : g.emitters Φ = Er ++ El := by
    rw [emitters, ← hT, hgRL, List.filterMap_append]
  have hag : g.absorbers (discValues Φ) = Ar ++ Al := by
    rw [absorbers, hgRL, List.filterMap_append]
  set jl : CornerTag L → CornerTag L := glueTag r with hjl
  set jr : CornerTag L → CornerTag L := renameTag (2 * · + 1) with hjr
  have hjl2 : ∀ i, Prod.snd (jl i) = Prod.snd i := fun _ => rfl
  have hjr2 : ∀ i, Prod.snd (jr i) = Prod.snd i := fun _ => rfl
  have hjr_inj : Function.Injective jr :=
    renameTag_injective fun x y (h : 2 * x + 1 = 2 * y + 1) => by omega
  have hmid : (outTags β).map jl = r.inTags.map jr := map_glueTag_outTags r
  have hout : (outTags γ).map jr = outTags γ := by
    rw [outTags, List.map_map]
    rfl
  have hin : g.inTags = l.inTags.map jl := hl.inTags_openGlue hr hβ
  -- the two values on common tags
  have h₁ : (l.inTags.map jl ++ emitted El).Perm (r.inTags.map jr ++ absorbed Al) := by
    have h := (hl.perm_phase (discValues Φ) hα hβ).map jl
    rw [List.map_append, List.map_append, ← emitted_retag _ hcl, ← absorbed_retag _ hfl, hmid] at h
    exact h
  have h₂ : (r.inTags.map jr ++ emitted Er).Perm (outTags γ ++ absorbed Ar) := by
    have h := (hr.perm_phase (discValues Φ) hβ hγ).map jr
    rw [List.map_append, List.map_append, ← emitted_retag _ hcr, ← absorbed_retag _ hfr, hout] at h
    exact h
  have hN : ((l.inTags.map jl ++ emitted El) ++ emitted Er).Nodup := by
    have h := hgs.nodup_phase (Φ := Φ) hα
    rw [heg, hin, emitted_append] at h
    simpa [List.append_assoc] using h
  have hpass : ∀ c ∈ Er, ∀ f ∈ Al, c.PassesAbsorber f := by
    intro c hc f hf
    obtain ⟨z, hz, hzc⟩ := List.mem_filterMap.1 hc
    obtain ⟨y, hy, hyf⟩ := List.mem_filterMap.1 hf
    have hyv := hgs.absorber_isValue hα (hgRL ▸ List.mem_append_right _ hy) hyf
    cases z <;> simp only [CellItem.emitter, Option.map_eq_some_iff, reduceCtorEq] at hzc <;>
      obtain ⟨i, -, rfl⟩ := hzc <;> exact copair_passes_discValues Φ _ _ _ _ hyv
  -- the first value, on common tags
  set y₀ := phaseMap (l.emitters Φ) (l.absorbers (discValues Φ)) l.inTags (outTags β)
    (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x) with hy₀
  have e₁ : ∀ (S M : List (CornerTag L)) (_ : S = l.inTags.map jl) (_ : M = (outTags β).map jl)
      (p : openIntervals α = S.map Prod.snd) (q : openIntervals β = M.map Prod.snd),
      phaseMap El Al S M (Φ.perm (IntervalPerm.ofEq p) x) =
        Φ.perm (IntervalPerm.ofEq q) (Φ.perm (IntervalPerm.ofEq map_snd_outTags) y₀) := by
    rintro _ _ rfl rfl p q
    have h := phaseMap_retag hjl2 hr.glueTag_injective hcl hfl
      (hl.perm_phase (discValues Φ) hα hβ) (hl.nodup_phase hα)
      (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x)
    rw [retag, Φ.perm_ofEq_trans] at h
    rw [h, retag, Φ.perm_ofEq_trans]
  -- the second value, on common tags
  have e₂ : ∀ (M U : List (CornerTag L)) (_ : M = r.inTags.map jr) (_ : U = (outTags γ).map jr)
      (q : openIntervals β = M.map Prod.snd) (u : U.map Prod.snd = openIntervals γ)
      (z : Φ.obj (openIntervals β)),
      Φ.perm (IntervalPerm.ofEq u) (phaseMap Er Ar M U (Φ.perm (IntervalPerm.ofEq q) z)) =
        Φ.perm (IntervalPerm.ofEq map_snd_outTags)
          (phaseMap (r.emitters Φ) (r.absorbers (discValues Φ)) r.inTags (outTags γ)
            (Φ.perm (IntervalPerm.ofEq r.map_snd_inTags.symm) z)) := by
    rintro _ _ rfl rfl q u z
    have h := phaseMap_retag hjr2 hjr_inj hcr hfr
      (hr.perm_phase (discValues Φ) hβ hγ) (hr.nodup_phase hβ)
      (Φ.perm (IntervalPerm.ofEq r.map_snd_inTags.symm) z)
    rw [retag, Φ.perm_ofEq_trans] at h
    rw [h, retag, Φ.perm_ofEq_trans]
  have q₀ : openIntervals β = (r.inTags.map jr).map Prod.snd := by
    rw [List.map_map]
    exact r.map_snd_inTags.symm
  have hp := phaseMap_phaseMap hpass h₁ h₂ hN
    (Φ.perm (IntervalPerm.ofEq (show openIntervals α = (l.inTags.map jl).map Prod.snd by
      rw [List.map_map]; exact l.map_snd_inTags.symm)) x)
  rw [e₁ _ _ rfl hmid.symm _ q₀] at hp
  have hcast : ∀ (S : List (CornerTag L)) (_ : S = l.inTags.map jl)
      (p : openIntervals α = S.map Prod.snd)
      (p' : openIntervals α = (l.inTags.map jl).map Prod.snd),
      phaseMap (Er ++ El) (Ar ++ Al) S (outTags γ) (Φ.perm (IntervalPerm.ofEq p) x) =
        phaseMap (Er ++ El) (Ar ++ Al) (l.inTags.map jl) (outTags γ)
          (Φ.perm (IntervalPerm.ofEq p') x) := by
    rintro _ rfl p p'
    rfl
  simp only [value, LinearMap.smul_apply, LinearMap.comp_apply, ← Units.smul_def,
    LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add]
  rw [← e₂ _ _ rfl hout.symm q₀ map_snd_outTags, ← hy₀, hp, LinearMap.map_smul_of_tower, smul_smul,
    ← Int.negOnePow_add, heg, hag, hcast _ hin g.map_snd_inTags.symm
      (by rw [List.map_map]; exact l.map_snd_inTags.symm)]
  congr 1
  -- the signs
  have hRsub : R' ⊆ g := fun z hz => hgRL ▸ List.mem_append_left _ hz
  have hLsub : L' ⊆ g := fun z hz => hgRL ▸ List.mem_append_right _ hz
  rw [show Absorber.totalDeg Al = _ from (hgs.totalDeg_phases hα hLsub).1,
    show Emitter.totalDeg Er = _ from (hgs.totalDeg_phases hα hRsub).2, hgRL, phaseExp_append]
  have hr₂ : discDegree dim R' = discDegree dim r ∧ phaseExp dim R' = phaseExp dim r := by
    rw [hR']
    clear * - hβ
    induction r with
    | nil => exact ⟨rfl, rfl⟩
    | cons z u ih =>
      cases z <;> simp [glueRightItem, List.filterMap_cons, discDegree_cons, phaseExp_cons,
        CellItem.emitDegree, CellItem.absorbDegree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, ih]
  have hl₂ : discDegree dim L' = discDegree dim l ∧ phaseExp dim L' = phaseExp dim l := by
    rw [hL']
    have hs : ∀ o, (inSlot r o).isSome := fun o => by
      obtain ⟨a, ha, -⟩ := hr.exists_inSlot o
      simp [ha]
    clear * - hβ hs
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons z u ih =>
      cases z with
      | annulus c w => exact (Fin.cast hβ c).elim0
      | openOut o b =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs o)
        simp [glueLeftItem, ha, discDegree_cons, phaseExp_cons,
          CellItem.emitDegree, CellItem.absorbDegree, CellItem.degree, CellItem.cellDim,
          CellItem.detCount, ih]
      | _ =>
        simp [glueLeftItem, discDegree_cons, phaseExp_cons,
          CellItem.emitDegree, CellItem.absorbDegree, CellItem.degree, CellItem.cellDim,
          CellItem.detCount, ih]
  rw [hr₂.2, hl₂.2]

end IsNodal

end CellList

end ChainFactorization
