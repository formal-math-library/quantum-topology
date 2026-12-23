/-
The page of coupons with bands.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandFilling

/-!
# The segments of a drawing with bands

On the page of the coupons the strand that passes at the chosen slot of a component of the link
becomes the coupon of its band; the other strands pass as before, with the label moved by the tie of
the band they belong to.  So both rows of the page are those of the presentation with the labels
renamed.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandLabel`: the new label of a slot.
* `ShortProofs.SurgeryHQFT.bandSegs`: the new segments.

## Main results

* `ShortProofs.SurgeryHQFT.layerTop_bandSegs`, `layerBottom_bandSegs`: the two rows.
* `ShortProofs.SurgeryHQFT.firstSlot_bandSegs_old`, `firstSlot_bandSegs_band`: the first slots.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (z : Fin Q.components → G)

/-- The arc of an arc or component among those of the drawing with bands. -/
def bandName (b : P.graph.Arc ⊕ Fin Q.components) : (bandGraph Q).Arc ⊕ Fin 0 :=
  .inl (bandArc Q b)

/-- A label of the drawing with bands: the element times the tie of a band, and the band. -/
def bandLabel (a : G × (P.graph.Arc ⊕ Fin Q.components)) :
    G × ((bandGraph Q).Arc ⊕ Fin 0) :=
  (a.1 * Sum.elim (fun _ => 1) z a.2, bandName Q a.2)

/-- A passing strand in the drawing with bands at the slot `p`. -/
def bandAt (p : ℕ) (a : G × (P.graph.Arc ⊕ Fin Q.components)) :
    Fin (bandGraph Q).coupons ⊕ (G × ((bandGraph Q).Arc ⊕ Fin 0)) :=
  match a.2 with
  | .inl _ => .inr (bandLabel Q z a)
  | .inr c =>
    if (Q.componentSlot c : ℕ) = p then .inl (Fin.natAdd P.graph.coupons c)
    else .inr (bandLabel Q z a)

/-- The segments of the drawing with bands, from the slot `p`. -/
def bandSegs : ℕ → List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin Q.components))) →
    List (Fin (bandGraph Q).coupons ⊕ (G × ((bandGraph Q).Arc ⊕ Fin 0)))
  | _, [] => []
  | p, .inl c :: r => .inl (Fin.castAdd Q.components c) :: bandSegs (p + P.graph.size c) r
  | p, .inr a :: r => bandAt Q z p a :: bandSegs (p + 1) r

section Layer

variable (io : Fin P.graph.coupons → List (G × (P.graph.Arc ⊕ Fin Q.components)))
  (io' : Fin (bandGraph Q).coupons → List (G × ((bandGraph Q).Arc ⊕ Fin 0)))
  (s' : Fin (bandGraph Q).coupons → G)

/-- **A row with bands is the row of the presentation, renamed.** -/
theorem layerTop_bandSegs_aux (hlen : ∀ c, (io c).length = P.graph.size c)
    (hold : ∀ c, (io' (Fin.castAdd Q.components c)).map
        (moveLabel (s' (Fin.castAdd Q.components c))) =
      ((io c).map (moveLabel (Q.shift c))).map (bandLabel Q z))
    (W : List (G × (P.graph.Arc ⊕ Fin Q.components)))
    (hband : ∀ c a, W[(Q.componentSlot c : ℕ)]? = some a →
      (io' (Fin.natAdd P.graph.coupons c)).map (moveLabel (s' (Fin.natAdd P.graph.coupons c))) =
        [bandLabel Q z a]) :
    ∀ segs p, (∀ i < (layerTop io Q.shift segs).length,
        (layerTop io Q.shift segs)[i]? = W[p + i]?) →
      layerTop io' s' (bandSegs Q z p segs) = (layerTop io Q.shift segs).map (bandLabel Q z)
  | [], _, _ => rfl
  | .inl c :: r, p, hW => by
    rw [bandSegs]
    simp only [layerTop, List.map_append, hold]
    refine congrArg _ (layerTop_bandSegs_aux hlen hold W hband r _ fun i hi => ?_)
    have h := hW (P.graph.size c + i) (by simp [layerTop, hlen]; omega)
    simp only [layerTop] at h
    rw [List.getElem?_append_right (by simp [hlen])] at h
    rw [add_assoc, ← h]
    simp [hlen]
  | .inr a :: r, p, hW => by
    have ih := layerTop_bandSegs_aux hlen hold W hband r (p + 1) fun i hi => by
      have h := hW (i + 1) (by simp [layerTop]; omega)
      rw [show p + 1 + i = p + (i + 1) by omega, ← h]
      simp [layerTop]
    rw [bandSegs]
    have hp : W[p]? = some a := by
      simpa [layerTop] using (hW 0 (by simp [layerTop])).symm
    rcases a with ⟨t, b | c⟩
    · simp [bandAt, layerTop, ih]
    · by_cases h : (Q.componentSlot c : ℕ) = p
      · simp only [bandAt, if_pos h, layerTop, List.map_cons, List.map_append, List.map_nil,
          hband c _ (h ▸ hp), ih]
      · simp [bandAt, if_neg h, layerTop, ih]

end Layer

/-- The bands of the components through a page from the slot `p` are there. -/
theorem mem_bandSegs (c : Fin Q.components) :
    ∀ segs p (i : ℕ) t, (layerTop P.drawnInputs Q.shift segs)[i]? = some (t, Sum.inr c) →
      p + i = Q.componentSlot c → Sum.inl (Fin.natAdd P.graph.coupons c) ∈ bandSegs Q z p segs
  | [], _, _, _, h, _ => by simp [layerTop] at h
  | .inl d :: r, p, i, t, h, hp => by
    rw [bandSegs]
    refine List.mem_cons_of_mem _ ?_
    simp only [layerTop] at h
    rcases Nat.lt_or_ge i (P.graph.size d) with hi | hi
    · rw [List.getElem?_append_left (by simp [Filling.drawnInputs, Colouring.inputs, hi])] at h
      simp [Filling.drawnInputs, Colouring.inputs, moveLabel, hi] at h
    · refine mem_bandSegs c r _ (i - P.graph.size d) t ?_ (by omega)
      rw [List.getElem?_append_right (by simp [Filling.drawnInputs, Colouring.inputs, hi])] at h
      simpa [Filling.drawnInputs, Colouring.inputs] using h
  | .inr a :: r, p, i, t, h, hp => by
    rw [bandSegs]
    rcases i with - | i
    · obtain rfl : a = (t, Sum.inr c) := by simpa [layerTop] using h
      simp [bandAt, show (Q.componentSlot c : ℕ) = p by omega]
    · exact List.mem_cons_of_mem _ (mem_bandSegs c r _ i t (by simpa [layerTop] using h) (by omega))

/-- A passing strand gives no old coupon. -/
theorem bandAt_ne_castAdd (p : ℕ) (a : G × (P.graph.Arc ⊕ Fin Q.components))
    (c : Fin P.graph.coupons) : bandAt Q z p a ≠ .inl (Fin.castAdd Q.components c) := by
  rcases a with ⟨t, b | e⟩
  · simp [bandAt]
  · simp only [bandAt]
    split_ifs
    · simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · simp

/-- An old coupon is on the page with bands if it is on the page. -/
theorem castAdd_mem_bandSegs {c : Fin P.graph.coupons} : ∀ segs p,
    Sum.inl (Fin.castAdd Q.components c) ∈ bandSegs Q z p segs ↔ Sum.inl c ∈ segs
  | [], _ => by simp [bandSegs]
  | .inl d :: r, p => by simp [bandSegs, castAdd_mem_bandSegs r]
  | .inr a :: r, p => by
    simp [bandSegs, castAdd_mem_bandSegs r, (bandAt_ne_castAdd Q z p a c).symm]

/-- A band on the page from a slot has its chosen slot there. -/
theorem le_of_natAdd_mem_bandSegs {c : Fin Q.components} : ∀ segs p,
    Sum.inl (Fin.natAdd P.graph.coupons c) ∈ bandSegs Q z p segs → p ≤ Q.componentSlot c
  | [], _, h => by simp [bandSegs] at h
  | .inl d :: r, p, h => by
    simp only [bandSegs, List.mem_cons, Sum.inl.injEq] at h
    rcases h with h | h
    · have := congrArg Fin.val h
      simp at this
      omega
    · have := le_of_natAdd_mem_bandSegs r _ h
      omega
  | .inr ⟨t, .inl b⟩ :: r, p, h => by
    simp only [bandSegs, bandAt, List.mem_cons] at h
    rcases h with h | h
    · simp at h
    · have := le_of_natAdd_mem_bandSegs r _ h
      omega
  | .inr ⟨t, .inr e⟩ :: r, p, h => by
    simp only [bandSegs, bandAt, List.mem_cons] at h
    rcases h with h | h
    · split_ifs at h with he
      obtain rfl : c = e := by simpa [Fin.ext_iff] using h
      omega
    · have := le_of_natAdd_mem_bandSegs r _ h
      omega

/-- No coupon comes twice on the page with bands. -/
theorem nodup_bandSegs : ∀ segs p, (segs.filterMap Sum.getLeft?).Nodup →
    ((bandSegs Q z p segs).filterMap Sum.getLeft?).Nodup
  | [], _, _ => by simp [bandSegs]
  | .inl d :: r, p, h => by
    simp only [List.filterMap_cons, Sum.getLeft?_inl, List.nodup_cons] at h
    simp only [bandSegs, List.filterMap_cons, Sum.getLeft?_inl, List.nodup_cons]
    refine ⟨fun hm => h.1 ?_, nodup_bandSegs r _ h.2⟩
    rw [List.mem_filterMap] at hm ⊢
    obtain ⟨a, ha, e⟩ := hm
    rw [Sum.getLeft?_eq_some_iff] at e
    exact ⟨.inl d, (castAdd_mem_bandSegs Q z r _).1 (e ▸ ha), rfl⟩
  | .inr ⟨t, .inl b⟩ :: r, p, h => by
    simp only [List.filterMap_cons, Sum.getLeft?_inr] at h
    exact nodup_bandSegs r (p + 1) h
  | .inr ⟨t, .inr e⟩ :: r, p, h => by
    simp only [List.filterMap_cons, Sum.getLeft?_inr] at h
    simp only [bandSegs, bandAt]
    split_ifs with he
    · simp only [List.filterMap_cons, Sum.getLeft?_inl, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_bandSegs r _ h⟩
      obtain ⟨a, ha, ea⟩ := List.mem_filterMap.1 hm
      rw [Sum.getLeft?_eq_some_iff] at ea
      have := le_of_natAdd_mem_bandSegs Q z r _ (ea ▸ ha)
      omega
    · exact nodup_bandSegs r _ h

/-- **The page with bands carries every coupon once.** -/
theorem bandSegs_perm : ((bandSegs Q z 0 Q.segments).filterMap Sum.getLeft?).Perm
    (List.finRange (P.graph.coupons + Q.components)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_bandSegs Q z _ _
    ((List.nodup_finRange _).perm Q.segments_perm.symm)) (List.nodup_finRange _)).2 fun c =>
    ⟨fun _ => List.mem_finRange _, fun _ => List.mem_filterMap.2 ⟨.inl c, ?_, rfl⟩⟩
  induction c using Fin.addCases with
  | left c =>
    refine (castAdd_mem_bandSegs Q z _ _).2 ?_
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1
      (Q.segments_perm.symm.subset (List.mem_finRange c))
    rw [Sum.getLeft?_eq_some_iff] at e
    exact e ▸ ha
  | right c =>
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    exact mem_bandSegs Q z c _ 0 _ t ht (zero_add _)

/-! ### The rows and first slots for the filling in the sphere -/

variable (τ : ∀ c : Fin Q.components,
    Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))
  (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x) (B : Fin Q.components → C)
  (hB : ∀ c, S.grading.component
    (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) (B c))

/-- The shifts of the coupons and of the bands. -/
def bandShift : Fin (bandGraph Q).coupons → G :=
  Fin.addCases (motive := fun _ => G) Q.shift (trackShift Q τ γ)

/-- The shifted tie of a band is that of the label at its slot. -/
theorem bandLabel_band (c : Fin Q.components) (a : G × (P.graph.Arc ⊕ Fin Q.components))
    (ha : a = Q.topAt (Q.componentSlot c)) :
    [moveLabel (trackShift Q τ γ c) ((1 : G), (Sum.inl (bandArc Q (.inr c)) :
      (bandGraph Q).Arc ⊕ Fin 0))] = [bandLabel Q (trackTie Q τ γ) a] := by
  obtain ⟨t, ht⟩ := Q.componentSlot_label c
  rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact Fin.isLt _)] at ht
  have h : (Q.topAt (Q.componentSlot c)).2 = Sum.inr c :=
    congrArg Prod.snd (Option.some_injective _ ht)
  subst ha
  simp only [moveLabel, bandLabel, bandName, h, Sum.elim_inr, trackTie, mul_one,
    mul_inv_cancel_left]

/-- **The row above the page with bands.** -/
theorem layerTop_bandSegs :
    layerTop (bandFilling Q τ γ hγ B hB).drawnInputs (bandShift Q τ γ)
        (bandSegs Q (trackTie Q τ γ) 0 Q.segments) =
      (layerTop P.drawnInputs Q.shift Q.segments).map (bandLabel Q (trackTie Q τ γ)) := by
  refine layerTop_bandSegs_aux Q _ P.drawnInputs _ _
    (fun c => by simp [Filling.drawnInputs, Colouring.inputs]) (fun c => ?_)
    (layerTop P.drawnInputs Q.shift Q.segments) (fun c a ha => ?_) _ 0 (fun i _ => by simp)
  · show (((bandInputs Q τ (Fin.castAdd Q.components c)).map (Prod.map id Sum.inl)).map _ :
      List (G × ((bandGraph Q).Arc ⊕ Fin 0))) = _
    rw [bandInputs_old Q τ γ hγ, bandShift, Fin.addCases_left]
    simp [Filling.drawnInputs, moveLabel, bandLabel, bandName, Function.comp_def]
  · show (((bandInputs Q τ (Fin.natAdd P.graph.coupons c)).map (Prod.map id Sum.inl)).map _ :
      List (G × ((bandGraph Q).Arc ⊕ Fin 0))) = _
    rw [bandInputs_band Q τ γ hγ, bandShift, Fin.addCases_right]
    refine bandLabel_band Q τ γ c a ?_
    rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact Fin.isLt _)] at ha
    exact (Option.some_injective _ ha).symm

/-- **The row below the page with bands.** -/
theorem layerBottom_bandSegs :
    layerBottom (bandFilling Q τ γ hγ B hB).drawnOutputs (bandShift Q τ γ)
        (bandSegs Q (trackTie Q τ γ) 0 Q.segments) =
      (layerBottom P.drawnOutputs Q.shift Q.segments).map (bandLabel Q (trackTie Q τ γ)) := by
  have e : ∀ {m : ℕ} {ι : Type} (io : Fin m → List (G × ι)) (s : Fin m → G) segs,
      layerBottom io s segs = layerTop io s segs := fun io s segs => by
    induction segs with
    | nil => rfl
    | cons a r ih => rcases a with c | a <;> simp [layerBottom, layerTop, ih]
  rw [e, e]
  refine layerTop_bandSegs_aux Q _ P.drawnOutputs _ _
    (fun c => by simp [Filling.drawnOutputs, Colouring.outputs]) (fun c => ?_)
    (layerBottom P.drawnOutputs Q.shift Q.segments) (fun c a ha => ?_) _ 0
    (fun i _ => by rw [e, zero_add])
  · show (((bandOutputs Q τ (Fin.castAdd Q.components c)).map (Prod.map id Sum.inl)).map _ :
      List (G × ((bandGraph Q).Arc ⊕ Fin 0))) = _
    rw [bandOutputs_old Q τ γ hγ, bandShift, Fin.addCases_left]
    simp [Filling.drawnOutputs, moveLabel, bandLabel, bandName, Function.comp_def]
  · show (((bandOutputs Q τ (Fin.natAdd P.graph.coupons c)).map (Prod.map id Sum.inl)).map _ :
      List (G × ((bandGraph Q).Arc ⊕ Fin 0))) = _
    rw [bandOutputs_band Q τ γ hγ, bandShift, Fin.addCases_right]
    refine bandLabel_band Q τ γ c a ?_
    rw [List.getElem?_eq_getElem (by rw [Q.length_layerBottom]; exact Fin.isLt _)] at ha
    rw [← Option.some_injective _ ha, ← Q.bottomAt_eq_topAt
      (fun ⟨b, hb⟩ => not_sameCycle_slot Q c b
        (((Q.layout_slot b).symm.trans hb).symm ▸ Equiv.Perm.SameCycle.refl _ _))]
    rfl

/-- The first slot of a coupon on the page with bands. -/
theorem firstSlot_bandSegs_old (c : Fin P.graph.coupons) : ∀ segs p, Sum.inl c ∈ segs →
    (bandFilling Q τ γ hγ B hB).firstSlot (bandSegs Q (trackTie Q τ γ) p segs)
      (Fin.castAdd Q.components c) = P.firstSlot segs c
  | [], _, h => by simp at h
  | .inl d :: r, p, h => by
    simp only [bandSegs]
    simp only [Filling.firstSlot]
    by_cases hd : d = c
    · simp [hd]
    · rw [if_neg hd, if_neg (fun e => hd (Fin.castAdd_injective _ _ e))]
      rw [firstSlot_bandSegs_old c r _ (by simpa [Ne.symm hd] using h)]
      exact congrArg (· + _) (Fin.append_left _ _ _)
  | .inr a :: r, p, h => by
    have ih := firstSlot_bandSegs_old c r (p + 1) (by simpa using h)
    simp only [bandSegs]
    rcases hb : bandAt Q (trackTie Q τ γ) p a with d | b
    · have hd : d ≠ Fin.castAdd Q.components c := fun e =>
        bandAt_ne_castAdd Q (trackTie Q τ γ) p a c (e ▸ hb)
      simp only [Filling.firstSlot]
      rw [if_neg hd, ih]
      obtain ⟨e, rfl⟩ : ∃ e, d = Fin.natAdd P.graph.coupons e := by
        rcases a with ⟨t, b | e⟩
        · simp [bandAt] at hb
        · simp only [bandAt] at hb
          split_ifs at hb
          exact ⟨e, (Sum.inl.inj hb).symm⟩
      exact congrArg (· + _) (Fin.append_right _ _ _)
    · simp only [Filling.firstSlot]
      rw [ih]

/-- The first slot of a band on the page is the chosen slot of its component. -/
theorem firstSlot_bandSegs_band (c : Fin Q.components) : ∀ segs p (i : ℕ) t,
    (layerTop P.drawnInputs Q.shift segs)[i]? = some (t, Sum.inr c) →
      p + i = Q.componentSlot c →
    (bandFilling Q τ γ hγ B hB).firstSlot (bandSegs Q (trackTie Q τ γ) p segs)
      (Fin.natAdd P.graph.coupons c) = i
  | [], _, _, _, h, _ => by simp [layerTop] at h
  | .inl d :: r, p, i, t, h, hp => by
    simp only [bandSegs]
    simp only [layerTop] at h
    rcases Nat.lt_or_ge i (P.graph.size d) with hi | hi
    · rw [List.getElem?_append_left (by simp [Filling.drawnInputs, Colouring.inputs, hi])] at h
      simp [Filling.drawnInputs, Colouring.inputs, moveLabel, hi] at h
    · rw [List.getElem?_append_right (by simp [Filling.drawnInputs, Colouring.inputs, hi])] at h
      have ih := firstSlot_bandSegs_band c r (p + P.graph.size d) (i - P.graph.size d) t
        (by simpa [Filling.drawnInputs, Colouring.inputs] using h) (by omega)
      simp only [Filling.firstSlot]
      rw [if_neg (fun e => by
        have := congrArg Fin.val e
        simp at this
        omega), ih]
      show bandSize Q _ + _ = i
      rw [bandSize, Fin.append_left]
      omega
  | .inr a :: r, p, i, t, h, hp => by
    simp only [bandSegs]
    rcases i with - | i
    · obtain rfl : a = (t, Sum.inr c) := by simpa [layerTop] using h
      simp [bandAt, show (Q.componentSlot c : ℕ) = p by omega, Filling.firstSlot]
    · have ih := firstSlot_bandSegs_band c r (p + 1) i t (by simpa [layerTop] using h) (by omega)
      rcases hb : bandAt Q (trackTie Q τ γ) p a with d | b
      · obtain ⟨e, he, rfl⟩ : ∃ e, (Q.componentSlot e : ℕ) = p ∧
            d = Fin.natAdd P.graph.coupons e := by
          rcases a with ⟨t', b | e⟩
          · simp [bandAt] at hb
          · simp only [bandAt] at hb
            split_ifs at hb with he
            exact ⟨e, he, (Sum.inl.inj hb).symm⟩
        simp only [Filling.firstSlot]
        rw [if_neg (fun ee => by
          obtain rfl : e = c := by simpa [Fin.ext_iff] using ee
          omega), ih]
        show bandSize Q _ + _ = i + 1
        rw [bandSize, Fin.append_right]
        omega
      · simp only [Filling.firstSlot]
        rw [ih]
        omega

end ShortProofs.SurgeryHQFT

end
