/-
The value of a cell respects the relations between cells.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.AbsorbBivalent
import Canon.Lemmas.ChainFactorization.OpenPresentation.AbsorbUnit
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscEquations

/-!
# The value respects the relations

Renaming, exchange, rotation, reversal and the absorption of a disc with two slots keep the value
up to their signs; the three absorptions of a unit follow from the local equations of the values
of discs.

## Main results

* `CellList.respectsRelations_value`.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

namespace CellList

variable {Φ} {α β : OpenClosedBoundary L} {l : CellList α β}

/-- The branes at an edge from a disc with one slot into a disc. -/
theorem IsNodal.unit_branes (hl : l.IsNodal) (hα : α.numClosed = 0) {a b : ℕ} {lb : Option L}
    {la : Option L} {w : List (ℕ × Option L)} (hD : CellItem.disc [(b, lb)] ∈ l)
    (hE : CellItem.edge a b ∈ l) (hX : CellItem.disc ((a, la) :: w) ∈ l) :
    ∃ (p : L) (v : List (ℕ × L)), lb = some p ∧ la = some p ∧
      w = v.map (fun q => (q.1, some q.2)) ∧
        (((a, p) :: v).getLast (List.cons_ne_nil _ _)).2 = p := by
  obtain ⟨u, -, hu'⟩ := hl.exists_corners hα hD
  simp only [CellItem.word] at hu'
  obtain ⟨p, rfl⟩ : ∃ p, lb = some p := by
    rcases u with _ | ⟨q, _ | _⟩ <;> simp at hu'
    exact ⟨q.2, hu'.2⟩
  obtain ⟨v, hv, hv'⟩ := hl.exists_corners hα hX
  simp only [CellItem.word] at hv hv'
  rcases v with _ | ⟨⟨a', k⟩, v⟩
  · simp at hv'
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hv'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
  have hb := hl.intervalAt_of_mem hα (a := b) (i := (p, p))
    (List.mem_flatMap.2 ⟨_, hD, by simp [CellItem.slotTags, CellItem.word, corners, cornerTags]⟩)
  have hlast : (Sum.inl a, ((((a, k) :: v).getLast (List.cons_ne_nil _ _)).2, k)) ∈
      cornerTags ((a, k) :: v) := by
    rw [cornerTags, List.mem_iff_getElem]
    refine ⟨0, by simp, ?_⟩
    simp [List.getElem_rotate, List.getLast_eq_getElem]
  have ha := hl.intervalAt_of_mem hα (a := a)
    (List.mem_flatMap.2 ⟨_, hX, by rw [CellItem.slotTags, CellItem.word, hv]; exact hlast⟩)
  obtain ⟨p₁, p₂, hb₀, hb₁, hb₂⟩ := hl.exists_intervalAt hα
    (hl.end_mem_slots hE (a := b) (by simp [CellItem.ends]))
  obtain ⟨q₁, q₂, ha₀, ha₁, ha₂⟩ := hl.exists_intervalAt hα
    (hl.end_mem_slots hE (a := a) (by simp [CellItem.ends]))
  obtain ⟨h₁, h₂⟩ := hl.edge_labels a b hE
  rw [ha₂, hb₁] at h₁
  rw [hb₂, ha₁] at h₂
  rw [hb] at hb₀
  rw [ha] at ha₀
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂ hb₀ ha₀
  obtain ⟨e₁, e₂⟩ := hb₀
  obtain ⟨e₃, e₄⟩ := ha₀
  obtain rfl : k = p := e₄.trans (h₁.trans e₁.symm)
  exact ⟨k, v, rfl, rfl, rfl, e₃.trans (h₂.symm.trans e₂.symm)⟩

/-- The value respects the absorption of a unit into a disc with three slots. -/
theorem IsNodal.value_absorbUnit {pre post : CellList α β} {a b : ℕ}
    {la lb : Option L} {q r : ℕ × Option L}
    (hl : IsNodal
      (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: CellItem.disc [(a, la), q, r] ::
        post))
    (hl' : IsNodal (pre ++ CellItem.disc [q, r] :: post))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    value (discValues Φ)
        (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: CellItem.disc [(a, la), q, r] ::
          post) =
      value (discValues Φ) (pre ++ CellItem.disc [q, r] :: post) := by
  obtain ⟨p, v, rfl, rfl, hw, hlast⟩ := hl.unit_branes hα (a := a) (b := b) (lb := lb) (la := la)
    (w := [q, r]) (by simp) (by simp) (by simp)
  obtain ⟨⟨q, k⟩, ⟨r, k'⟩, rfl⟩ : ∃ v₀ v₁, v = [v₀, v₁] := by
    rcases v with _ | ⟨v₀, _ | ⟨v₁, _ | _⟩⟩ <;> simp at hw
    exact ⟨_, _, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain rfl : k' = p := hlast
  refine hl.value_unit_absorb hl' hα hβ rfl rfl ?_ ?_ ?_ ?_ (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ ?_
    (fun U V h hN => phaseMap_absorbUnit
      (by simpa [copair, Emitter.ofDisc, corners, (discValues Φ).tags_disc, cornerTags] using h)
      (by simpa [copair, Emitter.ofDisc] using hN))
  all_goals try simp [CellItem.degree, CellItem.absorbDegree, CellItem.cellDim, CellItem.detCount]
  intro t ht
  simp [CellItem.slotTags, CellItem.word, corners, cornerTags] at ht ⊢
  tauto

/-- The value respects the absorption of two units into a disc without slots. -/
theorem IsNodal.value_absorbUnitPair {pre post : CellList α β} {a b : ℕ}
    {k : L} {lb : Option L}
    (hl : IsNodal
      (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: CellItem.disc [(a, some k)] ::
        post))
    (hl' : IsNodal (pre ++ CellItem.freeDisc k :: post))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    value (discValues Φ)
        (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: CellItem.disc [(a, some k)] ::
          post) =
      value (discValues Φ) (pre ++ CellItem.freeDisc k :: post) := by
  obtain ⟨p, v, rfl, hk, -, -⟩ := hl.unit_branes hα (a := a) (b := b) (lb := lb) (la := some k)
    (w := []) (by simp) (by simp) (by simp)
  obtain rfl : k = p := Option.some.inj hk
  refine hl.value_unit_absorb hl' hα hβ rfl rfl ?_ ?_ ?_ ?_ (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ ?_
    (fun U V h hN => phaseMap_absorbUnitPair
      (by simpa [copair, Emitter.ofDisc, corners, (discValues Φ).tags_disc, cornerTags] using h)
      (by simpa [copair, Emitter.ofDisc] using hN))
  all_goals try simp [CellItem.degree, CellItem.absorbDegree, CellItem.cellDim, CellItem.detCount]
  intro t ht
  simp [CellItem.slotTags, CellItem.word, corners, cornerTags] at ht

/-- The value of a unit at a larger disc vanishes. -/
theorem IsNodal.value_unitAtDisc {pre post : CellList α β} {a b : ℕ}
    {la lb : Option L} {w : List (ℕ × Option L)} (h : 3 ≤ w.length)
    (hl : IsNodal
      (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: CellItem.disc ((a, la) :: w) ::
        post))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    value (discValues Φ)
        (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: CellItem.disc ((a, la) :: w) ::
          post) =
      0 := by
  obtain ⟨p, v, rfl, rfl, rfl, hlast⟩ := hl.unit_branes hα (a := a) (b := b) (lb := lb) (la := la)
    (w := w) (by simp) (by simp) (by simp)
  have hv : 3 ≤ v.length := by simpa using h
  rw [List.getLast_cons (List.ne_nil_of_length_pos (by omega))] at hlast
  refine hl.value_unit_zero hα hβ (f := (discValues Φ).disc ((a, p) :: v)) ?_ (fun _ => rfl)
    (fun U V h hN => phaseMap_unitAtDisc hv hlast
      (by simpa [copair, Emitter.ofDisc, (discValues Φ).tags_disc, cornerTags] using h)
      (by simpa [copair, Emitter.ofDisc] using hN))
  simp [CellItem.absorber, corners, List.filterMap_map]

/-- The value respects all relations between cells. -/
theorem respectsRelations_value (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    RespectsRelations K dim (value (discValues Φ) :
      CellList α β → Φ.obj (openIntervals α) →ₗ[K] Φ.obj (openIntervals β)) := by
  intro l c l' hl h
  have key : ((c = 0 ∨ l'.IsNodal) → value (discValues Φ) l =
      (c : K) • value (discValues Φ) l') := by
    intro hc
    cases h with
    | rename l f => simp [hl.value_rename (Φ := Φ) hα hβ f]
    | exchange pre post x y => rw [hl.value_exchange hα hβ, Int.cast_smul_eq_zsmul]
    | rotate pre post q t => rw [hl.value_rotate hα hβ, Int.cast_smul_eq_zsmul]
    | reverse pre post a b => rw [hl.value_reverse hα hβ, Int.cast_smul_eq_zsmul]
    | absorbBivalent pre post a b y la lb hy =>
      simp [hl.value_absorbBivalent (Φ := Φ) hy (hc.resolve_left one_ne_zero) hα hβ]
    | absorbUnit pre post a b la lb q r hla hlast =>
      simp [hl.value_absorbUnit (hc.resolve_left one_ne_zero) hα hβ]
    | absorbUnitPair pre post a b k lb hlb =>
      simp [hl.value_absorbUnitPair (hc.resolve_left one_ne_zero) hα hβ]
    | unitAtDisc pre post a b la lb w hw hla hlast =>
      simp [hl.value_unitAtDisc hw hα hβ]
    | unitAtAnnulus pre post a b la lb i => exact (Fin.cast hβ i).elim0
  refine ⟨fun hl' _ => key (Or.inr hl'), fun hn => ?_⟩
  by_cases hc : c = 0
  · rw [key (Or.inl hc), hc, Int.cast_zero, zero_smul]
  · exact absurd ⟨h.isNodal hl hc, h.degree_eq hc⟩ hn

end CellList

end ChainFactorization
