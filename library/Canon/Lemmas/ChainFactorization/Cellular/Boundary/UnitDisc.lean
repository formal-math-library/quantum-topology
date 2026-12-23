/-
The boundary of a disc with at least four slots that meets a unit.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Rotate

/-!
# The boundary at a unit on a disc

Next to a unit a block of a disc leaves a disc that is killed, unless just one old slot besides
that of the unit stays.  The two such blocks leave, after absorbing, the disc without the slot of
the unit, with opposite signs.

## Main results

* `ChainFactorization.signedSum_splitTerms_unitAtDisc`
-/

universe w u

namespace ChainFactorization

open CellList CellItem

/-- A sum over the splittings of a word with one possibly nonzero term. -/
theorem wordSum_eq_single {E : Type*} {M : Type*} [AddCommMonoid M]
    (F : List E → List E → M) (u v : List E)
    (h : ∀ a b, a ++ b = u ++ v → a.length ≠ u.length → F a b = 0) :
    wordSum F (u ++ v) = F u v := by
  induction u generalizing F with
  | nil =>
    cases v with
    | nil => rfl
    | cons x v =>
      rw [List.nil_append, wordSum,
        wordSum_congr (G := fun _ _ => (0 : M)) fun a b hab =>
          h (x :: a) b (by simp [hab]) (by simp),
        wordSum_zero, add_zero]
  | cons x u ih =>
    rw [List.cons_append, wordSum, h [] (x :: (u ++ v)) rfl (by simp), zero_add]
    exact ih _ fun a b hab hne => h (x :: a) b (by simp [hab]) (by simpa using hne)

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Renaming two slots that a word does not contain. -/
theorem map_swap_eq_self {y q : ℕ} {w : List (ℕ × Option L)} (h : ∀ z ∈ w, z.1 ≠ y ∧ z.1 ≠ q) :
    w.map (Prod.map (Equiv.swap y q) id) = w :=
  (List.map_congr_left fun z hz => show Prod.map _ id z = id z from
    Prod.ext (Equiv.swap_apply_of_ne_of_ne (h z hz).1 (h z hz).2) rfl).trans (List.map_id _)

/-- One of the blocks whose term survives: the small disc and the edge disappear, and the block
gets the slot that stayed. -/
theorem chainClass_unit_survivor {A C : CellList α β} {a b : ℕ} {la lb l₀ l₁ : Option L}
    {s B : List (ℕ × Option L)} {q : ℕ × Option L} (hs : s.Perm [(a, la), (0, l₀), q])
    (hB : ∀ z ∈ B, z.1 ≠ 1 ∧ z.1 ≠ q.1) (hq : q.1 ≠ 1)
    (h : CellList.IsNodal
      (A ++ disc [(b, lb)] :: edge a b :: disc s :: disc (B ++ [(1, l₁)]) :: edge 0 1 :: C)) :
    chainClass K d
        (A ++ disc [(b, lb)] :: edge a b :: disc s :: disc (B ++ [(1, l₁)]) :: edge 0 1 :: C) =
      sign K (d * ((B.length : ℤ) + 1 - 3 + d) + d) •
        chainClass K d (A ++ disc (B ++ [(q.1, l₁)]) :: C) ∨ B.length < 2 := by
  by_cases hlen : B.length < 2
  · exact .inr hlen
  refine .inl ?_
  have hs3 : s.length = 3 := hs.length_eq
  have e₁ := chainClass_exchange (K := K) (d := d) (A ++ [disc [(b, lb)], edge a b]) (edge 0 1 :: C)
    (disc s) (disc (B ++ [(1, l₁)]))
  have e₂ := chainClass_reverse (K := K) (d := d)
    (A ++ [disc [(b, lb)], edge a b, disc (B ++ [(1, l₁)]), disc s]) C 0 1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂
  rw [e₁, e₂]
  have h' : CellList.IsNodal
      ((A ++ [disc [(b, lb)], edge a b, disc (B ++ [(1, l₁)]), disc s]) ++ edge 1 0 :: C) := by
    refine IsNodal.reverse (h.of_perm ?_)
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact List.Perm.append_left _ (((List.Perm.swap _ _ _).cons _).cons _)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h'
  obtain ⟨q, lq⟩ := q
  rw [chainClass_absorb_unit (x := disc (B ++ [(1, l₁)])) (by simp [word]) rfl hs h']
  simp only [modifyWord, List.map_append, map_swap_eq_self hB, List.map_cons, List.map_nil,
    Prod.map_apply, Equiv.swap_apply_left, id_eq, chains_smul_smul]
  congr 1
  simp only [← sign_add]
  refine sign_congr ?_
  simp only [CellItem.degree, cellDim, detCount, hs3, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_sub (show 3 ≤ B.length + (0 + 1) by omega)]
  push_cast
  generalize (B.length : ZMod 2) = k, (d : ZMod 2) = δ
  revert k δ
  decide

open Classical in
/-- **The boundary of a disc with at least four slots at a unit** vanishes after the unit. -/
theorem signedSum_splitTerms_unitAtDisc {A C : CellList α β} {a b : ℕ} {la lb : Option L}
    {w : List (ℕ × Option L)} (hw : 3 ≤ w.length) (h2 : ∀ z ∈ w, 2 ≤ z.1)
    (hS : CellList.IsNodal (A ++ disc [(b, lb)] :: edge a b :: disc ((a, la) :: w) :: C))
    (hT : ∀ t ∈ (disc ((a, la) :: w) : CellItem L (Fin β.numClosed) (Fin α.numClosed)
        (Fin α.numOpen) (Fin β.numOpen)).splitTerms d,
      CellList.IsNodal (A ++ disc [(b, lb)] :: edge a b :: (t.2 ++ C))) :
    signedSum K (fun u => chainClass K d (A ++ disc [(b, lb)] :: edge a b :: (u ++ C)))
      ((disc ((a, la) :: w)).splitTerms d) = 0 := by
  rw [signedSum_splitTerms_disc]
  obtain ⟨x, w', rfl⟩ := List.exists_cons_of_length_pos (show 0 < w.length by omega)
  obtain rfl | ⟨mid, z, rfl⟩ := List.eq_nil_or_concat w'
  · simp at hw
  simp only [List.concat_eq_append] at *
  simp only [List.length_cons, List.length_append, List.length_nil] at hw
  set G := fun u : CellList α β => chainClass K d (A ++ disc [(b, lb)] :: edge a b :: (u ++ C))
    with hG
  set F := fun P B R : List (ℕ × Option L) => if CutCond (2 ≤ ·) P B R then
    sign K (cutExponent d P B R) • G (cutItems disc 0 1 P B R) else 0 with hF
  have hterm : ∀ P B R : List (ℕ × Option L), P ++ (B ++ R) = (a, la) :: x :: (mid ++ [z]) →
      CutCond (2 ≤ ·) P B R →
      CellList.IsNodal (A ++ disc [(b, lb)] :: edge a b :: (cutItems disc 0 1 P B R ++ C)) := by
    intro P B R hPBR hc
    exact hT _ (hPBR ▸ cutItems_mem_splitTerms d hc)
  -- a block with which more than two slots stay gives nothing
  have hzero : ∀ P B R : List (ℕ × Option L), (a, la) ∈ P → P.length + R.length ≠ 2 →
      F P B R = 0 := by
    intro P B R hP hne
    simp only [hF]
    split_ifs with hc
    · have e := chainClass_unit_disc_of_mem (K := K) (d := d) A []
        (disc (B ++ [(1, lastBrane P)]) :: edge 0 1 :: C) (a := a) (b := b) (la := la) (lb := lb)
        (w := P ++ (0, lastBrane B) :: R) (List.mem_append_left _ hP)
        (by have := hc.2.2; simp; omega)
      simp only [List.nil_append] at e
      simp only [hG, cutItems, List.cons_append, List.nil_append, e, chains_smul_zero]
    · rfl
  have hsplit : cutSum F ((a, la) :: x :: (mid ++ [z])) =
      F [(a, la)] (x :: mid) [z] + F [(a, la), x] (mid ++ [z]) [] := by
    rw [cutSum, wordSum, wordSum_congr (G := fun _ _ => (0 : SurfaceChains K d α β))
        fun B R _ => by simp [hF, CutCond], wordSum_zero, zero_add, wordSum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← List.cons_append]
      refine wordSum_eq_single _ _ _ fun B R hBR hne => hzero _ _ _ (by simp) ?_
      have := congrArg List.length hBR
      simp at this hne ⊢
      omega
    · refine (wordSum_eq_single _ [] (mid ++ [z]) fun u v _ hne => ?_).trans ?_
      · rw [wordSum_congr (G := fun _ _ => (0 : SurfaceChains K d α β)) fun B R _ =>
          hzero _ B R (by simp)
          (by simp only [List.length_cons, List.length_nil] at hne ⊢; omega), wordSum_zero]
      · refine (congrArg (wordSum _) (List.append_nil _).symm).trans
          (wordSum_eq_single _ (mid ++ [z]) [] fun B R hBR hne => hzero _ _ _ (by simp) ?_)
        have := congrArg List.length hBR
        simp only [List.length_append, List.length_cons, List.length_nil] at this hne ⊢
        omega
  rw [hsplit]
  have hx : 2 ≤ x.1 := h2 x (by simp)
  have hz : 2 ≤ z.1 := h2 z (by simp)
  have hnd : (a :: x.1 :: (mid.map Prod.fst ++ [z.1])).Nodup := by
    have := hS.nodup_slots
    simp only [slots, List.flatMap_append, List.flatMap_cons, word, List.map_append,
      List.nodup_append, List.map_cons, List.map_nil] at this
    exact this.2.1.2.1.2.1.1
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at hnd
  have hc₁ : CutCond (2 ≤ ·) [(a, la)] (x :: mid) [z] := ⟨by simp, by simp; omega, by simp⟩
  have hc₂ : CutCond (2 ≤ ·) [(a, la), x] (mid ++ [z]) [] := ⟨by simp, by simp; omega, by simp⟩
  have s₁ := hterm [(a, la)] (x :: mid) [z] (by simp) hc₁
  have s₂ := hterm [(a, la), x] (mid ++ [z]) [] (by simp) hc₂
  simp only [cutItems, List.cons_append, List.nil_append] at s₁ s₂
  have hla : la = z.2 := hS.label_eq_of_unit (a := a) (b := b) (p := z.1)
    (x := disc ((a, la) :: x :: (mid ++ [z]))) (lb := lb) (by simp) (by simp) (by simp)
    (by simp [word]) (by simp [word])
    ⟨a :: x.1 :: mid.map Prod.fst, x.1 :: (mid.map Prod.fst ++ [z.1]), by simp [word]⟩
  have e₁ := (chainClass_unit_survivor (K := K) (d := d) (l₀ := lastBrane (x :: mid)) (q := z)
    (B := x :: mid) (l₁ := lastBrane [(a, la)]) (List.Perm.refl _) (fun v hv => ⟨?_, ?_⟩)
    (show z.1 ≠ 1 by omega) s₁).resolve_right
      (by simp only [List.length_cons]; omega)
  have e₂ := (chainClass_unit_survivor (K := K) (d := d) (l₀ := lastBrane (mid ++ [z])) (q := x)
    (B := mid ++ [z]) (l₁ := lastBrane [(a, la), x]) ((List.Perm.swap _ _ _).cons _)
    (fun v hv => ⟨?_, ?_⟩) (show x.1 ≠ 1 by omega) s₂).resolve_right
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
  rotate_left
  · have : 2 ≤ v.1 := h2 v (by simp at hv ⊢; tauto)
    omega
  · rcases List.mem_append.1 hv with hv | hv
    · exact fun e => hnd.2.1.1 (e ▸ List.mem_map_of_mem hv)
    · rw [List.mem_singleton.1 hv]
      exact fun e => hnd.2.1.2.1 e.symm
  · have : 2 ≤ v.1 := h2 v (by simp at hv ⊢; tauto)
    omega
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact fun e => hnd.2.1.2.1 e
    · exact fun e => hnd.2.2.2.2 v.1 (List.mem_map_of_mem hv) z.1 (.inl rfl) e
  have hl₁ : ∀ o : Option L, lastBrane [(a, o)] = o := fun o => by
    simpa using lastBrane_append_singleton [] (a, o)
  have hl₂ : ∀ o : Option L, lastBrane [(a, o), x] = x.2 := fun o => by
    simpa using lastBrane_append_singleton [(a, o)] x
  rw [hl₁, hla] at e₁
  rw [hl₂] at e₂
  have e₃ := chainClass_rotate (K := K) (d := d) A C x (mid ++ [z])
  simp only [List.cons_append, List.append_assoc, List.nil_append] at e₁ e₂ e₃
  simp only [hF, if_pos hc₁, if_pos hc₂]
  simp only [hG, cutItems, List.cons_append, List.nil_append, hl₁, hl₂, List.append_assoc,
    hla] at e₁ e₂ ⊢
  rw [e₁, e₂, e₃]
  simp only [chains_smul_smul, rotationSign, ← sign_add, Prod.mk.eta]
  refine (add_smul (R := K) _ _ (chainClass K d (A ++ disc (mid ++ [z, x]) :: C))).symm.trans ?_
  convert zero_smul K (A := SurfaceChains K d α β) _ using 2
  rw [add_eq_zero_iff_eq_neg, show (∀ k : K, -k = sign K 1 * k) from fun k => by simp [sign],
    ← sign_add]
  refine sign_congr ?_
  simp only [cutExponent, List.length_append, List.length_cons, List.length_nil,
    Nat.cast_sub (show 3 ≤ mid.length + (0 + 1) + 1 by omega)]
  push_cast
  generalize (mid.length : ZMod 2) = k, (d : ZMod 2) = δ
  revert k δ
  decide

end ChainFactorization
