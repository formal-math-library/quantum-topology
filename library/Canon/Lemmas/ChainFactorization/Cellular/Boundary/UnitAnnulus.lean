/-
The boundary of an annulus that meets a unit away from the marked point.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.UnitDisc

/-!
# The boundary at a unit on an annulus

A degeneration of an annulus with a unit away from the marked point keeps the unit on an inner
slot or puts it on a disc, which is killed unless it has one other old slot: a neighbour of the
slot of the unit.  After absorbing, both neighbours give the annulus without that slot, with
opposite signs.

## Main results

* `ChainFactorization.signedSum_splitTerms_unitAtAnnulus`
-/

universe w u

namespace ChainFactorization

open CellList CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- A disc with the unit and one neighbour is absorbed by the annulus, whose new slot takes the
name of the neighbour. -/
theorem chainClass_unit_annulus_survivor {A C : CellList α β} {a b q : ℕ}
    {la lb lq l₀ l₁ : Option L} {c : Fin β.numClosed} {X Y s : List (ℕ × Option L)}
    (hs : s.Perm [(a, la), (1, l₁), (q, lq)]) (hXY : ∀ z ∈ X ++ Y, z.1 ≠ 0 ∧ z.1 ≠ q)
    (h : CellList.IsNodal
      (A ++ disc [(b, lb)] :: edge a b :: annulus c (X ++ (0, l₀) :: Y) :: disc s ::
        edge 0 1 :: C)) :
    chainClass K d
        (A ++ disc [(b, lb)] :: edge a b :: annulus c (X ++ (0, l₀) :: Y) :: disc s ::
          edge 0 1 :: C) =
      chainClass K d (A ++ annulus c (X ++ (q, l₀) :: Y) :: C) := by
  rw [chainClass_absorb_unit (x := annulus c (X ++ (0, l₀) :: Y)) (by simp [word]) rfl hs h]
  simp only [modifyWord, List.map_append, List.map_cons, Prod.map_apply, id_eq,
    Equiv.swap_apply_left,
    map_swap_eq_self fun z hz => hXY z (List.mem_append_left _ hz),
    map_swap_eq_self fun z hz => hXY z (List.mem_append_right _ hz)]

/-- A sum over the cuts of a word with at most one nonzero term. -/
theorem cutSum_eq_single {E M : Type*} [AddCommMonoid M] (F : List E → List E → List E → M)
    (u v x : List E) (h : ∀ P B R, P ++ (B ++ R) = u ++ (v ++ x) →
      P.length ≠ u.length ∨ B.length ≠ v.length → F P B R = 0) :
    cutSum F (u ++ (v ++ x)) = F u v x := by
  rw [cutSum, wordSum_eq_single _ u (v ++ x) fun P y hP hne =>
    (wordSum_congr (G := fun _ _ => (0 : M)) fun B R hBR =>
      h P B R (by rw [hBR, hP]) (.inl hne)).trans (wordSum_zero y)]
  exact wordSum_eq_single _ v x fun B R hBR hne => h u B R (by rw [hBR]) (.inr hne)

open Classical in
/-- **The boundary of an annulus at a unit away from the marked point** vanishes after the
unit. -/
theorem signedSum_splitTerms_unitAtAnnulus {A C : CellList α β} {a b : ℕ} {la lb : Option L}
    {c : Fin β.numClosed} {v w : List (ℕ × Option L)} (hv : v ≠ [])
    (h2 : ∀ z ∈ v ++ w, 2 ≤ z.1)
    (hS : CellList.IsNodal
      (A ++ disc [(b, lb)] :: edge a b :: annulus c (v ++ (a, la) :: w) :: C))
    (hT : ∀ t ∈ (annulus c (v ++ (a, la) :: w) : CellItem L (Fin β.numClosed) (Fin α.numClosed)
        (Fin α.numOpen) (Fin β.numOpen)).splitTerms d,
      CellList.IsNodal (A ++ disc [(b, lb)] :: edge a b :: (t.2 ++ C))) :
    signedSum K (fun u => chainClass K d (A ++ disc [(b, lb)] :: edge a b :: (u ++ C)))
      ((annulus c (v ++ (a, la) :: w)).splitTerms d) = 0 := by
  rw [signedSum_splitTerms_annulus]
  set G := fun u : CellList α β => chainClass K d (A ++ disc [(b, lb)] :: edge a b :: (u ++ C))
    with hG
  set F := fun P B R : List (ℕ × Option L) => if CutCond (fun _ => True) P B R then
    sign K (cutExponent 0 P B R) • G (cutItems (annulus c) 0 1 P B R) else 0 with hF
  set F' := fun P N R : List (ℕ × Option L) => if WrapCond P N R then
    sign K (wrapExponent P N R) • G (wrapItems c 0 1 P N R) else 0 with hF'
  obtain rfl | ⟨v', q, rfl⟩ := List.eq_nil_or_concat v
  · exact absurd rfl hv
  simp only [List.concat_eq_append] at *
  -- a disc with the unit and more than one other old slot gives nothing
  have hdisc : ∀ (S : List (ℕ × Option L)) (x : CellItem L (Fin β.numClosed) (Fin α.numClosed)
      (Fin α.numOpen) (Fin β.numOpen)), (a, la) ∈ S → 4 ≤ S.length →
      G [x, disc S, edge 0 1] = 0 := fun S x hS' h4 => by
    have e := chainClass_unit_disc_of_mem (K := K) (d := d) A [x] (edge 0 1 :: C)
      (a := a) (b := b) (la := la) (lb := lb) hS' h4
    simpa [hG] using e
  -- an annulus that keeps the unit on an inner slot gives nothing
  have hann : ∀ (x y : List (ℕ × Option L)) (S : List (ℕ × Option L)), x ≠ [] →
      G [annulus c (x ++ (a, la) :: y), disc S, edge 0 1] = 0 := fun x y S hx => by
    have e := chainClass_unit_annulus (K := K) (d := d) A (disc S :: edge 0 1 :: C)
      (a := a) (b := b) (la := la) (lb := lb) (c := c) (u := y) hx
    simpa [hG] using e
  have hR : ∀ P B C', F P B (C' ++ (a, la) :: w) = 0 := fun P B C' => by
    simp only [hF]
    split_ifs with hc
    · have e := hann (P ++ (0, lastBrane B) :: C') w (B ++ [(1, lastBrane P)]) (by simp)
      simp only [List.append_assoc, List.cons_append] at e
      simp only [cutItems, e, chains_smul_zero]
    · rfl
  have hP : ∀ A' B C', F (v' ++ [q] ++ (a, la) :: A') B C' = 0 := fun A' B C' => by
    simp only [hF]
    split_ifs with hc
    · have e := hann (v' ++ [q]) (A' ++ (0, lastBrane B) :: C')
        (B ++ [(1, lastBrane (v' ++ [q] ++ (a, la) :: A'))]) (by simp)
      simp only [cutItems, List.append_assoc, List.cons_append, List.nil_append] at e ⊢
      rw [e, chains_smul_zero]
    · rfl
  have hB : ∀ P B e f, B.length + e.length ≠ 1 → F P (B ++ (a, la) :: e) f = 0 :=
    fun P B e f hne => by
      simp only [hF]
      split_ifs with hc
      · have hlen := hc.2.1
        simp only [List.length_append, List.length_cons] at hlen
        simp only [cutItems]
        rw [hdisc _ _ (by simp) (by simp; omega), chains_smul_zero]
      · rfl
  have hM : ∀ P B e f, F' P (B ++ (a, la) :: e) f = 0 := fun P B e f => by
    simp only [hF']
    split_ifs with hc
    · have e' := hann ((0, lastBrane P) :: B) e
        (f ++ P ++ [(1, lastBrane (P ++ (B ++ (a, la) :: e)))]) (by simp)
      simp only [wrapItems, List.cons_append] at e' ⊢
      rw [e', chains_smul_zero]
    · rfl
  have hW : ∀ P N R, (a, la) ∈ P ++ R → P.length + R.length ≠ 2 → F' P N R = 0 :=
    fun P N R hm hne => by
      simp only [hF']
      split_ifs with hc
      · have hlen := hc.2
        simp only [wrapItems]
        rw [hdisc _ _ (by simp at hm ⊢; tauto) (by simp; omega), chains_smul_zero]
      · rfl
  -- the two survivors
  set X := chainClass K d (A ++ annulus c (v' ++ q :: w) :: C) with hX
  have hla : la = q.2 := hS.label_eq_of_unit (a := a) (b := b) (p := q.1)
    (x := annulus c (v' ++ [q] ++ (a, la) :: w)) (lb := lb) (by simp) (by simp) (by simp)
    (by simp [word]) (by simp [word])
    ⟨v'.map Prod.fst, w.map Prod.fst ++ (v'.map Prod.fst ++ q.1 :: a :: w.map Prod.fst),
      by simp [word]⟩
  have hnd : (v'.map Prod.fst ++ q.1 :: a :: w.map Prod.fst).Nodup := by
    have hn := hS.nodup_slots
    rw [slots_eq_flatten] at hn
    simpa [word] using (List.nodup_flatten.1 hn).1 _ (List.mem_map_of_mem
      (show annulus c (v' ++ [q] ++ (a, la) :: w) ∈ A ++ disc [(b, lb)] :: edge a b ::
        annulus c (v' ++ [q] ++ (a, la) :: w) :: C by simp))
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
  have h0 : ∀ z ∈ v' ++ w, z.1 ≠ 0 := fun z hz => by
    have := h2 z (by simp at hz ⊢; tauto)
    omega
  have hqne : ∀ z ∈ v' ++ w, z.1 ≠ q.1 := fun z hz e => by
    rcases List.mem_append.1 hz with hz | hz
    · exact hnd.2.2 z.1 (List.mem_map_of_mem hz) q.1 (.inl rfl) e
    · exact hnd.2.1.1.2 (e ▸ List.mem_map_of_mem hz)
  have zeroCuts : ∀ (H : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      SurfaceChains K d α β) (u : List (ℕ × Option L)),
      (∀ P B R, P ++ (B ++ R) = u → H P B R = 0) → cutSum H u = 0 := fun H u hH =>
    (cutSum_congr hH).trans (by simp [cutSum, wordSum_zero])
  -- the neighbour before the slot of the unit
  have left : F v' [q, (a, la)] w +
      cutSum (fun P N R => F' (v' ++ [q] ++ (a, la) :: P) N R) w = sign K v'.length • X := by
    obtain rfl | hv' := eq_or_ne v' []
    · have e : cutSum (fun P N R => F' ([] ++ [q] ++ (a, la) :: P) N R) w =
          F' [q, (a, la)] w [] := by
        have := cutSum_eq_single (fun P N R => F' ([] ++ [q] ++ (a, la) :: P) N R) [] w []
          fun P N R hPR hne => hW _ _ _ (by simp) (by
            have := congrArg List.length hPR
            simp only [List.length_append, List.length_cons, List.length_nil] at this hne ⊢
            omega)
        simpa using this
      have hc : WrapCond [q, (a, la)] w ([] : List (ℕ × Option L)) := ⟨by simp, by simp⟩
      have s₁ := hT (wrapExponent [q, (a, la)] w [], wrapItems c 0 1 [q, (a, la)] w []) (by
        simpa using wrapItems_mem_splitTerms (W := Fin β.numClosed) (CI := Fin α.numClosed)
          (OI := Fin α.numOpen) (OO := Fin β.numOpen) d c hc)
      simp only [wrapItems, List.nil_append, List.cons_append] at s₁ hX h0 hqne
      have e₁ := chainClass_unit_annulus_survivor (K := K) (d := d) (X := []) (Y := w) (q := q.1)
        (lq := q.2) (l₀ := lastBrane [q, (a, la)])
        (s := [q, (a, la), (1, lastBrane (q :: (a, la) :: w))])
        (((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)))
        (fun z hz => ⟨h0 z hz, hqne z hz⟩) (by simpa using s₁)
      have hl : lastBrane [q, (a, la)] = la := by
        simpa using lastBrane_append_singleton [q] (a, la)
      rw [e, show F [] [q, (a, la)] w = 0 by simp [hF, CutCond], zero_add]
      simp only [hF', if_pos hc, hG, wrapItems, List.nil_append, List.cons_append] at e₁ ⊢
      rw [e₁, hl, hla]
      refine congrArg₂ (· • ·) (sign_congr ?_) rfl
      simp [wrapExponent, CharTwo.two_eq_zero]
    · rw [zeroCuts _ w fun P N R _ => hW _ _ _ (by simp)
        (by have := List.length_pos_of_ne_nil hv'; simp; omega), add_zero]
      have hc : CutCond (fun _ => True) v' [q, (a, la)] w := ⟨hv', by simp, trivial⟩
      have s₁ := hT _ (by
        have := cutItems_mem_splitTerms_annulus (W := Fin β.numClosed) (CI := Fin α.numClosed)
          (OI := Fin α.numOpen) (OO := Fin β.numOpen) d c hc
        simpa using this)
      simp only [cutItems, List.cons_append, List.nil_append] at s₁
      have e₁ := chainClass_unit_annulus_survivor (K := K) (d := d) (X := v') (Y := w) (q := q.1)
        (lq := q.2) (l₀ := lastBrane [q, (a, la)]) (s := [q, (a, la), (1, lastBrane v')])
        (((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)))
        (fun z hz => ⟨h0 z hz, hqne z hz⟩) s₁
      have hl : lastBrane [q, (a, la)] = la := by
        simpa using lastBrane_append_singleton [q] (a, la)
      simp only [hF, if_pos hc, hG, cutItems, List.cons_append, List.nil_append, e₁, hX]
      rw [hl, hla]
      refine congrArg₂ (· • ·) (sign_congr ?_) rfl
      simp only [cutExponent, List.length_cons, List.length_nil]
      push_cast
      generalize (v'.length : ZMod 2) = k, (w.length : ZMod 2) = m
      revert k m
      decide
  -- the neighbour after it
  have right : wordSum (fun e f => F (v' ++ [q]) ((a, la) :: e) f) w +
      cutSum (fun P N R => F' P N (R ++ (a, la) :: w)) (v' ++ [q]) =
        sign K (v'.length + 1) • X := by
    obtain rfl | ⟨x, w', rfl⟩ : w = [] ∨ ∃ x w', w = x :: w' := by
      cases w <;> simp
    · obtain ⟨p, M, hpM⟩ := List.exists_cons_of_ne_nil hv
      have e : cutSum (fun P N R => F' P N (R ++ [(a, la)])) (p :: M) = F' [p] M [(a, la)] := by
        have := cutSum_eq_single (fun P N R => F' P N (R ++ [(a, la)])) [p] M []
          fun P N R hPR hne => by
          by_cases hP' : P = []
          · simp [hF', WrapCond, hP']
          · refine hW _ _ _ (by simp) ?_
            have h₁ := congrArg List.length hPR
            have := List.length_pos_of_ne_nil hP'
            simp only [List.length_append, List.length_cons, List.length_nil] at h₁ hne ⊢
            omega
        simpa using this
      have hz : wordSum (fun e f => F (v' ++ [q]) ((a, la) :: e) f) [] = 0 := by
        simp [wordSum, hF, CutCond]
      rw [hz, zero_add, hpM, e]
      have hc : WrapCond [p] M [(a, la)] := ⟨by simp, by simp⟩
      have heq : [p] ++ (M ++ [(a, la)]) = v' ++ [q] ++ [(a, la)] := by simp [hpM]
      have s₁ := hT (wrapExponent [p] M [(a, la)], wrapItems c 0 1 [p] M [(a, la)])
        (heq ▸ wrapItems_mem_splitTerms d c hc)
      simp only [wrapItems, List.cons_append, List.nil_append] at s₁
      have hpn : (p.1 :: M.map Prod.fst).Nodup := by
        rw [← List.map_cons, ← hpM, List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.2 ⟨hnd.1, List.nodup_singleton _, fun x hx y hy =>
          hnd.2.2 x hx y (.inl (List.mem_singleton.1 hy))⟩
      have e₁ := chainClass_unit_annulus_survivor (K := K) (d := d) (X := []) (Y := M) (q := p.1)
        (lq := p.2) (l₀ := lastBrane [p]) (s := [(a, la), p, (1, lastBrane (p :: M))])
        ((List.Perm.swap _ _ _).cons _)
        (fun z hz => by
          have hzm : z ∈ v' ++ [q] := by rw [hpM]; simp at hz ⊢; exact .inr hz
          have := h2 z (by simpa using hzm)
          refine ⟨by omega, fun he => (List.nodup_cons.1 hpn).1 ?_⟩
          exact he ▸ List.mem_map_of_mem hz)
        (by simpa using s₁)
      have hl : lastBrane [p] = p.2 := by simpa using lastBrane_append_singleton [] p
      simp only [hX, hpM, hF', if_pos hc, hG, wrapItems, List.nil_append, List.cons_append, hl,
        Prod.mk.eta] at e₁ ⊢
      rw [e₁]
      refine congrArg₂ (· • ·) (sign_congr ?_) rfl
      have hlen := congrArg List.length hpM
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      simp only [wrapExponent, List.length_cons, List.length_nil]
      push_cast
      rw [show M.length = v'.length by omega]
      generalize (v'.length : ZMod 2) = k
      revert k
      decide
    · rw [zeroCuts _ _ fun P N R _ => ?_, add_zero,
        show wordSum (fun e f => F (v' ++ [q]) ((a, la) :: e) f) (x :: w') =
          F (v' ++ [q]) [(a, la), x] w' from
        wordSum_eq_single (fun e f => F (v' ++ [q]) ((a, la) :: e) f) [x] w'
          fun e f _ hne => hB _ [] e f (by simpa using hne)]
      swap
      · by_cases hP' : P = []
        · simp [hF', WrapCond, hP']
        · exact hW _ _ _ (by simp) (by
            have := List.length_pos_of_ne_nil hP'; simp; omega)
      have hc : CutCond (fun _ => True) (v' ++ [q]) [(a, la), x] w' := ⟨by simp, by simp, trivial⟩
      have s₁ := hT _ (by
        have := cutItems_mem_splitTerms_annulus (W := Fin β.numClosed) (CI := Fin α.numClosed)
          (OI := Fin α.numOpen) (OO := Fin β.numOpen) d c hc
        simpa using this)
      simp only [cutItems, List.cons_append, List.nil_append] at s₁
      have hxw : ∀ z ∈ v' ++ [q] ++ w', z.1 ≠ x.1 := fun z hz he => by
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hz | rfl) | hz
        · exact hnd.2.2 z.1 (List.mem_map_of_mem hz) x.1 (.inr (.inr (.inl rfl))) he
        · exact hnd.2.1.1.2.1 he
        · exact hnd.2.1.2.2.1 (he ▸ List.mem_map_of_mem hz)
      have e₁ := chainClass_unit_annulus_survivor (K := K) (d := d) (X := v' ++ [q]) (Y := w')
        (q := x.1) (lq := x.2) (l₀ := lastBrane [(a, la), x])
        (s := [(a, la), x, (1, lastBrane (v' ++ [q]))])
        ((List.Perm.swap _ _ _).cons _)
        (fun z hz => ⟨by have := h2 z (by simp at hz ⊢; tauto); omega, hxw z hz⟩) s₁
      have hl : lastBrane [(a, la), x] = x.2 := by
        simpa using lastBrane_append_singleton [(a, la)] x
      simp only [hF, if_pos hc, hG, cutItems, List.cons_append, List.nil_append, hX, hl,
        List.append_assoc] at e₁ ⊢
      rw [e₁]
      refine congrArg₂ (· • ·) (sign_congr ?_) rfl
      simp only [cutExponent, List.length_append, List.length_cons, List.length_nil]
      push_cast
      generalize (v'.length : ZMod 2) = k, (w'.length : ZMod 2) = m
      revert k m
      decide
  -- every other cut gives nothing
  rw [cutSum_cons_middle F, cutSum_cons_middle F',
    zeroCuts _ (v' ++ [q]) (fun P B C' _ => hR P B C'), zeroCuts _ w fun A' B C' _ => hP A' B C',
    zero_add, add_zero]
  rw [show wordSum (fun P N => wordSum (fun e f => F' P (N ++ (a, la) :: e) f) w) (v' ++ [q]) = 0
    from (wordSum_congr fun P N _ => (wordSum_congr fun e f _ => hM P N e f).trans
      (wordSum_zero w)).trans (wordSum_zero _), add_zero, wordSum_append, wordSum, wordSum]
  simp only [List.cons_ne_nil, if_true, if_false, zero_add]
  have hmain : wordSum (fun P B => wordSum (fun e f => F P ((B ++ [q]) ++ (a, la) :: e) f) w) v' =
      F v' [q, (a, la)] w := by
    have h₁ := wordSum_eq_single
      (fun P B => wordSum (fun e f => F P ((B ++ [q]) ++ (a, la) :: e) f) w) v' []
      fun P B hPB hne => (wordSum_congr fun e f _ => hB _ _ _ _ (by
        have := congrArg List.length hPB
        simp at this hne ⊢
        omega)).trans (wordSum_zero w)
    have h₃ := wordSum_eq_single (fun e f => F v' ([q] ++ (a, la) :: e) f) [] w
      fun e f _ hne => hB v' [q] e f (by simp at hne ⊢; exact hne)
    simpa using h₁.trans (by simpa using h₃)
  rw [hmain]
  simp only [List.nil_append]
  rw [show ∀ x y z t : SurfaceChains K d α β, x + y + (z + t) = x + t + (z + y) from
    fun x y z t => by abel, left, add_comm (cutSum _ _), right]
  refine (add_smul (R := K) _ _ X).symm.trans ?_
  convert zero_smul K X using 2
  rw [sign_add]
  simp [sign]

end ChainFactorization
