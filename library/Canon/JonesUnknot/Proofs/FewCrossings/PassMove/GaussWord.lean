import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.SweptWord
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MoveSound

/-!
# Moves of Gauss diagrams on their words

A Gauss diagram on one circle is known from the cyclic word of its named ends. The moves of Gauss
diagrams are read off from neighbours in the word.

## Main results

* `RefinedNotions.PassMove.IsOfWord.isIso`: the diagrams of one word are isomorphic.
* `RefinedNotions.PassMove.IsOfWord.isErasure`: dropping names from the word erases arrows.
* `RefinedNotions.PassMove.IsOfWord.isFirstMove`, `RefinedNotions.PassMove.IsOfWord.isSecondMove`,
  `RefinedNotions.PassMove.IsOfWord.exists_isThirdMove`: the three moves.
-/

open Canon
open Equiv (swap)
open Function (Injective injective_id iterate_succ_apply')
open VolumeConjecture.Expansion.SignedWord (exists_return_filter formPerm_map_apply)

namespace RefinedNotions.PassMove

section Lists

variable {α : Type*} [DecidableEq α] {l : List α} {a b : α}

/-- Neighbours in a word follow one another in its cycle. -/
theorem formPerm_eq_of_infix (hl : l.Nodup) (h : [a, b] <:+: l) : l.formPerm a = b := by
  obtain ⟨p, q, rfl⟩ := h
  have hr : p ++ [a, b] ++ q ~r a :: b :: (q ++ p) := by
    simpa using List.isRotated_append (l := p) (l' := a :: b :: q)
  rw [List.formPerm_eq_of_isRotated hl hr]
  exact List.formPerm_apply_head a b _ (hr.nodup_iff.1 hl)

/-- An exchange of neighbours of which one is dropped is not seen. -/
theorem filter_map_swap (hl : l.Nodup) {o : Bool} (h : (if o then [a, b] else [b, a]) <:+: l)
    {q : α → Bool} (hq : q a = false) : (l.map (swap a b)).filter q = l.filter q := by
  have key : ∀ {a b : α}, [a, b] <:+: l → q a = false ∨ q b = false →
      (l.map (swap a b)).filter q = l.filter q := fun {a b} h hq => by
    obtain ⟨u, v, rfl⟩ := h
    have hu : ∀ w : List α, a ∉ w → b ∉ w → w.map (swap a b) = w := fun w ha hb =>
      (List.map_congr_left (g := id) fun x hx => Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hx ha) (ne_of_mem_of_not_mem hx hb)).trans (List.map_id w)
    simp only [List.append_assoc, List.nodup_append, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hl
    obtain ⟨-, ⟨⟨-, ha⟩, hb, -⟩, hn⟩ := hl
    rw [List.map_append, List.map_append, hu u (fun h => hn a h a (Or.inl rfl) rfl)
      (fun h => hn b h b (Or.inr (Or.inl rfl)) rfl), hu v ha hb]
    rcases hq with hq | hq <;> simp [List.filter_append, List.filter_cons, hq]
  cases o
  · exact Equiv.swap_comm a b ▸ key h (Or.inr hq)
  · exact key h (Or.inl hq)

end Lists

/-- The exchange of neighbouring visits in a third move, where the top strand meets the middle one
at `tm` and the bottom one at `tb`, and these two meet at `mb`. -/
def slide {ι : Type*} [DecidableEq ι] (tm tb mb : ι) : Equiv.Perm (ι × Bool) :=
  swap (tm, true) (tb, true) * swap (tm, false) (mb, true) * swap (tb, false) (mb, false)

/-- A third move is not seen when the crossings of the top strand are dropped. -/
theorem filter_map_slide {ι : Type*} [DecidableEq ι] {l : List (ι × Bool)} (hl : l.Nodup)
    {tm tb mb : ι} (h₁ : tm ≠ tb) (h₂ : tb ≠ mb) (h₃ : tm ≠ mb) {oT oM oB : Bool}
    (hT : (if oT then [(tm, true), (tb, true)] else [(tb, true), (tm, true)]) <:+: l)
    (hM : (if oM then [(tm, false), (mb, true)] else [(mb, true), (tm, false)]) <:+: l)
    (hB : (if oB then [(tb, false), (mb, false)] else [(mb, false), (tb, false)]) <:+: l)
    {p : ι → Bool} (hm : p tm = false) (hb : p tb = false) :
    (l.map (slide tm tb mb)).filter (fun v => p v.1) = l.filter fun v => p v.1 := by
  have hl₁ := hl.map (swap (tb, false) (mb, false)).injective
  have hl₂ := hl₁.map (swap (tm, false) (mb, true)).injective
  have hM' := hM.map (swap (tb, false) (mb, false))
  have hT' := (hT.map (swap (tb, false) (mb, false))).map (swap (tm, false) (mb, true))
  rw [slide, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← List.map_map, ← List.map_map,
    filter_map_swap (o := oT) hl₂ ?_ hm, filter_map_swap (o := oM) hl₁ ?_ hm,
    filter_map_swap (o := oB) hl hB hb]
  · convert hM' using 1
    cases oM <;> simp [Equiv.swap_apply_def, h₁, h₃]
  · convert hT' using 1
    cases oT <;> simp [Equiv.swap_apply_def, h₂, h₃]

namespace IsOfWord

variable {ι : Type*} [DecidableEq ι] {G H : GaussDiagram} {l : List (ι × Bool)} {s : ι → Bool}
  {e : Fin G.numArrows → ι} {e' : Fin H.numArrows → ι}

/-- The word holds all ends. -/
theorem mem (h : IsOfWord G l s e) (v : Fin G.numArrows × Bool) : Prod.map e id v ∈ l :=
  (h.mem_iff _).2 ⟨v.1, rfl⟩

/-- Every visit of the word is an end. -/
theorem exists_eq (h : IsOfWord G l s e) {v : ι × Bool} (hv : v ∈ l) :
    ∃ a, v = Prod.map e id (a, v.2) := by
  obtain ⟨a, ha⟩ := (h.mem_iff v).1 hv
  exact ⟨a, Prod.ext ha.symm rfl⟩

/-- Ends are told apart by their names. -/
theorem injective_map (h : IsOfWord G l s e) : Injective (Prod.map e (id : Bool → Bool)) :=
  h.injective.prodMap injective_id

/-- Several steps of the diagram are steps of the word. -/
theorem iterate_next (h : IsOfWord G l s e) (v : Fin G.numArrows × Bool) (k : ℕ) :
    Prod.map e id (G.next^[k] v) = l.formPerm^[k] (Prod.map e id v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', h.next_eq, ih]

/-- A word determines its Gauss diagram. -/
theorem isIso (hG : IsOfWord G l s e) (hH : IsOfWord H l s e') : G.IsIso H := by
  have hr : Set.range e = Set.range e' :=
    Set.ext fun i => (hG.mem_iff (i, true)).symm.trans (hH.mem_iff (i, true))
  let σ : Fin G.numArrows ≃ Fin H.numArrows := (Equiv.ofInjective e hG.injective).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective e' hH.injective).symm)
  have hσ : ∀ a, e' (σ a) = e a := fun a =>
    Equiv.apply_ofInjective_symm hH.injective ⟨e a, hr ▸ ⟨a, rfl⟩⟩
  have hmap : ∀ v : Fin G.numArrows × Bool,
      Prod.map e' id (Prod.map σ id v) = Prod.map e id v := fun v => Prod.ext (hσ v.1) rfl
  have hn : ∀ v, H.next (Prod.map σ id v) = Prod.map σ id (G.next v) := fun v =>
    hH.injective_map (by rw [hH.next_eq, hmap, hmap, hG.next_eq])
  refine ⟨?_, σ, fun a => by rw [hH.isPositive_eq, hσ, hG.isPositive_eq], hn⟩
  have h := GaussDiagram.numCircles_congr
    (G' := { H with numEmptyCircles := G.numEmptyCircles })
    (σ.prodCongr (Equiv.refl Bool)) hn rfl
  have h' := hG.numCircles_eq.trans hH.numCircles_eq.symm
  rw [h] at h'
  exact Nat.add_left_cancel h'

/-- The names of the arrows may be changed. -/
theorem map {κ : Type*} [DecidableEq κ] (h : IsOfWord G l s e) {f : ι → κ} {s' : κ → Bool}
    (hf : Injective (f ∘ e)) (hs : ∀ a, s' (f (e a)) = s (e a)) :
    IsOfWord G (l.map (Prod.map f id)) s' (f ∘ e) := by
  have hnd : (l.map (Prod.map f id)).Nodup := h.nodup.map_on fun v hv w hw hvw => by
    obtain ⟨a, ha⟩ := h.exists_eq hv
    obtain ⟨b, hb⟩ := h.exists_eq hw
    rw [ha, hb] at hvw ⊢
    exact congrArg (Prod.map e id) ((hf.prodMap injective_id) hvw)
  refine ⟨hnd, hf, fun v => ⟨fun hv => ?_, ?_⟩, fun a => (h.isPositive_eq a).trans (hs a).symm,
    fun v => ?_, h.numCircles_eq⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨a, ha⟩ := (h.mem_iff w).1 hw
    exact ⟨a, congrArg f ha⟩
  · rintro ⟨a, ha⟩
    exact List.mem_map.2 ⟨(e a, v.2), h.mem (a, v.2), Prod.ext ha rfl⟩
  · exact (congrArg (Prod.map f id) (h.next_eq v)).trans
      (formPerm_map_apply h.nodup hnd (h.mem v)).symm

/-- Dropping visits from a word erases arrows. -/
theorem isErasure {p : ι → Bool} (hG : IsOfWord G l s e)
    (hH : IsOfWord H (l.filter fun v => p v.1) s e') {S : Finset (Fin G.numArrows)}
    (hS : ∀ a, a ∈ S ↔ p (e a) = false) : G.IsErasure H S := by
  have hmem : ∀ a, e' a ∈ Set.range e ∧ p (e' a) = true := fun a => by
    have h := List.mem_filter.1 (hH.mem (a, true))
    exact ⟨(hG.mem_iff _).1 h.1, h.2⟩
  choose f hf using fun a => (hmem a).1
  have hmap : ∀ v : Fin H.numArrows × Bool,
      Prod.map e id (Prod.map f id v) = Prod.map e' id v := fun v => Prod.ext (hf v.1) rfl
  refine ⟨hH.numCircles_eq.trans hG.numCircles_eq.symm, ⟨f, fun a b hab => hH.injective ?_⟩,
    fun a => ⟨?_, fun ha => ?_⟩, fun a => ?_, fun v => ?_⟩
  · rw [← hf, ← hf, hab]
  · rintro ⟨b, rfl⟩ hb
    exact Bool.false_ne_true (((hS _).1 hb).symm.trans ((congrArg p (hf b)).trans (hmem b).2))
  · have hp : p (e a) = true := by
      rw [← Bool.not_eq_false, ← hS]; exact ha
    obtain ⟨b, hb⟩ := (hH.mem_iff (e a, true)).1 (List.mem_filter.2 ⟨hG.mem (a, true), hp⟩)
    exact ⟨b, hG.injective ((hf b).trans hb)⟩
  · rw [hH.isPositive_eq, hG.isPositive_eq]
    exact congrArg s (hf a).symm
  · obtain ⟨k, hk, hk', hj⟩ := exists_return_filter hG.nodup (p := fun v => p v.1)
      (List.mem_filter.1 (hH.mem v)).1 (hmem v.1).2
    refine ⟨k, hk, hG.injective_map ?_, fun j hj0 hjk => (hS _).2 ?_⟩
    · rw [hG.iterate_next]
      refine (congrArg _ (hmap v)).trans (hk'.trans ?_)
      exact (hH.next_eq v).symm.trans (hmap _).symm
    · have h := hj j hj0 hjk
      rw [← hmap v] at h
      exact (congrArg (fun w => p w.1) (hG.iterate_next _ j)).trans h

/-- Neighbours in the word are neighbours on the circle. -/
theorem next_of_infix (h : IsOfWord G l s e) {v w : Fin G.numArrows × Bool}
    (hvw : [Prod.map e id v, Prod.map e id w] <:+: l) : G.next v = w :=
  h.injective_map ((h.next_eq v).trans (formPerm_eq_of_infix h.nodup hvw))

/-- The first move: an arrow with neighbouring ends is dropped. -/
theorem isFirstMove {i : ι} {b : Bool} {p : ι → Bool} (hG : IsOfWord G l s e)
    (hH : IsOfWord H (l.filter fun v => p v.1) s e') (hp : ∀ k, p k = false ↔ k = i)
    (hi : (i, b) ∈ l) (h : l.formPerm (i, b) = (i, !b)) : G.IsFirstMove H := by
  obtain ⟨a, rfl⟩ := (hG.mem_iff _).1 hi
  refine ⟨a, b, hG.injective_map ((hG.next_eq _).trans h), hG.isErasure hH fun c => ?_⟩
  rw [hp, Finset.mem_singleton, hG.injective.eq_iff]

/-- The second move: two arrows of opposite signs, with neighbouring tails and neighbouring heads,
are dropped. -/
theorem isSecondMove {i j : ι} {p : ι → Bool} (hG : IsOfWord G l s e)
    (hH : IsOfWord H (l.filter fun v => p v.1) s e') (hp : ∀ k, p k = false ↔ k = i ∨ k = j)
    (hs : s i ≠ s j) (h : ∀ b, [(i, b), (j, b)] <:+: l ∨ [(j, b), (i, b)] <:+: l) :
    G.IsSecondMove H := by
  have hi : (i, true) ∈ l := by
    rcases h true with h | h <;> exact h.subset (by simp)
  have hj : (j, true) ∈ l := by
    rcases h true with h | h <;> exact h.subset (by simp)
  obtain ⟨a, rfl⟩ := (hG.mem_iff _).1 hi
  obtain ⟨a', rfl⟩ := (hG.mem_iff _).1 hj
  have hadj : ∀ b, G.AreAdjacent (a, b) (a', b) := fun b => (h b).imp
    (fun h => hG.next_of_infix (v := (a, b)) (w := (a', b)) h)
    fun h => hG.next_of_infix (v := (a', b)) (w := (a, b)) h
  refine ⟨a, a', fun h => hs (congrArg (fun c => s (e c)) h), ?_, hadj true, hadj false,
    hG.isErasure hH fun c => ?_⟩
  · rwa [hG.isPositive_eq, hG.isPositive_eq]
  · rw [hp, Finset.mem_insert, Finset.mem_singleton, hG.injective.eq_iff, hG.injective.eq_iff]

/-- The third move: the neighbouring visits of three strands are exchanged. -/
theorem exists_isThirdMove {tm tb mb : ι} (hG : IsOfWord G l s e) (h₁ : tm ≠ tb) (h₂ : tb ≠ mb)
    (h₃ : tm ≠ mb) {oT oM oB : Bool}
    (hT : (if oT then [(tm, true), (tb, true)] else [(tb, true), (tm, true)]) <:+: l)
    (hM : (if oM then [(tm, false), (mb, true)] else [(mb, true), (tm, false)]) <:+: l)
    (hB : (if oB then [(tb, false), (mb, false)] else [(mb, false), (tb, false)]) <:+: l)
    (hs₁ : oM = oB ↔ s tm = s tb) (hs₂ : oT = oM ↔ s tb = s mb) :
    ∃ (H : GaussDiagram) (e' : _), G.IsThirdMove H ∧
      IsOfWord H (l.map (slide tm tb mb)) s e' := by
  have hm : ∀ {i : ι} {b : Bool} {u : List (ι × Bool)}, u <:+: l → (i, b) ∈ u →
      i ∈ Set.range e := fun hu hi => (hG.mem_iff _).1 (hu.subset hi)
  obtain ⟨a, rfl⟩ := hm (i := tm) (b := true) hT (by split_ifs <;> simp)
  obtain ⟨b, rfl⟩ := hm (i := tb) (b := true) hT (by split_ifs <;> simp)
  obtain ⟨c, rfl⟩ := hm (i := mb) (b := true) hM (by split_ifs <;> simp)
  have hab : a ≠ b := fun h => h₁ (congrArg e h)
  have hbc : b ≠ c := fun h => h₂ (congrArg e h)
  have hac : a ≠ c := fun h => h₃ (congrArg e h)
  let K : GaussDiagram := { G with next := G.triangleSwap a b c * G.next * G.triangleSwap a b c }
  have hnext : ∀ {o : Bool} {v w : Fin G.numArrows × Bool},
      (if o then [Prod.map e id v, Prod.map e id w] else
        [Prod.map e id w, Prod.map e id v]) <:+: l →
        if o then G.next v = w else G.next w = v := fun {o v w} h => by
    cases o
    · exact hG.next_of_infix h
    · exact hG.next_of_infix h
  have hK : G.IsThirdMove K := ⟨a, b, c, hab, hbc, hac, oT, oM, oB,
    hnext (v := (a, true)) (w := (b, true)) hT, hnext (v := (a, false)) (w := (c, true)) hM,
    hnext (v := (b, false)) (w := (c, false)) hB, by rwa [hG.isPositive_eq, hG.isPositive_eq],
    by rwa [hG.isPositive_eq, hG.isPositive_eq], K.isIso_refl⟩
  have hinj := hG.injective_map
  have hσ : ∀ v, slide (e a) (e b) (e c) (Prod.map e id v) =
      Prod.map e id (G.triangleSwap a b c v) := fun v => by
    show _ = Prod.map e id (swap (a, true) (b, true) (swap (a, false) (c, true)
      (swap (b, false) (c, false) v)))
    rw [hinj.map_swap, hinj.map_swap, hinj.map_swap]
    rfl
  have hi := G.triangleSwap_involutive hab hbc hac
  have hnd : (l.map (slide (e a) (e b) (e c))).Nodup := hG.nodup.map (Equiv.injective _)
  refine ⟨K, e, hK, hnd, hG.injective, fun v => ⟨fun hv => ?_, ?_⟩, hG.isPositive_eq, fun v => ?_,
    hK.numCircles_eq.symm.trans hG.numCircles_eq⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨d, hd⟩ := hG.exists_eq hw
    rw [hd]
    exact ⟨_, congrArg Prod.fst (hσ (d, w.2)).symm⟩
  · rintro ⟨d, hd⟩
    refine List.mem_map.2 ⟨_, hG.mem (G.triangleSwap a b c (d, v.2)), (hσ _).trans ?_⟩
    rw [hi]
    exact Prod.ext hd rfl
  · have h := formPerm_map_apply hG.nodup hnd (hG.mem (G.triangleSwap a b c v))
    rw [hσ, hi, ← hG.next_eq, hσ] at h
    exact h.symm

end IsOfWord

end RefinedNotions.PassMove
