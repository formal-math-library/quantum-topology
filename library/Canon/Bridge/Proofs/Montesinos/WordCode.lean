/-
The code of a sliced diagram is determined by the threadings of its unoriented word.
-/
import Canon.Bridge.Proofs.Montesinos.WordThreads
import Canon.Other.Proofs.Lemmas.Knot.Tangle.EdgeLabellings
import Canon.Other.Proofs.Knot.Tangle.Diagram

/-!
# Threadings and codes

The labellings of a sliced diagram are the threadings of the word left by forgetting directions,
the slots of each crossing being read from its lower right corner on.  So two closed diagrams
whose words draw the same picture have the same unoriented code.

## Main results

* `Canon.UnorientedWord.isIso_linkDiagram_of_samePicture`
-/

namespace Canon.UnorientedWord

open SlicedTangle

/-- Words of oriented slices without coupons on one colour. -/
abbrev Oriented : Type := List (Slice Unit (NoCoupon Unit))

/-- The word left by forgetting the directions of a sliced word. -/
abbrev forget (v : Oriented) : List UnorientedSlice := v.map (·.forgetDirections)

/-- The positions of the slots `0` at the crossings of a sliced word, from the bottom. -/
def slots : Oriented → List (Fin 4)
  | [] => []
  | ⟨_, .crossing a b o, _⟩ :: v => firstSlot a b o :: slots v
  | ⟨_, .cup _, _⟩ :: v => slots v
  | ⟨_, .cap _, _⟩ :: v => slots v
  | ⟨_, .coupon box, _⟩ :: _ => box.elim

/-- The colours at the corners of the crossings given by colours at their slots. -/
def corners (v : Oriented) (i : ℕ) (F : ℕ → Fin 4 → Bool) : List (Fin 4 → Bool) :=
  (List.range (slots v).length).map fun j q => F (i + j) (q - (slots v).getD j 0)

theorem flags_forget : ∀ v : Oriented,
    flags (forget v) = (slots v).map fun s => decide (s = 0 ∨ s = 2)
  | [] => rfl
  | ⟨_, .crossing a b o, _⟩ :: v => by
    obtain ⟨_, x⟩ := a
    obtain ⟨_, y⟩ := b
    refine List.cons_eq_cons.2 ⟨?_, flags_forget v⟩
    cases x <;> cases y <;> cases o <;> rfl
  | ⟨_, .cup _, _⟩ :: v | ⟨_, .cap _, _⟩ :: v => flags_forget v
  | ⟨_, .coupon box, _⟩ :: _ => box.elim

@[simp]
theorem length_crossingSigns : ∀ v : Oriented, (crossingSigns v).length = (slots v).length
  | [] => rfl
  | ⟨_, .crossing a b o, _⟩ :: v => by
    simp [crossingSigns, slots, Slice.crossingSigns, ← length_crossingSigns v, Nat.add_comm]
  | ⟨_, .cup _, _⟩ :: v | ⟨_, .cap _, _⟩ :: v => length_crossingSigns v
  | ⟨_, .coupon box, _⟩ :: _ => box.elim

private theorem ofFn_joinLabels (l m r : List (TangleEnd Unit))
    (a : Fin l.length ⊕ Fin r.length → Bool) (b : Fin m.length → Bool) :
    List.ofFn (joinLabels l m r a b) =
      List.ofFn (a ∘ Sum.inl) ++ (List.ofFn b ++ List.ofFn (a ∘ Sum.inr)) := by
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn, joinLabels, Function.comp_apply]
  obtain ⟨x, hx⟩ : ∃ x, (splitEquiv l m r).symm x = ⟨i, by simpa using h₁⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  rw [← hx, Equiv.apply_symm_apply]
  have hi := congrArg Fin.val hx
  rcases x with (x | x) | x <;> simp [splitEquiv] at hi <;> subst hi
  · rw [show (⟨x.1, by simpa using h₂⟩ : Fin _) = Fin.castAdd _ x from rfl, Fin.append_left]
    rfl
  · rw [show (⟨l.length + (m.length + x.1), by simp⟩ : Fin _) =
      Fin.natAdd _ (Fin.natAdd _ x) from rfl, Fin.append_right, Fin.append_right]
    rfl
  · rw [show (⟨l.length + x.1, by simpa using h₂⟩ : Fin _) =
      Fin.natAdd _ (Fin.castAdd _ x) from rfl, Fin.append_right, Fin.append_left]
    rfl

private theorem count_bind_ofFn {n : ℕ} (a : List Bool) (f : List Bool → Multiset (List Bool)) :
    ∀ R : Multiset (List Bool), (∀ T ∈ R, T.length = n) → (R.bind f).count a =
      ∑ h : Fin n → Bool, R.count (List.ofFn h) * (f (List.ofFn h)).count a := by
  intro R
  induction R using Multiset.induction with
  | empty => simp
  | cons T R ih =>
    intro hR
    obtain ⟨g, rfl⟩ : ∃ g : Fin n → Bool, List.ofFn g = T := by
      obtain rfl := hR T (Multiset.mem_cons_self T R)
      exact ⟨T.get, List.ofFn_get T⟩
    rw [Multiset.cons_bind, Multiset.count_add, ih fun T hT => hR T (Multiset.mem_cons_of_mem hT)]
    simp only [Multiset.count_cons, add_mul, Finset.sum_add_distrib, List.ofFn_inj, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact add_comm _ _

/-- The labellings of a slice are its threadings. -/
theorem labelMatrix_eq (x : Slice Unit (NoCoupon Unit)) (i : ℕ) (F : ℕ → Fin 4 → Bool)
    (g : LineLabels x.src) (h : LineLabels x.tgt) :
    x.labelMatrix (F i) g h =
      (threads (forget [x]) (corners [x] i F) (List.ofFn g)).count (List.ofFn h) := by
  obtain ⟨l, x, r⟩ := x
  have hsplit : ∀ (L : List Bool) (M R : List Bool), L.length = l.length →
      (L ++ (M ++ R)).take l.length = L ∧ (L ++ (M ++ R)).drop l.length = M ++ R := fun L M R hL =>
    ⟨List.take_left' hL, List.drop_left' hL⟩
  have heq : ∀ {L L' M M' R R' : List Bool}, L.length = l.length → L'.length = l.length →
      M.length = M'.length → L ++ (M ++ R) = L' ++ (M' ++ R') → L = L' ∧ M = M' ∧ R = R' :=
    fun hL hL' hM e => by
      obtain ⟨e₁, e₂⟩ := List.append_inj e (hL.trans hL'.symm)
      exact ⟨e₁, List.append_inj e₂ hM⟩
  have hfun : ∀ {p q : ℕ} (a c : Fin p ⊕ Fin q → Bool),
      List.ofFn (a ∘ Sum.inl) = List.ofFn (c ∘ Sum.inl) →
      List.ofFn (a ∘ Sum.inr) = List.ofFn (c ∘ Sum.inr) → a = c := fun a c e₁ e₂ =>
    funext fun x => by
      rcases x with x | x
      exacts [congrFun (List.ofFn_inj.1 e₁) x, congrFun (List.ofFn_inj.1 e₂) x]
  cases x with
  | coupon box => exact box.elim
  | crossing a b o =>
    obtain ⟨⟨s, u⟩, rfl⟩ := (labelsEquiv l [a, b] r).surjective g
    obtain ⟨⟨s', u'⟩, rfl⟩ := (labelsEquiv l [b, a] r).surjective h
    obtain ⟨p₀, p₁, hu⟩ : ∃ p₀ p₁, List.ofFn u = [p₀, p₁] := ⟨u (0 : Fin 2), u (1 : Fin 2), rfl⟩
    obtain ⟨q₀, q₁, hu'⟩ : ∃ p₀ p₁, List.ofFn u' = [p₀, p₁] :=
      ⟨u' (0 : Fin 2), u' (1 : Fin 2), rfl⟩
    set k := firstSlot a b o
    have eg : List.ofFn ((labelsEquiv l [a, b] r) (s, u)) =
        List.ofFn (s ∘ Sum.inl) ++ ([p₀, p₁] ++ List.ofFn (s ∘ Sum.inr)) :=
      hu ▸ ofFn_joinLabels l [a, b] r s u
    have eh : List.ofFn ((labelsEquiv l [b, a] r) (s', u')) =
        List.ofFn (s' ∘ Sum.inl) ++ ([q₀, q₁] ++ List.ofFn (s' ∘ Sum.inr)) :=
      hu' ▸ ofFn_joinLabels l [b, a] r s' u'
    have ev : ∀ (v : Fin 2 → Bool) (z₀ z₁ : Bool) (d : Fin 2 → Fin 4), List.ofFn v = [z₀, z₁] →
        ((v = fun j => F i (d j - k)) ↔ [z₀, z₁] = [F i (d 0 - k), F i (d 1 - k)]) :=
      fun v z₀ z₁ d hv => by rw [← hv, ← List.ofFn_inj]; rfl
    obtain ⟨h₁, h₂⟩ := hsplit (List.ofFn (s ∘ Sum.inl)) [p₀, p₁] (List.ofFn (s ∘ Sum.inr))
      (by simp)
    show crossingMatrix l r a b k (F i) (labelsEquiv l [a, b] r (s, u))
        (labelsEquiv l [b, a] r (s', u')) =
      (threads [⟨l.length, .crossing o, r.length⟩] [fun q => F (i + 0) (q - k)]
        (List.ofFn (labelsEquiv l [a, b] r (s, u)))).count
          (List.ofFn (labelsEquiv l [b, a] r (s', u')))
    rw [eg, eh]
    simp only [crossingMatrix, Equiv.symm_apply_apply, threads, add_zero]
    rw [h₁, h₂, ← List.drop_drop, h₂]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_append, List.length_cons, List.length_ofFn]
    have hlen : l.length + (r.length + 1 + 1) = l.length + (2 + r.length) := by omega
    by_cases hb : ([p₀, p₁] : List Bool) = [F i (3 - k), F i (0 - k)]
    · simp only [hlen, hb, and_self, if_true]
      rw [Multiset.count_singleton]
      refine if_congr ⟨fun ⟨e, _, e'⟩ => ?_, fun e => ?_⟩ rfl rfl
      · have := (ev u' q₀ q₁ ![2, 1] hu').1 e'
        simp at this
        simp [e, this]
      · obtain ⟨e₁, e₂, e₃⟩ := heq (M := [q₀, q₁]) (M' := [_, _]) List.length_ofFn List.length_ofFn (by rfl) e
        exact ⟨(hfun s' s e₁ e₃).symm, (ev u p₀ p₁ ![3, 0] hu).2 hb,
          (ev u' q₀ q₁ ![2, 1] hu').2 e₂⟩
    · simp only [hb, and_false, if_false]
      rw [Multiset.count_zero, if_neg]
      exact fun ⟨_, e, _⟩ => hb ((ev u p₀ p₁ ![3, 0] hu).1 e)
  | cup a =>
    obtain ⟨⟨s, u⟩, rfl⟩ := (labelsEquiv l [] r).surjective g
    obtain ⟨⟨s', u'⟩, rfl⟩ := (labelsEquiv l [a, a.flip] r).surjective h
    obtain ⟨q₀, q₁, hu'⟩ : ∃ p₀ p₁, List.ofFn u' = [p₀, p₁] :=
      ⟨u' (0 : Fin 2), u' (1 : Fin 2), rfl⟩
    have eg : List.ofFn ((labelsEquiv l [] r) (s, u)) =
        List.ofFn (s ∘ Sum.inl) ++ ([] ++ List.ofFn (s ∘ Sum.inr)) := ofFn_joinLabels l [] r s u
    have eh : List.ofFn ((labelsEquiv l [a, a.flip] r) (s', u')) =
        List.ofFn (s' ∘ Sum.inl) ++ ([q₀, q₁] ++ List.ofFn (s' ∘ Sum.inr)) :=
      hu' ▸ ofFn_joinLabels l [a, a.flip] r s' u'
    obtain ⟨hq₀, hq₁⟩ : u' (0 : Fin 2) = q₀ ∧ u' (1 : Fin 2) = q₁ := by
      simpa [List.ofFn_succ] using hu'
    obtain ⟨h₁, h₂⟩ := hsplit (List.ofFn (s ∘ Sum.inl)) [] (List.ofFn (s ∘ Sum.inr)) (by simp)
    show cupMatrix l r a (labelsEquiv l [] r (s, u)) (labelsEquiv l [a, a.flip] r (s', u')) =
      (threads [⟨l.length, .cup, r.length⟩] [] (List.ofFn (labelsEquiv l [] r (s, u)))).count
        (List.ofFn (labelsEquiv l [a, a.flip] r (s', u')))
    rw [eg, eh]
    simp only [cupMatrix, Equiv.symm_apply_apply, threads]
    rw [h₁, h₂, hq₀, hq₁]
    simp only [List.length_append, List.length_ofFn, List.length_nil, zero_add, if_true]
    rw [Multiset.bind_singleton]
    rw [show (Finset.univ : Finset Bool).val = {true, false} from rfl]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.count_cons, Multiset.count_singleton, List.nil_append]
    have key : ∀ c : Bool, List.ofFn (s' ∘ Sum.inl) ++ ([q₀, q₁] ++ List.ofFn (s' ∘ Sum.inr)) =
        List.ofFn (s ∘ Sum.inl) ++ ([c, c] ++ List.ofFn (s ∘ Sum.inr)) ↔
        s = s' ∧ q₀ = c ∧ q₁ = c := fun c => ⟨fun e => by
      obtain ⟨e₁, e₂, e₃⟩ := heq (M := [q₀, q₁]) List.length_ofFn List.length_ofFn (by rfl) e
      exact ⟨(hfun s' s e₁ e₃).symm, by simpa using e₂⟩,
      fun ⟨e, e', e''⟩ => by rw [e, e', e'']⟩
    simp only [key]
    cases q₀ <;> cases q₁ <;> by_cases e : s = s' <;> simp [e]
  | cap a =>
    obtain ⟨⟨s, u⟩, rfl⟩ := (labelsEquiv l [a, a.flip] r).surjective g
    obtain ⟨⟨s', u'⟩, rfl⟩ := (labelsEquiv l [] r).surjective h
    obtain ⟨p₀, p₁, hu⟩ : ∃ p₀ p₁, List.ofFn u = [p₀, p₁] := ⟨u (0 : Fin 2), u (1 : Fin 2), rfl⟩
    obtain ⟨hp₀, hp₁⟩ : u (0 : Fin 2) = p₀ ∧ u (1 : Fin 2) = p₁ := by
      simpa [List.ofFn_succ] using hu
    have eg : List.ofFn ((labelsEquiv l [a, a.flip] r) (s, u)) =
        List.ofFn (s ∘ Sum.inl) ++ ([p₀, p₁] ++ List.ofFn (s ∘ Sum.inr)) :=
      hu ▸ ofFn_joinLabels l [a, a.flip] r s u
    have eh : List.ofFn ((labelsEquiv l [] r) (s', u')) =
        List.ofFn (s' ∘ Sum.inl) ++ ([] ++ List.ofFn (s' ∘ Sum.inr)) :=
      ofFn_joinLabels l [] r s' u'
    obtain ⟨h₁, h₂⟩ := hsplit (List.ofFn (s ∘ Sum.inl)) [p₀, p₁] (List.ofFn (s ∘ Sum.inr))
      (by simp)
    show capMatrix l r a (labelsEquiv l [a, a.flip] r (s, u)) (labelsEquiv l [] r (s', u')) =
      (threads [⟨l.length, .cap, r.length⟩] [] (List.ofFn (labelsEquiv l [a, a.flip] r (s, u)))).count
        (List.ofFn (labelsEquiv l [] r (s', u')))
    rw [eg, eh]
    simp only [capMatrix, Equiv.symm_apply_apply, threads, hp₀, hp₁]
    rw [h₁, h₂, ← List.drop_drop, h₂]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_append, List.length_cons, List.length_ofFn]
    by_cases hb : p₀ = p₁
    · rw [if_pos (c := _ ∧ ∃ c : Bool, [p₀, p₁] = [c, c]) ⟨by omega, p₀, by rw [hb]⟩,
        Multiset.count_singleton]
      refine if_congr ⟨fun ⟨e, _⟩ => by rw [e], fun e => ?_⟩ rfl rfl
      obtain ⟨e₁, -, e₃⟩ := heq (M := []) (M' := []) List.length_ofFn List.length_ofFn (by rfl) e
      exact ⟨(hfun s' s e₁ e₃).symm, hb⟩
    · rw [if_neg fun h => hb h.2, if_neg, Multiset.count_zero]
      rintro ⟨-, c, e⟩
      simp at e
      exact hb (e.1.trans e.2.symm)

theorem isPath_forget : ∀ {s t : List (TangleEnd Unit)} {v : Oriented}, IsPath s v t →
    UnorientedSlicedTangle.IsPath s.length (forget v) t.length
  | _, _, [], h => congrArg List.length h
  | _, _, x :: _, h => ⟨x.src_forgetDirections.trans (congrArg _ h.1),
      x.tgt_forgetDirections ▸ isPath_forget h.2⟩

theorem corners_cons (x : Slice Unit (NoCoupon Unit)) (v : Oriented) (i : ℕ)
    (F : ℕ → Fin 4 → Bool) :
    corners (x :: v) i F = corners [x] i F ++ corners v (i + x.crossingSigns.length) F := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact box.elim
  | crossing a b o =>
    simp [corners, slots, Slice.crossingSigns, List.range_succ_eq_map, Function.comp_def,
      add_assoc, add_comm 1]
  | cup a => simp [corners, slots, Slice.crossingSigns]
  | cap a => simp [corners, slots, Slice.crossingSigns]

/-- The labellings of a word are its threadings. -/
theorem wordMatrix_eq : ∀ {t u : List (TangleEnd Unit)} (v : Oriented) (h : IsPath t v u) (i : ℕ)
    (F : ℕ → Fin 4 → Bool) (g : LineLabels t) (g' : LineLabels u),
    wordMatrix v h i F g g' = (threads (forget v) (corners v i F) (List.ofFn g)).count (List.ofFn g')
  | t, _, [], h, i, F, g, g' => by
    cases h
    simp [wordMatrix, corners, slots, threads, Matrix.one_apply, List.ofFn_inj, Multiset.count_singleton,
      eq_comm]
  | t, u, x :: v, h, i, F, g, g' => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    show (x.labelMatrix (F i) * wordMatrix v h₂ (i + x.crossingSigns.length) F) g g' = _
    rw [Matrix.mul_apply, corners_cons, show forget (x :: v) = forget [x] ++ forget v from rfl,
      threads_append _ _ _ _ _ (by simp only [corners, List.length_map, List.length_range]; rw [flags_forget, List.length_map]),
      count_bind_ofFn (n := x.tgt.length) _ _ _ fun T hT => length_of_mem_threads
        (isPath_forget (s := x.src) (t := x.tgt) (v := [x]) ⟨rfl, rfl⟩) hT (List.length_ofFn)]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg₂ (· * ·) (labelMatrix_eq x i F g k) (wordMatrix_eq v h₂ _ F k g')

/-- The labellings of the code built on nothing are the threadings from the empty line. -/
theorem weight_eq {t : List (TangleEnd Unit)} (v : Oriented) (h : IsPath [] v t)
    (F : ℕ → Fin 4 → Bool) (g : LineLabels t) :
    ((PartialCode.initial []).addWord v h).weight F g =
      (threads (forget v) (corners v 0 F) []).count (List.ofFn g) := by
  rw [PartialCode.weight_addWord, PartialCode.weight_initial, Matrix.vecMul, dotProduct]
  simp only [one_mul]
  rw [Finset.sum_eq_single (fun i => i.elim0), wordMatrix_eq]
  · rfl
  · exact fun b _ hb => absurd (funext fun i => i.elim0) hb
  · exact fun hg => absurd (Finset.mem_univ _) hg

theorem numCrossings_addWord {t : List (TangleEnd Unit)} (v : Oriented) (h : IsPath [] v t) :
    ((PartialCode.initial []).addWord v h).1 = (slots v).length := by
  have := congrArg List.length (PartialCode.ofFn_sign_addWord v h (PartialCode.initial []))
  simpa [PartialCode.initial] using this

/-- Two closed codes with the same labellings under a renaming of the slots are the same. -/
theorem eq_of_weight_eq_of_equiv (p q : PartialCode ([] : List (TangleEnd Unit)) [])
    (φ : Fin p.1 × Fin 4 ≃ Fin q.1 × Fin 4)
    (h : ∀ F F' : ℕ → Fin 4 → Bool, (∀ x : Fin p.1 × Fin 4, F' x.1 x.2 = F (φ x).1 (φ x).2) →
      p.weight F' = q.weight F) :
    p.2.2.1 = q.2.2.1 ∧ ∀ x y, p.2.2.2.1 (Sum.inl x) = Sum.inl y →
      q.2.2.2.1 (Sum.inl (φ x)) = Sum.inl (φ y) := by
  classical
  obtain ⟨c, sign, n, σ⟩ := p
  obtain ⟨c', sign', n', τ⟩ := q
  let g : LineLabels ([] : List (TangleEnd Unit)) := fun i => i.elim0
  have hne : ∀ {d : ℕ} (z : Fin ([] : List (TangleEnd Unit)).length ⊕
      Fin ([] : List (TangleEnd Unit)).length) (P : Fin d → Prop), ∀ i, P i := fun z _ _ =>
    z.elim Fin.elim0 Fin.elim0
  refine ⟨?_, fun x y hxy => ?_⟩
  · have H := congrFun (h (fun _ _ => true) (fun _ _ => true) fun _ => rfl) g
    have k : ∀ {d : ℕ} {out : _ → Bool} (π : Pairing out),
        π.Keeps (PartialCode.placeLabels (c := d) (fun _ _ => true) g) := fun π z => by
      rcases π.1 z with w | w | w <;> rcases z with z | z | z <;>
        first | rfl | exact w.elim0 | exact z.elim0
    exact Nat.pow_right_injective le_rfl ((if_pos (k σ)).symm.trans (H.trans (if_pos (k τ))))
  · let F : ℕ → Fin 4 → Bool := fun i s =>
      decide ((i = (φ x).1 ∧ s = (φ x).2) ∨ (i = (φ y).1 ∧ s = (φ y).2))
    let F' : ℕ → Fin 4 → Bool := fun i s =>
      if hi : i < c then F (φ (⟨i, hi⟩, s)).1 (φ (⟨i, hi⟩, s)).2 else false
    have hF : ∀ z : Fin c × Fin 4, F' z.1 z.2 = decide (z = x ∨ z = y) := fun z => by
      simp only [F', F, z.1.2, dite_true, Fin.eta, Prod.mk.eta, Fin.val_inj, ← Prod.ext_iff,
        EmbeddingLike.apply_eq_iff_eq]
    have hyx : σ.1 (Sum.inl y) = Sum.inl x := by rw [← hxy, σ.2.1]
    have hp : σ.Keeps (PartialCode.placeLabels F' g) := by
      rintro (z | z | z)
      · rcases hz : σ.1 (Sum.inl z) with w | w | w
        · show F' w.1 w.2 = F' z.1 z.2
          rw [hF, hF, decide_eq_decide]
          have hw : σ.1 (Sum.inl w) = Sum.inl z := by rw [← hz, σ.2.1]
          constructor <;> rintro (rfl | rfl)
          exacts [.inr (Sum.inl_injective (hw.symm.trans hxy)),
            .inl (Sum.inl_injective (hw.symm.trans hyx)),
            .inr (Sum.inl_injective (hz.symm.trans hxy)),
            .inl (Sum.inl_injective (hz.symm.trans hyx))]
        all_goals exact w.elim0
      all_goals exact z.elim0
    have H := congrFun (h F F' fun z => by simp [F', z.1.2]) g
    have hq : τ.Keeps (PartialCode.placeLabels F g) := by
      by_contra hn
      simp only [PartialCode.weight] at H
      rw [if_pos hp, if_neg hn] at H
      exact (pow_ne_zero n two_ne_zero) H
    rcases hτ : τ.1 (Sum.inl (φ x)) with w | w | w
    · have := hq (Sum.inl (φ x))
      rw [hτ] at this
      change F w.1 w.2 = F (φ x).1 (φ x).2 at this
      simp only [F, Fin.val_inj, ← Prod.ext_iff, true_or, decide_true, decide_eq_true_eq,
        and_self] at this
      rcases this with h' | h'
      · exact absurd (τ.2.2 (Sum.inl (φ x))) (by rw [hτ, h']; simp)
      · rw [h']
    all_goals exact w.elim0

/-- The edges of the code of a closed diagram. -/
theorem edge_linkDiagram (w : SlicedTangle Unit (NoCoupon Unit) [] [])
    (x : Fin ((PartialCode.initial []).addWord w.slices w.isPath).1 × Fin 4) :
    ((PartialCode.initial []).addWord w.slices w.isPath).2.2.2.1 (Sum.inl x) =
      Sum.inl (w.linkDiagram.edge x) := by
  revert x
  unfold SlicedTangle.linkDiagram SlicedTangle.code
  generalize (PartialCode.initial []).addWord w.slices w.isPath = P
  obtain ⟨c, sign, n, σ⟩ := P
  intro x
  show σ.1 (Sum.inl x) = Sum.inl (Equiv.sumEmpty _ (Fin 0) (Sum.map id _ (σ.1 (Sum.inl x))))
  rcases σ.1 (Sum.inl x) with y | y | y
  · rfl
  · exact y.elim0
  · exact y.elim0

/-- The crossings of the code of a closed diagram. -/
theorem numCrossings_linkDiagram (w : SlicedTangle Unit (NoCoupon Unit) [] []) :
    w.linkDiagram.numCrossings = (slots w.slices).length :=
  numCrossings_addWord w.slices w.isPath

/-- The threadings of a closed word are the labellings of its code. -/
theorem count_threads_linkDiagram (w : SlicedTangle Unit (NoCoupon Unit) [] [])
    (G : ℕ → Fin 4 → Bool) :
    (threads (forget w.slices) (corners w.slices 0 G) []).count [] =
      if ∀ x, G (w.linkDiagram.edge x).1 (w.linkDiagram.edge x).2 = G x.1 x.2 then
        2 ^ w.linkDiagram.numFreeCircles else 0 := by
  classical
  have h := weight_eq w.slices w.isPath G fun i => i.elim0
  rw [List.ofFn_zero] at h
  rw [← h, PartialCode.weight]
  refine if_congr ⟨fun H x => ?_, fun H z => ?_⟩ ?_ rfl
  · exact (congrArg (PartialCode.placeLabels G fun i : Fin ([] : List (TangleEnd Unit)).length => i.elim0)
      (edge_linkDiagram w x)).symm.trans (H (Sum.inl x))
  · rcases z with z | z | z
    · exact (congrArg (PartialCode.placeLabels G fun i : Fin ([] : List (TangleEnd Unit)).length => i.elim0)
        (edge_linkDiagram w z)).trans (H z)
    · exact z.elim0
    · exact z.elim0
  · rfl

/-- Closed diagrams whose words draw the same picture have the same unoriented code. -/
theorem isIso_linkDiagram_of_samePicture (d d' : SlicedTangle Unit (NoCoupon Unit) [] [])
    (h : SamePicture (forget d.slices) (forget d'.slices)) :
    d.linkDiagram.toUnorientedDiagram.IsIso d'.linkDiagram.toUnorientedDiagram := by
  obtain ⟨J, hJ, hfl, hthreads⟩ := h
  set v := d.slices
  set v' := d'.slices
  have hn : (flags (forget v)).length = (slots v).length := by rw [flags_forget, List.length_map]
  rw [hn] at hJ hthreads
  have hlen : J.length = (slots v).length := by simpa using hJ.length_eq
  have hn' : (slots v').length = (slots v).length := by
    have := congrArg List.length hfl
    rwa [flags_forget, List.length_map, List.length_map, hlen] at this
  set p := (PartialCode.initial []).addWord v d.isPath with hp
  set q := (PartialCode.initial []).addWord v' d'.isPath with hq
  have hp1 : p.1 = (slots v).length := numCrossings_addWord v d.isPath
  have hq1 : q.1 = (slots v).length := (numCrossings_addWord v' d'.isPath).trans hn'
  -- the crossing of `d` that each crossing of `d'` is
  let f : Fin q.1 → Fin p.1 := fun j => ⟨(J[(j : ℕ)]'(by omega)).1, by
    rw [hp1]
    exact List.mem_range.1 (hJ.subset (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩))⟩
  have hnd : (J.map Prod.fst).Nodup := hJ.nodup_iff.2 List.nodup_range
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun a b e => Fin.ext ((hnd.getElem_inj_iff (hi := by simp; omega) (hj := by simp; omega)).1
      (by simpa using congrArg Fin.val e)), by simp [hp1, hq1]⟩
  set e := (Equiv.ofBijective f hf).symm
  let a : ℕ → Fin 4 := fun i => (slots v).getD i 0
  let b : ℕ → Fin 4 := fun i => (slots v').getD i 0
  let sh : ℕ → Fin 4 := fun j => (J.getD j (0, 0)).2
  let k : Fin p.1 → Fin 4 := fun i => a i - b (e i) - sh (e i)
  have hpar : ∀ i : Fin p.1, k i = 0 ∨ k i = 2 := by
    intro i
    obtain ⟨j, rfl⟩ := hf.2 i
    simp only [k]
    rw [show e (f j) = j from Equiv.ofBijective_symm_apply_apply _ _ _]
    have hj : (j : ℕ) < (slots v').length := by have := j.2; omega
    have hj' : (J[(j : ℕ)]'(by omega)).1 < (slots v).length := hp1 ▸ (f j).2
    have := congrArg (fun l : List Bool => l[(j : ℕ)]?) hfl
    simp [flags_forget, hj, hj', show (j : ℕ) < J.length by omega,
      List.getD_eq_getElem?_getD] at this
    simp only [a, b, sh, f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hj, hj',
      show (j : ℕ) < J.length by omega, Option.getD_some]
    revert this
    generalize (slots v')[(j : ℕ)] = y
    generalize (slots v)[(J[(j : ℕ)]).1] = x
    generalize (J[(j : ℕ)]).2 = z
    revert x y z
    decide
  let φ : Fin p.1 × Fin 4 ≃ Fin q.1 × Fin 4 :=
    (Equiv.prodCongrRight fun i : Fin p.1 =>
      ({ toFun := fun s => s + k i
         invFun := fun s => s - k i
         left_inv := fun s => (by decide : ∀ s k : Fin 4, s + k - k = s) s _
         right_inv := fun s => (by decide : ∀ s k : Fin 4, s - k + k = s) s _ } :
        Fin 4 ≃ Fin 4)).trans (e.prodCongr (Equiv.refl _))
  have hφ : ∀ x, φ x = (e x.1, x.2 + k x.1) := fun _ => rfl
  have hw : ∀ F F' : ℕ → Fin 4 → Bool, (∀ x : Fin p.1 × Fin 4, F' x.1 x.2 = F (φ x).1 (φ x).2) →
      p.weight F' = q.weight F := by
    intro F F' hF
    funext g
    obtain rfl : g = fun i => i.elim0 := funext fun i => i.elim0
    rw [hp, hq, weight_eq v d.isPath, weight_eq v' d'.isPath]
    let G : ℕ → Fin 4 → Bool := fun i s =>
      if hi : i < p.1 then F (e ⟨i, hi⟩) (s - b (e ⟨i, hi⟩) - sh (e ⟨i, hi⟩)) else false
    have e₁ : corners v 0 F' = (List.range (slots v).length).map G := by
      refine List.map_congr_left fun i hi => funext fun s => ?_
      have hi' : i < p.1 := hp1 ▸ List.mem_range.1 hi
      simp only [G, hi', dite_true, zero_add]
      refine (hF (⟨i, hi'⟩, s - a i)).trans ?_
      rw [hφ]
      congr 1
      exact (by decide : ∀ s x y z : Fin 4, s - x + (x - y - z) = s - y - z) s _ _ _
    have e₂ : corners v' 0 F = J.map (fun x q => G x.1 (q + x.2)) := by
      refine List.ext_getElem (by simp [corners, hn', hlen]) fun j h₁ h₂ => funext fun s => ?_
      have hj : j < q.1 := by simp [corners] at h₁; omega
      have hjJ : j < J.length := by simpa using h₂
      have hej : e (f ⟨j, hj⟩) = ⟨j, hj⟩ := Equiv.ofBijective_symm_apply_apply _ _ _
      have hi : (J[j]'hjJ).1 < p.1 := (f ⟨j, hj⟩).2
      simp only [corners, List.getElem_map, G, hi, dite_true]
      rw [show (⟨(J[j]'hjJ).1, hi⟩ : Fin p.1) = f ⟨j, hj⟩ from rfl, hej]
      refine (congrFun (List.getElem_map _) s).trans ?_
      simp only [b, sh, List.getElem_range, zero_add]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hjJ, Option.getD_some]
      exact congrArg (F j) ((by decide : ∀ s z y : Fin 4, s - y = s + z - y - z) s _ _)
    rw [e₁, e₂, hthreads Bool G]
  obtain ⟨hfree, hedge⟩ := eq_of_weight_eq_of_equiv p q φ hw
  refine ⟨hfree, e, fun i : Fin p.1 => decide (k i = 2), fun x => ?_⟩
  have hval : ∀ y : Fin p.1 × Fin 4, ((e y.1, y.2 + if decide (k y.1 = 2) then 2 else 0) :
      Fin q.1 × Fin 4) = φ y := fun y => by
    rw [hφ]
    rcases hpar y.1 with h | h <;> simp [h]
  refine ((hval (d.linkDiagram.edge x)).trans ?_).trans
    (congrArg d'.linkDiagram.edge (hval x)).symm
  exact Sum.inl_injective ((hedge _ _ (edge_linkDiagram d x)).symm.trans (edge_linkDiagram d' (φ x)))

end Canon.UnorientedWord
