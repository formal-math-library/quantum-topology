/-
Every disc of a prime diagram has a code made crossing by crossing.
-/
import Canon.JonesUnknot.Proofs.Halves.Disc
import Canon.Lemmas.Diagram.Sweep

/-!
# The codes of discs grow

Let `A` be the code of a disc of a prime diagram, and let a crossing be added to the disc so that a
disc with a connected outside arises.  Then the new disc has the code that `Disc.attach` makes from
`A`, after a rotation of the rim.  So every part of a prime diagram that is swept by discs with at
most `m` arcs on the rim has a code made crossing by crossing, never with more than `m` ends.

## Main results

* `RefinedNotions.JonesUnknot.Disc.IsPartOf.exists_attach`: the code of the new disc.
* `RefinedNotions.JonesUnknot.Disc.exists_isGrown`: the code of a swept part.
-/

open Diagram

namespace RefinedNotions.JonesUnknot.Disc

variable {A : Disc} {P : PD} {φ : ℕ → P.Dart}

/-- The crossings of the disc in which `φ` gives the places of the darts of a code. -/
def crossings (A : Disc) (φ : ℕ → P.Dart) : Set P.Crossing :=
  {x | ∃ c < A.size, (φ (4 * c)).1 = x}

/-- The rim of a code may be read from any of its darts. -/
theorem IsPartOf.rotate (h : A.IsPartOf P φ) (p : ℕ) : (A.rotate p).IsPartOf P φ where
  __ := h.toIsWellFormed.rotate p
  __ := h
  isRim := h.isRim.of_isRotated ⟨p, (List.map_rotate φ A.rim p).symm⟩

/-- Two lists with equal images have equal images term by term. -/
theorem _root_.List.forall_mem_zip_of_map_eq {α β γ : Type*} {f : α → γ} {g : β → γ} {l : List α}
    {l' : List β} (h : l.map f = l'.map g) : ∀ e ∈ l.zip l', f e.1 = g e.2 := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.zip_cons_cons, List.forall_mem_cons]
      exact ⟨h.1, ih h.2⟩

/-- More than two arcs lead out of a part of a prime diagram, unless it is the whole diagram. -/
theorem _root_.Diagram.PD.IsRim.two_lt_length {S : Set P.Crossing} {l : List P.Dart}
    (h : P.IsRim S l) (hP : P.IsPrime) (hl : l ≠ []) : 2 < l.length := by
  have key : ∀ x y, x ∈ l → ¬ ∀ d ∈ l, d = x ∨ d = y := fun x y hx hall =>
    hP.not_forall_eq_or_eq ((h.mem_iff x).1 hx).1 ((h.mem_iff x).1 hx).2 y fun d hd hd' =>
      hall d ((h.mem_iff d).2 ⟨hd, hd'⟩)
  match l, hl, key with
  | [a], _, key => exact absurd (by simp) (key a a (by simp))
  | [a, b], _, key => exact absurd (by simp) (key a b (by simp))
  | a :: b :: c :: l, _, _ => simp

/-- The places of the darts when a crossing is added to a code: the new crossing has its first dart
at `x`. -/
def place (A : Disc) (φ : ℕ → P.Dart) (x : P.Dart) (d : ℕ) : P.Dart :=
  if d < 4 * A.size then φ d else (x.1, x.2 + (d - 4 * A.size : ℕ))

/-- The darts of the old crossings stay at their places. -/
theorem place_of_lt (x : P.Dart) {d : ℕ} (hd : d < 4 * A.size) : A.place φ x d = φ d := if_pos hd

/-- The darts of the new crossing follow the first one counterclockwise. -/
theorem place_add (x : P.Dart) (k : ℕ) : A.place φ x (4 * A.size + k) = (x.1, x.2 + k) := by
  simp [place]

/-- The disc has one crossing more. -/
theorem crossings_attach (r : ℕ) (b : Bool) (x : P.Dart) :
    (A.attach r b).crossings (A.place φ x) = insert x.1 (A.crossings φ) := by
  have h0 : A.place φ x (4 * A.size) = x := by simpa using A.place_add (φ := φ) x 0
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h1 | rfl
    · exact Or.inr ⟨c, h1, by rw [place_of_lt x (by omega)]⟩
    · exact Or.inl (by rw [h0])
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨A.size, Nat.lt_succ_self _, by rw [h0]⟩
    · exact ⟨c, Nat.lt_succ_of_lt hc, by rw [place_of_lt x (by omega)]⟩

/-- Let the first arcs on the rim of a disc lead to the darts `us` of one crossing outside, in the
opposite order, and let `vs` be its other darts.  Then `Disc.attach` gives the code of the disc with
this crossing. -/
theorem IsPartOf.attach (h : A.IsPartOf P φ) {c : P.Crossing} (hc : c ∉ A.crossings φ) {i : ZMod 4}
    {us vs t : List P.Dart} (huv : us ++ vs = [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)])
    (hrim : A.rim.map φ = (us.map P.edge).reverse ++ t)
    (ht : P.IsRim (insert c (A.crossings φ)) (vs ++ t)) :
    (A.attach us.length (P.isOver (c, i + 1))).IsPartOf P (A.place φ (c, i)) := by
  have hlen : us.length + vs.length = 4 := by rw [← List.length_append, huv]; rfl
  have h0 : A.place φ (c, i) (4 * A.size) = (c, i) := by simpa using A.place_add (φ := φ) (c, i) 0
  have hfour : (List.range' (4 * A.size) us.length).map (A.place φ (c, i)) = us ∧
      (List.range' (4 * A.size + us.length) (4 - us.length)).map (A.place φ (c, i)) = vs := by
    refine List.append_inj ?_ (by simp)
    rw [← List.map_append, huv, List.range'_append_1, Nat.add_sub_cancel' (by omega)]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, add_assoc,
      place_add, h0]
    rfl
  have hold : ∀ l : List ℕ, (∀ d ∈ l, d < 4 * A.size) → l.map (A.place φ (c, i)) = l.map φ :=
    fun l hl => List.map_congr_left fun d hd => place_of_lt _ (hl d hd)
  have htake : (A.rim.take us.length).map φ = (us.map P.edge).reverse := by
    rw [List.map_take, hrim, List.take_left' (by simp)]
  have hdrop : (A.rim.drop us.length).map φ = t := by
    rw [List.map_drop, hrim, List.drop_left' (by simp)]
  have h1 : ∀ a < A.size, ∀ j < 4, A.place φ (c, i) (4 * a + j) = φ (4 * a + j) :=
    fun a ha j hj => place_of_lt _ (by omega)
  have h1' : ∀ a < A.size, A.place φ (c, i) (4 * a) = φ (4 * a) := fun a ha => h1 a ha 0 (by omega)
  refine { toIsWellFormed := h.toIsWellFormed.attach (by omega) _, injective := ?_, turn := ?_,
           isOver := ?_, edge := ?_, isRim := ?_ }
  · intro a ha b hb hab
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
    · rw [h1' a ha, h1' b hb] at hab
      exact h.injective a ha b hb hab
    · rw [h1' a ha, h0] at hab
      exact absurd ⟨a, ha, hab⟩ hc
    · rw [h1' b hb, h0] at hab
      exact absurd ⟨b, hb, hab.symm⟩ hc
    · rfl
  · intro a ha j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · rw [h1 a ha j hj, h1' a ha]
      exact h.turn a ha j hj
    · rw [place_add, h0]
  · intro a b hab
    change (A.over ++ [P.isOver (c, i + 1)])[a]? = some b at hab
    rw [List.getElem?_append, h.length_over] at hab
    split_ifs at hab with ha
    · rw [h1 a ha 1 (by omega)]
      exact h.isOver a b hab
    · obtain rfl : a = A.size := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hab
        simp at hab
      rw [place_add]
      simpa using hab
  · intro e he
    rcases List.mem_append.1 he with he | he
    · rw [place_of_lt _ (h.edge_lt e he).1, place_of_lt _ (h.edge_lt e he).2]
      exact h.edge e he
    · have h2 := h.rim_lt _ (List.mem_of_mem_take (List.of_mem_zip he).1)
      rw [place_of_lt _ h2]
      have h3 := List.forall_mem_zip_of_map_eq (f := φ) (g := fun d => P.edge (A.place φ (c, i) d))
        (l := A.rim.take us.length) (l' := (List.range' (4 * A.size) us.length).reverse) ?_ e he
      · rw [h3, P.edge_edge]
      · rw [htake, List.map_reverse, ← Function.comp_def, ← List.map_map, hfour.1]
  · have h2 := A.crossings_attach (φ := φ) us.length (P.isOver (c, i + 1)) (c, i)
    have h3 : (A.attach us.length (P.isOver (c, i + 1))).rim.map (A.place φ (c, i)) = vs ++ t := by
      change List.map _ (_ ++ _) = _
      rw [List.map_append, hfour.2, hold _ fun d hd => h.rim_lt d (List.mem_of_mem_drop hd), hdrop]
    change P.IsRim (crossings _ _) _
    rw [h2, h3]
    exact ht

/-- A crossing that is added to a disc of a prime diagram is added to its code by
`Disc.attach`, after a rotation of the rim. -/
theorem IsPartOf.exists_attach (h : A.IsPartOf P φ) (hP : P.IsPrime)
    (hS : P.IsDiscPart (A.crossings φ)) {c : P.Crossing} (hc : c ∉ A.crossings φ)
    (hi : ∃ i, (P.edge (c, i)).1 ∈ A.crossings φ) (hS' : P.IsDiscPart (insert c (A.crossings φ)))
    (hne : (insert c (A.crossings φ))ᶜ.Nonempty) :
    ∃ p r b ψ, 0 < r ∧ r < 4 ∧ r < A.rim.length ∧ ((A.rotate p).attach r b).IsPartOf P ψ ∧
      (∀ d < 4 * A.size, ψ d = φ d) ∧
      ((A.rotate p).attach r b).crossings ψ = insert c (A.crossings φ) := by
  obtain ⟨i, us, vs, hus, hvs, huv, hu, hv⟩ := hP.exists_split_darts hS hc hi hS' hne
  obtain ⟨t, ⟨p, hp⟩, ht⟩ := h.isRim.insert hS hc hus hvs huv hu hv
  have hlen : us.length + vs.length = 4 := by rw [← List.length_append, huv]; rfl
  have hus0 : 0 < us.length := List.length_pos_iff.2 hus
  have hvs0 : 0 < vs.length := List.length_pos_iff.2 hvs
  have hrim : (A.rotate p).rim.map φ = (us.map P.edge).reverse ++ t := by
    rw [← hp]
    exact List.map_rotate φ A.rim p
  have ht0 : t ≠ [] := by
    rintro rfl
    have h1 := (h.rotate p).isRim.two_lt_length hP (by rw [hrim]; simpa using hus)
    have h2 := ht.two_lt_length hP (by simpa using hvs)
    rw [hrim] at h1
    simp only [List.append_nil, List.length_reverse, List.length_map] at h1 h2
    omega
  refine ⟨p, us.length, P.isOver (c, i + 1), (A.rotate p).place φ (c, i), hus0, by omega, ?_,
    (h.rotate p).attach hc huv hrim ht, fun d hd => place_of_lt (A := A.rotate p) _ hd,
    crossings_attach (A := A.rotate p) _ _ _⟩
  have h1 := congrArg List.length hrim
  have h2 := List.length_pos_iff.2 ht0
  simp only [Disc.rotate, List.length_map, List.length_rotate, List.length_append,
    List.length_reverse] at h1
  omega

/-- The code of the disc round a crossing of a prime diagram with more than one crossing. -/
theorem isPartOf_single (hP : P.IsPrime) (c : P.Crossing) (hne : ({c} : Set P.Crossing)ᶜ.Nonempty) :
    (single (P.isOver (c, 1))).IsPartOf P (fun d => (c, d)) ∧
      (single (P.isOver (c, 1))).crossings (fun d => (c, d)) = {c} := by
  have h1 : (single (P.isOver (c, 1))).crossings (fun d => ((c, d) : P.Dart)) = {c} := by
    ext x
    constructor
    · rintro ⟨-, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, Nat.one_pos, rfl⟩
  refine ⟨?_, h1⟩
  refine { toIsWellFormed := isWellFormed_single _, injective := ?_, turn := ?_, isOver := ?_,
           edge := ?_, isRim := ?_ }
  · intro a ha b hb _
    exact (Nat.lt_one_iff.1 ha).trans (Nat.lt_one_iff.1 hb).symm
  · intro a ha j _
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    simp
  · rintro (_ | a) b hb
    · simpa [single] using hb
    · simp [single] at hb
  · simp [single]
  · change P.IsRim ((single (P.isOver (c, 1))).crossings fun d => ((c, d) : P.Dart)) _
    rw [h1]
    exact hP.isRim_singleton c hne

/-- **Every swept part of a prime diagram has a code that is made crossing by crossing.** -/
theorem exists_isGrown (hP : P.IsPrime) {m : ℕ} {S : Set P.Crossing} (hS : P.IsSwept m S)
    (hne : Sᶜ.Nonempty) :
    ∃ (A : Disc) (φ : ℕ → P.Dart), A.IsGrown m ∧ A.IsPartOf P φ ∧ A.crossings φ = S := by
  induction hS with
  | single c =>
    exact ⟨_, _, .single _, (isPartOf_single hP c hne).1, (isPartOf_single hP c hne).2⟩
  | @insert S c h hc hi hS hm ih =>
    obtain ⟨A, φ, hA, hφ, rfl⟩ := ih ⟨c, hc⟩
    obtain ⟨p, r, b, ψ, h0, h4, hr, hψ, -, hcr⟩ :=
      hφ.exists_attach hP (h.isDiscPart hP) hc hi hS hne
    refine ⟨_, ψ, .attach (hA.rotate p) h0 h4 ?_ b ?_, hψ, hcr⟩
    · simpa [Disc.rotate] using hr
    · have h1 : _ = P.numOut (crossings _ _) := hψ.isRim.length_eq
      rw [hcr, List.length_map] at h1
      exact h1.le.trans hm

end RefinedNotions.JonesUnknot.Disc
