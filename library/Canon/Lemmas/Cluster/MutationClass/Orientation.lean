import Canon.Lemmas.Cluster.MutationClass.Soundness

/-!
# Orientations of a diagram inside a certified set of quivers

A certificate that every orientation of a diagram in which all triangles are oriented cycles is a
principal subquiver of one of the quivers of a trie, up to reversal of all arrows.
-/

namespace Cluster.MutationClass

/-- The arc `x`, added to the arcs `l`, closes a triangle that is not an oriented cycle. -/
noncomputable def conflicts (x : Arc) (l : List Arc) : Bool :=
  List.rec false (fun y _ r =>
    (((y.1.beq x.2.1 && !(noArc x.1 y.2.1 l)) || (y.2.1.beq x.1 && !(noArc y.1 x.2.1 l))) ||
      (y.1.beq x.1 && !(noArc y.2.1 x.2.1 l))) || r) l

/-- The arcs with both ends in the set with mask `M`. -/
noncomputable def restrict (M : ℕ) (l : List Arc) : List Arc :=
  List.rec [] (fun x _ r => bif M.testBit x.1 && M.testBit x.2.1 then x :: r else r) l

/-- The map coded by `τ` is injective on the vertices below `m`, with values below `n`. -/
noncomputable def injectiveBelow (n τ m : ℕ) : Bool :=
  Nat.rec true (fun i r => (Nat.ble (act τ i).succ n && !((mask τ i).testBit (act τ i))) && r) m

/-- The quiver `l` on `m` vertices is sent by the map coded by `τ` onto a principal subquiver of
the quiver `Q`, or of its opposite if `σ` is not zero. -/
noncomputable def checkSub (n m σ τ : ℕ) (l Q : List Arc) : Bool :=
  injectiveBelow n τ m &&
    bif σ.beq 0 then
      ((weight n (move τ l)).add (weight n (rev (restrict (mask τ m) Q)))).beq
        ((weight n (rev (move τ l))).add (weight n (restrict (mask τ m) Q)))
    else
      ((weight n (move τ l)).add (weight n (restrict (mask τ m) Q))).beq
        ((weight n (rev (move τ l))).add (weight n (rev (restrict (mask τ m) Q))))

/-- The left branch of a trie. -/
noncomputable def Trie.left (T : Trie) : Trie :=
  Trie.rec Trie.leaf (fun l _ _ _ => l) T

/-- The right branch of a trie. -/
noncomputable def Trie.right (T : Trie) : Trie :=
  Trie.rec Trie.leaf (fun _ r _ _ => r) T

/-- All admissible orientations of the remaining edges `es`, added to `acc`, are found in the
trie `T` at the places given by the certificate. -/
noncomputable def search (n m : ℕ) (T : Trie) (es : List Arc) : List Arc → Trie → Bool :=
  List.rec (fun acc C => force (C.get 0) fun d =>
      checkSub n m ((d.div 8192).mod 2) (d.div 16384) acc (arcs 32 (T.get (d.mod 8192))))
    (fun x _ r acc C =>
      (conflicts x acc || r (x :: acc) C.left) &&
        (conflicts (x.2.1, x.1, x.2.2) acc || r ((x.2.1, x.1, x.2.2) :: acc) C.right)) es

/-- The edges form a diagram on the vertices below `m` without more than `24` edges. -/
noncomputable def validDiagram (m : ℕ) (es : List Arc) : Bool :=
  validArcs m es && List.rec true (fun x _ r => Nat.ble 1 x.2.2 && r) es

/-! ### Soundness -/

/-- A failed test exhibits an arc. -/
theorem exists_of_not_noArc {b a : ℕ} {l : List Arc} (h : noArc b a l = false) :
    ∃ x ∈ l, x.1 = b ∧ x.2.1 = a := by
  induction l with
  | nil => exact absurd (show true = false from h) (by simp)
  | cons x l ih =>
    have h : (!(x.1.beq b && x.2.1.beq a) && noArc b a l) = false := h
    rw [Bool.and_eq_false_iff] at h
    rcases h with h | h
    · rw [Bool.not_eq_false', Bool.and_eq_true] at h
      exact ⟨x, List.mem_cons_self, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
    · obtain ⟨y, hy, hy'⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-- A conflict exhibits three arcs `i → j → k`, `i → k`. -/
theorem exists_of_conflicts {x : Arc} {l L : List Arc} (h : conflicts x l = true) (hx : x ∈ L)
    (hl : ∀ y ∈ l, y ∈ L) :
    ∃ p ∈ L, ∃ q ∈ L, ∃ r ∈ L, p.2.1 = q.1 ∧ r.1 = p.1 ∧ r.2.1 = q.2.1 := by
  suffices ∀ s : List Arc, (∀ y ∈ s, y ∈ L) →
      List.rec (motive := fun _ => Bool) false (fun y _ r =>
        (((y.1.beq x.2.1 && !(noArc x.1 y.2.1 l)) || (y.2.1.beq x.1 && !(noArc y.1 x.2.1 l))) ||
          (y.1.beq x.1 && !(noArc y.2.1 x.2.1 l))) || r) s = true →
      ∃ p ∈ L, ∃ q ∈ L, ∃ r ∈ L, p.2.1 = q.1 ∧ r.1 = p.1 ∧ r.2.1 = q.2.1 from this l hl h
  intro s hs
  induction s with
  | nil => simp
  | cons y s ih =>
    intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hy := hs y List.mem_cons_self
    rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h
    · obtain ⟨z, hz, hz1, hz2⟩ := exists_of_not_noArc h2
      exact ⟨x, hx, y, hy, z, hl z hz, (Nat.eq_of_beq_eq_true h1).symm, hz1, hz2⟩
    · obtain ⟨z, hz, hz1, hz2⟩ := exists_of_not_noArc h2
      exact ⟨y, hy, x, hx, z, hl z hz, Nat.eq_of_beq_eq_true h1, hz1, hz2⟩
    · obtain ⟨z, hz, hz1, hz2⟩ := exists_of_not_noArc h2
      exact ⟨y, hy, z, hl z hz, x, hx, hz1.symm, (Nat.eq_of_beq_eq_true h1).symm, hz2.symm⟩
    · exact ih (fun w hw => hs w (List.mem_cons_of_mem _ hw)) h

/-- The properties checked by `injectiveBelow`. -/
theorem injectiveBelow_sound {n τ m : ℕ} (h : injectiveBelow n τ m = true) :
    (∀ a < m, act τ a < n) ∧ ∀ a < m, ∀ b < a, act τ a ≠ act τ b := by
  induction m with
  | zero => exact ⟨by simp, by simp⟩
  | succ m ih =>
    have h : ((Nat.ble (act τ m).succ n && !((mask τ m).testBit (act τ m))) &&
      injectiveBelow n τ m) = true := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih h3
    refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · exact i1 a ha
      · exact Nat.le_of_ble_eq_true h1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · exact i2 a ha b hb
      · intro e
        rw [Bool.eq_false_iff] at h2
        exact h2 ((testBit_mask τ a _).2 ⟨b, hb, e.symm⟩)

/-- The recursion of `restrict`. -/
theorem restrict_cons (M : ℕ) (x : Arc) (l : List Arc) :
    restrict M (x :: l) =
      bif M.testBit x.1 && M.testBit x.2.1 then x :: restrict M l else restrict M l := rfl

/-- The restriction keeps the multiplicities inside the set with mask `M`. -/
theorem restrict_spec {n : ℕ} (M : ℕ) {l : List Arc} (h : Ends n l) :
    Ends n (restrict M l) ∧ total (restrict M l) ≤ total l ∧ ∀ a b,
      M.testBit a = true → M.testBit b = true → count (restrict M l) a b = count l a b := by
  induction l with
  | nil => exact ⟨h, le_refl _, fun _ _ _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [restrict_cons]
    cases hx : (M.testBit x.1 && M.testBit x.2.1)
    · rw [cond_false]
      refine ⟨i1, by rw [total_cons]; omega, fun a b ha hb => ?_⟩
      rw [count_cons, if_neg, i3 a b ha hb, Nat.zero_add]
      rintro ⟨rfl, rfl⟩
      simp [ha, hb] at hx
    · rw [cond_true]
      refine ⟨fun y hy => ?_, by rw [total_cons, total_cons]; omega, fun a b ha hb => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact h y List.mem_cons_self
        · exact i1 y hy
      · rw [count_cons, count_cons, i3 a b ha hb]

/-- A successful test exhibits a principal submatrix, up to sign. -/
theorem checkSub_sound {n m σ τ : ℕ} {l Q : List Arc} (hl : Ends m l) (hQ : Ends n Q)
    (ht : total l + total Q < 1024) (h : checkSub n m σ τ l Q = true) :
    ∃ f : Fin m ↪ Fin n, toMatrix m l = (toMatrix n Q).submatrix f f ∨
      toMatrix m l = -(toMatrix n Q).submatrix f f := by
  rw [checkSub, Bool.and_eq_true] at h
  obtain ⟨hb, hi⟩ := injectiveBelow_sound h.1
  let g : Fin m → Fin n := fun a => ⟨act τ a, hb a a.2⟩
  have hg : Function.Injective g := fun a b e => by
    have e : act τ a = act τ b := congrArg Fin.val e
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hlt
    · exact absurd e.symm (hi b b.2 a hlt)
    · exact Fin.ext heq
    · exact absurd e (hi a a.2 b hlt)
  obtain ⟨r1, r2, r3⟩ := restrict_spec (mask τ m) hQ
  have hl' : Ends n (move τ l) := by
    intro y hy
    clear h ht
    induction l with
    | nil => simp [move] at hy
    | cons x l ih =>
      rw [move_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨hb _ (hl x List.mem_cons_self).1, hb _ (hl x List.mem_cons_self).2⟩
      · exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hy
  have main : ∀ R : List Arc, Ends n R → total R ≤ total Q →
      weight n (move τ l) + weight n (rev R) = weight n (rev (move τ l)) + weight n R →
      toMatrix n (move τ l) = toMatrix n R := by
    intro R hR hRt hw
    have := toMatrix_append_eq (D := []) hl' (by simp [Ends]) hR
      (by rw [total_move]; show total l + 0 + total R < 1024; omega)
      (by show weight n (move τ l) + 0 + _ = weight n (rev (move τ l)) + 0 + _; omega)
    rwa [List.append_nil] at this
  have back : ∀ a b : Fin m, toMatrix m l a b = toMatrix n (move τ l) (g a) (g b) ∧
      toMatrix n (restrict (mask τ m) Q) (g a) (g b) = toMatrix n Q (g a) (g b) := by
    intro a b
    have hM : ∀ c : Fin m, (mask τ m).testBit (g c) = true := fun c =>
      (testBit_mask τ m _).2 ⟨c, c.2, rfl⟩
    simp only [toMatrix, Matrix.of_apply]
    rw [count_move hg (fun _ => rfl) hl, count_move hg (fun _ => rfl) hl, r3 _ _ (hM a) (hM b),
      r3 _ _ (hM b) (hM a)]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨g, hg⟩, ?_⟩
  have h2 := h.2
  cases hσ : σ.beq 0 with
  | true =>
    rw [hσ, cond_true] at h2
    left
    ext a b
    rw [(back a b).1, main _ r1 r2 (Nat.eq_of_beq_eq_true h2), (back a b).2]
    rfl
  | false =>
    rw [hσ, cond_false] at h2
    right
    ext a b
    have e : rev (rev (restrict (mask τ m) Q)) = restrict (mask τ m) Q := by
      generalize restrict (mask τ m) Q = s
      induction s with
      | nil => rfl
      | cons x s ih => rw [rev_cons, rev_cons, ih]
    rw [(back a b).1, main _ r1.rev (by rw [total_rev]; exact r2)
      (by rw [e]; exact Nat.eq_of_beq_eq_true h2), toMatrix_rev, Matrix.neg_apply, (back a b).2]
    rfl

/-- A successful search finds every admissible orientation of its diagram in the trie. -/
theorem search_sound {n m : ℕ} {T : Trie} (hT : Certified n T T) {L : List Arc} (hL : Ends m L)
    (hc : ¬ ∃ p ∈ L, ∃ q ∈ L, ∃ r ∈ L, p.2.1 = q.1 ∧ r.1 = p.1 ∧ r.2.1 = q.2.1)
    (choose : Arc → Arc) (hchoose : ∀ x, choose x = x ∨ choose x = (x.2.1, x.1, x.2.2))
    (es acc : List Arc) (C : Trie) (hes : ∀ x ∈ es, choose x ∈ L) (hacc : ∀ x ∈ acc, x ∈ L)
    (ht : total es + total acc ≤ 24) (h : search n m T es acc C = true) :
    ∃ (i : ℕ) (f : Fin m ↪ Fin n),
      toMatrix m ((es.map choose).reverse ++ acc) = (entryMatrix n T i).submatrix f f ∨
      toMatrix m ((es.map choose).reverse ++ acc) = -(entryMatrix n T i).submatrix f f := by
  induction es generalizing acc C with
  | nil =>
    have h : (force (C.get 0) fun d => checkSub n m ((d.div 8192).mod 2) (d.div 16384) acc
      (arcs 32 (T.get (d.mod 8192)))) = true := h
    rw [force_eq] at h
    obtain ⟨cert, hq⟩ := hT ((C.get 0).mod 8192)
    simp only [checkQuiver, Bool.and_eq_true] at hq
    obtain ⟨hE, -, -, hTot⟩ := validArcs_sound hq.1
    obtain ⟨f, hf⟩ := checkSub_sound (fun x hx => hL x (hacc x hx)) hE (by omega) h
    exact ⟨_, f, hf⟩
  | cons x es ih =>
    have h : ((conflicts x acc || search n m T es (x :: acc) C.left) &&
        (conflicts (x.2.1, x.1, x.2.2) acc ||
          search n m T es ((x.2.1, x.1, x.2.2) :: acc) C.right)) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    have hxL : choose x ∈ L := hes x List.mem_cons_self
    have hes' : ∀ y ∈ es, choose y ∈ L := fun y hy => hes y (List.mem_cons_of_mem _ hy)
    rw [total_cons] at ht
    have step : ∀ C', search n m T es (choose x :: acc) C' = true →
        ∃ (i : ℕ) (f : Fin m ↪ Fin n),
          toMatrix m (((x :: es).map choose).reverse ++ acc) = (entryMatrix n T i).submatrix f f ∨
          toMatrix m (((x :: es).map choose).reverse ++ acc) =
            -(entryMatrix n T i).submatrix f f := by
      intro C' hC'
      have hw : (choose x).2.2 = x.2.2 := by rcases hchoose x with e | e <;> rw [e]
      have := ih (choose x :: acc) C' hes'
        (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hxL) (hacc y))
        (by rw [total_cons, hw]; omega) hC'
      simpa [List.append_assoc] using this
    rcases hchoose x with e | e
    · rcases h.1 with hh | hh
      · exact absurd (exists_of_conflicts hh (e ▸ hxL) hacc) hc
      · exact step C.left (by rw [e]; exact hh)
    · rcases h.2 with hh | hh
      · exact absurd (exists_of_conflicts hh (e ▸ hxL) hacc) hc
      · exact step C.right (by rw [e]; exact hh)

/-- The orientation that `B` gives to an edge. -/
noncomputable def orient {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (x : Arc) : Arc :=
  if h : x.1 < m ∧ x.2.1 < m then
    if 0 < B ⟨x.1, h.1⟩ ⟨x.2.1, h.2⟩ then x else (x.2.1, x.1, x.2.2)
  else x

/-- The arcs oriented by `B` have the multiplicities of the positive entries of `B`. -/
theorem orient_spec {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} (hB : Quiv.Skew B) {es : List Arc}
    (hE : Ends m es) (hnz : ∀ i j : Fin m, (∃ x ∈ es, x.1 = (i : ℕ) ∧ x.2.1 = (j : ℕ)) → B i j ≠ 0)
    (i j : Fin m) : count (es.map (orient B)) i j =
      if 0 < B i j then count es i j + count es j i else 0 := by
  induction es with
  | nil => simp [count_nil]
  | cons x es ih =>
    obtain ⟨hx1, hx2⟩ := hE x List.mem_cons_self
    have hne : B ⟨x.1, hx1⟩ ⟨x.2.1, hx2⟩ ≠ 0 :=
      hnz _ _ ⟨x, List.mem_cons_self, rfl, rfl⟩
    have hsk := hB ⟨x.1, hx1⟩ ⟨x.2.1, hx2⟩
    rw [List.map_cons, count_cons, count_cons, count_cons,
      ih (fun z hz => hE z (List.mem_cons_of_mem _ hz))
        fun i j ⟨z, hz, hz'⟩ => hnz i j ⟨z, List.mem_cons_of_mem _ hz, hz'⟩]
    have key : (if (orient B x).1 = (i : ℕ) ∧ (orient B x).2.1 = (j : ℕ) then
        (orient B x).2.2 else 0) = if 0 < B i j then
          ((if x.1 = (i : ℕ) ∧ x.2.1 = (j : ℕ) then x.2.2 else 0) +
            if x.1 = (j : ℕ) ∧ x.2.1 = (i : ℕ) then x.2.2 else 0) else 0 := by
      have hd := hB.diag
      by_cases h1 : x.1 = (i : ℕ) ∧ x.2.1 = (j : ℕ)
      · obtain rfl : (⟨x.1, hx1⟩ : Fin m) = i := Fin.ext h1.1
        obtain rfl : (⟨x.2.1, hx2⟩ : Fin m) = j := Fin.ext h1.2
        have hxy : x.1 ≠ x.2.1 := fun e => by
          have := hd ⟨x.1, hx1⟩
          simp only [e] at hne this
          exact hne this
        by_cases hp : 0 < B ⟨x.1, hx1⟩ ⟨x.2.1, hx2⟩ <;>
          simp [orient, hx1, hx2, hp, hxy, hxy.symm]
      · by_cases h2 : x.1 = (j : ℕ) ∧ x.2.1 = (i : ℕ)
        · obtain rfl : (⟨x.1, hx1⟩ : Fin m) = j := Fin.ext h2.1
          obtain rfl : (⟨x.2.1, hx2⟩ : Fin m) = i := Fin.ext h2.2
          have hxy : x.1 ≠ x.2.1 := fun e => h1 ⟨e, e.symm⟩
          by_cases hp : 0 < B ⟨x.1, hx1⟩ ⟨x.2.1, hx2⟩
          · have hn : ¬ 0 < B ⟨x.2.1, hx2⟩ ⟨x.1, hx1⟩ := by omega
            simp [orient, hx1, hx2, hp, hn, hxy, hxy.symm]
          · have hn : 0 < B ⟨x.2.1, hx2⟩ ⟨x.1, hx1⟩ := by omega
            simp [orient, hx1, hx2, hp, hn, hxy, hxy.symm]
        · have h2' : ¬(x.2.1 = (i : ℕ) ∧ x.1 = (j : ℕ)) := fun e => h2 ⟨e.2, e.1⟩
          by_cases hp : 0 < B ⟨x.1, hx1⟩ ⟨x.2.1, hx2⟩ <;>
            simp [orient, hx1, hx2, hp, h1, h2, h2']
    rw [key]
    split <;> omega

/-- If the search over a diagram succeeds, every orientation of the diagram in which the
triangles are oriented cycles has a finite mutation class. -/
theorem isMutationFinite_of_search {n m : ℕ} {T C : Trie} (hT : Certified n T T) {es : List Arc}
    (hv : validDiagram m es = true) (hs : search n m T es [] C = true)
    {B : Matrix (Fin m) (Fin m) ℤ} (hskew : Quiv.Skew B)
    (habs : ∀ i j, |B i j| = (count es i j + count es j i : ℕ))
    (hcyc : ∀ i j k, 0 < B i j → 0 < B j k → ¬ 0 < B i k) : IsMutationFinite B := by
  rw [validDiagram, Bool.and_eq_true] at hv
  obtain ⟨hE, -, -, hTot⟩ := validArcs_sound hv.1
  have hpos : ∀ x ∈ es, 1 ≤ x.2.2 := by
    have h := hv.2
    clear habs hs hTot hE hv
    induction es with
    | nil => simp
    | cons x es ih =>
      simp only [Bool.and_eq_true] at h
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_of_ble_eq_true h.1
      · exact ih h.2 y hy
  have hnz : ∀ i j : Fin m, (∃ x ∈ es, x.1 = (i : ℕ) ∧ x.2.1 = (j : ℕ)) → B i j ≠ 0 := by
    rintro i j ⟨x, hx, hx1, hx2⟩ h0
    have h := habs i j
    rw [h0, abs_zero] at h
    have h' : 1 ≤ count es i j := by
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      rw [count_append, count_cons, if_pos ⟨hx1, hx2⟩]
      have := hpos x hx
      omega
    omega
  have hends : Ends m (es.map (orient B)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := hE x hx
    by_cases hp : 0 < B ⟨x.1, h1⟩ ⟨x.2.1, h2⟩ <;> simp [orient, h1, h2, hp]
  have hmat : toMatrix m (es.map (orient B)).reverse = B := by
    have hrev : ∀ (l : List Arc) (a b : ℕ), count l.reverse a b = count l a b := fun l a b => by
      simp [count, List.map_reverse, List.sum_reverse]
    ext i j
    simp only [toMatrix, Matrix.of_apply, hrev, orient_spec hskew hE hnz]
    have h := habs i j
    have hs := hskew i j
    rcases lt_trichotomy (B i j) 0 with hb | hb | hb
    · rw [if_neg (by omega), if_pos (by omega)]
      rw [abs_of_neg hb] at h
      omega
    · rw [if_neg (by omega), if_neg (by omega)]
      omega
    · rw [if_pos hb, if_neg (by omega)]
      rw [abs_of_pos hb] at h
      omega
  have hpos' : ∀ p ∈ es.map (orient B), ∀ hp : p.1 < m ∧ p.2.1 < m,
      0 < B ⟨p.1, hp.1⟩ ⟨p.2.1, hp.2⟩ := by
    intro p hp hpb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := hE x hx
    have hne := hnz ⟨x.1, h1⟩ ⟨x.2.1, h2⟩ ⟨x, hx, rfl, rfl⟩
    have hsk := hskew ⟨x.1, h1⟩ ⟨x.2.1, h2⟩
    by_cases h0 : 0 < B ⟨x.1, h1⟩ ⟨x.2.1, h2⟩
    · simp [orient, h1, h2, h0]
    · simp [orient, h1, h2, h0]
      omega
  obtain ⟨i, f, hf⟩ := search_sound hT hends (by
      rintro ⟨p, hp, q, hq, r, hr, e1, e2, e3⟩
      have h1 := hpos' p hp (hends p hp)
      have h2 := hpos' q hq (hends q hq)
      have h3 := hpos' r hr (hends r hr)
      simp only [e2, e3] at h3
      simp only [e1] at h1
      exact hcyc _ _ _ h1 h2 h3)
    (orient B) (fun x => by unfold orient; split_ifs <;> simp) es [] C
    (fun x hx => List.mem_map.2 ⟨x, hx, rfl⟩) (by simp) (by simpa [total] using hTot) hs
  rw [List.append_nil, hmat] at hf
  rcases hf with rfl | rfl
  · exact (isMutationFinite_of_mem_orbitSet hT ⟨i, 1, Or.inl rfl⟩).submatrix f
  · exact (isMutationFinite_of_mem_orbitSet hT
      (B := -entryMatrix n T i) ⟨i, 1, Or.inr rfl⟩).submatrix f

end Cluster.MutationClass
