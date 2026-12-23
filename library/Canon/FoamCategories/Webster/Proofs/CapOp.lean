import Canon.FoamCategories.Webster.Proofs.CapFrame

/-!
# How diagrams above a cap act below it

The box of a cap stands, for each triple `w` above it, in the gap before the red strand that
follows the cap. A dot or a crossing above the cap is then a diagram below it: the same one when
it is away from the gap, and a strand that slides across the box when it crosses that red strand.
These diagrams keep what is killed below the box.

## Main definitions

* `FloerLinks.Webster.Stendhal.gapPos`: the gap of the box.
* `FloerLinks.Webster.Stendhal.dotOp`, `FloerLinks.Webster.Stendhal.crossOp`: the diagrams
  below the cap of a dot and a
  crossing above it.

## Main statements

* `FloerLinks.Webster.Stendhal.dotOp_mul_mem`, `FloerLinks.Webster.Stendhal.crossOp_mul_mem`:
  they keep what is killed.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}

/-- The position of the red strand number `j` of a list of strands, or its length if there is
none. -/
def gapPos : ℕ → List (Option I) → ℕ
  | _, [] => 0
  | 0, none :: _ => 0
  | c + 1, none :: L => gapPos c L + 1
  | c, some _ :: L => gapPos c L + 1

/-- The gap is a position. -/
lemma gapPos_le : ∀ (c : ℕ) (L : List (Option I)), gapPos c L ≤ L.length
  | _, [] => by simp [gapPos]
  | 0, none :: _ => by simp [gapPos]
  | c + 1, none :: L => by simpa [gapPos] using gapPos_le c L
  | c, some _ :: L => by simpa [gapPos] using gapPos_le c L

/-- The gap is followed by a red strand or by none. -/
lemma gapPos_cases : ∀ (c : ℕ) (L : List (Option I)),
    gapPos c L = L.length ∨ L[gapPos c L]? = some none
  | _, [] => .inl rfl
  | 0, none :: _ => .inr (by simp [gapPos])
  | c + 1, none :: L => by simpa [gapPos] using gapPos_cases c L
  | c, some _ :: L => by simpa [gapPos] using gapPos_cases c L

/-- The number of red strands on the left of the gap. -/
lemma redCount_take_gapPos : ∀ (c : ℕ) (L : List (Option I)), c ≤ redCount L →
    redCount (L.take (gapPos c L)) = c
  | 0, [], _ => rfl
  | c + 1, [], h => by simp at h
  | 0, none :: _, _ => rfl
  | c + 1, none :: L, h => by simpa [gapPos] using redCount_take_gapPos c L (by simpa using h)
  | c, some _ :: L, h => by simpa [gapPos] using redCount_take_gapPos c L (by simpa using h)

/-- The gap is determined by these properties. -/
lemma gapPos_eq_of : ∀ {c p : ℕ} {L : List (Option I)}, p ≤ L.length →
    redCount (L.take p) = c → (p = L.length ∨ L[p]? = some none) → gapPos c L = p
  | c, p, [], h, _, _ => by simpa [gapPos] using (Nat.le_zero.1 (by simpa using h)).symm
  | c, 0, some i :: L, _, _, h => by simp at h
  | c, 0, none :: L, _, hc, _ => by
    obtain rfl : c = 0 := by simpa using hc.symm
    simp [gapPos]
  | c, p + 1, none :: L, h, hc, h' => by
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨redCount (L.take p), by simpa using hc.symm⟩
    simpa [gapPos] using gapPos_eq_of (c := c) (p := p) (L := L) (by simpa using h)
      (by simpa using hc) (by simpa using h')
  | c, p + 1, some i :: L, h, hc, h' => by
    simpa [gapPos] using gapPos_eq_of (c := c) (p := p) (L := L) (by simpa using h)
      (by simpa using hc) (by simpa using h')

/-- The box stands in a gap. -/
lemma isGap_gapPos (j : Fin (l + 1)) (w : Triple ν l) : w.IsGap j (gapPos j w.1) :=
  ⟨(gapPos_le _ _).trans_eq w.length_eq, redCount_take_gapPos _ _ (by
    rw [w.redCount_eq]; exact Nat.le_of_lt_succ j.isLt)⟩

/-- A crossing outside the strands exchanges nothing. -/
lemma swap_of_le {m : ℕ} {M : I →₀ ℕ} (u : Triple M m) {a : ℕ} (h : KLR.size M + m ≤ a + 1) :
    u.swap a = u := by
  have key : ∀ (L : List (Option I)) (a : ℕ), L.length ≤ a + 1 → KLR.swapAt L a = L := by
    intro L
    induction L with
    | nil => intro a _; cases a <;> rfl
    | cons o L ih =>
      intro a ha
      cases a with
      | zero => cases L with
        | nil => rfl
        | cons o' L => simp at ha
      | succ a => simp only [KLR.swapAt, ih a (by simpa using ha)]
  exact Triple.ext (key _ _ (by simpa using h))

/-- Swapping keeps the number of red strands on a side of the pair. -/
lemma redCount_take_swap (w : Triple ν l) {b p : ℕ} (h : b + 1 ≠ p) :
    redCount ((w.swap b).1.take p) = redCount (w.1.take p) := by
  rcases lt_or_ge (b + 1) (KLR.size ν + l) with hlt | hlt
  swap
  · rw [swap_of_le w hlt]
  obtain ⟨l₁, l₂, o, o', hw, rfl⟩ := w.exists_split₂ hlt
  rw [Triple.swap_val_append hw rfl, hw]
  rcases le_or_gt p l₁.length with hp | hp
  · rw [List.take_append_of_le_length hp, List.take_append_of_le_length hp]
  · obtain ⟨d, rfl⟩ : ∃ d, p = l₁.length + (d + 2) := ⟨p - l₁.length - 2, by omega⟩
    simp only [List.take_length_add_append, List.take_succ_cons, redCount_append]
    cases o <;> cases o' <;> simp

/-- A crossing away from the gap keeps it. -/
lemma gapPos_swap (w : Triple ν l) {b : ℕ} (h : b + 1 ≠ gapPos j w.1) (h' : b ≠ gapPos j w.1) :
    gapPos j (w.swap b).1 = gapPos j w.1 := by
  refine gapPos_eq_of (by simpa using (gapPos_le (j : ℕ) w.1)) ?_ ?_
  · rw [redCount_take_swap w h]
    exact (isGap_gapPos j w).2
  · rcases gapPos_cases (j : ℕ) w.1 with hc | hc
    · exact .inl (by simpa using hc)
    · exact .inr (by rw [Triple.swap, KLR.swapAt_getElem? _ h'.symm h.symm, hc])

/-- A black strand that crosses the red strand of the gap from its right moves the gap by one. -/
lemma gapPos_swap_self {w : Triple ν l} {i : I} (h : w.1[gapPos j w.1 + 1]? = some (some i)) :
    gapPos j (w.swap (gapPos j w.1)).1 = gapPos j w.1 + 1 := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ (by simpa using hlt)
  have hc := (gapPos_cases (j : ℕ) w.1).resolve_left (by omega)
  have hr := (isGap_gapPos j w).2
  have ha' := ha
  rw [hw] at hc hr ha'
  rw [ha'] at hc hr
  obtain rfl : o = none := by simpa using hc
  obtain rfl : o' = some i := by rw [hw, ha'] at h; simpa using h
  refine gapPos_eq_of (by simpa using hlt.le) ?_ (.inr ?_) <;>
    rw [Triple.swap_val_append hw ha, ha]
  · simpa [List.take_length_add_append, redCount_append] using hr
  · simp

/-- A black strand that crosses the red strand of the gap from its left moves the gap by one. -/
lemma gapPos_swap_pred {w : Triple ν l} {b : ℕ} {i : I} (hb : b + 1 = gapPos j w.1)
    (h : w.1[b]? = some (some i)) (hlt : b + 1 < KLR.size ν + l) :
    gapPos j (w.swap b).1 = b := by
  obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ hlt
  have hc := (gapPos_cases (j : ℕ) w.1).resolve_left (by simp; omega)
  have hr := (isGap_gapPos j w).2
  rw [← hb, hw, ha] at hc hr
  obtain rfl : o = some i := by simpa [hw, ha] using h
  obtain rfl : o' = none := by simpa using hc
  refine gapPos_eq_of (by simp; omega) ?_ (.inr ?_) <;>
    rw [Triple.swap_val_append hw ha, ha]
  · simpa [List.take_length_add_append, redCount_append] using hr
  · simp

variable (P Λ g) in
/-- The diagram below the cap of a dot above it. -/
def dotOp (j : Fin (l + 1)) (b : ℕ) (w : Triple ν l) : StendhalAlgebra P Λ (ν + g) :=
  if b < gapPos j w.1 then x P Λ (ν + g) b else x P Λ (ν + g) (b + (KLR.size g + 2))

variable (P Λ g) in
/-- The diagram below the cap of a crossing above it, for units `s` of the colours. -/
def crossOp (j : Fin (l + 1)) (s : I → kˣ) (b : ℕ) (w : Triple ν l) :
    StendhalAlgebra P Λ (ν + g) :=
  if b + 1 < gapPos j w.1 then tau P Λ (ν + g) b
  else if gapPos j w.1 < b then tau P Λ (ν + g) (b + (KLR.size g + 2))
  else if b = gapPos j w.1 then
    match w.1[b + 1]? with
    | some (some i) => ((s i)⁻¹ : kˣ).val • slide P Λ (ν + g) b (KLR.size g + 2 + 1)
    | _ => 0
  else
    match w.1[b]? with
    | some (some _) => slideBack P Λ (ν + g) b (KLR.size g + 2 + 1)
    | _ => 0

variable (P Λ) in
/-- What is killed below the cap in the frame of `w`. -/
def capKilled (R : Set (StendhalAlgebra P (boxLabels Λ j) g)) (w : Triple ν l) :
    Submodule k (StendhalAlgebra P Λ (ν + g)) :=
  frameKilled P Λ R (isGap_gapPos j w)

variable {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w w' : Triple ν l} {b p : ℕ}
  {y : StendhalAlgebra P Λ (ν + g)}

/-- A frame at the gap of `w`. -/
lemma capKilled_eq (h : w.IsGap j p) (hp : gapPos j w.1 = p) :
    capKilled P Λ R w = frameKilled P Λ R h := by
  subst hp
  rfl

/-- An inserted box does not see a crossing on its left. -/
lemma swap_insertBox_left (w : Triple ν l) (z : Triple g 2) (hb : b + 1 < p)
    (hp : p ≤ KLR.size ν + l) : (insertBox w p z).swap b = insertBox (w.swap b) p z := by
  obtain ⟨l₁, l₂, o, o', hw, rfl⟩ := w.exists_split₂ (a := b) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, p = l₁.length + (d + 2) := ⟨p - l₁.length - 2, by omega⟩
  refine Triple.ext ?_
  rw [insertBox_val, Triple.swap_val_append hw rfl,
    Triple.swap_val_append (l₁ := l₁) (l₂ := l₂.take d ++ z.1 ++ l₂.drop d) (p := o) (q := o')
      (by simp [hw, List.take_length_add_append, List.drop_append]) rfl]
  simp [List.take_length_add_append, List.drop_append]

/-- An inserted box moves a crossing on its right by its size. -/
lemma swap_insertBox_right (w : Triple ν l) (z : Triple g 2) (hb : p ≤ b) :
    (insertBox w p z).swap (b + (KLR.size g + 2)) = insertBox (w.swap b) p z := by
  rcases lt_or_ge (b + 1) (KLR.size ν + l) with hlt | hlt
  swap
  · rw [swap_of_le _ (by rw [KLR.size_add]; omega), swap_of_le _ hlt]
  obtain ⟨l₁, l₂, o, o', hw, rfl⟩ := w.exists_split₂ hlt
  refine Triple.ext ?_
  rw [insertBox_val, Triple.swap_val_append hw rfl,
    Triple.swap_val_append (l₁ := l₁.take p ++ z.1 ++ l₁.drop p) (l₂ := l₂) (p := o) (q := o')
      (by simp [hw, List.take_append_of_le_length hb, List.drop_append_of_le_length hb])
      (by simp; omega)]
  simp [List.take_append_of_le_length hb, List.drop_append_of_le_length hb]

/-- A dot away from the box keeps what is killed below it. -/
lemma x_mul_mem_frameKilled (h : w.IsGap j p) {a : ℕ}
    (ha : a < p ∨ p + (KLR.size g + 2) ≤ a) (hy : y ∈ frameKilled P Λ R h) :
    x P Λ (ν + g) a * y ∈ frameKilled P Λ R h :=
  mul_mem_frameKilled_of_placed (fun _ hz =>
    mul_mem_placedKilled (fun z => by rw [idem_frame, StendhalAlgebra.x_mul_e])
      (fun c _ => StendhalAlgebra.x_mul_x P Λ a _)
      (fun c hc => (StendhalAlgebra.tau_mul_x P Λ (a := p + c) (b := a) (by omega)
        (by omega)).symm) hz) hy

/-- A crossing on the left of the box keeps what is killed below it. -/
lemma tau_mul_mem_frameKilled_left (h : w.IsGap j p) (h' : (w.swap b).IsGap j p)
    (hb : b + 1 < p) (hy : y ∈ frameKilled P Λ R h) :
    tau P Λ (ν + g) b * y ∈ frameKilled P Λ R h' :=
  mul_mem_frameKilled_of_placed (fun _ hz =>
    mul_mem_placedKilled (fun z => by
        rw [idem_frame, idem_frame, StendhalAlgebra.tau_mul_e, swap_insertBox_left w z hb h.1])
      (fun c _ => StendhalAlgebra.tau_mul_x P Λ (a := b) (b := p + c) (by omega) (by omega))
      (fun c _ => StendhalAlgebra.tau_mul_tau P Λ (a := b) (b := p + c) (by omega)) hz) hy

/-- A crossing on the right of the box keeps what is killed below it. -/
lemma tau_mul_mem_frameKilled_right (h : w.IsGap j p) (h' : (w.swap b).IsGap j p)
    (hb : p ≤ b) (hy : y ∈ frameKilled P Λ R h) :
    tau P Λ (ν + g) (b + (KLR.size g + 2)) * y ∈ frameKilled P Λ R h' :=
  mul_mem_frameKilled_of_placed (fun _ hz =>
    mul_mem_placedKilled (fun z => by
        rw [idem_frame, idem_frame, StendhalAlgebra.tau_mul_e, swap_insertBox_right w z hb])
      (fun c hc => StendhalAlgebra.tau_mul_x P Λ (a := b + (KLR.size g + 2)) (b := p + c)
        (by omega) (by omega))
      (fun c hc => (StendhalAlgebra.tau_mul_tau P Λ (a := p + c) (b := b + (KLR.size g + 2))
        (by omega)).symm) hz) hy

/-- A swap keeps a gap that it does not straddle. -/
lemma _root_.Canon.Stendhal.Triple.IsGap.swap (h : w.IsGap j p) (hb : b + 1 ≠ p) : (w.swap b).IsGap j p :=
  ⟨h.1, (redCount_take_swap w hb).trans h.2⟩

/-- The dot below the cap keeps what is killed. -/
theorem dotOp_mul_mem (b : ℕ) (hy : y ∈ capKilled P Λ R w) :
    dotOp P Λ g j b w * y ∈ capKilled P Λ R w := by
  unfold dotOp
  split_ifs with hb
  · exact x_mul_mem_frameKilled _ (.inl hb) hy
  · exact x_mul_mem_frameKilled _ (.inr (by omega)) hy

/-- The crossing below the cap keeps what is killed. -/
theorem crossOp_mul_mem (hR : HasBlackEdges R) (s : I → kˣ) (b : ℕ)
    (hy : y ∈ capKilled P Λ R w) :
    crossOp P Λ g j s b w * y ∈ capKilled P Λ R (w.swap b) := by
  have hg := isGap_gapPos j w
  unfold crossOp
  split_ifs with h1 h2 h3
  · rw [capKilled_eq (hg.swap h1.ne) (gapPos_swap w h1.ne (by omega))]
    exact tau_mul_mem_frameKilled_left hg _ h1 hy
  · rw [capKilled_eq (hg.swap (by omega)) (gapPos_swap w (by omega) (by omega))]
    exact tau_mul_mem_frameKilled_right hg _ h2.le hy
  · subst h3
    split
    next o i hi =>
      have hq : gapPos j (w.swap (gapPos j w.1)).1 = gapPos j w.1 + 1 := gapPos_swap_self hi
      have hg' : (w.swap (gapPos j w.1)).IsGap j (gapPos j w.1 + 1) :=
        hq ▸ isGap_gapPos j (w.swap (gapPos j w.1))
      have hblack : (w.swap (gapPos j w.1)).1[gapPos j w.1]? = some (some i) := by
        rcases KLR.swapAt_getElem?_self w.1 (gapPos j w.1) with ⟨he, -⟩ | ⟨-, he⟩
        · rw [Triple.swap, he, hi]
        · simp [hi] at he
      rw [smul_mul_assoc, capKilled_eq hg' hq]
      refine Submodule.smul_mem _ _ ?_
      rw [slide, mul_assoc]
      exact slide_mul_mem_frameKilled hR (hg.swap (by omega)) hg' hblack
        (tau_mul_mem_frameKilled_right hg _ le_rfl hy)
    next => simp
  · obtain h4 : b + 1 = gapPos j w.1 := by omega
    split
    next o i hi =>
      rcases lt_or_ge (b + 1) (KLR.size ν + l) with hlt | hlt
      swap
      · rw [slideBack, StendhalAlgebra.tau_out P Λ (by rw [KLR.size_add]; omega), zero_mul,
          zero_mul]
        exact zero_mem _
      have hq : gapPos j (w.swap b).1 = b := gapPos_swap_pred h4 hi hlt
      have hg' : w.IsGap j (b + 1) := h4 ▸ hg
      have hg'' : w.IsGap j b := ⟨by omega, by
        have := hg'.2
        obtain ⟨hb', hv⟩ := List.getElem?_eq_some_iff.1 hi
        rw [List.take_succ_eq_append_getElem hb', hv, redCount_append] at this
        simpa using this⟩
      rw [capKilled_eq (hg''.swap (by omega)) hq, slideBack, mul_assoc]
      refine tau_mul_mem_frameKilled_right hg'' _ le_rfl ?_
      refine slideBack_mul_mem_frameKilled hR hg'' hg' hi ?_
      rwa [← capKilled_eq hg' h4.symm]
    next => simp

end FloerLinks.Webster.Stendhal

end
