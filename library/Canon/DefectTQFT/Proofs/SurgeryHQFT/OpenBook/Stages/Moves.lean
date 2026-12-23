/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Projection
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Lift
import Mathlib.Algebra.BigOperators.Fin

/-!
# Flips of ordered triangles and runs of flips

A triangle of a stage lists its corners in increasing order and says whether this order runs
clockwise; then it is rising.  A flip is given by the four corners of its quadrilateral in
increasing order, their places round it and the sign of its tetrahedron, so that the two triangles
before it and the two after it can be read off.  A run is a sequence of flips along a path of
centres, the triangles staying positive between two flips.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Ordered`, `anticlockwise`: ordered triangles.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip`: flips, their effect and their inverses.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Runs`: runs of flips along a path of centres.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.sum_circuit_apply`: a flip keeps the boundary.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Runs.append`: runs compose.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Runs.reverse`: a run at one time may be undone.
-/

open Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex Triangulates)

variable {V W : Type*} {N M n : ℕ}

/-- A triangle with its corners in increasing order, and whether that order runs clockwise. -/
abbrev Ordered (V : Type*) : Type _ := (Fin 3 → V) × Bool

/-- The renumbering of the corners of a triangle whose order runs clockwise or not. -/
def turnover (r : Bool) : Equiv.Perm (Fin 3) :=
  bif r then Equiv.swap 1 2 else 1

theorem turnover_turnover (r : Bool) (l : Fin 3) : turnover r (turnover r l) = l := by
  cases r <;> simp [turnover]

/-- The corners anticlockwise from the least one. -/
def anticlockwise (t : Ordered V) : Fin 3 → V :=
  t.1 ∘ turnover t.2

theorem anticlockwise_turnover (t : Ordered V) (l : Fin 3) :
    anticlockwise t (turnover t.2 l) = t.1 l :=
  congrArg t.1 (turnover_turnover t.2 l)

/-- An ordered triangle with the names of its corners changed. -/
def renameTri (g : V → W) (t : Ordered V) : Ordered W :=
  (g ∘ t.1, t.2)

theorem anticlockwise_renameTri (g : V → W) (t : Ordered V) :
    anticlockwise (renameTri g t) = g ∘ anticlockwise t :=
  rfl

/-- **A flip**: the places of its two triangles, the corners of the quadrilateral in increasing
order, their places round it and the sign of the tetrahedron. -/
structure Flip (V : Type*) (N : ℕ) where
  /-- The two triangles. -/
  pair : Bool → Fin N
  /-- The corners of the quadrilateral, increasing. -/
  vertex : Fin 4 → V
  /-- The places of the corners round the quadrilateral, the removed diagonal between `1` and
  `3`. -/
  order : Equiv.Perm (Fin 4)
  /-- The sign of the tetrahedron. -/
  positive : Bool

namespace Flip

/-- A triangle before the flip. -/
def lower (f : Flip V N) (b : Bool) : Ordered V :=
  (f.vertex ∘ (lowerFace f.order b).succAbove,
    !(f.positive == DualModel.isUpper (lowerFace f.order b)))

/-- A triangle after the flip. -/
def upper (f : Flip V N) (b : Bool) : Ordered V :=
  (f.vertex ∘ (upperFace f.order b).succAbove,
    f.positive == DualModel.isUpper (upperFace f.order b))

/-- The triangles after the flip. -/
def apply (f : Flip V N) (T : Fin N → Ordered V) : Fin N → Ordered V :=
  update (update T (f.pair false) (f.upper false)) (f.pair true) (f.upper true)

/-- The flip may be made. -/
structure Valid (f : Flip V N) (T : Fin N → Ordered V) : Prop where
  /-- The triangles are two. -/
  pair_ne : f.pair false ≠ f.pair true
  /-- The corners are four. -/
  injective : Injective f.vertex
  /-- The triangles are those before the flip. -/
  eq_lower : ∀ b, T (f.pair b) = f.lower b

theorem apply_pair {f : Flip V N} (hp : f.pair false ≠ f.pair true) (T : Fin N → Ordered V)
    (b : Bool) : f.apply T (f.pair b) = f.upper b := by
  cases b
  · rw [apply, update_of_ne hp, update_self]
  · rw [apply, update_self]

theorem apply_of_ne (f : Flip V N) (T : Fin N → Ordered V) {i : Fin N} (h : ∀ b, f.pair b ≠ i) :
    f.apply T i = T i := by
  rw [apply, update_of_ne (h true).symm, update_of_ne (h false).symm]

/-- The flip undone. -/
def back (f : Flip V N) : Flip V N where
  pair := f.pair
  vertex := f.vertex
  order := f.order * (Equiv.swap 0 1 * Equiv.swap 2 3)
  positive := !f.positive

theorem back_faces (f : Flip V N) (b : Bool) :
    lowerFace f.back.order b = upperFace f.order b ∧
      upperFace f.back.order b = lowerFace f.order b := by
  cases b <;> exact ⟨congrArg f.order (by decide), congrArg f.order (by decide)⟩

theorem lower_back (f : Flip V N) (b : Bool) : f.back.lower b = f.upper b := by
  rw [lower, upper, (f.back_faces b).1]
  simp only [back]
  cases f.positive <;> cases DualModel.isUpper (upperFace f.order b) <;> rfl

theorem upper_back (f : Flip V N) (b : Bool) : f.back.upper b = f.lower b := by
  rw [lower, upper, (f.back_faces b).2]
  simp only [back]
  cases f.positive <;> cases DualModel.isUpper (lowerFace f.order b) <;> rfl

theorem Valid.back {f : Flip V N} {T : Fin N → Ordered V} (h : f.Valid T) :
    f.back.Valid (f.apply T) :=
  ⟨h.pair_ne, h.injective, fun b => by
    rw [lower_back]; exact apply_pair h.pair_ne T b⟩

theorem back_apply {f : Flip V N} {T : Fin N → Ordered V} (h : f.Valid T) :
    f.back.apply (f.apply T) = T := by
  funext i
  by_cases hi : ∃ b, f.pair b = i
  · obtain ⟨b, rfl⟩ := hi
    rw [show f.pair b = f.back.pair b from rfl, apply_pair (show f.back.pair false ≠ _ from
      h.pair_ne), upper_back]
    exact (h.eq_lower b).symm
  · rw [not_exists] at hi
    rw [apply_of_ne _ _ (show ∀ b, f.back.pair b ≠ i from hi), apply_of_ne _ _ hi]

/-- A flip with other names and other places. -/
def map (g : V → W) (ι : Fin N → Fin M) (f : Flip V N) : Flip W M where
  pair b := ι (f.pair b)
  vertex := g ∘ f.vertex
  order := f.order
  positive := f.positive

theorem lower_map (g : V → W) (ι : Fin N → Fin M) (f : Flip V N) (b : Bool) :
    (f.map g ι).lower b = renameTri g (f.lower b) :=
  rfl

theorem upper_map (g : V → W) (ι : Fin N → Fin M) (f : Flip V N) (b : Bool) :
    (f.map g ι).upper b = renameTri g (f.upper b) :=
  rfl

variable {g : V → W} {ι : Fin N → Fin M} {f : Flip V N} {T : Fin N → Ordered V}
  {T' : Fin M → Ordered W}

theorem Valid.map (h : f.Valid T) (hg : Injective g) (hι : Injective ι)
    (hT : ∀ j, T' (ι j) = renameTri g (T j)) : (f.map g ι).Valid T' :=
  ⟨fun e => h.pair_ne (hι e), hg.comp h.injective, fun b => by
    rw [lower_map, ← h.eq_lower b]; exact hT _⟩

theorem apply_map (hp : f.pair false ≠ f.pair true) (hι : Injective ι)
    (hT : ∀ j, T' (ι j) = renameTri g (T j)) (j : Fin N) :
    (f.map g ι).apply T' (ι j) = renameTri g (f.apply T j) := by
  by_cases hj : ∃ b, f.pair b = j
  · obtain ⟨b, rfl⟩ := hj
    rw [apply_pair hp, ← upper_map g ι]
    exact apply_pair (fun e => hp (hι e)) _ b
  · rw [not_exists] at hj
    rw [apply_of_ne _ _ hj, apply_of_ne _ _ fun b e => hj b (hι e), hT]

theorem apply_map_of_notMem {i : Fin M} (hi : ∀ j, ι j ≠ i) : (f.map g ι).apply T' i = T' i :=
  apply_of_ne _ _ fun b => hi (f.pair b)

/-- The value of an antisymmetric function of pairs round a triangle. -/
def around {A : Type*} [AddCommGroup A] (F : V → V → A) (t : Fin 3 → V) : A :=
  F (t 0) (t 1) + F (t 1) (t 2) + F (t 2) (t 0)

/-- **A flip keeps the boundary** of its quadrilateral. -/
theorem sum_around {A : Type*} [AddCommGroup A] {F : V → V → A} (hF : ∀ u v, F v u = -F u v)
    (f : Flip V N) :
    ∑ b, around F (anticlockwise (f.lower b)) = ∑ b, around F (anticlockwise (f.upper b)) := by
  set G : Fin 4 → A := fun j =>
    bif DualModel.isUpper j then -around F (f.vertex ∘ j.succAbove)
      else around F (f.vertex ∘ j.succAbove) with hG
  have hacw : ∀ t : Ordered V,
      around F (anticlockwise t) = bif t.2 then -around F t.1 else around F t.1 := by
    rintro ⟨t, r⟩
    cases r
    · rfl
    · simp [around, anticlockwise, turnover, Equiv.swap_apply_def, hF (t 1) (t 2),
        hF (t 0) (t 2), hF (t 1) (t 0)]
      abel
  have hzero : G 0 + G 1 + G 2 + G 3 = 0 := by
    simp [hG, around, DualModel.isUpper, show (0 : Fin 4).succAbove 0 = 1 from rfl,
      show (0 : Fin 4).succAbove 1 = 2 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
      show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
      show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
      show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
      show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
      show (3 : Fin 4).succAbove 2 = 2 from rfl, hF (f.vertex 0) (f.vertex 2),
      hF (f.vertex 0) (f.vertex 3), hF (f.vertex 1) (f.vertex 3)]
    abel
  have hsum : G (f.order 0) + G (f.order 1) + G (f.order 2) + G (f.order 3) = 0 := by
    have := Equiv.sum_comp f.order G
    rw [Fin.sum_univ_four, Fin.sum_univ_four, hzero] at this
    exact this
  have hlo : ∀ j, (bif !(f.positive == DualModel.isUpper j) then -around F (f.vertex ∘ j.succAbove)
      else around F (f.vertex ∘ j.succAbove)) = bif f.positive then -G j else G j := fun j => by
    cases f.positive <;> cases h : DualModel.isUpper j <;> simp [hG, h]
  have hup : ∀ j, (bif f.positive == DualModel.isUpper j then -around F (f.vertex ∘ j.succAbove)
      else around F (f.vertex ∘ j.succAbove)) = bif f.positive then G j else -G j := fun j => by
    cases f.positive <;> cases h : DualModel.isUpper j <;> simp [hG, h]
  rw [← sub_eq_zero]
  simp only [hacw, lower, upper, hlo, hup, Fintype.sum_bool, lowerFace, upperFace, cond_true,
    cond_false]
  cases f.positive <;> simp only [cond_true, cond_false]
  · rw [← hsum]; abel
  · rw [← neg_eq_zero, ← hsum]; abel

/-- **A valid flip keeps the boundary.** -/
theorem sum_circuit_apply {A : Type*} [AddCommGroup A] {F : V → V → A}
    (hF : ∀ u v, F v u = -F u v) (h : f.Valid T) :
    ∑ i, around F (anticlockwise (f.apply T i)) = ∑ i, around F (anticlockwise (T i)) := by
  classical
  set S : Finset (Fin N) := Finset.univ.image f.pair
  have hinj : Injective f.pair := fun b b' e => by
    cases b <;> cases b' <;> first | rfl | exact absurd e h.pair_ne | exact absurd e.symm h.pair_ne
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S fun i =>
    around F (anticlockwise (T i))]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi => ?_)
  · rw [Finset.sum_image hinj.injOn, Finset.sum_image hinj.injOn]
    simp only [apply_pair h.pair_ne, h.eq_lower]
    exact (sum_around hF f).symm
  · rw [apply_of_ne f T fun b e => Finset.mem_compl.1 hi
      (Finset.mem_image.2 ⟨b, Finset.mem_univ b, e⟩)]

end Flip

/-- The triangles after a list of flips. -/
def after (T : Fin N → Ordered V) (l : List (Flip V N)) : Fin N → Ordered V :=
  l.foldl (fun T f => f.apply T) T

@[simp]
theorem after_nil (T : Fin N → Ordered V) : after T [] = T :=
  rfl

@[simp]
theorem after_cons (T : Fin N → Ordered V) (f : Flip V N) (l : List (Flip V N)) :
    after T (f :: l) = after (f.apply T) l :=
  rfl

theorem after_append (T : Fin N → Ordered V) (l l' : List (Flip V N)) :
    after T (l ++ l') = after (after T l) l' :=
  List.foldl_append ..

/-- The triangles of a table triangulate at the centres. -/
def IsStage (c : Fin n → ℂ) (T : Fin N → Ordered (Vertex n)) : Prop :=
  Triangulates c fun i => anticlockwise (T i)

/-- **A run**: flips made one after another along a path of centres, from the time `a` to the time
`b`, the triangles triangulating at every time between. -/
inductive Runs (c : ℝ → Fin n → ℂ) :
    ℝ → (Fin N → Ordered (Vertex n)) → List (Flip (Vertex n) N) → ℝ → Prop
  | rest {a b : ℝ} {T : Fin N → Ordered (Vertex n)} (hab : a ≤ b)
      (h : ∀ t ∈ Set.Icc a b, IsStage (c t) T) : Runs c a T [] b
  | flip {a b e : ℝ} {T : Fin N → Ordered (Vertex n)} {f : Flip (Vertex n) N}
      {l : List (Flip (Vertex n) N)} (hab : a ≤ b) (h : ∀ t ∈ Set.Icc a b, IsStage (c t) T)
      (hf : f.Valid T) (hl : Runs c b (f.apply T) l e) : Runs c a T (f :: l) e

namespace Runs

variable {c : ℝ → Fin n → ℂ} {a b e : ℝ} {T : Fin N → Ordered (Vertex n)}
  {l l' : List (Flip (Vertex n) N)}

theorem le (h : Runs c a T l b) : a ≤ b := by
  induction h with
  | rest hab _ => exact hab
  | flip hab _ _ _ ih => exact hab.trans ih

theorem isStage_first (h : Runs c a T l b) : IsStage (c a) T := by
  cases h with
  | rest hab h => exact h _ (Set.left_mem_Icc.2 hab)
  | flip hab h _ _ => exact h _ (Set.left_mem_Icc.2 hab)

theorem isStage_last (h : Runs c a T l b) : IsStage (c b) (after T l) := by
  induction h with
  | rest hab h => exact h _ (Set.right_mem_Icc.2 hab)
  | flip _ _ _ _ ih => exact ih

/-- **Runs compose.** -/
theorem append (h : Runs c a T l b) (h' : Runs c b (after T l) l' e) :
    Runs c a T (l ++ l') e := by
  induction h with
  | rest hab h =>
    rename_i a b T
    have union : ∀ {d}, (∀ t ∈ Set.Icc b d, IsStage (c t) T) →
        ∀ t ∈ Set.Icc a d, IsStage (c t) T := fun h'' t ht =>
      (le_total t b).elim (fun hle => h t ⟨ht.1, hle⟩) fun hge => h'' t ⟨hge, ht.2⟩
    cases h' with
    | rest hbe h' => exact .rest (hab.trans hbe) (union h')
    | flip hbd h' hf hl => exact .flip (hab.trans hbd) (union h') hf hl
  | flip hab h hf _ ih => exact .flip hab h hf (ih h')

/-- A flip at one time. -/
theorem single {f : Flip (Vertex n) N} (h : IsStage (c a) T) (hf : f.Valid T)
    (h' : IsStage (c a) (f.apply T)) : Runs c a T [f] a :=
  .flip le_rfl (fun _ ht => by rwa [le_antisymm ht.2 ht.1]) hf
    (.rest le_rfl fun _ ht => by rwa [le_antisymm ht.2 ht.1])

/-- **A run at one time may be undone.** -/
theorem reverse (h : Runs c a T l a) :
    Runs c a (after T l) (l.reverse.map Flip.back) a ∧
      after (after T l) (l.reverse.map Flip.back) = T := by
  induction l generalizing T with
  | nil => exact ⟨h, rfl⟩
  | cons f l ih =>
    cases h with
    | flip hab h hf hl =>
      rename_i x
      obtain rfl : x = a := le_antisymm hl.le hab
      obtain ⟨hr, hT⟩ := ih hl
      rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, after_cons]
      refine ⟨hr.append ?_, by rw [after_append, hT, after_cons, after_nil, Flip.back_apply hf]⟩
      rw [hT]
      refine single hl.isStage_first hf.back ?_
      rw [Flip.back_apply hf]
      exact h _ (Set.left_mem_Icc.2 le_rfl)

/-- A run along another path with other names. -/
theorem transform {c' : ℝ → Fin n → ℂ} {M : ℕ} {T' : Fin M → Ordered (Vertex n)}
    {g : Vertex n → Vertex n} {ι : Fin N → Fin M} {τ : ℝ → ℝ} (hτ : Monotone τ)
    (hg : Injective g) (hι : Bijective ι)
    (hc : ∀ t ∈ Set.Icc a b, ∀ (S : Fin N → Ordered (Vertex n))
      (S' : Fin M → Ordered (Vertex n)),
      (∀ j, S' (ι j) = renameTri g (S j)) → IsStage (c t) S → IsStage (c' (τ t)) S')
    (hmid : ∀ x y, x ≤ y → Set.Icc (τ x) (τ y) ⊆ τ '' Set.Icc x y)
    (hT : ∀ j, T' (ι j) = renameTri g (T j)) (h : Runs c a T l b) :
    Runs c' (τ a) T' (l.map (Flip.map g ι)) (τ b) := by
  induction h generalizing T' with
  | rest hab h =>
    refine .rest (hτ hab) fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := hmid _ _ hab ht
    exact hc u hu _ _ hT (h u hu)
  | flip hab h hf hl ih =>
    refine .flip (hτ hab) (fun t ht => ?_) (hf.map hg hι.1 hT)
      (ih (fun t ht => hc t ⟨hab.trans ht.1, ht.2⟩) (Flip.apply_map hf.pair_ne hι.1 hT))
    obtain ⟨u, hu, rfl⟩ := hmid _ _ hab ht
    exact hc u ⟨hu.1, hu.2.trans hl.le⟩ _ _ hT (h u hu)

/-- A run along a path with the same centres between its ends. -/
theorem congr {c' : ℝ → Fin n → ℂ} (hc : ∀ t ∈ Set.Icc a b, c t = c' t) (h : Runs c a T l b) :
    Runs c' a T l b := by
  induction h with
  | rest hab h => exact .rest hab fun t ht => hc t ht ▸ h t ht
  | flip hab h hf hl ih =>
    exact .flip hab (fun t ht => hc t ⟨ht.1, ht.2.trans hl.le⟩ ▸ h t ht) hf
      (ih fun t ht => hc t ⟨hab.trans ht.1, ht.2⟩)

/-- The depths of the flips of a run. -/
theorem exists_depth (h : Runs c a T l b) :
    ∃ s : ℕ → ℝ, s 0 = a ∧ s (l.length + 1) = b ∧ (∀ j ≤ l.length, s j ≤ s (j + 1)) ∧
      (∀ j ≤ l.length, ∀ t ∈ Set.Icc (s j) (s (j + 1)),
        IsStage (c t) (after T (l.take j))) ∧
      ∀ j (hj : j < l.length), (l[j]).Valid (after T (l.take j)) := by
  induction l generalizing a T with
  | nil =>
    cases h with | rest hab h =>
    refine ⟨fun j => if j = 0 then a else b, rfl, rfl, fun j hj => ?_, fun j hj => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩ <;> obtain rfl : j = 0 := Nat.le_zero.1 hj
    · exact hab
    · exact h
  | cons f l ih =>
    cases h with | flip hab h hf hl =>
    obtain ⟨s, h₀, h₁, hle, hst, hv⟩ := ih hl
    refine ⟨fun j => Nat.casesOn j a s, (rfl : a = a), h₁, fun j hj => ?_, fun j hj t ht => ?_,
      fun j hj => ?_⟩
    · cases j with
      | zero => exact hab.trans_eq h₀.symm
      | succ j => exact hle j (Nat.le_of_succ_le_succ hj)
    · cases j with
      | zero => exact h t ⟨ht.1, ht.2.trans_eq h₀⟩
      | succ j =>
        rw [List.take_succ_cons, after_cons]
        exact hst j (Nat.le_of_succ_le_succ hj) t ht
    · cases j with
      | zero => exact hf
      | succ j =>
        rw [List.take_succ_cons, after_cons]
        exact hv j (Nat.lt_of_succ_lt_succ hj)

end Runs

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
