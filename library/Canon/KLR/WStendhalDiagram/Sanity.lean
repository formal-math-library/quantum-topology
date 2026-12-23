import Canon.KLR.WStendhalDiagram
import Canon.Lemmas.KLR.WStendhalDiagram
import Canon.Lemmas.KLR.WStendhalExamples
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Tests for `w`-Stendhal diagrams

One crossing of two red strands is a diagram of the transposition and a double crossing is not
a diagram of the identity; three red strands fix the sense in which `w` is read. A red crossing
has no black strand between its two strands. For `w = 1` the `w`-Stendhal diagrams are the
Stendhal diagrams. A red crossing exchanges its height with every piece on other strands, while a
black strand does not pass the crossing point of two red strands, nor are the two reduced crossings
of three red strands isotopic. A red strand keeps its label.
-/

namespace KLR.WStendhalDiagramSanity

open KLRAlgebra (lo hi)
open WStendhalDiagram WStendhalExamples

universe u

variable {I : Type u}

/-! ### The permutation and reducedness -/

theorem isStack_redCross {l : ℕ} (lam : Fin l → I → ℕ) (m : Fin (l - 1)) :
    IsStack [redCross m (bare lam)] (bare lam) (bare lam) :=
  ⟨rfl, rfl, rfl⟩

theorem isReducedFor_redCross (lam : Fin 2 → I → ℕ) :
    IsReducedFor (Equiv.swap 0 1) [redCross (0 : Fin 1) (bare lam)] :=
  ⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩

/-- An example: the red crossing of two strands. -/
example (lam : Fin 2 → I → ℕ) : WStendhalDiagram lam (Equiv.swap 0 1) (ν := 0)
    ((bare lam).relabel _) (bare lam) :=
  WStendhalDiagram.mk [redCross (0 : Fin 1) (bare lam)] (isStack_redCross lam 0)
    (isReducedFor_redCross lam)

/-- Two red strands do not cross twice. -/
theorem not_isReducedFor_double (lam : Fin 2 → I → ℕ) :
    ¬ IsReducedFor 1 [redCross (0 : Fin 1) (bare lam), redCross (0 : Fin 1) (bare lam)] :=
  fun h => absurd (show (2 : ℕ) = inversions (1 : Equiv.Perm (Fin 2)) from h.2) (by decide)

/-- The first strand at the top, crossing two others on its way down, ends in the last place. -/
theorem isReducedFor_cycle (lam : Fin 3 → I → ℕ) (w : Equiv.Perm (Fin 3))
    (h : IsReducedFor w [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)]) :
    w 0 = 2 ∧ w 1 = 0 ∧ w 2 = 1 := by
  have e : w = (redPerm [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)])⁻¹ := by
    rw [h.1, inv_inv]
  subst e
  exact ⟨by rfl, by rfl, by rfl⟩

theorem exists_isReducedFor_cycle (lam : Fin 3 → I → ℕ) :
    IsReducedFor (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)
      [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)] :=
  ⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩

/-- The longest permutation of three strands has three inversions, a transposition of neighbours
one, the identity none. -/
theorem inversions_values :
    inversions (Equiv.swap (0 : Fin 3) 2) = 3 ∧ inversions (Equiv.swap (0 : Fin 2) 1) = 1 ∧
      inversions (1 : Equiv.Perm (Fin 3)) = 0 := by
  decide

/-- The two reduced words of the longest permutation of three strands. -/
theorem isReducedFor_braid (lam : Fin 3 → I → ℕ) :
    IsReducedFor (Equiv.swap (0 : Fin 3) 2) [redCross (0 : Fin 2) (bare lam),
        redCross (1 : Fin 2) (bare lam), redCross (0 : Fin 2) (bare lam)] ∧
      IsReducedFor (Equiv.swap (0 : Fin 3) 2) [redCross (1 : Fin 2) (bare lam),
        redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)] :=
  ⟨⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩,
    ⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩⟩

/-- Two red strands with a black strand between them do not cross. -/
theorem not_isValid_redCross {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    {s : StendhalTriple lam ν} {m : Fin (l - 1)} (h : s.kappa (lo m) ≠ s.kappa (hi m)) :
    ¬ (redCross m s).IsValid :=
  h

/-! ### Isotopy -/

section General

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I} {w : Equiv.Perm (Fin l)}

/-- A dot and a red crossing exchange their heights. -/
theorem mk_redCross_dot {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (u v : List (Piece lam ν)) (m : Fin (l - 1)) (b : Fin (Multiset.card ν))
    (r : StendhalTriple lam ν) (h₁ h₂ h₃ h₄) :
    WStendhalDiagram.mk (w := w) (s := s) (t := t)
        (u ++ [redCross m r, Sum.inl (StendhalDiagram.dot b r)] ++ v) h₁ h₂ =
      WStendhalDiagram.mk (u ++ [Sum.inl (StendhalDiagram.dot b r), redCross m r] ++ v) h₃ h₄ :=
  Quot.sound ⟨u, v, _, _, Or.inr (Or.inl ⟨m, b, r, rfl, rfl⟩), rfl, rfl⟩

/-- A crossing of black strands and a red crossing exchange their heights. -/
theorem mk_redCross_cross {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (u v : List (Piece lam ν)) (m : Fin (l - 1)) (a : Fin (Multiset.card ν - 1))
    (r : StendhalTriple lam ν) (h₁ h₂ h₃ h₄) :
    WStendhalDiagram.mk (w := w) (s := s) (t := t)
        (u ++ [redCross m (r.swap a), Sum.inl (StendhalDiagram.cross a r)] ++ v) h₁ h₂ =
      WStendhalDiagram.mk (u ++ [Sum.inl (StendhalDiagram.cross a r), redCross m r] ++ v) h₃ h₄ :=
  Quot.sound ⟨u, v, _, _, Or.inr (Or.inr (Or.inl ⟨m, a, r, rfl, rfl⟩)), rfl, rfl⟩

/-- So do a red crossing and the crossing of another red strand with a black strand, towards the
left of the red strand. -/
theorem mk_redCross_left {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (u v : List (Piece lam ν)) {m : Fin (l - 1)} {m' : Fin l} (hlo : m' ≠ lo m) (hhi : m' ≠ hi m)
    (r r' : StendhalTriple lam ν) (h₁ h₂ h₃ h₄) :
    WStendhalDiagram.mk (w := w) (s := s) (t := t)
        (u ++ [redCross m r', Sum.inl (StendhalDiagram.left m' r r')] ++ v) h₁ h₂ =
      WStendhalDiagram.mk (u ++ [Sum.inl (StendhalDiagram.left m' r r'), redCross m r] ++ v)
        h₃ h₄ :=
  Quot.sound ⟨u, v, _, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', r, r', hlo, hhi, rfl, rfl⟩))),
    rfl, rfl⟩

/-- And towards its right. -/
theorem mk_redCross_right {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (u v : List (Piece lam ν)) {m : Fin (l - 1)} {m' : Fin l} (hlo : m' ≠ lo m) (hhi : m' ≠ hi m)
    (r r' : StendhalTriple lam ν) (h₁ h₂ h₃ h₄) :
    WStendhalDiagram.mk (w := w) (s := s) (t := t)
        (u ++ [redCross m r, Sum.inl (StendhalDiagram.right m' r r')] ++ v) h₁ h₂ =
      WStendhalDiagram.mk (u ++ [Sum.inl (StendhalDiagram.right m' r r'), redCross m r'] ++ v)
        h₃ h₄ :=
  Quot.sound ⟨u, v, _, _,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', r, r', hlo, hhi, rfl, rfl⟩)))), rfl, rfl⟩

/-- So do two red crossings of four different red strands. -/
theorem mk_redCross_redCross {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (u v : List (Piece lam ν)) {m m' : Fin (l - 1)} (hne : m ≠ m') (hlo : hi m ≠ lo m')
    (hhi : hi m' ≠ lo m) (r : StendhalTriple lam ν) (h₁ h₂ h₃ h₄) :
    WStendhalDiagram.mk (w := w) (s := s) (t := t) (u ++ [redCross m r, redCross m' r] ++ v) h₁ h₂ =
      WStendhalDiagram.mk (u ++ [redCross m' r, redCross m r] ++ v) h₃ h₄ :=
  Quot.sound ⟨u, v, _, _,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, m', r, hne, hlo, hhi, rfl, rfl⟩)))), rfl, rfl⟩

/-- A function of stacks that exchanges of heights keep is a function of diagrams. -/
theorem eq_of_mk_eq {X : Type*} (F : List (Piece lam ν) → X)
    {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (hF : ∀ D D' : List (Piece lam ν), IsStack D (s.relabel lam) t → Slide D D' → F D = F D')
    {D D' : List (Piece lam ν)} {h₁ h₂ h₃ h₄}
    (h : WStendhalDiagram.mk (w := w) (s := s) (t := t) D h₁ h₂ =
      WStendhalDiagram.mk D' h₃ h₄) : F D = F D' := by
  have key : ∀ x y : {D : List (Piece lam ν) //
      IsStack D (s.relabel lam) t ∧ IsReducedFor w D},
      Relation.EqvGen (fun a b => Slide a.1 b.1) x y → F x.1 = F y.1 := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact hF a.1 b.1 a.2.1 hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact key ⟨D, h₁, h₂⟩ ⟨D', h₃, h₄⟩ (Quot.eqvGen_exact h)

/-- The number of black strands on the left of a red crossing, summed over the red crossings. -/
def crossingPlace : List (Piece lam ν) → ℕ :=
  fun D => (D.map (Sum.elim (fun _ => 0) fun x => (x.2.kappa (lo x.1) : ℕ))).sum

theorem isValid_of_isStack {D : List (Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : IsStack D a b) : ∀ x ∈ D, x.IsValid := by
  induction D generalizing b with
  | nil => simp
  | cons p D ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2.2 x hx

theorem crossingPlace_slide {D D' : List (Piece lam ν)} {a b : StendhalTriple lam ν}
    (hD : IsStack D a b) (h : Slide D D') : crossingPlace D = crossingPlace D' := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  have hv : ∀ x ∈ p, x.IsValid := fun x hx => isValid_of_isStack hD x (by simp [hx])
  have e : crossingPlace p = crossingPlace q := by
    rcases he with ⟨p', q', -, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
      ⟨m, m', s, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, t, h1, h2, rfl, rfl⟩ |
      ⟨m, m', s, -, -, -, rfl, rfl⟩
    · simp [crossingPlace, Function.comp_def]
    · simp [crossingPlace, redCross]
    · simp [crossingPlace, redCross]
    · have hs : s.Step m' t := hv (Sum.inl (StendhalDiagram.left m' s t)) (by simp)
      simp [crossingPlace, redCross, hs.2.2 _ (Ne.symm h1)]
    · have hs : s.Step m' t := hv (Sum.inl (StendhalDiagram.right m' s t)) (by simp)
      simp [crossingPlace, redCross, hs.2.2 _ (Ne.symm h1)]
    · simp [crossingPlace, redCross, add_comm]
  simp only [crossingPlace, List.map_append, List.sum_append] at e ⊢
  rw [e]

/-- A black strand does not pass the crossing point of two red strands by an isotopy. -/
theorem mk_slide_ne {m : Fin (l - 1)} {s u t : StendhalTriple lam ν}
    (hs : s.Step (hi m) u) (ht : u.Step (lo m) t) {s' : StendhalTriple (lam ∘ ⇑w⁻¹) ν}
    {h₁ h₂ h₃ h₄} :
    WStendhalDiagram.mk (w := w) (s := s') (t := t)
        [Sum.inl (StendhalDiagram.left (lo m) u t), Sum.inl (StendhalDiagram.left (hi m) s u),
          redCross m s] h₁ h₂ ≠
      WStendhalDiagram.mk [redCross m t, Sum.inl (StendhalDiagram.left (lo m) u t),
          Sum.inl (StendhalDiagram.left (hi m) s u)] h₃ h₄ := by
  intro h
  have e := eq_of_mk_eq crossingPlace (fun D D' hD hh => crossingPlace_slide hD hh) h
  have hne : lo m ≠ hi m := fun e => by simpa [lo, hi] using congrArg Fin.val e
  have h1 : u.kappa (lo m) = s.kappa (lo m) := hs.2.2 _ hne
  have h2 := ht.2.1
  simp [crossingPlace, redCross] at e
  rw [h1] at h2
  omega

/-- **The two reduced crossings of three red strands are not isotopic**: no isotopy moves a red
strand over the crossing of two others. -/
theorem mk_braid_ne {lam : Fin 3 → I → ℕ}
    {s : StendhalTriple (lam ∘ ⇑(Equiv.swap (0 : Fin 3) 2)⁻¹) 0} {h₁ h₂ h₃ h₄} :
    WStendhalDiagram.mk (w := Equiv.swap (0 : Fin 3) 2) (s := s) (t := bare lam)
        [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam),
          redCross (0 : Fin 2) (bare lam)] h₁ h₂ ≠
      WStendhalDiagram.mk [redCross (1 : Fin 2) (bare lam), redCross (0 : Fin 2) (bare lam),
          redCross (1 : Fin 2) (bare lam)] h₃ h₄ := by
  intro h
  let F : List (Piece lam (0 : Multiset I)) → ℕ :=
    fun D => (D.map (Sum.elim (fun _ => 0) fun x => (x.1 : ℕ))).sum
  have e := eq_of_mk_eq F (fun D D' _ hh => ?_) h
  · simp [F, redCross] at e
  · obtain ⟨u, v, p, q, he, rfl, rfl⟩ := hh
    have e : F p = F q := by
      rcases he with ⟨p', q', -, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
        ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, t, -, -, rfl, rfl⟩ |
        ⟨m, m', s, -, -, -, rfl, rfl⟩
      all_goals simp [F, redCross, Function.comp_def, add_comm]
    simp only [F, List.map_append, List.sum_append] at e ⊢
    rw [e]

/-- The labels of the red strands of an arrangement, from the left. -/
def redLabels {lam : Fin l → I → ℕ} (_ : StendhalTriple lam ν) : Fin l → I → ℕ :=
  lam

/-- **A red strand keeps its label**: the strand in the place `m` at the top is the one in the place
`w m` at the bottom. -/
theorem redLabels_bottom {s t} (_ : WStendhalDiagram (ν := ν) lam w s t) (m : Fin l) :
    redLabels s (w m) = redLabels t m := by
  simp [redLabels]

/-! ### The identity permutation -/

/-- For `w = 1` there is no red crossing. -/
theorem eq_map_inl {D : List (Piece lam ν)} (h : IsReducedFor 1 D) :
    ∃ D' : List (StendhalDiagram.Piece lam ν), D = D'.map Sum.inl := by
  have h2 : (D.map Piece.redCount).sum = 0 := by
    rw [h.2]
    exact Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun x _ hx =>
      (lt_irrefl x.1) (hx.1.trans hx.2)
  clear h
  induction D with
  | nil => exact ⟨[], rfl⟩
  | cons p D ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h2
    obtain ⟨D', rfl⟩ := ih h2.2
    rcases p with p | p
    · exact ⟨p :: D', rfl⟩
    · exact absurd h2.1 Nat.one_ne_zero

theorem isStack_map_inl {D : List (StendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν} :
    IsStack (D.map Sum.inl) a b ↔ StendhalDiagram.IsStack D a b := by
  induction D generalizing b with
  | nil => rfl
  | cons p D ih => exact and_congr Iff.rfl (and_congr Iff.rfl ih)

theorem isReducedFor_map_inl (D : List (StendhalDiagram.Piece lam ν)) :
    IsReducedFor 1 (D.map Sum.inl) :=
  ⟨(redPerm_map_inl D).trans inv_one.symm, (sum_redCount_map_inl D).trans
    (Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun x _ hx =>
      (lt_irrefl x.1) (hx.1.trans hx.2)).symm⟩

variable (lam) in
/-- A Stendhal diagram as a diagram of the identity. -/
def ofStendhal (s : StendhalTriple (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) ν)
    (t : StendhalTriple lam ν) :
    StendhalDiagram lam (s.relabel lam) t → WStendhalDiagram lam 1 s t :=
  Quot.map (fun D => ⟨D.1.map Sum.inl, isStack_map_inl.2 D.2, isReducedFor_map_inl _⟩)
    fun a b ⟨u, v, p, q, he, h, h'⟩ => ⟨u.map Sum.inl, v.map Sum.inl, _, _,
      Or.inl ⟨p, q, he, rfl, rfl⟩, by simp [h], by simp [h']⟩

/-- The Stendhal pieces of a stack. -/
def stendhalPieces (D : List (Piece lam ν)) : List (StendhalDiagram.Piece lam ν) :=
  D.filterMap (Sum.elim some fun _ => none)

theorem stendhalPieces_map_inl (D : List (StendhalDiagram.Piece lam ν)) :
    stendhalPieces (D.map Sum.inl) = D := by
  simp [stendhalPieces, List.filterMap_map, Function.comp_def]

/-- For `w = 1` the diagrams are exactly the Stendhal diagrams. -/
theorem ofStendhal_bijective (s : StendhalTriple (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) ν)
    (t : StendhalTriple lam ν) : Function.Bijective (ofStendhal lam s t) := by
  have hst : ∀ D : {D : List (Piece lam ν) // IsStack D (s.relabel lam) t ∧ IsReducedFor 1 D},
      StendhalDiagram.IsStack (stendhalPieces D.1) (s.relabel lam) t := by
    rintro ⟨D, h1, h2⟩
    obtain ⟨D', rfl⟩ := eq_map_inl h2
    rw [stendhalPieces_map_inl]
    exact isStack_map_inl.1 h1
  let g : WStendhalDiagram lam 1 s t → StendhalDiagram lam (s.relabel lam) t :=
    Quot.map (fun D => ⟨stendhalPieces D.1, hst D⟩) fun a b ⟨u, v, p, q, he, h, h'⟩ => by
      refine ⟨stendhalPieces u, stendhalPieces v, stendhalPieces p, stendhalPieces q, ?_,
        by simp [stendhalPieces, h], by simp [stendhalPieces, h']⟩
      obtain ⟨D', hD'⟩ := eq_map_inl a.2.2
      rw [h] at hD'
      have no : ∀ x ∈ p, ∀ y, x ≠ Sum.inr y := by
        intro x hx y e
        have : x ∈ D'.map Sum.inl := hD' ▸ (by simp [hx])
        subst e
        simp at this
      rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, b, r, rfl, rfl⟩ | ⟨m, a', r, rfl, rfl⟩ |
        ⟨m, m', r, r', -, -, rfl, rfl⟩ | ⟨m, m', r, r', -, -, rfl, rfl⟩ |
        ⟨m, m', r, -, -, -, rfl, rfl⟩
      · rw [stendhalPieces_map_inl, stendhalPieces_map_inl]
        exact he
      all_goals exact absurd rfl (no _ List.mem_cons_self _)
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun D => ?_, fun D => ?_⟩
  · induction D using Quot.ind with
    | mk D => exact congrArg (Quot.mk _) (Subtype.ext (stendhalPieces_map_inl D.1))
  · induction D using Quot.ind with
    | mk D =>
      obtain ⟨D', hD'⟩ := eq_map_inl D.2.2
      exact congrArg (Quot.mk _) (Subtype.ext (by
        show (stendhalPieces D.1).map Sum.inl = D.1
        rw [hD', stendhalPieces_map_inl]))

end General

end KLR.WStendhalDiagramSanity
