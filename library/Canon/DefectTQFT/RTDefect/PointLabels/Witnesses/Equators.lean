/-
The equators of one drawn sphere.
-/
import Canon.DefectTQFT.RTDefect.PointLabels
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Halves
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique

/-!
# The equators of a drawn sphere

Two equators of one drawn sphere run through the same punctures in the same order.  So they can only
differ between the first punctures of the two rows.  There the strand along a piece of wall is the
same behind the equator and in front of it.

## Main results

* `DefectTQFT.RTDefect.eq_zero_or_lt_back_iff`: the sides of the pieces of walls.
* `DefectTQFT.RTDefect.alongWall_eq_of_isEquator`: strands do not depend on the equator.
* `DefectTQFT.RTDefect.exists_label_of_isEquator`: the labels do not.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Strands

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- A strand that is joined to the first object of a row passes no object. -/
theorem passAlong_first {A : B} (behind behind' : Bool) : ∀ {n : ℕ} (X : Fin n → B) {p : Fin n},
    p.1 = 0 → ∀ a : A ⊗ X p ⟶ X p, passAlong behind X p a = passAlong behind' X p a
  | _ + 1, _, 0, _, _ => rfl

/-- The strand along a piece is the same behind a morphism and in front of it if the piece lies
between the first objects of the two rows. -/
theorem alongWall_congr (θ : 𝟭 B ≅ 𝟭 B) {r : Bool → ℕ} {X : ∀ b, Fin (r b) → B} {A : B}
    {s : 𝟙_ B ⟶ A ⊗ A} {back back' m n : ℕ} {b c : Bool} {i : Fin (r b)} {j : Fin (r c)}
    (h : i.1 = 0 ∧ j.1 = 0 ∨ (m < back ↔ m < back')) (a : A ⊗ X b i ⟶ X b i)
    (a' : A ⊗ X c j ⟶ X c j) :
    alongWall θ s back m n b c i j a a' = alongWall θ s back' m n b c i j a a' := by
  rcases h with ⟨hi, hj⟩ | h
  · have e : rowTurn θ (decide (m < back)) i j m n A = rowTurn θ (decide (m < back')) i j m n A := by
      simp [rowTurn, hi, hj]
    have h {b : Bool} {p : Fin (r b)} (hp : p.1 = 0) (a : A ⊗ X b p ⟶ X b p) :=
      passAlong_first (decide (m < back)) (decide (m < back')) (X b) hp a
    funext f
    cases b <;> cases c <;> simp only [alongWall, e, h hi, h hj]
  · unfold alongWall
    rw [decide_eq_decide.2 h]

end Strands

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right left' right' : ℕ} {back back' : ∀ b, Fin (d.marks b).length → ℕ}

/-- A surface with a given equator. -/
abbrev IsEquator.equatorialSphere (h : IsEquator d left right back) : EquatorialSphere P E where
  toSphereDrawing := d
  left := left
  right := right
  left_ne_right := h.1
  label_ends := h.2.1
  chain_circle := h.2.2.1
  next b i behind :=
    if behind then (d.around b i).take (back b i) else (d.around b i).drop (back b i)
  next_append _ _ := List.take_append_drop _ _
  isAround := h.2.2.2

/-- At all punctures but the first ones in the two rows the same walls are behind every equator. -/
theorem lt_back_iff (h : IsEquator d left right back) (h' : IsEquator d left' right' back')
    {b : Bool} {i : Fin (d.marks b).length} (hi : i.1 ≠ 0) {m : ℕ}
    (hm : m < (d.around b i).length) : m < back b i ↔ m < back' b i := by
  obtain ⟨l, hl, ha⟩ := h.2.2.2 b i
  obtain ⟨l', hl', ha'⟩ := h'.2.2.2 b i
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain rfl : l = l' := by
    rw [(eq_of_infix h.equatorialSphere hl).1, (eq_of_infix h'.equatorialSphere hl').1]
    simp [hj]
  have hn : l ∉ d.around b i := by
    obtain ⟨-, star, hs, hs', -⟩ := ha
    have := (hs'.sublist hs)
    rw [← List.take_append_drop (back b i) (d.around b i), List.mem_append]
    simp only [List.cons_append, List.nodup_cons, List.nodup_append] at this
    rintro (h | h)
    · exact this.2.2.2 _ h _ List.mem_cons_self rfl
    · exact this.2.2.1.1 h
  have hm' (n u : ℕ) : u ∈ (d.around b i).take n ++ l :: (d.around b i).drop n ↔
      u = l ∨ u ∈ d.around b i := by
    conv_rhs => rw [← List.take_append_drop n (d.around b i)]
    simp only [List.mem_append, List.mem_cons]
    tauto
  have e := eq_of_isAround (isDefectSphere_sphere h.equatorialSphere).1 ha ha' fun u =>
    (hm' _ u).trans (hm' _ u).symm
  have := congrArg List.length ((List.append_cons_inj_of_notMem
    (fun h => hn (List.mem_of_mem_take h)) fun h => hn (List.mem_of_mem_drop h)).1 e).1
  simp only [List.length_take] at this
  omega

variable {b c : Bool} {i : Fin (d.marks b).length} {j : Fin (d.marks c).length} {l : List ℕ}
  {m n u t : ℕ}

/-- Both ends of a piece of a wall are on the same side of an equator. -/
theorem lt_back_iff_of_isPiece (h : IsEquator d left right back)
    (hu : (d.around b i)[m]? = some u) (ht : (d.around c j)[n]? = some t)
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [(d.marks b)[i], u] <+: l)
    (hq : [(d.marks c)[j], t] <+: l.reverse) : m < back b i ↔ n < back c j := by
  have key {b : Bool} {i : Fin (d.marks b).length} {m u : ℕ} (hu : (d.around b i)[m]? = some u) :
      u ∈ h.equatorialSphere.next b i (decide (m < back b i)) := by
    by_cases hm : m < back b i
    · simp only [hm, decide_true, ↓reduceIte]
      exact List.mem_of_getElem? ((List.getElem?_take_of_lt hm).trans hu)
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_of_getElem? (i := m - back b i) (List.getElem?_drop.trans ?_)
      rwa [Nat.add_sub_cancel' (not_lt.1 hm)]
  exact decide_eq_decide.1 (behind_eq_of_isPiece h.equatorialSphere hl hp hq (key hu) (key ht))

/-- So pieces of walls are on the same side of all equators, unless they lie between the first
punctures of the two rows. -/
theorem eq_zero_or_lt_back_iff (h : IsEquator d left right back)
    (h' : IsEquator d left' right' back') (hu : (d.around b i)[m]? = some u)
    (ht : (d.around c j)[n]? = some t) (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hp : [(d.marks b)[i], u] <+: l) (hq : [(d.marks c)[j], t] <+: l.reverse) :
    i.1 = 0 ∧ j.1 = 0 ∨ (m < back b i ↔ m < back' b i) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  by_cases hi : i.1 = 0
  · exact (lt_back_iff_of_isPiece h hu ht hl hp hq).trans ((lt_back_iff h h'
      (fun hj => hn ⟨hi, hj⟩) (List.getElem?_eq_some_iff.1 ht).1).trans
        (lt_back_iff_of_isPiece h' hu ht hl hp hq).symm)
  · exact lt_back_iff h h' hi (List.getElem?_eq_some_iff.1 hu).1

/-- The strand along a piece of a wall does not depend on the equator. -/
theorem alongWall_eq_of_isEquator (h : IsEquator d left right back)
    (h' : IsEquator d left' right' back') (hu : (d.around b i)[m]? = some u)
    (ht : (d.around c j)[n]? = some t) (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hp : [(d.marks b)[i], u] <+: l) (hq : [(d.marks c)[j], t] <+: l.reverse)
    {A : (regionProduct E d.regions).carrier} (s : 𝟙_ _ ⟶ A ⊗ A)
    (a : A ⊗ (d.strand b i).obj ⟶ (d.strand b i).obj)
    (a' : A ⊗ (d.strand c j).obj ⟶ (d.strand c j).obj) :
    alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist s (back b i) m
        n b c i j a a' =
      alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist s
        (back' b i) m n b c i j a a' :=
  alongWall_congr (X := fun b i => (d.strand b i).obj) _
    (eq_zero_or_lt_back_iff h h' hu ht hl hp hq) a a'

/-- A label for one equator is one for every equator. -/
theorem exists_label_of_isEquator (h : IsEquator d left right back)
    (h' : IsEquator d left' right' back') (x : PointLabel h) :
    ∃ y : PointLabel h', y.hom = x.hom := by
  obtain ⟨f, ps, hf, hp⟩ := x
  refine ⟨⟨f, ps, hf, fun p => (hp p).trans ⟨?_, ?_⟩⟩, rfl⟩
  · rintro ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', h₁, h₂, h₃, h₄, h₅, h₆, h₇, e⟩
    exact ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      e.trans (alongWall_eq_of_isEquator h h' h₁ h₂ h₅ h₆ h₇ _ _ _)⟩
  · rintro ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', h₁, h₂, h₃, h₄, h₅, h₆, h₇, e⟩
    exact ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      e.trans (alongWall_eq_of_isEquator h' h h₁ h₂ h₅ h₆ h₇ _ _ _)⟩

end DefectTQFT.RTDefect

end
