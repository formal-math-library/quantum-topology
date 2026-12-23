/-
The types of rows without positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Values
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.Rotate

/-!
# The spherical and euclidean types

A row of at least three fractions with denominators at least two and no positive excess has, up to
moving integral parts into the band and a symmetry of the indices, one of eight shapes: the
dihedral `(2, 2, n)`, the polyhedral `(2, 3, 3)`, `(2, 3, 4)`, `(2, 3, 5)` and the euclidean
`(2, 3, 6)`, `(3, 3, 3)`, `(2, 4, 4)`, `(2, 2, 2, 2)`.

## Main definitions

* `Montesinos.IsSmallType`

## Main results

* `Montesinos.exists_smallType`
-/

noncomputable section

namespace Montesinos

/-- The normal forms of the rows without positive excess. -/
inductive IsSmallType : List ℚ → Prop
  /-- Type `(2, 2, n)`. -/
  | dihedral {n b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hbn : b < n) (hcop : b.Coprime n) :
      IsSmallType [1 / 2, 1 / 2, (b : ℚ) / n]
  /-- Type `(2, 3, 3)`. -/
  | tetrahedral {a b : ℕ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hab : a ≤ b) :
      IsSmallType [1 / 2, (a : ℚ) / 3, (b : ℚ) / 3]
  /-- Type `(2, 3, 4)`. -/
  | octahedral {a b : ℕ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 3) :
      IsSmallType [1 / 2, (a : ℚ) / 3, (b : ℚ) / 4]
  /-- Type `(2, 3, 5)`. -/
  | icosahedral {a b : ℕ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) :
      IsSmallType [1 / 2, (a : ℚ) / 3, (b : ℚ) / 5]
  /-- Type `(2, 3, 6)`. -/
  | hexagonal {a b : ℕ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 5) :
      IsSmallType [1 / 2, (a : ℚ) / 3, (b : ℚ) / 6]
  /-- Type `(3, 3, 3)`. -/
  | triangular {a b c : ℕ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
      (hab : a ≤ b) (hbc : b ≤ c) : IsSmallType [(a : ℚ) / 3, (b : ℚ) / 3, (c : ℚ) / 3]
  /-- Type `(2, 4, 4)`. -/
  | square {a b : ℕ} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) (hab : a ≤ b) :
      IsSmallType [1 / 2, (a : ℚ) / 4, (b : ℚ) / 4]
  /-- Type `(2, 2, 2, 2)`. -/
  | pillow : IsSmallType [1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- A fraction in the unit interval over its denominator. -/
theorem exists_eq_natCast_div {f : ℚ} (h0 : 0 < f) (h1 : f < 1) :
    ∃ m : ℕ, 0 < m ∧ m < f.den ∧ m.Coprime f.den ∧ f = (m : ℚ) / f.den := by
  have hn : 0 < f.num := Rat.num_pos.2 h0
  have hlt : f.num < f.den := by
    have h := h1
    rw [← Rat.num_div_den f, div_lt_one (by exact_mod_cast f.den_pos)] at h
    exact_mod_cast h
  refine ⟨f.num.natAbs, by omega, by omega, f.reduced, ?_⟩
  conv_lhs => rw [← Rat.num_div_den f]
  rw [show ((f.num.natAbs : ℕ) : ℚ) = ((f.num.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm,
    Int.natAbs_of_nonneg hn.le]

/-- Three entries can be put in the order of a key. -/
theorem exists_perm_sorted {α β : Type*} [LinearOrder β] (k : α → β) (x y z : α) :
    ∃ a b c, [a, b, c].Perm [x, y, z] ∧ k a ≤ k b ∧ k b ≤ k c := by
  have h₁ : ∀ {a b c : α}, [b, a, c].Perm [a, b, c] := List.Perm.swap _ _ _
  have h₂ : ∀ {a b c : α}, [a, c, b].Perm [a, b, c] := (List.Perm.swap _ _ _).cons _
  rcases le_total (k x) (k y) with hxy | hxy <;> rcases le_total (k y) (k z) with hyz | hyz <;>
    rcases le_total (k x) (k z) with hxz | hxz
  exacts [⟨x, y, z, List.Perm.refl _, hxy, hyz⟩, ⟨x, y, z, List.Perm.refl _, hxy, hyz⟩,
    ⟨x, z, y, h₂, hxz, hyz⟩, ⟨z, x, y, h₁.trans h₂, hxz, hxy⟩, ⟨y, x, z, h₁, hxy, hxz⟩,
    ⟨y, z, x, h₂.trans h₁, hyz, hxz⟩, ⟨z, y, x, h₁.trans (h₂.trans h₁), hyz, hxy⟩,
    ⟨z, y, x, h₁.trans (h₂.trans h₁), hyz, hxy⟩]

/-- Lists of three are rotations of one another or of the reverse when they are permutations. -/
theorem isRotated_or_reverse_of_perm {α : Type*} {a b c : α} {l : List α}
    (h : l.Perm [a, b, c]) : [a, b, c].IsRotated l ∨ [a, b, c].reverse.IsRotated l := by
  have h' := List.mem_permutations.2 h
  simp [List.permutations, List.permutationsAux, List.permutationsAux.rec,
    List.permutationsAux2] at h'
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [.inl ⟨0, rfl⟩, .inr ⟨1, rfl⟩, .inr ⟨0, rfl⟩, .inl ⟨1, rfl⟩, .inl ⟨2, rfl⟩, .inr ⟨2, rfl⟩]

/-- Three sorted fractions with angles adding up to at least `π` are of small type. -/
theorem isSmallType_of_sorted {f g h : ℚ} (hf : (0 : ℚ) < f ∧ f < 1) (hg : (0 : ℚ) < g ∧ g < 1)
    (hh : (0 : ℚ) < h ∧ h < 1) (hfg : toLex (f.den, f) ≤ toLex (g.den, g))
    (hgh : toLex (g.den, g) ≤ toLex (h.den, h))
    (hA : f.den * g.den * h.den ≤ g.den * h.den + f.den * h.den + f.den * g.den) :
    IsSmallType [f, g, h] := by
  obtain ⟨m, hm0, hm, hmc, hfm⟩ := exists_eq_natCast_div hf.1 hf.2
  obtain ⟨u, hu0, hu, huc, hgu⟩ := exists_eq_natCast_div hg.1 hg.2
  obtain ⟨v, hv0, hv, hvc, hhv⟩ := exists_eq_natCast_div hh.1 hh.2
  have le_num : ∀ {x y : ℚ} {i j : ℕ}, toLex (x.den, x) ≤ toLex (y.den, y) →
      x = (i : ℚ) / x.den → y = (j : ℚ) / y.den → x.den ≤ y.den ∧ (x.den = y.den → i ≤ j) := by
    intro x y i j hxy hx hy
    rcases Prod.Lex.le_iff.1 hxy with hlt | ⟨he, hle⟩
    · exact ⟨le_of_lt hlt, fun e => absurd e (ne_of_lt hlt)⟩
    · simp only [ofLex_toLex] at he hle
      refine ⟨he.le, fun _ => ?_⟩
      rw [hx, hy, ← he, div_le_div_iff_of_pos_right (by exact_mod_cast x.den_pos)] at hle
      exact_mod_cast hle
  obtain ⟨h₁, h₁'⟩ := le_num hfg hfm hgu
  obtain ⟨h₂, h₂'⟩ := le_num hgh hgu hhv
  have two : ∀ {i d : ℕ}, d = 2 → 0 < i → i < d → ((i : ℕ) : ℚ) / (d : ℕ) = 1 / 2 := by
    intro i d hd h0 hi
    obtain rfl : i = 1 := by omega
    simp [hd]
  have no : ∀ {P : Prop} {i d : ℕ}, i.Coprime d → (h : ¬i.Coprime d := by decide) → P :=
    fun h h' => absurd h h'
  have ha3 : f.den ≤ 3 := by
    have : f.den * (g.den * h.den) ≤ 3 * (g.den * h.den) := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have ha2 : 2 ≤ f.den := by omega
  rw [hfm, hgu, hhv]
  generalize f.den = A, g.den = B, h.den = C at *
  rcases (by omega : A = 2 ∨ A = 3) with rfl | rfl
  · have hb4 : B ≤ 4 := by nlinarith
    rw [two rfl hm0 hm]
    rcases (by omega : B = 2 ∨ B = 3 ∨ B = 4) with rfl | rfl | rfl
    · rw [two rfl hu0 hu]
      exact .dihedral h₂ hv0 hv hvc
    · rcases (by omega : C = 3 ∨ C = 4 ∨ C = 5 ∨ C = 6) with rfl | rfl | rfl | rfl
      · exact .tetrahedral (by omega) (by omega) (h₂' rfl)
      · exact .octahedral (by omega) (by interval_cases v <;> first | omega | exact (no hvc))
      · exact .icosahedral (by omega) (by omega)
      · exact .hexagonal (by omega) (by interval_cases v <;> first | omega | exact (no hvc))
    · obtain rfl : C = 4 := by omega
      exact .square (by interval_cases u <;> first | omega | exact (no huc))
        (by interval_cases v <;> first | omega | exact (no hvc)) (h₂' rfl)
  · obtain rfl : B = 3 := by nlinarith
    obtain rfl : C = 3 := by omega
    exact .triangular (by omega) (by omega) (by omega) (h₁' rfl) (h₂' rfl)

/-- A fractional part has the same denominator. -/
theorem den_fract (x : ℚ) : (Int.fract x).den = x.den := by
  rw [Int.fract, Rat.sub_intCast_den]

/-- The fractional parts take the integral parts of the sum into the band. -/
theorem sum_eq_sum_fract (r : List ℚ) :
    r.sum = ((r.map fun x => ⌊x⌋).sum : ℤ) + (r.map Int.fract).sum := by
  induction r with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    linear_combination -(Int.floor_add_fract x)

/-- **The small types.**  A row without positive excess has the invariants of a normal form. -/
theorem exists_smallType (e : ℤ) {r : List ℚ} (hr : 3 ≤ r.length) (hden : ∀ x ∈ r, 2 ≤ x.den)
    (hA : hyperbolicExcess r ≤ 0) :
    ∃ (e₀ : ℤ) (r₀ : List ℚ), IsSmallType r₀ ∧ (∀ x ∈ r₀, 2 ≤ x.den) ∧
      r₀.length = r.length ∧ (e : ℚ) + r.sum = (e₀ : ℚ) + r₀.sum ∧
      ((r.map Int.fract).IsRotated (r₀.map Int.fract) ∨
        (r.map Int.fract).reverse.IsRotated (r₀.map Int.fract)) := by
  have hfr : ∀ x ∈ r.map Int.fract, (0 : ℚ) < x ∧ x < 1 ∧ 2 ≤ x.den ∧ Int.fract x = x := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine ⟨(Int.fract_nonneg x).lt_of_ne' fun h0 => ?_, Int.fract_lt_one x,
      (den_fract x).symm ▸ hden x hx, Int.fract_fract x⟩
    have := den_fract x
    rw [h0, Rat.den_zero] at this
    have := hden x hx
    omega
  have key : ∀ r₀ : List ℚ, IsSmallType r₀ → r₀.Perm (r.map Int.fract) →
      ((r.map Int.fract).IsRotated r₀ ∨ (r.map Int.fract).reverse.IsRotated r₀) →
      ∃ (e₀ : ℤ) (r₁ : List ℚ), IsSmallType r₁ ∧ (∀ x ∈ r₁, 2 ≤ x.den) ∧
        r₁.length = r.length ∧ (e : ℚ) + r.sum = (e₀ : ℚ) + r₁.sum ∧
        ((r.map Int.fract).IsRotated (r₁.map Int.fract) ∨
          (r.map Int.fract).reverse.IsRotated (r₁.map Int.fract)) := by
    intro r₀ hs hp hrot
    have hmap : r₀.map Int.fract = r₀ :=
      (List.map_congr_left fun x hx => (hfr x (hp.subset hx)).2.2.2).trans (List.map_id _)
    refine ⟨e + (r.map fun x => ⌊x⌋).sum, r₀, hs, fun x hx => (hfr x (hp.subset hx)).2.2.1,
      by simpa using hp.length_eq, ?_, by rwa [hmap]⟩
    rw [hp.sum_eq, sum_eq_sum_fract r, Int.cast_add, add_assoc]
  rw [hyperbolicExcess, sub_nonpos] at hA
  have hlow : ∀ x ∈ r, (1 / 2 : ℝ) ≤ 1 - 1 / (x.den : ℝ) := fun x hx => by
    have h2 : (2 : ℝ) ≤ x.den := by exact_mod_cast hden x hx
    have : 1 / (x.den : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    linarith
  match r, hr, hden, hfr, hA, hlow, key with
  | [x, y, z], _, hden, hfr, hA, _, key =>
    obtain ⟨f, g, h, hp, hfg, hgh⟩ := exists_perm_sorted (fun x : ℚ => toLex (x.den, x))
      (Int.fract x) (Int.fract y) (Int.fract z)
    have hmem : ∀ w ∈ [f, g, h], (0 : ℚ) < w ∧ w < 1 := fun w hw =>
      ⟨(hfr w (hp.subset hw)).1, (hfr w (hp.subset hw)).2.1⟩
    have hsum : 1 - 1 / (f.den : ℝ) + (1 - 1 / (g.den : ℝ)) + (1 - 1 / (h.den : ℝ)) ≤ 2 := by
      have e₁ := (hp.map fun w : ℚ => 1 - 1 / (w.den : ℝ)).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        den_fract] at e₁ hA
      linarith
    refine key [f, g, h] (isSmallType_of_sorted (hmem f (by simp)) (hmem g (by simp))
      (hmem h (by simp)) hfg hgh ?_) hp (isRotated_or_reverse_of_perm hp)
    have hf := f.den_pos
    have hg := g.den_pos
    have hh := h.den_pos
    field_simp at hsum
    exact_mod_cast (by nlinarith : (f.den : ℝ) * g.den * h.den ≤
      g.den * h.den + f.den * h.den + f.den * g.den)
  | [x, y, z, w], _, hden, hfr, hA, hlow, key =>
    have hhalf : ∀ v ∈ [x, y, z, w], Int.fract v = 1 / 2 := by
      intro v hv
      have hd : v.den = 2 := by
        by_contra hne
        have h3 : (3 : ℝ) ≤ v.den := by
          exact_mod_cast (show 3 ≤ v.den by have := hden v hv; omega)
        have : 1 / (v.den : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hA
        have hx := hlow x (by simp)
        have hy := hlow y (by simp)
        have hz := hlow z (by simp)
        have hw := hlow w (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> linarith
      obtain ⟨m, hm0, hm, -, e₁⟩ := exists_eq_natCast_div (hfr _ (List.mem_map_of_mem hv)).1
        (hfr _ (List.mem_map_of_mem hv)).2.1
      rw [den_fract, hd] at hm e₁
      obtain rfl : m = 1 := by omega
      simpa using e₁
    have e₁ : [x, y, z, w].map Int.fract = [1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
      simp only [List.map_cons, List.map_nil, hhalf x (by simp), hhalf y (by simp),
        hhalf z (by simp), hhalf w (by simp)]
    exact key _ .pillow (by rw [e₁]) (.inl (by rw [e₁]))
  | x :: y :: z :: w :: v :: l, _, _, _, hA, hlow, _ =>
    exfalso
    have hl : 0 ≤ (l.map fun x : ℚ => 1 - 1 / (x.den : ℝ)).sum := List.sum_nonneg fun u hu => by
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
      linarith [hlow u (by simp [hu'])]
    simp only [List.map_cons, List.sum_cons] at hA
    linarith [hlow x (by simp), hlow y (by simp), hlow z (by simp), hlow w (by simp),
      hlow v (by simp)]

end Montesinos

end
