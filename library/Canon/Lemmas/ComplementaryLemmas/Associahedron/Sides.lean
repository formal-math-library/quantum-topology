import Canon.Combinatorics.Associahedron

/-!
# The triangles of a triangulated polygon

A minimal face of the associahedron is a triangulation of the polygon with the vertices `0, …, n`.
The sides of its triangles are written as pairs of natural numbers.

* `ComplementaryLemmas.Triangulation.exists_apex`: every vertex except `0` and `n` is the middle vertex of
  one triangle.
* `ComplementaryLemmas.Triangulation.exists_between`: every side of length at least `2` is the longest side
  of a triangle.
* `ComplementaryLemmas.Triangulation.exists_isMin_notMem`: a set of diagonals that do not cross lies in a
  triangulation without a given further diagonal.
-/

open Associahedron

namespace ComplementaryLemmas.Triangulation

variable {n : ℕ}

/-- A side of a triangle, or of the polygon. -/
def Side (F : Face n) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ n ∧ (q = p + 1 ∨ (p = 0 ∧ q = n) ∨ ∃ d ∈ F.diagonals, d.1.1.val = p ∧ d.1.2.val = q)

theorem side_iff (F : Face n) {i j : Fin (n + 1)} (h : i < j) : Side F i j ↔ F.IsSide i j := by
  have hij : i.val < j.val := h
  constructor
  · rintro ⟨-, -, h | h | ⟨d, hd, h₁, h₂⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨d, hd, Prod.ext (Fin.ext h₁) (Fin.ext h₂)⟩)
  · rintro (h | h | ⟨d, hd, h⟩)
    · exact ⟨hij, by omega, .inl h⟩
    · exact ⟨hij, by omega, .inr (.inl h)⟩
    · exact ⟨hij, by omega, .inr (.inr ⟨d, hd, congrArg (fun x => x.1.val) h,
        congrArg (fun x => x.2.val) h⟩)⟩

/-- Sides do not cross. -/
theorem Side.not_crosses {F : Face n} {p q r s : ℕ} (h : Side F p q) (h' : Side F r s) :
    ¬(p < r ∧ r < q ∧ q < s) := by
  rintro ⟨h₁, h₂, h₃⟩
  obtain ⟨-, hq, h | h | ⟨d, hd, rfl, rfl⟩⟩ := h
  · omega
  · have := h'.2.1
    omega
  · obtain ⟨-, hs, h' | h' | ⟨e, he, rfl, rfl⟩⟩ := h'
    · omega
    · omega
    · exact F.noncrossing d hd e he (.inl ⟨h₁, h₂, h₃⟩)

/-- In a triangulation every diagonal that crosses no side is a side. -/
theorem side_of_isMin {F : Face n} (hF : IsMin F) {p q : ℕ} (hpq : p < q) (hq : q ≤ n)
    (h : ∀ r s, Side F r s → ¬(p < r ∧ r < q ∧ q < s) ∧ ¬(r < p ∧ p < s ∧ s < q)) :
    Side F p q := by
  by_cases h₁ : q = p + 1
  · exact ⟨hpq, hq, .inl h₁⟩
  by_cases h₀ : p = 0 ∧ q = n
  · exact ⟨hpq, hq, .inr (.inl h₀)⟩
  let d : Diagonal n := ⟨(⟨p, by omega⟩, ⟨q, by omega⟩), by dsimp only; omega⟩
  have hd (e : Diagonal n) (he : e ∈ F.diagonals) : ¬d.Crosses e := by
    obtain ⟨h₂, h₃⟩ := h e.1.1 e.1.2
      ⟨by have := e.2.1; omega, by omega, .inr (.inr ⟨e, he, rfl, rfl⟩)⟩
    rintro (h' | h')
    · exact h₂ h'
    · exact h₃ h'
  have symm (e f : Diagonal n) (h : ¬e.Crosses f) : ¬f.Crosses e := fun h' => h (Or.symm h')
  let G : Face n := ⟨insert d F.diagonals, fun e he f hf => by
    rcases Finset.mem_insert.1 he with rfl | he' <;> rcases Finset.mem_insert.1 hf with rfl | hf'
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact lt_irrefl _ h
    · exact hd f hf'
    · exact symm _ _ (hd e he')
    · exact F.noncrossing e he' f hf'⟩
  have hG : d ∈ F.diagonals :=
    (hF (show G ≤ F from Finset.subset_insert _ _) :) (Finset.mem_insert_self _ _)
  exact ⟨hpq, hq, .inr (.inr ⟨d, hG, rfl, rfl⟩)⟩

/-- Every side of length at least `2` is the longest side of a triangle. -/
theorem exists_between {F : Face n} (hF : IsMin F) {p q : ℕ} (h : Side F p q) (h₂ : p + 2 ≤ q) :
    ∃ v, p < v ∧ v < q ∧ Side F p v ∧ Side F v q := by
  classical
  have hq := h.2.1
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image
    ((Finset.range q).filter fun v => Side F p v) id
    ⟨p + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega, .inl rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_range, id] at hv hmax
  refine ⟨v, hv.2.1, hv.1, hv.2, side_of_isMin hF hv.1 hq fun r s hrs =>
    ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact h.not_crosses hrs ⟨by have := hv.2.1; omega, by omega, by omega⟩
  · rcases lt_trichotomy r p with hr | rfl | hr
    · exact hrs.not_crosses h ⟨hr, by have := hv.2.1; omega, hc.2.2⟩
    · have := hmax s ⟨hc.2.2, hrs⟩
      omega
    · exact hv.2.not_crosses hrs ⟨hr, hc.1, hc.2.1⟩

/-- Every vertex except `0` and `n` is the middle vertex of a triangle. -/
theorem exists_apex {F : Face n} (hF : IsMin F) {v : ℕ} (h₀ : 0 < v) (h₁ : v < n) :
    ∃ a b, Side F a v ∧ Side F v b ∧ Side F a b := by
  classical
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image
    ((Finset.range (n + 1)).filter fun b => Side F v b) id
    ⟨v + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega, .inl rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image
    ((Finset.range v).filter fun a => Side F a v) id
    ⟨v - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega,
      .inl (by omega)⟩⟩
  simp only [Finset.mem_filter, Finset.mem_range, id] at hb hmax ha hmin
  have hvb := hb.2.1
  refine ⟨a, b, ha.2, hb.2, side_of_isMin hF (by omega) (by omega) fun r s hrs =>
    ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · -- `a < r < b < s`
    rcases lt_trichotomy r v with hr | rfl | hr
    · exact ha.2.not_crosses hrs ⟨hc.1, hr, by omega⟩
    · have := hmax s ⟨by have := hrs.2.1; omega, hrs⟩
      omega
    · exact hb.2.not_crosses hrs ⟨hr, hc.2⟩
  · -- `r < a < s < b`
    rcases lt_trichotomy s v with hs | rfl | hs
    · exact hrs.not_crosses ha.2 ⟨hc.1, hc.2.1, hs⟩
    · have := hmin r ⟨by omega, hrs⟩
      omega
    · exact hrs.not_crosses hb.2 ⟨by omega, hs, hc.2.2⟩

/-- That triangle is unique. -/
theorem apex_unique {F : Face n} {v a b a' b' : ℕ} (h₁ : Side F a v) (h₂ : Side F v b)
    (h₃ : Side F a b) (h₁' : Side F a' v) (h₂' : Side F v b') (h₃' : Side F a' b') :
    a = a' ∧ b = b' := by
  have := h₁.1
  have := h₂.1
  have := h₁'.1
  have := h₂'.1
  have := h₁.not_crosses h₃'
  have := h₁'.not_crosses h₃
  have := h₃.not_crosses h₂'
  have := h₃'.not_crosses h₂
  omega

/-- A side other than `(0, n)` is a shorter side of a triangle. -/
theorem exists_parent {F : Face n} (hF : IsMin F) {p q : ℕ} (h : Side F p q)
    (h₀ : ¬(p = 0 ∧ q = n)) :
    (∃ b, Side F q b ∧ Side F p b) ∨ ∃ a, Side F a p ∧ Side F a q := by
  have hpq := h.1
  have hqn := h.2.1
  by_cases hp : p = 0
  · obtain ⟨a, b, h₁, h₂, h₃⟩ := exists_apex hF (v := q) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · exact .inl ⟨b, h₂, by rwa [hp, ← ha]⟩
    · exact absurd ⟨by omega, h₁.1, h₂.1⟩ (h.not_crosses h₃)
  · obtain ⟨a, b, h₁, h₂, h₃⟩ := exists_apex hF (v := p) (by omega) (by omega)
    rcases lt_trichotomy b q with hb | rfl | hb
    · exact absurd ⟨h₁.1, h₂.1, hb⟩ (h₃.not_crosses h)
    · exact .inr ⟨a, h₁, h₃⟩
    · have := h₂.2.1
      obtain ⟨a', b', h₁', h₂', h₃'⟩ := exists_apex hF (v := q) (by omega) (by omega)
      rcases lt_trichotomy a' p with ha | rfl | ha
      · exact absurd ⟨ha, hpq, hb⟩ (h₁'.not_crosses h₂)
      · exact .inl ⟨b', h₂', h₃'⟩
      · exact absurd ⟨ha, h₁'.1, h₂'.1⟩ (h.not_crosses h₃')

/-- In a triangulation every diagonal can be exchanged for one that crosses no other. -/
theorem exists_flip {F : Face n} (hF : IsMin F) {d : Diagonal n} (hd : d ∈ F.diagonals) :
    ∃ e : Diagonal n, e.Crosses d ∧ ∀ f ∈ F.diagonals, e.Crosses f → f = d := by
  have hs (f : Diagonal n) (hf : f ∈ F.diagonals) : Side F f.1.1 f.1.2 :=
    ⟨by have := f.2.1; omega, by omega, .inr (.inr ⟨f, hf, rfl, rfl⟩)⟩
  obtain ⟨v, hpv, hvq, h₁, h₂⟩ := exists_between hF (hs d hd) d.2.1
  rcases exists_parent hF (hs d hd) d.2.2 with ⟨b, h₃, h₄⟩ | ⟨a, h₃, h₄⟩
  · have := h₃.1
    have := h₃.2.1
    refine ⟨⟨(⟨v, by omega⟩, ⟨b, by omega⟩), by dsimp only; omega⟩,
      .inr ⟨hpv, hvq, h₃.1⟩, fun f hf hc => ?_⟩
    have k₁ := (hs f hf).not_crosses h₁
    have k₁' := h₁.not_crosses (hs f hf)
    have k₂ := (hs f hf).not_crosses h₂
    have k₂' := h₂.not_crosses (hs f hf)
    have k₃ := (hs f hf).not_crosses h₃
    have k₃' := h₃.not_crosses (hs f hf)
    have k₄ := (hs f hf).not_crosses h₄
    have k₄' := h₄.not_crosses (hs f hf)
    have hc' : (v < f.1.1.val ∧ f.1.1.val < b ∧ b < f.1.2.val) ∨
        (f.1.1.val < v ∧ v < f.1.2.val ∧ f.1.2.val < b) := hc
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega
  · have := h₃.1
    have := h₃.2.1
    refine ⟨⟨(⟨a, by omega⟩, ⟨v, by omega⟩), by dsimp only; omega⟩,
      .inl ⟨h₃.1, hpv, hvq⟩, fun f hf hc => ?_⟩
    have k₁ := (hs f hf).not_crosses h₁
    have k₁' := h₁.not_crosses (hs f hf)
    have k₂ := (hs f hf).not_crosses h₂
    have k₂' := h₂.not_crosses (hs f hf)
    have k₃ := (hs f hf).not_crosses h₃
    have k₃' := h₃.not_crosses (hs f hf)
    have k₄ := (hs f hf).not_crosses h₄
    have k₄' := h₄.not_crosses (hs f hf)
    have hc' : (a < f.1.1.val ∧ f.1.1.val < v ∧ v < f.1.2.val) ∨
        (f.1.1.val < a ∧ a < f.1.2.val ∧ f.1.2.val < v) := hc
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega

/-- Diagonals that do not cross are sides of some triangulation. -/
theorem exists_isMin (S : Finset (Diagonal n)) (hS : ∀ d ∈ S, ∀ e ∈ S, ¬d.Crosses e) :
    ∃ F : Face n, IsMin F ∧ S ⊆ F.diagonals := by
  obtain ⟨F, hF, hmin⟩ :=
    Finite.exists_le_minimal (p := fun _ : Face n => True) (a := ⟨S, hS⟩) trivial
  exact ⟨F, fun G hG => hmin.2 trivial hG, hF⟩

/-- Some such triangulation does not contain a given further diagonal. -/
theorem exists_isMin_notMem {S : Finset (Diagonal n)} (hS : ∀ d ∈ S, ∀ e ∈ S, ¬d.Crosses e)
    {d : Diagonal n} (hd : d ∉ S) : ∃ F : Face n, IsMin F ∧ S ⊆ F.diagonals ∧ d ∉ F.diagonals := by
  have symm {e f : Diagonal n} (h : ¬e.Crosses f) : ¬f.Crosses e := fun h' => h (Or.symm h')
  have irrefl (e : Diagonal n) : ¬e.Crosses e := by
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact lt_irrefl _ h
  -- it is enough that some diagonal crosses `d` and no member of `S`
  suffices h : ∃ e : Diagonal n, e.Crosses d ∧ ∀ f ∈ S, ¬e.Crosses f by
    obtain ⟨e, he, hf⟩ := h
    obtain ⟨F, hF, hSF⟩ := exists_isMin (insert e S) fun f hf' g hg => by
      rcases Finset.mem_insert.1 hf' with rfl | h₁ <;> rcases Finset.mem_insert.1 hg with rfl | h₂
      · exact irrefl _
      · exact hf g h₂
      · exact symm (hf f h₁)
      · exact hS f h₁ g h₂
    exact ⟨F, hF, (Finset.subset_insert _ _).trans hSF, fun h =>
      F.noncrossing e (hSF (Finset.mem_insert_self _ _)) d h he⟩
  by_cases hdS : ∀ f ∈ S, ¬d.Crosses f
  · obtain ⟨F, hF, hSF⟩ := exists_isMin (insert d S) fun f hf' g hg => by
      rcases Finset.mem_insert.1 hf' with rfl | h₁ <;> rcases Finset.mem_insert.1 hg with rfl | h₂
      · exact irrefl _
      · exact hdS g h₂
      · exact symm (hdS f h₁)
      · exact hS f h₁ g h₂
    obtain ⟨e, he, h⟩ := exists_flip hF (hSF (Finset.mem_insert_self _ _))
    exact ⟨e, he, fun f hf hc => hd (h f (hSF (Finset.mem_insert_of_mem hf)) hc ▸ hf)⟩
  · push Not at hdS
    obtain ⟨e, he, hde⟩ := hdS
    exact ⟨e, Or.symm hde, hS e he⟩

end ComplementaryLemmas.Triangulation
