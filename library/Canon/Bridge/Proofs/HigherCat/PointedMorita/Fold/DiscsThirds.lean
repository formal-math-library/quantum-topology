import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCalculus

/-!
# The rule of thirds for little discs in the plane

Cells in rows are divided into a lower, a middle and an upper third, the middle one being one row.
Configurations obey the rule of thirds when the first coordinate increases along the columns as
long as one stays in the lower and middle or in the middle and upper thirds and does not move
towards the middle row the wrong way, and the second coordinate increases from third to third and
inside each outer third away from the opposite corner. These configurations are closed under
composition and convex, and there is one over every map of cells.

## Main definitions

* `Canon.LittleDiscs.ThirdsGrid`, `Canon.LittleDiscs.ThirdsGrid.cells`
* `Canon.LittleDiscs.ThirdsGrid.thirds`

## Main results

* `Canon.LittleDiscs.ThirdsGrid.exists_isThirds_of_rules`
* `Canon.LittleDiscs.ThirdsGrid.isThirds_comp`
-/

open CategoryTheory
open scoped unitInterval

namespace Canon.LittleDiscs

/-- Finitely many cells with coordinates, in rows divided into thirds numbered zero, one, two,
the thirds increasing with the row and the middle one being a single row. -/
structure ThirdsGrid where
  /-- The number of cells. -/
  card : ℕ
  /-- The column of a cell. -/
  x : Fin card → ℕ
  /-- The row of a cell. -/
  y : Fin card → ℕ
  /-- The third of a cell. -/
  third : Fin card → ℕ
  ext_cell : ∀ q q', x q = x q' → y q = y q' → q = q'
  third_le_two : ∀ q, third q ≤ 2
  third_mono : ∀ q q', y q ≤ y q' → third q ≤ third q'
  middle_eq : ∀ q q', third q = 1 → third q' = 1 → y q = y q'

namespace ThirdsGrid

/-- A partial map of cells, monotone in the column and in the row, which sends the middle third
to itself and an outer third to itself or to the middle. -/
@[ext]
structure Hom (A B : ThirdsGrid) where
  /-- The value at a cell, if there is one. -/
  toFun : Fin A.card → Option (Fin B.card)
  x_mono : ∀ {q q' t t'}, toFun q = some t → toFun q' = some t' → A.x q ≤ A.x q' →
    B.x t ≤ B.x t'
  y_mono : ∀ {q q' t t'}, toFun q = some t → toFun q' = some t' → A.y q ≤ A.y q' →
    B.y t ≤ B.y t'
  lower : ∀ {q t}, toFun q = some t → A.third q ≤ 1 → B.third t ≤ 1
  upper : ∀ {q t}, toFun q = some t → 1 ≤ A.third q → 1 ≤ B.third t

instance : SmallCategory ThirdsGrid where
  Hom := Hom
  id _ :=
    { toFun := some
      x_mono := fun h h' e ↦ by cases h; cases h'; exact e
      y_mono := fun h h' e ↦ by cases h; cases h'; exact e
      lower := fun h e ↦ by cases h; exact e
      upper := fun h e ↦ by cases h; exact e }
  comp f g :=
    { toFun := fun q ↦ (f.toFun q).bind g.toFun
      x_mono := fun h h' e ↦ by
        obtain ⟨_, hf, hg⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, hf', hg'⟩ := Option.bind_eq_some_iff.1 h'
        exact g.x_mono hg hg' (f.x_mono hf hf' e)
      y_mono := fun h h' e ↦ by
        obtain ⟨_, hf, hg⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, hf', hg'⟩ := Option.bind_eq_some_iff.1 h'
        exact g.y_mono hg hg' (f.y_mono hf hf' e)
      lower := fun h e ↦ by
        obtain ⟨_, hf, hg⟩ := Option.bind_eq_some_iff.1 h
        exact g.lower hg (f.lower hf e)
      upper := fun h e ↦ by
        obtain ⟨_, hf, hg⟩ := Option.bind_eq_some_iff.1 h
        exact g.upper hg (f.upper hf e) }
  id_comp _ := Hom.ext rfl
  comp_id f := Hom.ext (funext fun q ↦ by
    show (f.toFun q).bind some = f.toFun q
    cases f.toFun q <;> rfl)
  assoc _ _ _ := Hom.ext (funext fun _ ↦ Option.bind_assoc _ _ _)

/-- The finite pointed set of the cells. -/
abbrev cells : ThirdsGrid ⥤ SegalGamma where
  obj A := ⟨A.card⟩
  map f := ⟨f.toFun⟩

variable {A B C : ThirdsGrid}

/-- The first coordinate increases from a cell to another: later in the column, and in the lower
two thirds not higher, or in the upper two thirds not lower. -/
def RowLE (A : ThirdsGrid) (q q' : Fin A.card) : Prop :=
  A.x q ≤ A.x q' ∧ ((A.third q ≤ 1 ∧ A.third q' ≤ 1 ∧ A.y q' ≤ A.y q) ∨
    (1 ≤ A.third q ∧ 1 ≤ A.third q' ∧ A.y q ≤ A.y q'))

/-- The second coordinate increases from a cell to another in the same outer third: later in the
row, and in the lower third not further left, in the upper third not further right. -/
def ColLE (A : ThirdsGrid) (q q' : Fin A.card) : Prop :=
  A.y q ≤ A.y q' ∧ ((A.third q = 0 ∧ A.third q' = 0 ∧ A.x q ≤ A.x q') ∨
    (A.third q = 2 ∧ A.third q' = 2 ∧ A.x q' ≤ A.x q))

theorem RowLE.image (f : A ⟶ B) {q q' : Fin A.card} {t t' : Fin B.card}
    (h : f.toFun q = some t) (h' : f.toFun q' = some t') (e : A.RowLE q q') : B.RowLE t t' := by
  refine ⟨f.x_mono h h' e.1, ?_⟩
  rcases e.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact .inl ⟨f.lower h a, f.lower h' b, f.y_mono h' h c⟩
  · exact .inr ⟨f.upper h a, f.upper h' b, f.y_mono h h' c⟩

/-- Two cells ordered along the second coordinate in one outer third go to increasing thirds, to
the middle row or to two cells ordered in the same way. -/
theorem ColLE.image (f : A ⟶ B) {q q' : Fin A.card} {t t' : Fin B.card}
    (h : f.toFun q = some t) (h' : f.toFun q' = some t') (e : A.ColLE q q') :
    B.third t < B.third t' ∨ (B.third t = 1 ∧ B.third t' = 1) ∨ B.ColLE t t' := by
  have hy := f.y_mono h h' e.1
  have := B.third_mono t t' hy
  have := B.third_le_two t
  have := B.third_le_two t'
  rcases e.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · have := f.lower h (by omega)
    have := f.lower h' (by omega)
    by_cases h₀ : B.third t < B.third t'
    · exact .inl h₀
    by_cases h₁ : B.third t = 1
    · exact .inr (.inl ⟨h₁, by omega⟩)
    exact .inr (.inr ⟨hy, .inl ⟨by omega, by omega, f.x_mono h h' c⟩⟩)
  · have := f.upper h (by omega)
    have := f.upper h' (by omega)
    by_cases h₀ : B.third t < B.third t'
    · exact .inl h₀
    by_cases h₁ : B.third t' = 1
    · exact .inr (.inl ⟨by omega, h₁⟩)
    exact .inr (.inr ⟨hy, .inr ⟨by omega, by omega, f.x_mono h' h c⟩⟩)

/-- Centres and a radius which obey the rule of thirds over a map of cells. -/
structure Rules (f : A ⟶ B) (c : Fin A.card → EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop where
  first : ∀ {q q' t t'}, f.toFun q = some t → f.toFun q' = some t' → B.x t = B.x t' →
    A.RowLE q q' → c q 0 ≤ c q' 0 ∧ (A.x q < A.x q' → c q 0 + 2 * r ≤ c q' 0)
  second_lt : ∀ {q q' t t'}, f.toFun q = some t → f.toFun q' = some t' → B.y t = B.y t' →
    A.third q < A.third q' → c q 1 + 2 * r ≤ c q' 1
  second_eq : ∀ {q q' t t'}, f.toFun q = some t → f.toFun q' = some t' →
    A.third q = 1 → A.third q' = 1 → c q 1 = c q' 1
  second : ∀ {q q' t t'}, f.toFun q = some t → f.toFun q' = some t' → B.y t = B.y t' →
    A.ColLE q q' → c q 1 ≤ c q' 1 ∧ (A.y q < A.y q' → c q 1 + 2 * r ≤ c q' 1)

theorem Rules.id : Rules (𝟙 A) (fun _ ↦ 0) 1 where
  first {q q' t t'} h h' e _ := by
    obtain rfl : q = t := Option.some.inj h
    obtain rfl : q' = t' := Option.some.inj h'
    exact ⟨le_rfl, fun hlt ↦ absurd e hlt.ne⟩
  second_lt {q q' t t'} h h' e hlt := by
    obtain rfl : q = t := Option.some.inj h
    obtain rfl : q' = t' := Option.some.inj h'
    have := A.third_mono q' q e.ge
    omega
  second_eq _ _ _ _ := rfl
  second {q q' t t'} h h' e _ := by
    obtain rfl : q = t := Option.some.inj h
    obtain rfl : q' = t' := Option.some.inj h'
    exact ⟨le_rfl, fun hlt ↦ absurd e hlt.ne⟩

theorem Rules.congr {f : A ⟶ B} {c c' : Fin A.card → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : Rules f c r) (e : ∀ q t, f.toFun q = some t → c' q = c q) : Rules f c' r where
  first hq hq' := by rw [e _ _ hq, e _ _ hq']; exact h.first hq hq'
  second_lt hq hq' := by rw [e _ _ hq, e _ _ hq']; exact h.second_lt hq hq'
  second_eq hq hq' := by rw [e _ _ hq, e _ _ hq']; exact h.second_eq hq hq'
  second hq hq' := by rw [e _ _ hq, e _ _ hq']; exact h.second hq hq'

theorem Rules.mix {f : A ⟶ B} {c c' : Fin A.card → EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}
    (h : Rules f c r) (h' : Rules f c' r') {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Rules f (fun q ↦ (1 - t) • c q + t • c' q) ((1 - t) * r + t * r') where
  first hq hq' e hr := by
    have a := h.first hq hq' e hr
    have b := h'.first hq hq' e hr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [a.1, b.1], fun hlt ↦ by nlinarith [a.2 hlt, b.2 hlt]⟩
  second_lt hq hq' e hlt := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [h.second_lt hq hq' e hlt, h'.second_lt hq hq' e hlt]
  second_eq hq hq' e e' := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h.second_eq hq hq' e e', h'.second_eq hq hq' e e']
  second hq hq' e hc := by
    have a := h.second hq hq' e hc
    have b := h'.second hq hq' e hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [a.1, b.1], fun hlt ↦ by nlinarith [a.2 hlt, b.2 hlt]⟩

/-- Two cells with one image are a diameter apart in one of the coordinates. -/
theorem Rules.two_mul_le_abs {f : A ⟶ B} {c : Fin A.card → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : Rules f c r) {q q' : Fin A.card} {t : Fin B.card} (hne : q ≠ q')
    (hq : f.toFun q = some t) (hq' : f.toFun q' = some t) :
    2 * r ≤ |(c q - c q') 0| ∨ 2 * r ≤ |(c q - c q') 1| := by
  wlog hx : A.x q ≤ A.x q' generalizing q q'
  · rcases this hne.symm hq' hq (le_of_not_ge hx) with h₀ | h₁
    · exact .inl (h₀.trans_eq (by rw [← neg_sub, PiLp.neg_apply, abs_neg]))
    · exact .inr (h₁.trans_eq (by rw [← neg_sub, PiLp.neg_apply, abs_neg]))
  simp only [PiLp.sub_apply]
  have h₁ := A.third_mono q q'
  have h₂ := A.third_mono q' q
  have := A.third_le_two q
  have := A.third_le_two q'
  rcases lt_trichotomy (A.third q) (A.third q') with hlt | e | hgt
  · exact .inr (le_trans (by linarith [h.second_lt hq hq' rfl hlt]) (neg_le_abs _))
  swap
  · exact .inr (le_trans (by linarith [h.second_lt hq' hq rfl hgt]) (le_abs_self _))
  have hstrict : A.x q = A.x q' → A.y q ≠ A.y q' := fun ex ey ↦ hne (A.ext_cell q q' ex ey)
  have row : A.RowLE q q' → A.x q < A.x q' → 2 * r ≤ |c q 0 - c q' 0| := fun hr hl ↦
    le_trans (by linarith [(h.first hq hq' rfl hr).2 hl]) (neg_le_abs _)
  have col : A.ColLE q q' → A.y q < A.y q' → 2 * r ≤ |c q 1 - c q' 1| := fun hc hl ↦
    le_trans (by linarith [(h.second hq hq' rfl hc).2 hl]) (neg_le_abs _)
  have col' : A.ColLE q' q → A.y q' < A.y q → 2 * r ≤ |c q 1 - c q' 1| := fun hc hl ↦
    le_trans (by linarith [(h.second hq' hq rfl hc).2 hl]) (le_abs_self _)
  by_cases h₀ : A.third q = 0
  · rcases lt_trichotomy (A.y q) (A.y q') with hl | ey | hl
    · exact .inr (col ⟨hl.le, .inl ⟨h₀, by omega, hx⟩⟩ hl)
    · exact .inl (row ⟨hx, .inl ⟨by omega, by omega, ey.ge⟩⟩
        (hx.lt_of_ne fun ex ↦ hstrict ex ey))
    · rcases hx.lt_or_eq with hl' | ex
      · exact .inl (row ⟨hx, .inl ⟨by omega, by omega, hl.le⟩⟩ hl')
      · exact .inr (col' ⟨hl.le, .inl ⟨by omega, h₀, ex.ge⟩⟩ hl)
  by_cases hM : A.third q = 1
  · have ey := A.middle_eq q q' hM (by omega)
    exact .inl (row ⟨hx, .inl ⟨by omega, by omega, ey.ge⟩⟩
      (hx.lt_of_ne fun ex ↦ hstrict ex ey))
  rcases lt_trichotomy (A.y q') (A.y q) with hl | ey | hl
  · exact .inr (col' ⟨hl.le, .inr ⟨by omega, by omega, hx⟩⟩ hl)
  · exact .inl (row ⟨hx, .inr ⟨by omega, by omega, ey.ge⟩⟩
      (hx.lt_of_ne fun ex ↦ hstrict ex ey.symm))
  · rcases hx.lt_or_eq with hl' | ex
    · exact .inl (row ⟨hx, .inr ⟨by omega, by omega, hl.le⟩⟩ hl')
    · exact .inr (col ⟨hl.le, .inr ⟨by omega, by omega, ex.ge⟩⟩ hl)

/-- A configuration obeys the rule of thirds over a map of cells. -/
def IsThirds (f : A ⟶ B) (φ : RectilinearFamily 2 (cells.obj A) (cells.obj B) 0) : Prop :=
  φ.map = cells.map f ∧ ∀ s, ∃ r, (∀ q : Fin A.card, f.toFun q ≠ none → φ.radius q s = r) ∧
    Rules f (fun q ↦ φ.centre q s) r

/-- Centres and a radius which obey the rule of thirds give a configuration which does. -/
theorem exists_isThirds_of_rules (f : A ⟶ B) (c : Fin A.card → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : 0 < r) (hin : ∀ q, f.toFun q ≠ none → ‖c q‖ + r ≤ 1) (h : Rules f c r) :
    ∃ φ : RectilinearFamily 2 (cells.obj A) (cells.obj B) 0, IsThirds f φ ∧
      ∀ (q : Fin A.card) s, φ.centre q s = (f.toFun q).elim 0 (fun _ ↦ c q) ∧
        φ.radius q s = (f.toFun q).elim 1 (fun _ ↦ r) := by
  refine ⟨{ map := cells.map f
            centre := fun q ↦ ContinuousMap.const _ ((f.toFun q).elim 0 fun _ ↦ c q)
            radius := fun q ↦ ContinuousMap.const _ ((f.toFun q).elim 1 fun _ ↦ r)
            radius_pos := fun q s ↦ by cases f.toFun q <;> simp [hr]
            inside := fun q s hq ↦ by
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hq
              simpa [show f.toFun q = some t from ht] using hin q (by simpa [cells] using hq)
            separated := fun q q' s hne hq e ↦ by
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hq
              have ht₁ : f.toFun q = some t := ht
              have ht₂ : f.toFun q' = some t := e.symm.trans ht
              simp only [ht₁, ht₂, Option.elim_some, ContinuousMap.const_apply, ← two_mul]
              rcases h.two_mul_le_abs hne ht₁ ht₂ with h₀ | h₁
              · exact h₀.trans (RectilinearFamily.abs_coord_le_dist _ _ 0)
              · exact h₁.trans (RectilinearFamily.abs_coord_le_dist _ _ 1)
            centre_of_none := fun q hq ↦ by simp [show f.toFun q = none from hq]
            radius_of_none := fun q hq ↦ by simp [show f.toFun q = none from hq]
            radius_of_dim_zero := fun h₂ ↦ absurd h₂ two_ne_zero },
    ⟨rfl, fun s ↦ ⟨r, fun q hq ↦ ?_, ?_⟩⟩, fun q s ↦ ⟨rfl, rfl⟩⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hq
    simp [ht]
  · exact h.congr fun q t hq ↦ by simp [hq]

theorem isThirds_comp {f : A ⟶ B} {g : B ⟶ C}
    {φ : RectilinearFamily 2 (cells.obj A) (cells.obj B) 0}
    {ψ : RectilinearFamily 2 (cells.obj B) (cells.obj C) 0}
    (hφ : IsThirds f φ) (hψ : IsThirds g ψ) : IsThirds (f ≫ g) (φ.comp ψ) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · show φ.map ≫ ψ.map = _
    rw [hφ.1, hψ.1, ← cells.map_comp]
  obtain ⟨r, hr, h⟩ := hφ.2 s
  obtain ⟨R, hR, H⟩ := hψ.2 s
  have hval : ∀ {q : Fin A.card} {u}, (f ≫ g).toFun q = some u → ∃ t, f.toFun q = some t ∧
      g.toFun t = some u ∧ (φ.comp ψ).centre q s = ψ.centre t s + R • φ.centre q s ∧
      (φ.comp ψ).radius q s = R * r := by
    intro q u hu
    obtain ⟨t, ht, ht'⟩ := Option.bind_eq_some_iff.1 hu
    have e₁ : φ.map.toFun q = some t := by rw [hφ.1]; exact ht
    have e₂ : ψ.map.toFun t = some u := by rw [hψ.1]; exact ht'
    refine ⟨t, ht, ht', ?_, ?_⟩
    · simp [RectilinearFamily.comp, RectilinearFamily.compCentre, e₁, e₂,
        hR t (by simp [ht'])]
    · simp [RectilinearFamily.comp, RectilinearFamily.compRadius, e₁, e₂,
        hR t (by simp [ht']), hr q (by simp [ht])]
  have key : ∀ {q q' : Fin A.card} {t t' : Fin B.card} {u : Fin C.card} (i : Fin 2),
      f.toFun q = some t → f.toFun q' = some t' → g.toFun t = some u →
      ψ.centre t s i + 2 * R ≤ ψ.centre t' s i →
      ψ.centre t s i + R * φ.centre q s i + 2 * (R * r) ≤
        ψ.centre t' s i + R * φ.centre q' s i := by
    intro q q' t t' u i ht ht' hu hle
    have h₂ := φ.inside q s (by rw [hφ.1]; simp [cells, ht])
    have h₃ := φ.inside q' s (by rw [hφ.1]; simp [cells, ht'])
    rw [hr q (by simp [ht])] at h₂
    rw [hr q' (by simp [ht'])] at h₃
    have h₄ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (φ.centre q s) i)
    have h₅ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (φ.centre q' s) i)
    have h₆ : 0 < R := (ψ.radius_pos t s).trans_eq (hR t (by simp [hu]))
    nlinarith [le_abs_self (φ.centre q s i), neg_le_abs (φ.centre q' s i)]
  refine ⟨R * r, fun q hq ↦ ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨t, -, -, -, e⟩ := hval hu
    exact e
  all_goals intro q q' u u' hu hu'
  all_goals obtain ⟨t, ht, htu, ec, -⟩ := hval hu
  all_goals obtain ⟨t', ht', htu', ec', -⟩ := hval hu'
  all_goals simp only [ec, ec', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  all_goals have hR₀ : 0 < R := (ψ.radius_pos t s).trans_eq (hR t (by simp [htu]))
  all_goals have hr₀ : 0 < r := (φ.radius_pos q s).trans_eq (hr q (by simp [ht]))
  all_goals have hRr : 0 < R * r := mul_pos hR₀ hr₀
  · intro e hrow
    have hrow' := RowLE.image f ht ht' hrow
    have a := H.first htu htu' e hrow'
    rcases hrow'.1.lt_or_eq with hlt | ex
    · have k := key 0 ht ht' htu (a.2 hlt)
      exact ⟨by linarith, fun _ ↦ k⟩
    · have b := h.first ht ht' ex hrow
      exact ⟨by nlinarith [a.1, b.1], fun hlt ↦ by nlinarith [a.1, b.2 hlt]⟩
  · intro e hlt
    have hy : A.y q < A.y q' := by
      by_contra hc
      have := A.third_mono q' q (le_of_not_gt hc)
      omega
    have hty := f.y_mono ht ht' hy.le
    have := A.third_le_two q'
    have := f.lower ht (by omega)
    have := f.upper ht' (by omega)
    by_cases h₀ : B.third t < B.third t'
    · exact key 1 ht ht' htu (H.second_lt htu htu' e h₀)
    have := B.third_mono t t' hty
    have ey := B.middle_eq t t' (by omega) (by omega)
    have := H.second_eq htu htu' (by omega : B.third t = 1) (by omega)
    nlinarith [h.second_lt ht ht' ey hlt]
  · intro e₁ e₁'
    have := f.lower ht (by omega)
    have := f.upper ht (by omega)
    have := f.lower ht' (by omega)
    have := f.upper ht' (by omega)
    rw [H.second_eq htu htu' (by omega) (by omega), h.second_eq ht ht' e₁ e₁']
  · intro e hcol
    rcases ColLE.image f ht ht' hcol with h₀ | ⟨h₁, h₁'⟩ | hcol'
    · have k := key 1 ht ht' htu (H.second_lt htu htu' e h₀)
      exact ⟨by linarith, fun _ ↦ k⟩
    · have a := H.second_eq htu htu' h₁ h₁'
      have b := h.second ht ht' (B.middle_eq t t' h₁ h₁') hcol
      exact ⟨by nlinarith [b.1], fun hlt ↦ by nlinarith [b.2 hlt]⟩
    · have a := H.second htu htu' e hcol'
      rcases hcol'.1.lt_or_eq with hlt | ey
      · have k := key 1 ht ht' htu (a.2 hlt)
        exact ⟨by linarith, fun _ ↦ k⟩
      · have b := h.second ht ht' ey hcol
        exact ⟨by nlinarith [a.1, b.1], fun hlt ↦ by nlinarith [a.1, b.2 hlt]⟩

theorem isThirds_mix {f : A ⟶ B} {φ φ' : RectilinearFamily 2 (cells.obj A) (cells.obj B) 0}
    (hφ : IsThirds f φ) (hφ' : IsThirds f φ') (t : I) :
    ∃ χ, IsThirds f χ ∧ ∀ i s,
      χ.centre i s = (1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s ∧
        χ.radius i s = (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s := by
  have : Subsingleton (TopologicalSimplex 0) := ⟨fun a b ↦ Subtype.ext (funext fun k ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    exact (Fin.sum_univ_one a.1).symm.trans
      (a.2.2.trans (b.2.2.symm.trans (Fin.sum_univ_one b.1))))⟩
  let s₀ : TopologicalSimplex 0 := stdSimplex.vertex 0
  by_cases hd : ∃ q : Fin A.card, f.toFun q ≠ none
  swap
  · refine ⟨φ, hφ, fun (i : Fin A.card) s ↦ ?_⟩
    have hi : f.toFun i = none := by_contra fun hi ↦ hd ⟨i, hi⟩
    simp [φ.centre_of_none i (by rw [hφ.1]; exact hi),
      φ.radius_of_none i (by rw [hφ.1]; exact hi),
      φ'.centre_of_none i (by rw [hφ'.1]; exact hi),
      φ'.radius_of_none i (by rw [hφ'.1]; exact hi)]
  obtain ⟨q₀, hq₀⟩ := hd
  obtain ⟨r, hr, h⟩ := hφ.2 s₀
  obtain ⟨r', hr', h'⟩ := hφ'.2 s₀
  have t₀ : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have t₁ : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have hp : 0 < r := (φ.radius_pos q₀ s₀).trans_eq (hr q₀ hq₀)
  have hp' : 0 < r' := (φ'.radius_pos q₀ s₀).trans_eq (hr' q₀ hq₀)
  obtain ⟨χ, hχ, e⟩ := exists_isThirds_of_rules f
    (fun q ↦ (1 - (t : ℝ)) • φ.centre q s₀ + (t : ℝ) • φ'.centre q s₀)
    ((1 - (t : ℝ)) * r + (t : ℝ) * r')
    (by
      rcases t₀.lt_or_eq with ht | ht
      · exact add_pos_of_nonneg_of_pos (mul_nonneg t₁ hp.le) (mul_pos ht hp')
      · simp [← ht, hp])
    (fun q hq ↦ by
      have a := φ.inside q s₀ (by rw [hφ.1]; exact hq)
      have b := φ'.inside q s₀ (by rw [hφ'.1]; exact hq)
      rw [hr q hq] at a
      rw [hr' q hq] at b
      refine (add_le_add_left (norm_add_le _ _) _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg t₁, Real.norm_of_nonneg t₀]
      nlinarith)
    (h.mix h' t₀ t.2.2)
  refine ⟨χ, hχ, fun (i : Fin A.card) s ↦ ?_⟩
  obtain rfl := Subsingleton.elim s s₀
  rw [(e i s₀).1, (e i s₀).2]
  rcases hi : f.toFun i with - | u
  · simp [φ.centre_of_none i (by rw [hφ.1]; exact hi),
      φ.radius_of_none i (by rw [hφ.1]; exact hi),
      φ'.centre_of_none i (by rw [hφ'.1]; exact hi),
      φ'.radius_of_none i (by rw [hφ'.1]; exact hi)]
  · simp [hr i (by simp [hi]), hr' i (by simp [hi])]

/-- A configuration over every map obeys the rule of thirds: the coordinates, made small. -/
theorem exists_isThirds (f : A ⟶ B) : ∃ φ, IsThirds f φ := by
  let N : ℕ := ∑ q, (A.x q + A.y q)
  have hN : ∀ q, ((A.x q : ℝ) + A.y q) ≤ N := fun q ↦ by
    exact_mod_cast Finset.single_le_sum (f := fun q ↦ A.x q + A.y q) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ q)
  let d : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hd : 0 < d := by positivity
  let c : Fin A.card → EuclideanSpace ℝ (Fin 2) := fun q ↦
    WithLp.toLp 2 ![d * (A.x q : ℝ), d * (A.y q : ℝ)]
  have le' : ∀ {a b : ℕ}, a ≤ b → d * (a : ℝ) ≤ d * (b : ℝ) := fun h ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hd.le
  have lt' : ∀ {a b : ℕ}, a < b → d * (a : ℝ) + 2 * (d / 2) ≤ d * (b : ℝ) := fun {a b} h ↦ by
    have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  obtain ⟨φ, hφ, -⟩ := exists_isThirds_of_rules f c (d / 2) (by positivity)
    (fun q _ ↦ by
      refine (add_le_add_left SmallGrid.norm_le_sum _).trans ?_
      simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        abs_of_nonneg (mul_nonneg hd.le (Nat.cast_nonneg _))]
      have h₁ : d * (2 * ((N : ℝ) + 1)) = 1 := one_div_mul_cancel (by positivity)
      nlinarith [hN q])
    { first := fun _ _ _ hr ↦ ⟨le' hr.1, lt'⟩
      second_lt := fun {q q' _ _} _ _ _ hlt ↦ lt' (lt_of_not_ge fun hy ↦
        absurd hlt (not_lt.2 (A.third_mono q' q hy)))
      second_eq := fun {q q' _ _} _ _ e e' ↦ congrArg (fun a : ℕ ↦ d * (a : ℝ))
        (A.middle_eq q q' e e')
      second := fun _ _ _ hc ↦ ⟨le' hc.1, lt'⟩ }
  exact ⟨φ, hφ⟩

/-- **The rule of thirds.** -/
noncomputable def thirds : DiscRule 2 cells where
  Allowed := IsThirds
  map_eq h := h.1
  id_mem A := ⟨(cells.map_id A).symm, fun _ ↦ ⟨1, fun _ _ ↦ rfl, Rules.id⟩⟩
  comp_mem := isThirds_comp
  mix_mem := isThirds_mix
  exists_mem := exists_isThirds

end ThirdsGrid

end Canon.LittleDiscs
