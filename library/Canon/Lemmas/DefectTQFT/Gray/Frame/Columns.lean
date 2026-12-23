/-
Framed normal forms in two columns.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.ColumnTime
import Canon.Lemmas.DefectTQFT.Gray.Frame.FramedFill

/-!
# Framed normal forms in two columns

A grid frame reads the cube in a box of cells through a coordinate across the surfaces, a column
time and a coordinate of the level. A picture of two columns, filled with normal forms along grid
frames with the same two outer coordinates, is the picture of all their columns side by side,
read along a frame.

## Main definitions and results

* `DefectTQFT.IsLineCoord`, `DefectTQFT.gridPoint`, `DefectTQFT.exists_gridFrame`.
* `DefectTQFT.besideMark`, `DefectTQFT.besidePart`, `DefectTQFT.offCube`.
* `DefectTQFT.IsCellData`, `DefectTQFT.IsCellData.beside`.
* `DefectTQFT.IsFrameNormal.eq_off_cube`, `DefectTQFT.IsFrameNormal.fill_columns`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- An increasing piecewise affine bijection of the line that leads the unit interval from below
to above `[0, h]`. -/
structure IsLineCoord (h : ℝ) (a : ℝ → ℝ) : Prop where
  pa : IsPiecewiseAffine a
  mono : StrictMono a
  surj : Surjective a
  zero_lt : a 0 < 0
  lt_one : h < a 1

/-- The coordinates of a point in a grid. -/
def gridPoint (a : ℝ → ℝ) (τ : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a (q 0), τ (q 1, q 2), b (q 2)]

variable {a b : ℝ → ℝ} {τ τ₁ τ₂ : ℝ × ℝ → ℝ} {n n₁ n₂ : ℕ} {A C : ℝ}

/-- Grid coordinates are a frame around their box. -/
theorem exists_gridFrame (hA : 0 < A) (hC : 0 < C) (ha : IsLineCoord A a)
    (hτ : IsColumnTime n τ) (hb : IsLineCoord C b) :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 ![A, 2 * n + 1, C] ∧
      ∀ q, F q = gridPoint a τ b q := by
  obtain ⟨F, hF, hFq⟩ := exists_triangular (a := fun p => a p.1) (b := τ) (c := b)
    (ha.pa.comp IsPiecewiseAffine.fst) (fun _ _ => ha.mono) (fun _ _ => ha.surj) hτ.pa hτ.mono
    hτ.surjective hb.pa hb.mono hb.surj
  refine ⟨F, ⟨hF, fun q i hq => ?_, fun q i hq => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩, hFq⟩
  · fin_cases i <;> simp [hFq] at hq ⊢
    · simp [hq]
    · rw [hq]; exact hτ.ends 0 _ _ (.inl le_rfl)
    · simp [hq]
  · fin_cases i <;> simp [hFq] at hq ⊢
    · simp [hq]
    · rw [hq]; exact hτ.ends 1 _ _ (.inr le_rfl)
    · simp [hq]
  · fin_cases i <;> simp [hFq]
    exacts [ha.zero_lt, hτ.zero_lt 0, hb.zero_lt]
  · fin_cases i <;> simp [hFq]
    exacts [ha.lt_one, hτ.lt_one 1, hb.lt_one]
  · fin_cases i <;> simp
    exacts [hA, by positivity, hC]

/-- Points that on each axis agree, or both lie before, or both behind the unit interval, have
the same nearest point of the box in the grid. -/
theorem boxClamp_gridPoint_congr (ha : IsLineCoord A a) (hτ : IsColumnTime n τ)
    (hb : IsLineCoord C b) {p q : Fin 3 → ℝ}
    (h : ∀ i, p i = q i ∨ (p i ≤ 0 ∧ q i ≤ 0) ∨ (1 ≤ p i ∧ 1 ≤ q i)) :
    boxClamp 0 ![A, 2 * n + 1, C] (gridPoint a τ b p) =
      boxClamp 0 ![A, 2 * n + 1, C] (gridPoint a τ b q) := by
  have key : ∀ {c : ℝ → ℝ} {H x y : ℝ}, StrictMono c → c 0 < 0 → H < c 1 →
      (x = y ∨ (x ≤ 0 ∧ y ≤ 0) ∨ (1 ≤ x ∧ 1 ≤ y)) → max 0 (min H (c x)) = max 0 (min H (c y)) := by
    intro c H x y hc h₀ h₁ h
    rcases h with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [h]
    · rw [max_eq_left ((min_le_right _ _).trans ((hc.monotone hx).trans h₀.le)),
        max_eq_left ((min_le_right _ _).trans ((hc.monotone hy).trans h₀.le))]
    · rw [min_eq_left (h₁.le.trans (hc.monotone hx)), min_eq_left (h₁.le.trans (hc.monotone hy))]
  funext i
  fin_cases i
  · simpa [boxClamp, gridPoint] using key ha.mono ha.zero_lt ha.lt_one (h 0)
  · have e : τ (p 1, p 2) = τ (p 1, q 2) := by
      rcases h 2 with e | ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [e]
      · rw [← hτ.saturated (p 1) (p 2), ← hτ.saturated (p 1) (q 2),
          max_eq_left ((min_le_right _ _).trans hp), max_eq_left ((min_le_right _ _).trans hq)]
      · rw [← hτ.saturated (p 1) (p 2), ← hτ.saturated (p 1) (q 2), min_eq_left hp,
          min_eq_left hq]
    simpa [boxClamp, gridPoint, e] using
      key (hτ.mono (q 2)) (hτ.zero_lt _) (hτ.lt_one _) (h 1)
  · simpa [boxClamp, gridPoint] using key hb.mono hb.zero_lt hb.lt_one (h 2)

section Beside

variable {α : Type*}

/-- The picture `G₁` from the height `2 n + 3/2` of the axis `i` on, read `2 n + 2` lower, and
`G₀` below. -/
def besideMark (i : Fin 3) (n : ℕ) (G₀ G₁ : (Fin 3 → ℝ) → α) (r : Fin 3 → ℝ) : α :=
  if 2 * (n : ℝ) + 3 / 2 ≤ r i then G₁ (r - Pi.single i (2 * (n : ℝ) + 2)) else G₀ r

/-- The part `R₁` from the height `2 n + 3/2` of the axis `i` on, read `2 n + 2` lower, and `R₀`
below. -/
def besidePart (i : Fin 3) (n : ℕ) (R₀ R₁ : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {r | (2 * (n : ℝ) + 3 / 2 ≤ r i ∧ r - Pi.single i (2 * (n : ℝ) + 2) ∈ R₁) ∨
    (r i < 2 * (n : ℝ) + 3 / 2 ∧ r ∈ R₀)}

/-- Space without the open unit cube. -/
def offCube : Set (Fin 3 → ℝ) := {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i}

/-- Points outside the part of space without the open cube lie in it. -/
theorem notMem_offCube {r : Fin 3 → ℝ} : r ∉ offCube ↔ ∀ i, r i ∈ Ioo (0 : ℝ) 1 := by
  simp [offCube, mem_Ioo]

/-- The cells and the part only see the nearest point of the box, and the places lie in it. -/
structure IsCellData {X : Type*} (hi : Fin 3 → ℝ) (G : (Fin 3 → ℝ) → α) (R : Set (Fin 3 → ℝ))
    (π : X → Fin 3 → ℝ) : Prop where
  cell : ∀ r, G (boxClamp 0 hi r) = G r
  part : ∀ r ∉ R, r ∈ Icc 0 hi
  place : ∀ x, π x ∈ Icc 0 hi

end Beside

variable {D : DefectData.{u} 3} {M M' N S S' : DefectObj D}

/-- Cell data stacked along an axis. -/
theorem IsCellData.beside {hi hi₀ hi₁ : Fin 3 → ℝ} {G₀ G₁ : (Fin 3 → ℝ) → Mark D.Label}
    {R₀ R₁ : Set (Fin 3 → ℝ)} {π₁ : M.complex.Space → Fin 3 → ℝ}
    {π₀ : M'.complex.Space → Fin 3 → ℝ} {i : Fin 3} {n m : ℕ}
    (h₁ : IsCellData hi₁ G₁ R₁ π₁) (h₀ : IsCellData hi₀ G₀ R₀ π₀)
    (e₀ : hi₀ i = 2 * n + 1) (e₁ : hi₁ i = 2 * m + 1) (e : hi i = 2 * (n + m + 1) + 1)
    (he₀ : ∀ j, j ≠ i → hi₀ j = hi j) (he₁ : ∀ j, j ≠ i → hi₁ j = hi j) :
    IsCellData hi (besideMark i n G₀ G₁) (besidePart i n R₀ R₁)
      (tensorPlace (fun x => π₁ x + Pi.single i (2 * (n : ℝ) + 2)) π₀) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨fun r => ?_, fun r hr => ?_, fun x => ?_⟩
  · have hiff : 2 * (n : ℝ) + 3 / 2 ≤ boxClamp 0 hi r i ↔ 2 * (n : ℝ) + 3 / 2 ≤ r i := by
      simp only [boxClamp, Pi.zero_apply, e]
      grind
    by_cases h : 2 * (n : ℝ) + 3 / 2 ≤ r i
    · simp only [besideMark, hiff, if_pos h]
      rw [← h₁.cell, ← h₁.cell (r - _)]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [boxClamp, Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply, e, e₁]
        grind
      · simp only [boxClamp, Pi.sub_apply, Pi.single_eq_of_ne hj, Pi.zero_apply, he₁ j hj,
          sub_zero]
        grind
    · simp only [besideMark, hiff, if_neg h]
      rw [← h₀.cell, ← h₀.cell r]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [boxClamp, Pi.zero_apply, e, e₀]
        grind
      · simp only [boxClamp, Pi.zero_apply, he₀ j hj]
        grind
  · have hs : ∀ {u : Fin 3 → ℝ}, u ∈ Icc 0 hi₁ → u + Pi.single i (2 * (n : ℝ) + 2) ∈ Icc 0 hi := by
      intro u hu
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = i
      · subst hj; have := hu.1 j; simp at this ⊢; linarith
      · have := hu.1 j; simpa [Pi.single_eq_of_ne hj] using this
      · subst hj; have := hu.2 j; simp [e₁, e] at this ⊢; linarith
      · have := hu.2 j; simpa [Pi.single_eq_of_ne hj, he₁ j hj] using this
    by_cases h : 2 * (n : ℝ) + 3 / 2 ≤ r i
    · simpa using hs (h₁.part _ fun hn' => hr (.inl ⟨h, hn'⟩))
    · have hu := h₀.part r fun hn' => hr (.inr ⟨not_le.1 h, hn'⟩)
      refine ⟨hu.1, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; have := hu.2 j; simp [e₀, e] at this ⊢; linarith
      · exact he₀ j hj ▸ hu.2 j
  · rcases exists_tensor_point M M' x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy]
      have hu := h₁.place y
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = i
      · subst hj; have := hu.1 j; simp at this ⊢; linarith
      · have := hu.1 j; simpa [Pi.single_eq_of_ne hj] using this
      · subst hj; have := hu.2 j; simp [e₁, e] at this ⊢; linarith
      · have := hu.2 j; simpa [Pi.single_eq_of_ne hj, he₁ j hj] using this
    · rw [tensorPlace_right y x hy]
      have hu := h₀.place y
      refine ⟨hu.1, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; have := hu.2 j; simp [e₀, e] at this ⊢; linarith
      · exact he₀ j hj ▸ hu.2 j

/-- The time of the columns of `τ₂` followed by those of `τ₁`, read at a level that may be
rescaled. -/
theorem exists_columnsTime (h₁ : IsColumnTime n₁ τ₁) (h₂ : IsColumnTime n₂ τ₂) :
    ∃ σ : ℝ × ℝ → ℝ, IsPiecewiseAffine σ ∧ (∀ w, StrictMono fun v => σ (v, w)) ∧
      (∀ w, Surjective fun v => σ (v, w)) ∧
      (∀ v w, v ≤ -1 / 4 → σ (v, w) = v) ∧
      (∀ v w, 13 / 4 ≤ v → σ (v, w) = v + 2 * n₁ + 2 * n₂) ∧
      (∀ v w, 3 / 2 ≤ v →
        σ (v, w) = τ₁ (v - 2, w) + (2 * n₂ + 2) ∧ 2 * (n₂ : ℝ) + 3 / 2 ≤ σ (v, w)) ∧
      ∀ v w, v < 3 / 2 → σ (v, w) = τ₂ (v, w) ∧ σ (v, w) < 2 * (n₂ : ℝ) + 3 / 2 := by
  set σ : ℝ × ℝ → ℝ := fun p => τ₂ p + τ₁ (p.1 - 2, p.2) - (p.1 - 2) with hσ
  have up : ∀ v w, 3 / 2 ≤ v → σ (v, w) = τ₁ (v - 2, w) + (2 * n₂ + 2) := fun v w hv => by
    simp only [hσ, h₂.high v w (by linarith)]
    ring
  have down : ∀ v w, v ≤ 7 / 4 → σ (v, w) = τ₂ (v, w) := fun v w hv => by
    simp only [hσ, h₁.low (v - 2) w (by linarith)]
    ring
  have hm : ∀ w, StrictMono fun v => σ (v, w) := fun w v v' hv => by
    have lo : ∀ {x y : ℝ}, x < y → y ≤ 7 / 4 → σ (x, w) < σ (y, w) := fun hxy hy => by
      rw [down _ w (hxy.le.trans hy), down _ w hy]
      exact h₂.mono w hxy
    have hi : ∀ {x y : ℝ}, x < y → 3 / 2 ≤ x → σ (x, w) < σ (y, w) := fun {x y} hxy hx => by
      rw [up x w hx, up y w (hx.trans hxy.le)]
      have : τ₁ (x - 2, w) < τ₁ (y - 2, w) := h₁.mono w (by linarith : x - 2 < y - 2)
      linarith
    rcases le_or_gt v' (7 / 4) with h | h
    · exact lo hv h
    rcases le_or_gt (3 / 2) v with h' | h'
    · exact hi hv h'
    · exact (lo (y := 7 / 4) (by linarith) le_rfl).trans (hi h (by norm_num))
  have hlow : ∀ v w, v ≤ -1 / 4 → σ (v, w) = v := fun v w hv => by
    rw [down v w (by linarith), h₂.low v w hv]
  have hhigh : ∀ v w, 13 / 4 ≤ v → σ (v, w) = v + 2 * n₁ + 2 * n₂ := fun v w hv => by
    rw [up v w (by linarith), h₁.high _ w (by linarith)]
    ring
  have hpa : IsPiecewiseAffine σ := (h₂.pa.add (h₁.pa.comp
    ((IsPiecewiseAffine.fst.sub (IsPiecewiseAffine.const _)).prodMk IsPiecewiseAffine.snd))).sub
    (IsPiecewiseAffine.fst.sub (IsPiecewiseAffine.const _))
  have hmid : ∀ w, σ (3 / 2, w) = 2 * (n₂ : ℝ) + 3 / 2 := fun w => by
    rw [up _ w le_rfl, h₁.low _ w (by norm_num)]
    ring
  refine ⟨σ, hpa, hm, fun w u => ?_, hlow, hhigh,
    fun v w hv => ⟨up v w hv, (hmid w).symm.trans_le ((hm w).monotone hv)⟩,
    fun v w hv => ⟨down v w (by linarith), (hm w hv).trans_eq (hmid w)⟩⟩
  exact mem_range_of_exists_le_of_exists_ge
    (hpa.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    ⟨min u (-1 / 4), (hlow _ w (min_le_right _ _)).trans_le (min_le_left _ _)⟩
    ⟨max u (13 / 4), by
      simp only [hhigh _ w (le_max_right u (13 / 4))]
      linarith [le_max_left u (13 / 4), n₁.cast_nonneg (α := ℝ), n₂.cast_nonneg (α := ℝ)]⟩

variable {f₁ : M ⟶ S} {f₂ : M' ⟶ S'} {g : S ⊗ S' ⟶ N} {ν ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label}
  {σ : N.complex.Space → Fin 3 → ℝ} {F F₁ F₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
  {G G₁ G₂ : (Fin 3 → ℝ) → Mark D.Label} {R₁ R₂ : Set (Fin 3 → ℝ)}
  {π₁ : M.complex.Space → Fin 3 → ℝ} {π₂ : M'.complex.Space → Fin 3 → ℝ}

/-- A normal form along a grid frame shows its sphere off the open cube. -/
theorem IsFrameNormal.eq_off_cube {f : M ⟶ S} {ψ : S.complex.Space → Fin 3 → ℝ}
    (hτ : IsColumnTime n τ) (ha : IsLineCoord A a) (hb : IsLineCoord C b)
    (hF : ∀ q, F q = gridPoint a τ b q) (h : IsFrameNormal f ψ ν F 0 ![A, 2 * n + 1, C] G R₁ π₁)
    (d : IsCellData ![A, 2 * n + 1, C] G R₁ π₁) {p : Fin 3 → ℝ} (hp : p ∈ offCube) :
    G (F p) = ν (cubeClamp p) := by
  obtain ⟨i, hi⟩ := hp
  have hb₀ : cubeClamp p ∈ cubeBoundary :=
    ⟨fun j => ⟨cubeClamp_nonneg p j, cubeClamp_le_one p j⟩, i,
      hi.imp (fun h => by simp [cubeClamp, h]) fun h => by simp [cubeClamp, h]⟩
  refine (?_ : G (F p) = G (F (cubeClamp p))).trans (h.boundary hb₀)
  rw [← d.cell, ← d.cell (F (cubeClamp p)), hF, hF]
  refine congrArg G (boxClamp_gridPoint_congr ha hτ hb fun j => ?_)
  simp only [cubeClamp]
  grind

/-- Normal forms along grid frames put into two columns make a normal form in all their columns
side by side. -/
theorem IsFrameNormal.fill_columns
    {ψ₁ : S.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : S'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂)
    (hA : 0 < A) (hC : 0 < C) (ha : IsLineCoord A a) (hb : IsLineCoord C b)
    (ha' : a (-1 / 2) < 0) (hb' : b (-1 / 2) < 0)
    (hτ₁ : IsColumnTime n₁ τ₁) (hτ₂ : IsColumnTime n₂ τ₂)
    (hF₁ : ∀ q, F₁ q = gridPoint a τ₁ b q) (hF₂ : ∀ q, F₂ q = gridPoint a τ₂ b q)
    (hg : IsFrameNormal g σ ν F 0 ![1, 3, 1] G (besidePart 1 0 offCube offCube)
      (tensorPlace (fun x => (ψ₁.toHomeomorph x).1 + Pi.single 1 2)
        fun x => (ψ₂.toHomeomorph x).1))
    (hG : ∀ r ∈ besidePart 1 0 offCube offCube,
      G r = besideMark 1 0 (fun p => ν₂ (cubeClamp p)) (fun p => ν₁ (cubeClamp p)) r)
    (h₁ : IsFrameNormal f₁ (fun x => (ψ₁.toHomeomorph x).1) ν₁ F₁ 0 ![A, 2 * n₁ + 1, C] G₁ R₁ π₁)
    (d₁ : IsCellData ![A, 2 * n₁ + 1, C] G₁ R₁ π₁)
    (h₂ : IsFrameNormal f₂ (fun x => (ψ₂.toHomeomorph x).1) ν₂ F₂ 0 ![A, 2 * n₂ + 1, C] G₂ R₂ π₂)
    (d₂ : IsCellData ![A, 2 * n₂ + 1, C] G₂ R₂ π₂) :
    IsFramedNormal ((f₁ ⊗ₘ f₂) ≫ g) σ ν 0 ![A, 2 * (n₂ + n₁ + 1) + 1, C]
      (besideMark 1 n₂ G₂ G₁) (besidePart 1 n₂ R₂ R₁)
      (tensorPlace (fun x => π₁ x + Pi.single 1 (2 * (n₂ : ℝ) + 2)) π₂) := by
  set e : Fin 3 → ℝ := Pi.single 1 2 with he
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun i x => x + e i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y h => add_lt_add_left h _) fun i y => ⟨y - e i, sub_add_cancel y _⟩
  have hιp : ∀ p, ι p = p + e := fun p => funext (hι p)
  have hιt : IsTriangular ι :=
    .of_axisBox ⟨ι₁, ι₂, fun i x => x + e i, fun i x y h => add_lt_add_left h _, hι⟩
  set G' := besideMark 1 0 (fun p => G₂ (F₂ p)) (fun p => G₁ (F₁ p)) with hG'
  have he0 : (Pi.single 1 (2 * ((0 : ℕ) : ℝ) + 2) : Fin 3 → ℝ) = e := by simp [he]
  have hcube : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
      (p + e ∈ Icc (0 : Fin 3 → ℝ) ![1, 3, 1] ∧
        (p + e ∈ besidePart 1 0 offCube offCube → p ∈ cubeBoundary)) ∧
      (p ∈ Icc (0 : Fin 3 → ℝ) ![1, 3, 1] ∧
        (p ∈ besidePart 1 0 offCube offCube → p ∈ cubeBoundary)) := by
    intro p hp
    refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩, ⟨fun i => (hp i).1, fun i => ?_⟩, ?_⟩
    · have := hp i; fin_cases i <;> simp [he] at this ⊢ <;> linarith
    · have := hp i; fin_cases i <;> simp [he] at this ⊢ <;> linarith
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · simp only [he0, add_sub_cancel_right] at h
        obtain ⟨i, hi⟩ := h
        exact ⟨hp, i, hi.imp (fun h => le_antisymm h (hp i).1) fun h => le_antisymm (hp i).2 h⟩
      · have := (hp 1).1; simp [he] at h; linarith
    · have := hp i; fin_cases i <;> simp at this ⊢ <;> linarith
    · rintro (⟨h, -⟩ | ⟨-, i, hi⟩)
      · have := (hp 1).2; simp at h; linarith
      · exact ⟨hp, i, hi.imp (fun h => le_antisymm h (hp i).1) fun h => le_antisymm (hp i).2 h⟩
  have hfill := IsFrameNormal.fill (F := F) (G := G) (G' := G') (ι₁ := ι)
    (ι₂ := Homeomorph.refl _) hν₁ hs₁ hν₂ hs₂
    (by simpa only [hιp, Homeomorph.refl_apply, id_eq] using hg) h₁ h₂ hιt
    (.of_axisBox ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ => id, fun _ => strictMono_id,
      fun _ _ => rfl⟩)
    (fun p hp => by rw [hιp]; exact (hcube p hp).1) (fun p hp => (hcube p hp).2)
    (fun p q hp hq hpq => by
      have := congrFun hpq 1
      simp [hιp, he] at this
      linarith [(hp 1).1, (hq 1).2])
    (fun r hr => ?_) (fun p hp _ => ?_) fun p hp _ => ?_
  rotate_left
  · rw [hG r hr]
    rcases hr with ⟨h, hr⟩ | ⟨h, hr⟩
    · simp only [hG', besideMark, if_pos h]
      exact h₁.eq_off_cube hτ₁ ha hb hF₁ d₁ hr
    · simp only [hG', besideMark, if_neg (not_le.2 h)]
      exact h₂.eq_off_cube hτ₂ ha hb hF₂ d₂ hr
  · simp only [hG', besideMark]
    rw [if_pos (by simp [hιp, he]; linarith [(hp 1).1]), he0, hιp, add_sub_cancel_right]
  · simp only [hG', besideMark, Homeomorph.refl_apply, id_eq]
    rw [if_neg (by simp; linarith [(hp 1).2])]
  obtain ⟨s, s1, s2, s3, slow, shigh, sup, sdown⟩ := exists_columnsTime hτ₁ hτ₂
  obtain ⟨Ψ, hΨ, hΨq⟩ := exists_triangular (a := fun p => a p.1) (b := s) (c := b)
    (ha.pa.comp IsPiecewiseAffine.fst) (fun _ _ => ha.mono) (fun _ _ => ha.surj) s1 s2 s3
    hb.pa hb.mono hb.surj
  have hΨ₁ : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 →
      2 * (n₂ : ℝ) + 3 / 2 ≤ Ψ r 1 ∧ Ψ r - Pi.single 1 (2 * (n₂ : ℝ) + 2) = F₁ (r - e) := by
    intro r h
    refine ⟨by simpa [hΨq] using (sup _ _ h).2, funext fun i => ?_⟩
    fin_cases i <;> simp [hΨq, hF₁, gridPoint, he, (sup (r 1) (r 2) h).1]
  have hΨ₂ : ∀ r : Fin 3 → ℝ, r 1 < 3 / 2 → Ψ r 1 < 2 * (n₂ : ℝ) + 3 / 2 ∧ Ψ r = F₂ r := by
    intro r h
    refine ⟨by simpa [hΨq] using (sdown _ _ h).2, funext fun i => ?_⟩
    fin_cases i <;> simp [hΨq, hF₂, gridPoint, (sdown (r 1) (r 2) h).1]
  have h32 : 2 * ((0 : ℕ) : ℝ) + 3 / 2 = 3 / 2 := by simp
  have open₁ : ∀ p, F₁ p ∉ R₁ → ∀ i, p i ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => h₁.frame.mem_Ioo (d₁.part _ hp)
  have open₂ : ∀ p, F₂ p ∉ R₂ → ∀ i, p i ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => h₂.frame.mem_Ioo (d₂.part _ hp)
  have hn₁ : (0 : ℝ) ≤ n₁ := n₁.cast_nonneg
  have hn₂ : (0 : ℝ) ≤ n₂ := n₂.cast_nonneg
  have htr := IsFramedNormal.transport ⟨F, hfill⟩ (G' := besideMark 1 n₂ G₂ G₁)
    (R' := besidePart 1 n₂ R₂ R₁) hΨ (lo' := 0) (hi' := ![A, 2 * (n₂ + n₁ + 1) + 1, C])
    (L := fun _ => -1 / 2) (U := ![3 / 2, 7 / 2, 3 / 2])
    (fun i => by fin_cases i <;> simp <;> first | assumption | linarith)
    (fun i => by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun r i h => ?_) (fun r i h => ?_) (fun i => ?_) (fun i => ?_) (fun r => ?_) (fun r hr => ?_)
    (fun z => ?_) (fun r => ?_) fun r => ?_
  rotate_left
  · fin_cases i <;> simp [hΨq] at h ⊢ <;> rw [h]
    exact (slow _ _ (by norm_num)).trans (slow _ _ (by norm_num)).symm
  · fin_cases i <;> simp [hΨq] at h ⊢ <;> rw [h]
    exact (shigh _ _ (by norm_num)).trans (shigh _ _ (by norm_num)).symm
  · fin_cases i <;> simp [hΨq]
    exacts [ha', by rw [slow _ _ (by norm_num)]; norm_num, hb']
  · fin_cases i <;> simp [hΨq]
    exacts [ha.lt_one.trans (ha.mono (by norm_num)), by rw [shigh _ _ (by norm_num)]; linarith,
      hb.lt_one.trans (hb.mono (by norm_num))]
  · have hiff : 2 * ((0 : ℕ) : ℝ) + 3 / 2 ≤ boxClamp 0 ![1, 3, 1] r 1 ↔
        2 * ((0 : ℕ) : ℝ) + 3 / 2 ≤ r 1 := by
      simp [boxClamp]
    by_cases h : 2 * ((0 : ℕ) : ℝ) + 3 / 2 ≤ r 1
    · simp only [hG', besideMark, hiff, if_pos h]
      rw [← d₁.cell, ← d₁.cell (F₁ (r - _)), hF₁, hF₁]
      refine congrArg G₁ (boxClamp_gridPoint_congr ha hτ₁ hb fun i => ?_)
      fin_cases i <;> simp [boxClamp] at h ⊢ <;> grind
    · simp only [hG', besideMark, hiff, if_neg h]
      rw [← d₂.cell, ← d₂.cell (F₂ r), hF₂, hF₂]
      refine congrArg G₂ (boxClamp_gridPoint_congr ha hτ₂ hb fun i => ?_)
      fin_cases i <;> simp [boxClamp] at h ⊢ <;> grind
  · simp only [Set.mem_union, not_or] at hr
    have hr' := hr.1.1
    simp only [besidePart, mem_ofPred_eq, he0, h32, not_or, not_and, notMem_offCube] at hr'
    by_cases h : 3 / 2 ≤ r 1
    · have := hr'.1 h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := this i; fin_cases i <;> simp [he] at this ⊢ <;> linarith [this.1, this.2])
    · have := hr'.2 (not_le.1 h)
      refine ⟨fun i => (this i).1.le, fun i => ?_⟩
      have := this i; fin_cases i <;> simp at this ⊢ <;> linarith [this.1, this.2]
  · rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, hιp]
      exact (hcube _ fun i => Ioo_subset_Icc_self (h₁.frame.mem_Ioo
        ((F₁.apply_symm_apply _).symm ▸ d₁.place x) i)).1.1
    · rw [tensorPlace_right x z hx]
      exact (hcube _ fun i => Ioo_subset_Icc_self (h₂.frame.mem_Ioo
        ((F₂.apply_symm_apply _).symm ▸ d₂.place x) i)).2.1
  · by_cases h : 3 / 2 ≤ r 1
    · obtain ⟨hb₁, hs⟩ := hΨ₁ r h
      simp only [besideMark, hG', he0, h32, if_pos h, if_pos hb₁, hs]
    · obtain ⟨hb₂, hs⟩ := hΨ₂ r (not_le.1 h)
      rw [hs] at hb₂
      simp only [besideMark, hG', h32, if_neg h, hs, if_neg (not_le.2 hb₂)]
  · simp only [Set.mem_union, besidePart, mem_ofPred_eq, he0, h32, mem_image]
    by_cases h : 3 / 2 ≤ r 1
    · obtain ⟨hb₁, hs⟩ := hΨ₁ r h
      simp only [hb₁, hs, not_lt.2 hb₁, h, not_lt.2 h, true_and, false_and, or_false]
      constructor
      · intro hR
        by_cases hp : ∀ i, (r - e) i ∈ Icc (0 : ℝ) 1
        · exact .inl (.inr ⟨r - e, ⟨hp, hR⟩, by rw [hιp, sub_add_cancel]⟩)
        · refine .inl (.inl ?_)
          by_contra hn
          exact hp fun i => Ioo_subset_Icc_self (notMem_offCube.1 hn i)
      · rintro ((hO | ⟨p, ⟨-, hR⟩, rfl⟩) | ⟨p, ⟨hp, -⟩, rfl⟩)
        · by_contra hR
          exact notMem_offCube.2 (open₁ _ hR) hO
        · rwa [hιp, add_sub_cancel_right]
        · simp at h; linarith [(hp 1).2]
    · obtain ⟨hb₂, hs⟩ := hΨ₂ r (not_le.1 h)
      rw [hs] at hb₂
      simp only [hs, hb₂, not_le.2 hb₂, h, not_le.1 h, false_and, true_and, false_or]
      constructor
      · intro hR
        by_cases hp : ∀ i, r i ∈ Icc (0 : ℝ) 1
        · exact .inr ⟨r, ⟨hp, hR⟩, rfl⟩
        · refine .inl (.inl ?_)
          by_contra hn
          exact hp fun i => Ioo_subset_Icc_self (notMem_offCube.1 hn i)
      · rintro ((hO | ⟨p, ⟨hp, -⟩, rfl⟩) | ⟨p, ⟨-, hR⟩, rfl⟩)
        · by_contra hR
          exact notMem_offCube.2 (open₂ _ hR) hO
        · simp [hιp, he] at h; linarith [(hp 1).1]
        · exact hR
  convert htr using 2
  rename_i z
  rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [tensorPlace_left x z hx, tensorPlace_left x z hx, hιp]
    have hp := h₁.frame.mem_Ioo (show F₁ (F₁.symm (π₁ x)) ∈ _ from
      (F₁.apply_symm_apply _).symm ▸ d₁.place x) 1
    have := hΨ₁ (F₁.symm (π₁ x) + e) (by simp [he]; linarith [hp.1])
    rw [add_sub_cancel_right, F₁.apply_symm_apply] at this
    exact (sub_eq_iff_eq_add.1 this.2).symm
  · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
    have hp := h₂.frame.mem_Ioo (show F₂ (F₂.symm (π₂ x)) ∈ _ from
      (F₂.apply_symm_apply _).symm ▸ d₂.place x) 1
    have := hΨ₂ (F₂.symm (π₂ x)) (by linarith [hp.2])
    rw [F₂.apply_symm_apply] at this
    exact this.2.symm

end DefectTQFT

end
