import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardSheet

/-!
# The admissible parts of the two members of the exchange

On the grid of the exchange a choice of vertices is an admissible part when inner rows are used
only at the ends of the parameter and each cut only over rows where it may be used.

## Main definitions

* `CobordismGeneral.Exchange.memberSheet`: the sheet of the member at an end.

## Main results

* `CobordismGeneral.Exchange.isPiece_exchangeSheet`: the criterion.
* `CobordismGeneral.Exchange.isPiece_member_whole`, `_after`, `_column`, `_middle_left`,
  `_middle_right`, `_before_left`, `_before_right`: the parts of the members.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {hc : c ≤ j + 1}
  {B₀ : FramingSpace (c + 2) (j + 3)}

/-- The rows and the strips of the last time over which a cut may be used, by their vertices. -/
theorem isCutAt_levelFace {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌} {s : ℝ}
    {n : ℕ}
    (h : (∀ w, 3 ≤ (g.toOrderHom w : ℕ)) ∨
      ((s = 1 ∧ n = 2 ∨ s = -1 ∧ n = 1) ∧ ∀ w, 1 ≤ (g.toOrderHom w : ℕ)) ∨
      (s = 1 ∧ n = 1 ∨ s = -1 ∧ n = 2) ∧
        ((∀ w, (g.toOrderHom w : ℕ) ≤ 1) ∨ (∀ w, 2 ≤ (g.toOrderHom w : ℕ)) ∨
          (∀ w, (g.toOrderHom w : ℕ) ∈ Icc 1 2) ∧
            ((s = 1 ∧ ∀ u, 1 ≤ (k.toOrderHom u : ℕ)) ∨
              s = -1 ∧ ∀ u, (k.toOrderHom u : ℕ) = 0))) :
    IsCutAt (j := j) s n (levelFace j f g k) := by
  obtain ⟨-, hrow, htime⟩ := levelFace_vertices (j := j) f g k
  obtain ⟨-, hg, hk⟩ := exists_vertices (j := j) (A := a) (G := b) (E := e)
  have hrows : ∀ {p : ℕ → Prop}, (∀ w, p (g.toOrderHom w : ℕ)) →
      ∀ y, p (levelFace j f g k (planeDir j 1).castSucc y : ℕ) := fun {p} hp y ↦ by
    obtain ⟨w, rfl⟩ := hg y
    rw [hrow]
    exact hp w
  have htimes : ∀ {p : ℕ → Prop}, (∀ u, p (k.toOrderHom u : ℕ)) →
      ∀ y, p (levelFace j f g k (Fin.last (j + 2)) y : ℕ) := fun {p} hp y ↦ by
    obtain ⟨u, rfl⟩ := hk y
    rw [htime]
    exact hp u
  rcases h with h | ⟨hs, h⟩ | ⟨hs, h | h | ⟨h, ⟨hs', h'⟩ | ⟨hs', h'⟩⟩⟩
  exacts [Or.inl (hrows (p := (3 ≤ ·)) h), Or.inr (Or.inl ⟨hs, hrows (p := (1 ≤ ·)) h⟩),
    Or.inr (Or.inr ⟨hs, Or.inl (hrows (p := (· ≤ 1)) h)⟩),
    Or.inr (Or.inr ⟨hs, Or.inr (Or.inl (hrows (p := (2 ≤ ·)) h))⟩),
    Or.inr (Or.inr ⟨hs, Or.inr (Or.inr
      ⟨hrows (p := (· ∈ Icc 1 2)) h, Or.inl ⟨hs', htimes (p := (1 ≤ ·)) h'⟩⟩)⟩),
    Or.inr (Or.inr ⟨hs, Or.inr (Or.inr
      ⟨hrows (p := (· ∈ Icc 1 2)) h, Or.inr ⟨hs', htimes (p := (· = 0)) h'⟩⟩)⟩)]

variable {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1}

/-- **The criterion on the grid of the exchange.** -/
theorem isPiece_exchangeSheet (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) {a b e : ℕ}
    (f : ⦋a⦌ ⟶ ⦋3⦌) (g : ⦋b⦌ ⟶ ⦋3⦌) (k : ⦋e⦌ ⟶ ⦋1⦌)
    (hrows : ∀ w, (g.toOrderHom w : ℕ) ∈ Icc 1 2 → ∀ p, σ p = 1 ∨ σ p = -1)
    (hcuts : ∀ v, (f.toOrderHom v : ℕ) ∈ Icc 1 2 →
      ∀ p, IsCutAt (j := j) (σ p) (f.toOrderHom v) (levelFace j f g k)) :
    (exchangeSheet hc B₀ exchangeRows σ hσ).IsPiece f g k := by
  obtain ⟨hcut, hrow, -⟩ := levelFace_vertices (j := j) f g k
  obtain ⟨hf, hg, -⟩ := exists_vertices (j := j) (A := a) (G := b) (E := e)
  have hmodel : IsPlanarModel ((exchangeSheet hc B₀ exchangeRows σ hσ).part f g k)
      (exchangeProfile σ) (ContinuousMap.const P B₀) := by
    refine isPlanarModel_exchangeFace (hσ := hσ) (levelFace j f g k) hc (fun y hy ↦ ?_)
      (fun y hy ↦ ?_)
    · obtain ⟨w, rfl⟩ := hg y
      rw [hrow] at hy
      exact hrows w hy
    · obtain ⟨v, rfl⟩ := hf y
      rw [hcut] at hy ⊢
      exact hcuts v hy
  refine ⟨hmodel, fun γ ↦ hasCriticalPointsIn_exchange (fun p i l ↦ hB i l) γ hmodel _
      fun p ↦ exchangeCovector_pos (hσ p), fun i ↦ ?_⟩
  have hv : exchangeVertex (levelFace j f g k) i = (f.toOrderHom i : ℕ) := by
    rw [exchangeVertex, levelFace_comp, SimplexCategory.const_comp, Category.id_comp,
      Category.id_comp]
    obtain ⟨hcut₀, -⟩ :=
      levelFace_vertices (j := j) (SimplexCategory.const ⦋0⦌ ⦋3⦌ (f.toOrderHom i)) g k
    rw [← (vertex_zero_last (j := j) (A := 0) (G := b) (E := e)).1.1, hcut₀]
    rfl
  have h := isSlidable_exchangeVertex (σ := σ) (hσ := hσ) hc (levelFace j f g k)
    (fun r hr x ↦ val_levelFace_of_lt f g k hr x) i (hv ▸ hcuts i)
  rw [hv] at h
  refine ⟨_, _, Eq.mp (congrArg (fun D ↦ IsSlidable D _ _ c _ _ _) ?_) h⟩
  exact ((exchangeSheet hc B₀ exchangeRows σ hσ).part_reindex f g k _ (𝟙 _) (𝟙 _)).trans
    (by rw [Category.id_comp, Category.id_comp, SimplexCategory.const_comp])

variable (hc B₀) in
/-- The sheet of the member at an end of the parameter. -/
abbrev memberSheet (ε : ℝ) (hε : |ε| ≤ 1) : Sheet (exchangeObjects hc B₀) PUnit.{1} 3 3 1 :=
  exchangeSheet hc B₀ exchangeRows (ContinuousMap.const PUnit ε) fun _ ↦ hε

variable {ε : ℝ} {hε : |ε| ≤ 1} (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)

include hB

/-- The three rows between the ends of the first direction. -/
theorem isPiece_member_whole (h : ε = 1 ∨ ε = -1) :
    (memberSheet hc B₀ ε hε).IsPiece (between (m := 3) 0 3) (𝟙 ⦋3⦌) (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ h) fun v hv ↦ absurd hv ?_
  exact (show ∀ v : Fin 2, ¬(1 ≤ ((between (m := 3) 0 3).toOrderHom v : ℕ) ∧
    ((between (m := 3) 0 3).toOrderHom v : ℕ) ≤ 2) by decide) v

/-- The last row over all vertices of the first direction. -/
theorem isPiece_member_after (h : ε = 1 ∨ ε = -1) :
    (memberSheet hc B₀ ε hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ h) fun v hv _ ↦ isCutAt_levelFace ?_
  rcases h with rfl | rfl <;> fin_cases v <;> simp at hv
  exacts [Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩),
    Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩), Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩)]

/-- A column of the middle row over all vertices of the first direction. -/
theorem isPiece_member_column (h : ε = 1 ∨ ε = -1) {v : Fin 4} (hv : v = 1 ∨ v = 2) :
    (memberSheet hc B₀ ε hε).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ h) fun u hu _ ↦ isCutAt_levelFace ?_
  rcases h with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases u <;> simp at hu
  all_goals first
    | exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    | exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩)
    | exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩)
    | exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩)
    | exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)
    | exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩)

omit hε in
/-- The middle row of the member at `1`: the handle, and all vertices over the upper strip. -/
theorem isPiece_member_middle_left (hε : |(1 : ℝ)| ≤ 1) :
    (memberSheet hc B₀ 1 hε).IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 1 2)
        (𝟙 ⦋1⦌) ∧
      (memberSheet hc B₀ 1 hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  refine ⟨isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦
      isCutAt_levelFace ?_,
    isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦ isCutAt_levelFace ?_⟩ <;>
    rw [Set.mem_Icc] at hv <;> fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exacts [Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨by decide, Or.inl ⟨rfl, by decide⟩⟩)⟩),
    Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)]

omit hε in
/-- The middle row of the member at `-1`: the handle, and all vertices over the lower strip. -/
theorem isPiece_member_middle_right (hε : |(-1 : ℝ)| ≤ 1) :
    (memberSheet hc B₀ (-1) hε).IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2)
        (𝟙 ⦋1⦌) ∧
      (memberSheet hc B₀ (-1) hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
  refine ⟨isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦
      isCutAt_levelFace ?_,
    isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦ isCutAt_levelFace ?_⟩ <;>
    rw [Set.mem_Icc] at hv <;> fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exacts [Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨by decide, Or.inr ⟨rfl, by decide⟩⟩)⟩)]

omit hε in
/-- The first row of the member at `1` over the first cut. -/
theorem isPiece_member_before_left (hε : |(1 : ℝ)| ≤ 1) :
    (memberSheet hc B₀ 1 hε).IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 0 1)
      (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦ isCutAt_levelFace ?_
  rw [Set.mem_Icc] at hv
  fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩)

omit hε in
/-- The first row of the member at `-1` over the second cut. -/
theorem isPiece_member_before_right (hε : |(-1 : ℝ)| ≤ 1) :
    (memberSheet hc B₀ (-1) hε).IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 0 1)
      (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeSheet hB _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦ isCutAt_levelFace ?_
  rw [Set.mem_Icc] at hv
  fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)

end CobordismGeneral.Exchange
