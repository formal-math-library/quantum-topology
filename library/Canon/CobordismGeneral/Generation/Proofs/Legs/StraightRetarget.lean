import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightBirth

/-!
# Straight births follow a change of their last two directions

When the intervals and critical values of the last two directions of a straight birth are replaced
by others cutting a straight fold, the birth stays straight once the lower intervals are scaled up
as far as the greatest critical value has risen over the bottom of the window.  Where nothing has
changed they are not scaled.  Two straight births with the same last two directions and the same
sides of the lower intervals are joined linearly by straight ones.

## Main definitions

* `CobordismGeneral.Generation.valueExcess`: the greatest value over the bottom of the window.
* `CobordismGeneral.Generation.replaceLastTwo`: new intervals in the last two directions.
* `CobordismGeneral.Generation.IsStraightBirth.retargetGrid`: the followed intervals.

## Main results

* `CobordismGeneral.Generation.IsStraightBirth.isStraightBirth_retarget`: they are straight.
* `CobordismGeneral.Generation.IsStraightBirth.retargetGrid_eq`, `retargetGrid_comap`: starts and
  naturality.
* `CobordismGeneral.Generation.IsStraightBirth.mix`: straight births joined linearly.
-/

open Set Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

section Replace

variable {P : Type*} [TopologicalSpace P] {j : ℕ} {k : Fin (j + 2) → ℕ}

omit [TopologicalSpace P] in
/-- Values in each of `j + 2` directions given below the last two and in these. -/
def lastTwoCases {motive : Fin (j + 2) → Sort*} (top₁ : motive (Fin.last (j + 1)))
    (top₀ : motive (Fin.last j).castSucc) (below : ∀ r : Fin j, motive r.castSucc.castSucc)
    (r : Fin (j + 2)) : motive r :=
  Fin.lastCases top₁ (Fin.lastCases top₀ below) r

variable {motive : Fin (j + 2) → Sort*} (top₁ : motive (Fin.last (j + 1)))
  (top₀ : motive (Fin.last j).castSucc) (below : ∀ r : Fin j, motive r.castSucc.castSucc)

omit [TopologicalSpace P] in
/-- The value given in the last direction. -/
@[simp]
theorem lastTwoCases_last : lastTwoCases top₁ top₀ below (Fin.last (j + 1)) = top₁ :=
  Fin.lastCases_last

omit [TopologicalSpace P] in
/-- The value given in the direction before the last. -/
@[simp]
theorem lastTwoCases_castSucc_last : lastTwoCases top₁ top₀ below (Fin.last j).castSucc = top₀ :=
  (Fin.lastCases_castSucc _).trans Fin.lastCases_last

omit [TopologicalSpace P] in
/-- The values given below. -/
@[simp]
theorem lastTwoCases_castSucc_castSucc (r : Fin j) :
    lastTwoCases top₁ top₀ below r.castSucc.castSucc = below r :=
  (Fin.lastCases_castSucc _).trans (Fin.lastCases_castSucc _)

/-- The intervals below the last two directions with given ones in the last two. -/
def replaceLastTwo (L : MovingGrid P k) (G : MovingGrid P fun r ↦ k (lastDirections j r)) :
    MovingGrid P k where
  lo := lastTwoCases (motive := fun r ↦ Fin (k r + 1) → C(P, ℝ)) (G.lo 1) (G.lo 0)
    fun r ↦ L.lo r.castSucc.castSucc
  hi := lastTwoCases (motive := fun r ↦ Fin (k r + 1) → C(P, ℝ)) (G.hi 1) (G.hi 0)
    fun r ↦ L.hi r.castSucc.castSucc
  lo_lt_hi r := by
    induction r using lastTwoCases with
    | top₁ => erw [lastTwoCases_last, lastTwoCases_last]; exact G.lo_lt_hi 1
    | top₀ => erw [lastTwoCases_castSucc_last, lastTwoCases_castSucc_last]; exact G.lo_lt_hi 0
    | below r =>
      erw [lastTwoCases_castSucc_castSucc, lastTwoCases_castSucc_castSucc]; exact L.lo_lt_hi _
  monotone_lo r := by
    induction r using lastTwoCases with
    | top₁ => erw [lastTwoCases_last]; exact G.monotone_lo 1
    | top₀ => erw [lastTwoCases_castSucc_last]; exact G.monotone_lo 0
    | below r => erw [lastTwoCases_castSucc_castSucc]; exact L.monotone_lo _
  monotone_hi r := by
    induction r using lastTwoCases with
    | top₁ => erw [lastTwoCases_last]; exact G.monotone_hi 1
    | top₀ => erw [lastTwoCases_castSucc_last]; exact G.monotone_hi 0
    | below r => erw [lastTwoCases_castSucc_castSucc]; exact L.monotone_hi _

variable (L : MovingGrid P k) (G : MovingGrid P fun r ↦ k (lastDirections j r))

/-- The last two directions have the given intervals. -/
@[simp]
theorem lastTwoGrid_replaceLastTwo : lastTwoGrid (replaceLastTwo L G) = G := by
  refine MovingGrid.ext_ends (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  all_goals
    match r with
    | 0 => exact lastTwoCases_castSucc_last (motive := fun r ↦ Fin (k r + 1) → C(P, ℝ)) _ _ _
    | 1 => exact lastTwoCases_last (motive := fun r ↦ Fin (k r + 1) → C(P, ℝ)) _ _ _

/-- The lower directions keep theirs. -/
theorem replaceLastTwo_lower {r : Fin (j + 2)} (hr : (r : ℕ) < j) :
    (replaceLastTwo L G).lo r = L.lo r ∧ (replaceLastTwo L G).hi r = L.hi r := by
  obtain ⟨r, rfl⟩ : ∃ r' : Fin j, r'.castSucc.castSucc = r := ⟨⟨r, hr⟩, rfl⟩
  exact ⟨lastTwoCases_castSucc_castSucc (motive := fun r ↦ Fin (k r + 1) → C(P, ℝ)) _ _ _ r,
    lastTwoCases_castSucc_castSucc (motive := fun r ↦ Fin (k r + 1) → C(P, ℝ)) _ _ _ r⟩

omit L G in
/-- Grids agreeing in the lower and in the last two directions are equal. -/
theorem eq_of_lower_lastTwo {D D' : MovingGrid P k}
    (h : ∀ r : Fin (j + 2), (r : ℕ) < j → D.lo r = D'.lo r ∧ D.hi r = D'.hi r)
    (h' : lastTwoGrid D = lastTwoGrid D') : D = D' := by
  obtain ⟨hlo, hhi⟩ : (lastTwoGrid D).lo = (lastTwoGrid D').lo ∧
      (lastTwoGrid D).hi = (lastTwoGrid D').hi := by rw [h']; exact ⟨rfl, rfl⟩
  refine MovingGrid.ext_ends (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · induction r using Fin.lastCases with
    | last => exact congrFun hlo 1
    | cast r =>
      induction r using Fin.lastCases with
      | last => exact congrFun hlo 0
      | cast r => exact (h _ r.2).1
  · induction r using Fin.lastCases with
    | last => exact congrFun hhi 1
    | cast r =>
      induction r using Fin.lastCases with
      | last => exact congrFun hhi 0
      | cast r => exact (h _ r.2).2

/-- Replacing commutes with changes of parameters. -/
theorem replaceLastTwo_comap {P' : Type*} [TopologicalSpace P'] (φ : C(P', P)) :
    (replaceLastTwo L G).comap φ = replaceLastTwo (L.comap φ) (G.comap φ) := by
  refine eq_of_lower_lastTwo (fun r hr ↦ ?_) ?_
  · simp only [MovingGrid.comap, (replaceLastTwo_lower _ _ hr).1, (replaceLastTwo_lower _ _ hr).2,
      and_self]
  · refine Eq.trans ?_ (lastTwoGrid_replaceLastTwo _ _).symm
    exact congrArg (fun M : MovingGrid P fun r ↦ k (lastDirections j r) ↦ M.comap φ)
      (lastTwoGrid_replaceLastTwo L G)

end Replace

section Excess

variable {P : Type} [TopologicalSpace P] {l : Fin 2 → ℕ}

/-- The greatest critical value over the span, over the bottom of the window. -/
def valueExcess (G : MovingGrid P l) (μ : ℝ × P → ℝ) (s : P) : ℝ :=
  sSup ((fun X ↦ μ (X, s)) '' Icc (G.lo 0 0 s) (G.hi 0 (Fin.last _) s)) - G.lo 1 0 s

variable (G : MovingGrid P l) {μ : ℝ × P → ℝ} (hμ : Continuous μ)
include hμ

/-- The values are at most that high. -/
theorem le_valueExcess {s : P} {X : ℝ} (hX : X ∈ Icc (G.lo 0 0 s) (G.hi 0 (Fin.last _) s)) :
    μ (X, s) - G.lo 1 0 s ≤ valueExcess G μ s :=
  sub_le_sub_right (le_csSup
    (isCompact_Icc.image (hμ.comp (Continuous.prodMk_left s))).bddAbove ⟨X, hX, rfl⟩) _

/-- A bound in the open span bounds the excess. -/
theorem valueExcess_le {s : P} {e : ℝ}
    (h : ∀ X ∈ Ioo (G.lo 0 0 s) (G.hi 0 (Fin.last _) s), μ (X, s) ≤ G.lo 1 0 s + e) :
    valueExcess G μ s ≤ e := by
  have hlt : G.lo 0 0 s < G.hi 0 (Fin.last _) s :=
    (G.lo_lt_hi 0 0 s).trans_le (G.monotone_hi 0 s (Fin.zero_le _))
  refine sub_le_iff_le_add'.2 (csSup_le ((nonempty_Icc.2 hlt.le).image _) ?_)
  rintro _ ⟨X, hX, rfl⟩
  refine closure_minimal (s := Ioo (G.lo 0 0 s) (G.hi 0 (Fin.last _) s))
    (t := {X | μ (X, s) ≤ G.lo 1 0 s + e}) h
    (isClosed_le (hμ.comp (Continuous.prodMk_left s)) continuous_const) ?_
  rwa [closure_Ioo hlt.ne]

/-- The excess is continuous. -/
theorem continuous_valueExcess : Continuous (valueExcess G μ) := by
  have hle : ∀ s, G.lo 0 0 s ≤ G.hi 0 (Fin.last _) s := fun s ↦
    (G.lo_lt_hi 0 0 s).le.trans (G.monotone_hi 0 s (Fin.zero_le _))
  have e : valueExcess G μ = fun s ↦ sSup ((fun t : ℝ ↦
      μ ((1 - t) * G.lo 0 0 s + t * G.hi 0 (Fin.last _) s, s)) '' Icc 0 1) - G.lo 1 0 s := by
    funext s
    rw [valueExcess, ← segment_eq_Icc (hle s), segment_eq_image, ← image_comp]
    rfl
  rw [e]
  refine Continuous.sub (isCompact_Icc.continuous_sSup
    (f := fun s t ↦ μ ((1 - t) * G.lo 0 0 s + t * G.hi 0 (Fin.last _) s, s)) ?_)
    (ContinuousMap.continuous _)
  fun_prop

omit hμ in
/-- The excess is natural in the parameters. -/
theorem valueExcess_comap {P' : Type} [TopologicalSpace P'] (φ : C(P', P)) {ν : ℝ × P' → ℝ}
    (hν : ∀ X s, ν (X, s) = μ (X, φ s)) (s : P') :
    valueExcess (G.comap φ) ν s = valueExcess G μ (φ s) := by
  simp [valueExcess, MovingGrid.comap, hν]

end Excess

namespace IsStraightBirth

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {j : ℕ} {k : Fin (j + 2) → ℕ}
  {kk : ℕ} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
  (h : IsStraightBirth kk D μ p q) (φ : C(Q, P))
  {G : MovingGrid Q fun r ↦ k (lastDirections j r)} {ν : ℝ × Q → ℝ} {p' q' : C(Q, ℝ)}
  (hG : IsStraightFold G ν p' q')
include h hG

/-- The rise of the greatest value over the bottom of the window. -/
def valueRise : C(Q, ℝ) :=
  ⟨fun z ↦ max 0 (valueExcess G ν z - valueExcess (lastTwoGrid D) μ (φ z)), by
    have := continuous_valueExcess G (continuousOn_univ.1 hG.smooth.continuousOn)
    have := continuous_valueExcess (lastTwoGrid D) (continuousOn_univ.1 h.fold.smooth.continuousOn)
    fun_prop⟩

/-- The factor of the lower intervals. -/
def retargetRate : C(Q, ℝ) :=
  ⟨fun z ↦ √(1 + h.valueRise φ hG z / h.windowHeight (φ z)), by
    have hw : Continuous fun z ↦ h.windowHeight (φ z) := by
      unfold windowHeight
      fun_prop
    exact Real.continuous_sqrt.comp (continuous_const.add
      ((h.valueRise φ hG).continuous.div hw fun z ↦ (h.windowHeight_pos (φ z)).ne'))⟩

/-- The square of the factor is one and the relative rise. -/
theorem retargetRate_sq (z : Q) :
    h.retargetRate φ hG z ^ 2 = 1 + h.valueRise φ hG z / h.windowHeight (φ z) :=
  Real.sq_sqrt (add_nonneg zero_le_one
    (div_nonneg (le_max_left _ _) (h.windowHeight_pos (φ z)).le))

/-- The factor is positive. -/
theorem retargetRate_pos (z : Q) : 0 < h.retargetRate φ hG z :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (le_max_left _ _) (h.windowHeight_pos (φ z)).le))

/-- The intervals following new last two directions. -/
def retargetGrid : MovingGrid Q k :=
  replaceLastTwo (scaleGrid (D.comap φ) (fun _ ↦ h.retargetRate φ hG)
    fun _ ↦ h.retargetRate_pos φ hG) G

/-- The ends in a lower direction. -/
theorem retargetGrid_lower {r : Fin (j + 2)} (hr : (r : ℕ) < j) (i : Fin (k r + 1)) (z : Q) :
    (h.retargetGrid φ hG).lo r i z = h.retargetRate φ hG z * D.lo r i (φ z) ∧
      (h.retargetGrid φ hG).hi r i z = h.retargetRate φ hG z * D.hi r i (φ z) := by
  simp only [retargetGrid, (replaceLastTwo_lower _ _ hr).1, (replaceLastTwo_lower _ _ hr).2]
  exact ⟨rfl, rfl⟩

/-- **The followed intervals make a straight birth.** -/
theorem isStraightBirth_retarget (hkk : 1 ≤ kk) :
    IsStraightBirth kk (h.retargetGrid φ hG) ν p' q' where
  fold := by
    rw [retargetGrid, lastTwoGrid_replaceLastTwo]
    exact hG
  centre r hr z := by
    obtain ⟨e₁, -⟩ := h.retargetGrid_lower φ hG hr 0 z
    obtain ⟨-, e₂⟩ := h.retargetGrid_lower φ hG hr (Fin.last _) z
    obtain ⟨h₀, h₁⟩ := h.centre r hr (φ z)
    exact ⟨e₁ ▸ mul_neg_of_pos_of_neg (h.retargetRate_pos φ hG z) h₀,
      e₂ ▸ mul_pos (h.retargetRate_pos φ hG z) h₁⟩
  untimed r hr i z hz := by
    obtain ⟨e₁, e₂⟩ := h.retargetGrid_lower φ hG (r := r) (by omega) i z
    have hpos := h.retargetRate_pos φ hG z
    refine h.untimed r hr i (φ z) ⟨?_, ?_⟩
    · exact nonpos_of_mul_nonpos_right (e₁ ▸ hz.1) hpos
    · exact nonneg_of_mul_nonneg_right (e₂ ▸ hz.2) hpos
  row r hr hr' i z t ht X hX := by
    obtain ⟨e₁, e₂⟩ := h.retargetGrid_lower φ hG hr i z
    have hpos := h.retargetRate_pos φ hG z
    rw [e₁, e₂] at ht
    rw [retargetGrid, lastTwoGrid_replaceLastTwo] at hX ⊢
    have ht' : t / h.retargetRate φ hG z ∈ Icc (D.lo r i (φ z)) (D.hi r i (φ z)) := by
      constructor
      · rw [le_div_iff₀ hpos, mul_comm]
        exact ht.1
      · rw [div_le_iff₀ hpos, mul_comm]
        exact ht.2
    have hold : valueExcess (lastTwoGrid D) μ (φ z) ≤ (t / h.retargetRate φ hG z) ^ 2 :=
      valueExcess_le _ (continuousOn_univ.1 h.fold.smooth.continuousOn)
        (h.row r hr hr' i (φ z) _ ht')
    have hbig := h.windowHeight_le_sq hr hr' ht'
    have hnew := le_valueExcess G (continuousOn_univ.1 hG.smooth.continuousOn)
      (Ioo_subset_Icc_self hX)
    have hrise : valueExcess G ν z - valueExcess (lastTwoGrid D) μ (φ z) ≤ h.valueRise φ hG z :=
      le_max_right _ _
    have hmul : h.valueRise φ hG z ≤
        h.valueRise φ hG z / h.windowHeight (φ z) * (t / h.retargetRate φ hG z) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (h.windowHeight_pos (φ z))]
      exact mul_le_mul_of_nonneg_left hbig (le_max_left _ _)
    have hsq : t ^ 2 = (1 + h.valueRise φ hG z / h.windowHeight (φ z)) *
        (t / h.retargetRate φ hG z) ^ 2 := by
      rw [← h.retargetRate_sq φ hG z, ← mul_pow, mul_div_cancel₀ _ hpos.ne']
    linarith

/-- Where the last two directions are unchanged the lower ones are too. -/
theorem retargetGrid_eq {r : Fin (j + 2)} (hr : (r : ℕ) < j) (i : Fin (k r + 1)) {z : Q}
    (he : valueExcess G ν z = valueExcess (lastTwoGrid D) μ (φ z)) :
    (h.retargetGrid φ hG).lo r i z = D.lo r i (φ z) ∧
      (h.retargetGrid φ hG).hi r i z = D.hi r i (φ z) := by
  have e : h.retargetRate φ hG z = 1 := by simp [retargetRate, valueRise, he]
  simpa [e] using h.retargetGrid_lower φ hG hr i z

/-- The followed intervals are natural in the parameters. -/
theorem retargetGrid_comap {P' Q' : Type} [TopologicalSpace P'] [TopologicalSpace Q']
    {D' : MovingGrid P' k} {μ' : ℝ × P' → ℝ} {p₁ q₁ : C(P', ℝ)}
    (h' : IsStraightBirth kk D' μ' p₁ q₁) (φ' : C(Q', P'))
    {G' : MovingGrid Q' fun r ↦ k (lastDirections j r)} {ν' : ℝ × Q' → ℝ} {p₂ q₂ : C(Q', ℝ)}
    (hG' : IsStraightFold G' ν' p₂ q₂) (ψ : C(P', P)) (χ : C(Q', Q))
    (hχ : ∀ z, φ (χ z) = ψ (φ' z)) (hD : D' = D.comap ψ) (hμ : ∀ X s, μ' (X, s) = μ (X, ψ s))
    (hG₁ : G' = G.comap χ) (hν : ∀ X z, ν' (X, z) = ν (X, χ z)) :
    h'.retargetGrid φ' hG' = (h.retargetGrid φ hG).comap χ := by
  subst hD hG₁
  have hrate : h'.retargetRate φ' hG' = (h.retargetRate φ hG).comp χ := by
    refine ContinuousMap.ext fun z ↦ ?_
    have e : valueExcess (lastTwoGrid (D.comap ψ)) μ' (φ' z) =
        valueExcess (lastTwoGrid D) μ (φ (χ z)) :=
      (valueExcess_comap (lastTwoGrid D) ψ hμ (φ' z)).trans (by rw [hχ])
    simp only [retargetRate, valueRise, windowHeight, ContinuousMap.coe_mk,
      ContinuousMap.comp_apply, valueExcess_comap G χ hν, e]
    rw [hχ]
    rfl
  rw [retargetGrid, retargetGrid, replaceLastTwo_comap]
  refine congrArg (fun L ↦ replaceLastTwo L _) (MovingGrid.ext_ends
    (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_))
  · exact congrArg₂ (· * ·) (DFunLike.congr_fun hrate z) (congrArg (D.lo r i) (hχ z)).symm
  · exact congrArg₂ (· * ·) (DFunLike.congr_fun hrate z) (congrArg (D.hi r i) (hχ z)).symm

end IsStraightBirth

namespace IsStraightBirth

variable {P : Type} [TopologicalSpace P] {j : ℕ} {k : Fin (j + 2) → ℕ} {kk : ℕ}
  {D D' : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
  (h : IsStraightBirth kk D μ p q)
include h

/-- Each lower interval is on one side of zero. -/
theorem side {r : Fin (j + 2)} (hr : (r : ℕ) < j) (i : Fin (k r + 1)) (s : P) :
    D.hi r i s < 0 ∨ 0 < D.lo r i s := by
  by_contra! hn
  rcases Nat.lt_or_ge ((r : ℕ) + kk) (j + 1) with hr' | hr'
  · exact h.untimed r hr' i s ⟨hn.2, hn.1⟩
  · exact (h.windowHeight_pos s).not_ge
      ((h.windowHeight_le_sq hr hr' (t := 0) ⟨hn.2, hn.1⟩).trans_eq (by ring))

/-- **Straight births with the same last two directions and sides are joined linearly.** -/
theorem mix (hkk : 1 ≤ kk) (h' : IsStraightBirth kk D' μ p q)
    (hlast : lastTwoGrid D' = lastTwoGrid D)
    (hside : ∀ r : Fin (j + 2), (r : ℕ) < j → ∀ i s, 0 < D.lo r i s ↔ 0 < D'.lo r i s) :
    IsStraightBirth kk (D.mix D') (fun z : ℝ × P × I ↦ μ (z.1, z.2.1))
      (p.comp ⟨Prod.fst, continuous_fst⟩) (q.comp ⟨Prod.fst, continuous_fst⟩) := by
  have e : lastTwoGrid (D.mix D') =
      (lastTwoGrid D).comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P)) := by
    refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
      (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
    · have := congrArg (fun G : MovingGrid P (fun r ↦ k (lastDirections j r)) ↦ G.lo r i z.1) hlast
      simp only [lastTwoGrid] at this
      simp [lastTwoGrid, MovingGrid.mix, MovingGrid.comap, this]
      ring
    · have := congrArg (fun G : MovingGrid P (fun r ↦ k (lastDirections j r)) ↦ G.hi r i z.1) hlast
      simp only [lastTwoGrid] at this
      simp [lastTwoGrid, MovingGrid.mix, MovingGrid.comap, this]
      ring
  have hmin : ∀ {b c : ℝ} (t : I), min b c ≤ (1 - (t : ℝ)) * b + t * c := fun {b c} t ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left b c) (sub_nonneg.2 t.2.2),
      mul_le_mul_of_nonneg_left (min_le_right b c) t.2.1]
  have hmax : ∀ {b c : ℝ} (t : I), (1 - (t : ℝ)) * b + t * c ≤ max b c := fun {b c} t ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left b c) (sub_nonneg.2 t.2.2),
      mul_le_mul_of_nonneg_left (le_max_right b c) t.2.1]
  have key : ∀ {r : Fin (j + 2)}, (r : ℕ) < j → ∀ i z, ∀ t ∈ Icc ((D.mix D').lo r i z)
      ((D.mix D').hi r i z),
      (0 < t ∧ 0 < D.lo r i z.1 ∧ 0 < D'.lo r i z.1 ∧ (D.lo r i z.1 ≤ t ∨ D'.lo r i z.1 ≤ t)) ∨
        (t < 0 ∧ D.hi r i z.1 < 0 ∧ D'.hi r i z.1 < 0 ∧
          (t ≤ D.hi r i z.1 ∨ t ≤ D'.hi r i z.1)) := fun {r} hr i z t ht ↦ by
    rcases h.side hr i z.1 with hn | hp
    · have hn' := (h'.side hr i z.1).resolve_right fun hp' ↦
        ((hside r hr i z.1).2 hp').not_ge ((D.lo_lt_hi r i z.1).le.trans hn.le)
      have := ht.2.trans (hmax z.2)
      exact Or.inr ⟨this.trans_lt (max_lt hn hn'), hn, hn', le_max_iff.1 this⟩
    · have := (hmin z.2).trans ht.1
      exact Or.inl ⟨(lt_min hp ((hside r hr i z.1).1 hp)).trans_le this, hp,
        (hside r hr i z.1).1 hp, min_le_iff.1 this⟩
  refine ⟨e.symm ▸ h.fold.comap _, fun r hr z ↦ ⟨?_, ?_⟩, fun r hr i z hz ↦ ?_,
    fun r hr hr' i z t ht X hX ↦ ?_⟩
  · exact (hmax z.2).trans_lt (max_lt (h.centre r hr z.1).1 (h'.centre r hr z.1).1)
  · exact (lt_min (h.centre r hr z.1).2 (h'.centre r hr z.1).2).trans_le (hmin z.2)
  · rcases key (show (r : ℕ) < j by omega) i z 0 hz with hk | hk <;> exact lt_irrefl 0 hk.1
  rw [e] at hX ⊢
  have h₁ := fun u hu ↦ h.row r hr hr' i z.1 u hu X hX
  have h₂ := fun u hu ↦ hlast ▸ h'.row r hr hr' i z.1 u hu X (hlast.symm ▸ hX)
  change μ (X, z.1) ≤ (lastTwoGrid D).lo 1 0 z.1 + t ^ 2
  rcases key hr i z t ht with ⟨htp, hp, hp', hle | hle⟩ | ⟨htn, hn, hn', hle | hle⟩
  · nlinarith [h₁ _ ⟨le_rfl, (D.lo_lt_hi r i z.1).le⟩]
  · nlinarith [h₂ _ ⟨le_rfl, (D'.lo_lt_hi r i z.1).le⟩]
  · nlinarith [h₁ _ ⟨(D.lo_lt_hi r i z.1).le, le_rfl⟩]
  · nlinarith [h₂ _ ⟨(D'.lo_lt_hi r i z.1).le, le_rfl⟩]

end IsStraightBirth

end CobordismGeneral.Generation
