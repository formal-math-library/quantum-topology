import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeMember
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ExchangeSlices
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Sheets

/-!
# Sheets of the exchange

The grid of the exchange, with any four rows, is a sheet over the two objects on the sides of the
window.  A part of such a sheet, or of a slide between two of its parts, is admissible when the
values over each of its cuts lie on the side of its object, the critical values along the first
direction on its rows avoid the window, and zero is no critical value in a strip of the last time.

## Main definitions

* `CobordismGeneral.Exchange.exchangeObjects`: the two objects.
* `CobordismGeneral.Exchange.Sheet.IsExchange`: the sheets of the exchange.
* `CobordismGeneral.Exchange.exchangeSheet`: the grid of the exchange with any rows.

## Main results

* `CobordismGeneral.Exchange.Sheet.IsExchange.mix`: slides are sheets of the exchange.
* `CobordismGeneral.Exchange.Sheet.IsExchange.isPiece`: the criterion.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

/-! ### Vertices of a level in the directions of the plane and the last one -/

/-- The vertices of a level in the first direction of the plane. -/
def cutVertex {A G E : ℕ} (v : Fin (A + 1)) :
    Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ (planeDir j 0).castSucc + 1) :=
  ⟨v, by simp only [levelLens, levelVector_len]; simp; omega⟩

/-- The vertices of a level in the second direction of the plane. -/
def rowVertex {A G E : ℕ} (v : Fin (G + 1)) :
    Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ (planeDir j 1).castSucc + 1) :=
  ⟨v, by simp only [levelLens, levelVector_len]; simp; omega⟩

/-- The vertices of a level in the last direction. -/
def timeVertex {A G E : ℕ} (v : Fin (E + 1)) :
    Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ (Fin.last (j + 2)) + 1) :=
  ⟨v, by
    simp only [levelLens, levelVector_len, Fin.val_last]
    simp [show ¬ j + 2 < j by omega]; omega⟩

variable {A G E a b e : ℕ} (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌) (k : ⦋e⦌ ⟶ ⦋E⦌)

/-- Faces of levels act on the vertices in the three directions by the three maps. -/
theorem levelFace_vertices :
    (∀ v, levelFace j f g k (planeDir j 0).castSucc (cutVertex v) = cutVertex (f.toOrderHom v)) ∧
      (∀ v, levelFace j f g k (planeDir j 1).castSucc (rowVertex v) =
        rowVertex (g.toOrderHom v)) ∧
      ∀ v, levelFace j f g k (Fin.last (j + 2)) (timeVertex v) = timeVertex (k.toOrderHom v) := by
  suffices ∀ {i : ℕ} (r : Fin (i + 3)) (x : Fin (levelLens i ⦋a⦌ ⦋b⦌ ⦋e⦌ r + 1)),
      ((r : ℕ) = i → ∀ v : Fin (a + 1), (x : ℕ) = v →
          (levelFace i f g k r x : ℕ) = f.toOrderHom v) ∧
        ((r : ℕ) = i + 1 → ∀ v : Fin (b + 1), (x : ℕ) = v →
          (levelFace i f g k r x : ℕ) = g.toOrderHom v) ∧
        ((r : ℕ) = i + 2 → ∀ v : Fin (e + 1), (x : ℕ) = v →
          (levelFace i f g k r x : ℕ) = k.toOrderHom v) from
    ⟨fun v ↦ Fin.ext ((this _ _).1 (by simp) v rfl),
      fun v ↦ Fin.ext ((this _ _).2.1 (by simp) v rfl),
      fun v ↦ Fin.ext ((this _ _).2.2 (by simp) v rfl)⟩
  intro i
  induction i with
  | zero =>
    intro r x
    refine ⟨fun h v e ↦ ?_, fun h v e ↦ ?_, fun h v e ↦ ?_⟩
    · obtain rfl : r = 0 := Fin.ext h
      obtain rfl : x = v := Fin.ext e
      rfl
    · obtain rfl : r = 1 := Fin.ext h
      obtain rfl : x = v := Fin.ext e
      rfl
    · obtain rfl : r = 2 := Fin.ext h
      obtain rfl : x = v := Fin.ext e
      rfl
  | succ i ih =>
    intro r
    cases r using Fin.cases with
    | zero => exact fun x ↦ by simp
    | succ r =>
      intro x
      simp only [Fin.val_succ, Nat.add_right_cancel_iff, show i + 1 + 2 = i + 2 + 1 from rfl]
      exact ih r x

/-- The extreme vertices of a level are those of the extreme vertices of the three simplices. -/
theorem vertex_zero_last :
    ((cutVertex 0 : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) = 0 ∧
        (cutVertex (Fin.last A) : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) = Fin.last _) ∧
      ((rowVertex 0 : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) = 0 ∧
        (rowVertex (Fin.last G) : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) = Fin.last _) ∧
      (timeVertex 0 : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) = 0 ∧
        (timeVertex (Fin.last E) : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) = Fin.last _ := by
  refine ⟨⟨Fin.ext rfl, Fin.ext ?_⟩, ⟨Fin.ext rfl, Fin.ext ?_⟩, Fin.ext rfl, Fin.ext ?_⟩
  · simp [cutVertex, levelLens, levelVector_len]
  · simp [rowVertex, levelLens, levelVector_len]
  · simp [timeVertex, levelLens, levelVector_len, show ¬ j + 2 < j by omega]

/-- Every vertex of a level is a vertex of one of the three simplices. -/
theorem exists_vertices :
    (∀ x, ∃ v, x = (cutVertex v : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1))) ∧
      (∀ x, ∃ v, x = (rowVertex v : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1))) ∧
        ∀ x, ∃ v, x = (timeVertex v : Fin (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌ _ + 1)) := by
  refine ⟨fun x ↦ ⟨⟨x, ?_⟩, Fin.ext rfl⟩, fun x ↦ ⟨⟨x, ?_⟩, Fin.ext rfl⟩,
    fun x ↦ ⟨⟨x, ?_⟩, Fin.ext rfl⟩⟩ <;> have hx := x.2 <;>
    simp only [levelLens, levelVector_len, Fin.val_last] at hx <;>
    simp [show ¬ j + 2 < j by omega] at hx <;> omega

namespace Sheet

variable {Q : CriticalData (j + 2 + 1) → Prop} {ι : Type} {O : ObjectModels j c Q ι}
  (S : Sheet O P A G E)

/-- The left end of a cut. -/
abbrev cutLo (v : Fin (A + 1)) (p : P) : ℝ :=
  S.grid.lo (planeDir j 0).castSucc (cutVertex v) p

/-- The right end of a cut. -/
abbrev cutHi (v : Fin (A + 1)) (p : P) : ℝ :=
  S.grid.hi (planeDir j 0).castSucc (cutVertex v) p

/-- The lower end of a row. -/
abbrev rowLo (v : Fin (G + 1)) (p : P) : ℝ :=
  S.grid.lo (planeDir j 1).castSucc (rowVertex v) p

/-- The upper end of a row. -/
abbrev rowHi (v : Fin (G + 1)) (p : P) : ℝ :=
  S.grid.hi (planeDir j 1).castSucc (rowVertex v) p

/-- The lower end of a strip of the last time. -/
abbrev timeLo (v : Fin (E + 1)) (p : P) : ℝ :=
  S.grid.lo (Fin.last (j + 2)) (timeVertex v) p

/-- The upper end of a strip of the last time. -/
abbrev timeHi (v : Fin (E + 1)) (p : P) : ℝ :=
  S.grid.hi (Fin.last (j + 2)) (timeVertex v) p

variable (f₁ : ⦋a⦌ ⟶ ⦋A⦌) (g₁ : ⦋b⦌ ⟶ ⦋G⦌) (k₁ : ⦋e⦌ ⟶ ⦋E⦌) (x : P × unitInterval)

/-- The cuts of a slide. -/
theorem cut_mix (v : Fin (a + 1)) :
    (S.mix f f₁ g g₁ k k₁).cutLo v x =
        (1 - (x.2 : ℝ)) * S.cutLo (f.toOrderHom v) x.1 + x.2 * S.cutLo (f₁.toOrderHom v) x.1 ∧
      (S.mix f f₁ g g₁ k k₁).cutHi v x =
        (1 - (x.2 : ℝ)) * S.cutHi (f.toOrderHom v) x.1 + x.2 * S.cutHi (f₁.toOrderHom v) x.1 := by
  simp [cutLo, cutHi, mix, MovingGrid.mix, MovingGrid.reindex, (levelFace_vertices f g k).1 v,
    (levelFace_vertices f₁ g₁ k₁).1 v]

/-- The rows of a slide. -/
theorem row_mix (v : Fin (b + 1)) :
    (S.mix f f₁ g g₁ k k₁).rowLo v x =
        (1 - (x.2 : ℝ)) * S.rowLo (g.toOrderHom v) x.1 + x.2 * S.rowLo (g₁.toOrderHom v) x.1 ∧
      (S.mix f f₁ g g₁ k k₁).rowHi v x =
        (1 - (x.2 : ℝ)) * S.rowHi (g.toOrderHom v) x.1 + x.2 * S.rowHi (g₁.toOrderHom v) x.1 := by
  simp [rowLo, rowHi, mix, MovingGrid.mix, MovingGrid.reindex, (levelFace_vertices f g k).2.1 v,
    (levelFace_vertices f₁ g₁ k₁).2.1 v]

/-- The strips of the last time of a slide. -/
theorem time_mix (v : Fin (e + 1)) :
    (S.mix f f₁ g g₁ k k₁).timeLo v x =
        (1 - (x.2 : ℝ)) * S.timeLo (k.toOrderHom v) x.1 + x.2 * S.timeLo (k₁.toOrderHom v) x.1 ∧
      (S.mix f f₁ g g₁ k k₁).timeHi v x =
        (1 - (x.2 : ℝ)) * S.timeHi (k.toOrderHom v) x.1 + x.2 * S.timeHi (k₁.toOrderHom v) x.1 := by
  simp [timeLo, timeHi, mix, MovingGrid.mix, MovingGrid.reindex, (levelFace_vertices f g k).2.2 v,
    (levelFace_vertices f₁ g₁ k₁).2.2 v]

end Sheet

variable (hc : c ≤ j + 1) (B₀ : FramingSpace (c + 2) (j + 3))

/-- **The two objects of the exchange**, above and below the window. -/
def exchangeObjects : ObjectModels j c (CriticalData.IsInFiltration (c + 2)) Bool where
  grid := exchangeObjectGrid j
  framing := ContinuousMap.const _ B₀
  value s := if s then 1 else -1
  isModel s := isPlanarModel_exchangeObject hc s _
  hasCritical s := hasPlanarCriticalPoints_exchangeObject hc s _ _

/-- The grid of the exchange with any rows, as a sheet. -/
def exchangeSheet (Bs : Strips) (σ : C(P, ℝ)) (hσ : ∀ p, |σ p| ≤ 1) :
    Sheet (exchangeObjects hc B₀) P 3 3 1 where
  grid := stripGrid _ leftCuts rightCuts Bs σ hσ
  fn := exchangeProfile σ
  framing := ContinuousMap.const P B₀
  framing_eq _ := rfl
  tag := saddleLabel (ContinuousMap.const P B₀) (exchangeCovector P)
  word n := exchangeAbove n

variable {hc B₀}

/-- The intervals of the grid of the exchange at a vertex of each direction. -/
theorem exchangeSheet_intervals {Bs : Strips} {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1} (p : P)
    (v w : Fin 4) (u : Fin 2) :
    ((exchangeSheet hc B₀ Bs σ hσ).cutLo v p =
        (1 - σ p) / 2 * leftCuts.lo v + (1 + σ p) / 2 * rightCuts.lo v ∧
      (exchangeSheet hc B₀ Bs σ hσ).cutHi v p =
        (1 - σ p) / 2 * leftCuts.hi v + (1 + σ p) / 2 * rightCuts.hi v) ∧
    ((exchangeSheet hc B₀ Bs σ hσ).rowLo w p = Bs.lo w ∧
      (exchangeSheet hc B₀ Bs σ hσ).rowHi w p = Bs.hi w) ∧
    (exchangeSheet hc B₀ Bs σ hσ).timeLo u p = lastStrips.lo u ∧
      (exchangeSheet hc B₀ Bs σ hσ).timeHi u p = lastStrips.hi u := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Sheet.cutLo, Sheet.cutHi, Sheet.rowLo, Sheet.rowHi, Sheet.timeLo, Sheet.timeHi,
      exchangeSheet, stripGrid, ContinuousMap.coe_mk, directionStrips_planeDir_zero,
      directionStrips_planeDir_one, directionStrips_last, cutVertex, rowVertex, timeVertex] <;>
    ring

/-- **A sheet of the exchange**: its function and label, the far intervals of the lower
directions, and bounds on the intervals of the plane and of the last time. -/
structure Sheet.IsExchange (S : Sheet (exchangeObjects hc B₀) P A G E) (σ : C(P, ℝ)) : Prop where
  bound : ∀ p, |σ p| ≤ 1
  fn_eq : S.fn = exchangeProfile σ
  tag_eq : S.tag = saddleLabel S.framing (exchangeCovector P)
  lower : ∀ r : Fin (j + 2), (r : ℕ) < j → ∀ x p,
    S.grid.lo r.castSucc x p = farStrips.lo x ∧ S.grid.hi r.castSucc x p = farStrips.hi x
  cut : ∀ v p, -(9 / 2) ≤ S.cutLo v p ∧ S.cutHi v p ≤ 9 / 2
  row : ∀ v p, -2 ≤ S.rowLo v p ∧ S.rowHi v p ≤ 2
  time : ∀ v p, -(1 / 10000) ≤ S.timeLo v p ∧ S.timeHi v p ≤ 1 / 10000

/-- The sheet of the exchange is one. -/
theorem isExchange_exchangeSheet {Bs : Strips} (hBs : ∀ y, -2 ≤ Bs.lo y ∧ Bs.hi y ≤ 2)
    (σ : C(P, ℝ)) (hσ : ∀ p, |σ p| ≤ 1) :
    (exchangeSheet hc B₀ Bs σ hσ).IsExchange σ := by
  refine ⟨hσ, rfl, rfl, fun r hr x p ↦ ?_, fun v p ↦ ?_, fun v p ↦ ?_, fun v p ↦ ?_⟩
  · rw [← directionStrips_of_lt (A := leftCuts) (Bs := Bs) (r := r.castSucc) (by simpa using hr)]
    exact stripGrid_eq_of_ne (A' := rightCuts) (hσ := hσ) (by simp; omega) _ _
  · have h := exchangeGrid_first_bounds (σ := σ) (hσ := hσ)
      (k := levelLens j ⦋3⦌ ⦋3⦌ ⦋1⦌) (cutVertex v) p
    simp only [exchangeGrid, stripGrid, ContinuousMap.coe_mk, directionStrips_planeDir_zero] at h
    simpa [Sheet.cutLo, Sheet.cutHi, exchangeSheet, stripGrid] using h
  · obtain ⟨e₁, e₂⟩ := stripGrid_eq_of_ne (A := leftCuts) (A' := rightCuts) (Bs := Bs) (σ := σ)
      (hσ := hσ) (show (((planeDir j 1).castSucc : Fin (j + 3)) : ℕ) ≠ j by simp)
      (rowVertex (A := 3) (E := 1) v) p
    simp only [directionStrips_planeDir_one] at e₁ e₂
    exact ⟨(hBs v).1.trans e₁.ge, e₂.le.trans (hBs v).2⟩
  · obtain ⟨e₁, e₂⟩ := stripGrid_last (A := leftCuts) (A' := rightCuts) (Bs := Bs) (σ := σ)
      (hσ := hσ) (timeVertex (A := 3) (G := 3) v) p
    obtain ⟨h₁, h₂, -⟩ := lastStrips_bounds v
    exact ⟨h₁.trans e₁.ge, e₂.le.trans h₂⟩

variable {f g k} in
/-- A point in the span of a part has both plane coordinates within the outer cuts and rows of the
part. -/
theorem Sheet.mem_planeSpan_part (S : Sheet (exchangeObjects hc B₀) P A G E) {p : P} {z : Coord 2}
    (hz : z ∈ planeSpan (S.part f g k) p) :
    z 0 ∈ Ioo (S.cutLo (f.toOrderHom 0) p) (S.cutHi (f.toOrderHom (Fin.last a)) p) ∧
      z 1 ∈ Ioo (S.rowLo (g.toOrderHom 0) p) (S.rowHi (g.toOrderHom (Fin.last b)) p) := by
  obtain ⟨hcutv, hrowv, -⟩ := levelFace_vertices (j := j) f g k
  obtain ⟨⟨hc₀, hc₁⟩, ⟨hr₀, hr₁⟩, -⟩ := vertex_zero_last (j := j) (A := a) (G := b) (E := e)
  have h₀ := hz 0
  have h₁ := hz 1
  simp only [MovingGrid.reindex, ← hc₀, ← hc₁, hcutv] at h₀
  simp only [MovingGrid.reindex, ← hr₀, ← hr₁, hrowv] at h₁
  exact ⟨h₀, h₁⟩

namespace Sheet.IsExchange

variable {S : Sheet (exchangeObjects hc B₀) P A G E} {σ : C(P, ℝ)} (hS : S.IsExchange σ)

include hS

/-- **Slides are sheets of the exchange.** -/
theorem mix (f₁ : ⦋a⦌ ⟶ ⦋A⦌) (g₁ : ⦋b⦌ ⟶ ⦋G⦌) (k₁ : ⦋e⦌ ⟶ ⦋E⦌) :
    (S.mix f f₁ g g₁ k k₁).IsExchange (σ.comp ContinuousMap.fst) := by
  have hI : ∀ {m l u u' : ℝ} (t : unitInterval), m ≤ l → m ≤ u →
      u' = (1 - (t : ℝ)) * l + t * u → m ≤ u' :=
    fun t h h' e ↦ by subst e; nlinarith [t.2.1, t.2.2]
  have hI' : ∀ {M l u u' : ℝ} (t : unitInterval), l ≤ M → u ≤ M →
      u' = (1 - (t : ℝ)) * l + t * u → u' ≤ M :=
    fun t h h' e ↦ by subst e; nlinarith [t.2.1, t.2.2]
  refine ⟨fun x ↦ hS.bound x.1, ?_, ?_, fun r hr x p ↦ ?_, fun v p ↦ ?_, fun v p ↦ ?_,
    fun v p ↦ ?_⟩
  · funext z
    change S.fn (z.1, z.2.1) = _
    rw [hS.fn_eq]
    rfl
  · change S.tag.comp _ = _
    rw [hS.tag_eq]
    rfl
  · simp only [Sheet.mix, MovingGrid.mix, MovingGrid.reindex, ContinuousMap.coe_mk,
      (hS.lower r hr _ _).1, (hS.lower r hr _ _).2, val_levelFace_of_lt _ _ _
        (show ((r.castSucc : Fin (j + 3)) : ℕ) < j by simpa using hr)]
    constructor <;> ring
  · obtain ⟨e₁, e₂⟩ := S.cut_mix f g k f₁ g₁ k₁ p v
    exact ⟨hI p.2 (hS.cut _ _).1 (hS.cut _ _).1 e₁, hI' p.2 (hS.cut _ _).2 (hS.cut _ _).2 e₂⟩
  · obtain ⟨e₁, e₂⟩ := S.row_mix f g k f₁ g₁ k₁ p v
    exact ⟨hI p.2 (hS.row _ _).1 (hS.row _ _).1 e₁, hI' p.2 (hS.row _ _).2 (hS.row _ _).2 e₂⟩
  · obtain ⟨e₁, e₂⟩ := S.time_mix f g k f₁ g₁ k₁ p v
    exact ⟨hI p.2 (hS.time _ _).1 (hS.time _ _).1 e₁,
      hI' p.2 (hS.time _ _).2 (hS.time _ _).2 e₂⟩

variable {f g k}

/-- The plane coordinates of the span of a part are bounded. -/
theorem abs_le_of_mem_planeSpan {p : P} {z : Coord 2} (hz : z ∈ planeSpan (S.part f g k) p) :
    |z 0| ≤ 9 / 2 ∧ |z 1| ≤ 2 := by
  obtain ⟨h₀, h₁⟩ := S.mem_planeSpan_part hz
  exact ⟨abs_le.2 ⟨(hS.cut _ p).1.trans h₀.1.le, h₀.2.le.trans (hS.cut _ p).2⟩,
    abs_le.2 ⟨(hS.row _ p).1.trans h₁.1.le, h₁.2.le.trans (hS.row _ p).2⟩⟩

/-- The lower intervals of a part are far out, so their squares are large. -/
theorem lower_far {r : Fin (j + 2)} (hr : (r : ℕ) < j)
    (x : Fin (levelLens j ⦋a⦌ ⦋b⦌ ⦋e⦌ r.castSucc + 1)) (p : P)
    {t : ℝ} (ht : t ∈ Icc ((S.part f g k).lo r.castSucc x p)
      ((S.part f g k).hi r.castSucc x p)) : t ≠ 0 ∧ 400 ≤ t ^ 2 := by
  simp only [MovingGrid.reindex, (hS.lower r hr _ p).1, (hS.lower r hr _ p).2, farStrips,
    Strips.two] at ht
  split_ifs at ht <;> exact ⟨by rintro rfl; norm_num at ht, by nlinarith [ht.1, ht.2]⟩

/-- When the values over each cut lie on the side of its object, the critical values along the
first direction on the rows avoid the window and zero is no critical value in a strip, a part is
a planar model. -/
theorem isPlanarModel_part
    (hfirst : ∀ i : Fin (a + 1), ∃ w : ℝ,
      if S.word (f.toOrderHom i) then
        -(1 / 20000) ≤ w ∧ (∀ p, S.timeHi (k.toOrderHom (Fin.last e)) p ≤ w) ∧
          ∀ p x y, S.cutLo (f.toOrderHom i) p ≤ x → x ≤ S.cutHi (f.toOrderHom i) p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              w < sheared (σ p) x y
      else w ≤ 1 / 20000 ∧ (∀ p, w ≤ S.timeLo (k.toOrderHom 0) p) ∧
          ∀ p x y, S.cutLo (f.toOrderHom i) p ≤ x → x ≤ S.cutHi (f.toOrderHom i) p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              sheared (σ p) x y < w)
    (hsecond : ∀ (w : Fin (b + 1)) p x y, S.cutLo (f.toOrderHom 0) p < x →
      x < S.cutHi (f.toOrderHom (Fin.last a)) p → S.rowLo (g.toOrderHom w) p ≤ y →
      y ≤ S.rowHi (g.toOrderHom w) p → slope (σ p) (x - 3 / 16 * σ p * y) y = 0 →
      sheared (σ p) x y ∉
        Ioo (S.timeLo (k.toOrderHom 0) p) (S.timeHi (k.toOrderHom (Fin.last e)) p))
    (hzero : ∀ (u : Fin (e + 1)) p, S.cutLo (f.toOrderHom 0) p < 0 →
      0 < S.cutHi (f.toOrderHom (Fin.last a)) p → S.rowLo (g.toOrderHom 0) p < 0 →
      0 < S.rowHi (g.toOrderHom (Fin.last b)) p →
      (0 : ℝ) ∉ Icc (S.timeLo (k.toOrderHom u) p) (S.timeHi (k.toOrderHom u) p)) :
    IsPlanarModel (S.part f g k) (exchangeProfile σ) S.framing := by
  obtain ⟨hcutv, hrowv, htimev⟩ := levelFace_vertices (j := j) f g k
  obtain ⟨-, -, ht₀, ht₁⟩ := vertex_zero_last (j := j) (A := a) (G := b) (E := e)
  have hlast : ∀ p, lastSpan (S.part f g k) p =
      Ioo (S.timeLo (k.toOrderHom 0) p) (S.timeHi (k.toOrderHom (Fin.last e)) p) := fun p ↦ by
    simp only [lastSpan, MovingGrid.reindex, ← ht₀, ← ht₁, htimev]
  have hwindow : ∀ p, -(1 / 10000) ≤ (S.part f g k).lo (Fin.last (j + 2)) 0 p := fun p ↦ by
    simp only [MovingGrid.reindex, ← ht₀, htimev]
    exact (hS.time _ p).1
  have hcases := exists_vertices (j := j) (A := a) (G := b) (E := e)
  exact
    { smooth := isSmoothAlongFibres_exchangeProfile σ
      le := hc
      untimed := fun i hi x p h ↦ (hS.lower_far (by omega) x p h).1 rfl
      timed := fun i hi _ x p z hz t ht ↦ by
        have h := abs_sheared_le (hS.bound p) (hS.abs_le_of_mem_planeSpan hz).1
          (hS.abs_le_of_mem_planeSpan hz).2
        change sheared (σ p) (z 0) (z 1) - t ^ 2 ≤ _
        linarith [le_abs_self (sheared (σ p) (z 0) (z 1)), (hS.lower_far hi x p ht).2, hwindow p]
      first_plane := fun x p z hz hx hl ↦ by
        obtain ⟨v, rfl⟩ := hcases.1 x
        simp only [MovingGrid.reindex, hcutv] at hx
        rw [hlast p] at hl
        obtain ⟨w, h⟩ := hfirst v
        obtain ⟨hy₀, hy₁⟩ := (S.mem_planeSpan_part hz).2
        split_ifs at h <;> obtain ⟨-, hw, h⟩ := h <;>
          have h := h p (z 0) (z 1) hx.1 hx.2 hy₀.le hy₁.le
        · exact lt_irrefl _ ((hl.2.trans_le (hw p)).trans h)
        · exact lt_irrefl _ ((h.trans_le (hw p)).trans hl.1)
      second_plane := fun x p z hz hx hd hl ↦ by
        obtain ⟨v, rfl⟩ := hcases.2.1 x
        simp only [MovingGrid.reindex, hrowv] at hx
        rw [hlast p] at hl
        rw [fibreDeriv_exchangeProfile] at hd
        obtain ⟨⟨hx₀, hx₁⟩, -⟩ := S.mem_planeSpan_part hz
        exact hsecond v p (z 0) (z 1) hx₀ hx₁ hx.1 hx.2 (by simpa using hd) hl
      critical := fun x p z hz hd hl ↦ by
        obtain rfl := exchangeProfile_eq_zero_of_critical hd
        obtain ⟨v, rfl⟩ := hcases.2.2 x
        simp only [MovingGrid.reindex, htimev] at hl
        obtain ⟨h₀, h₁⟩ := S.mem_planeSpan_part hz
        exact hzero v p h₀.1 h₀.2 h₁.1 h₁.2 (by
          simpa [exchangeProfile, sheared, ExchangePlane.time] using hl) }

/-- A cut whose values lie on the side of its object has a window of last times, which contains
those of the object and leaves out the values over the cut and that of the object. -/
theorem exists_window (v : Fin (A + 1)) (hv : ∃ w : ℝ,
      if S.word v then
        -(1 / 20000) ≤ w ∧ (∀ p, S.timeHi (k.toOrderHom (Fin.last e)) p ≤ w) ∧
          ∀ p x y, S.cutLo v p ≤ x → x ≤ S.cutHi v p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              w < sheared (σ p) x y
      else w ≤ 1 / 20000 ∧ (∀ p, w ≤ S.timeLo (k.toOrderHom 0) p) ∧
          ∀ p x y, S.cutLo v p ≤ x → x ≤ S.cutHi v p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              sheared (σ p) x y < w) :
    ∃ m M : ℝ, -(1 / 10000) ≤ m ∧
      (∀ p (u : Fin (e + 1)), m ≤ S.timeLo (k.toOrderHom u) p ∧
        S.timeHi (k.toOrderHom u) p ≤ M) ∧
      (m ≤ lastStrips.lo (if S.word v then 0 else 1) ∧
        lastStrips.hi (if S.word v then 0 else 1) ≤ M) ∧
      (M < (if S.word v then 1 else -1) ∨ (if S.word v then 1 else -1) < m) ∧
      ∀ p x y, S.cutLo v p ≤ x → x ≤ S.cutHi v p →
        S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
          M < sheared (σ p) x y ∧ M < (if S.word v then 1 else -1) ∨
            sheared (σ p) x y < m ∧ (if S.word v then 1 else -1) < m := by
  obtain ⟨w, hw⟩ := hv
  have hmono : ∀ p (u : Fin (e + 1)),
      S.timeLo (k.toOrderHom 0) p ≤ S.timeLo (k.toOrderHom u) p ∧
        S.timeHi (k.toOrderHom u) p ≤ S.timeHi (k.toOrderHom (Fin.last e)) p := fun p u ↦
    ⟨S.grid.monotone_lo _ p (k.toOrderHom.monotone (Fin.zero_le u)),
      S.grid.monotone_hi _ p (k.toOrderHom.monotone (Fin.le_last u))⟩
  split_ifs at hw ⊢ <;> obtain ⟨hw₀, hw', hw''⟩ := hw
  · refine ⟨-(1 / 10000), min w (1 / 10000), le_rfl, fun p u ↦ ⟨(hS.time _ p).1,
      le_min ((hmono p u).2.trans (hw' p)) (hS.time _ p).2⟩, ?_,
      Or.inl ((min_le_right _ _).trans_lt (by norm_num)), fun p x y h₁ h₂ h₃ h₄ ↦
        Or.inl ⟨(min_le_left _ _).trans_lt (hw'' p x y h₁ h₂ h₃ h₄),
          (min_le_right _ _).trans_lt (by norm_num)⟩⟩
    simp only [lastStrips, Strips.two]
    norm_num
    linarith
  · refine ⟨max w (-(1 / 10000)), 1 / 10000, le_max_right _ _, fun p u ↦
      ⟨max_le ((hw' p).trans (hmono p u).1) (hS.time _ p).1, (hS.time _ p).2⟩, ?_,
      Or.inr (lt_of_lt_of_le (by norm_num) (le_max_right _ _)), fun p x y h₁ h₂ h₃ h₄ ↦
        Or.inr ⟨(hw'' p x y h₁ h₂ h₃ h₄).trans_le (le_max_left _ _),
          lt_of_lt_of_le (by norm_num) (le_max_right _ _)⟩⟩
    simp only [lastStrips, Strips.two]
    norm_num
    linarith

/-- The slice at a cut whose values lie on the side of its object slides to that object. -/
theorem exists_isSlidable (v : Fin (A + 1)) (hv : ∃ w : ℝ,
      if S.word v then
        -(1 / 20000) ≤ w ∧ (∀ p, S.timeHi (k.toOrderHom (Fin.last e)) p ≤ w) ∧
          ∀ p x y, S.cutLo v p ≤ x → x ≤ S.cutHi v p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              w < sheared (σ p) x y
      else w ≤ 1 / 20000 ∧ (∀ p, w ≤ S.timeLo (k.toOrderHom 0) p) ∧
          ∀ p x y, S.cutLo v p ≤ x → x ≤ S.cutHi v p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              sheared (σ p) x y < w) :
    ∃ m M, IsSlidable (S.part (SimplexCategory.const ⦋0⦌ ⦋A⦌ v) g k)
      (targetGrid P ((exchangeObjects hc B₀).grid (S.word v)) ⦋b⦌ ⦋e⦌) S.fn c
      ((exchangeObjects hc B₀).value (S.word v)) m M := by
  obtain ⟨m, M, hm, htime, htarget, hval, hsides⟩ := hS.exists_window v hv
  obtain ⟨-, -, htime₀⟩ := levelFace_vertices (j := j) (SimplexCategory.const ⦋0⦌ ⦋A⦌ v) g k
  refine ⟨m, M, ⟨?_, hc, fun p x ↦ ?_, fun p z hz ↦ ?_, hval, fun p r hr x ↦ ?_,
    fun r hr x p h ↦ (hS.lower_far (by omega) x p h).1 rfl,
    fun r hr _ x p t ht ↦ ⟨fun z hz ↦ ?_, ?_⟩⟩⟩
  · rw [hS.fn_eq]
    exact isSmoothAlongFibres_exchangeProfile σ
  · obtain ⟨u, rfl⟩ := (exists_vertices (A := 0) (G := b)).2.2 x
    refine ⟨?_, ?_⟩
    · simp only [MovingGrid.reindex, htime₀]
      exact htime p u
    · obtain ⟨e₁, e₂⟩ := (repeatedGrid_exchangeObject (S.word v) ⦋b⦌ ⦋e⦌ (Fin.last (j + 2))
        (timeVertex u)).2 (by simp)
      simp only [MovingGrid.comap, ContinuousMap.comp_apply, ContinuousMap.const_apply,
        exchangeObjects, e₁, e₂]
      exact htarget
  · obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := S.mem_planeSpan_part hz
    rw [hS.fn_eq]
    exact hsides p _ _ hx₀.le hx₁.le hy₀.le hy₁.le
  · have hr₁ : ((r.castSucc : Fin (j + 3)) : ℕ) < j := by simpa using hr
    obtain ⟨e₁, e₂⟩ := (repeatedGrid_exchangeObject (S.word v) ⦋b⦌ ⦋e⦌ r.castSucc x).1 hr₁
    simp only [MovingGrid.comap, ContinuousMap.comp_apply, ContinuousMap.const_apply,
      exchangeObjects, e₁, e₂]
    simp only [MovingGrid.reindex, (hS.lower r hr _ p).1, (hS.lower r hr _ p).2,
      val_levelFace_of_lt _ _ _ hr₁ x, and_self]
  · obtain ⟨hx, hy⟩ := hS.abs_le_of_mem_planeSpan hz
    rw [hS.fn_eq]
    change sheared (σ p) (z 0) (z 1) - t ^ 2 ≤ m
    linarith [le_abs_self (sheared (σ p) (z 0) (z 1)), abs_sheared_le (hS.bound p) hx hy,
      (hS.lower_far hr x p ht).2]
  · change (if S.word v then 1 else -1 : ℝ) - t ^ 2 ≤ m
    split_ifs <;> linarith [(hS.lower_far hr x p ht).2]

variable [T2Space P]

/-- **The criterion.** -/
theorem isPiece (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)
    (hside : ∀ i : Fin (a + 1), ∃ w : ℝ,
      if S.word (f.toOrderHom i) then
        -(1 / 20000) ≤ w ∧ (∀ p, S.timeHi (k.toOrderHom (Fin.last e)) p ≤ w) ∧
          ∀ p x y, S.cutLo (f.toOrderHom i) p ≤ x → x ≤ S.cutHi (f.toOrderHom i) p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              w < sheared (σ p) x y
      else w ≤ 1 / 20000 ∧ (∀ p, w ≤ S.timeLo (k.toOrderHom 0) p) ∧
          ∀ p x y, S.cutLo (f.toOrderHom i) p ≤ x → x ≤ S.cutHi (f.toOrderHom i) p →
            S.rowLo (g.toOrderHom 0) p ≤ y → y ≤ S.rowHi (g.toOrderHom (Fin.last b)) p →
              sheared (σ p) x y < w)
    (hsecond : ∀ (w : Fin (b + 1)) p x y, S.cutLo (f.toOrderHom 0) p < x →
      x < S.cutHi (f.toOrderHom (Fin.last a)) p → S.rowLo (g.toOrderHom w) p ≤ y →
      y ≤ S.rowHi (g.toOrderHom w) p → slope (σ p) (x - 3 / 16 * σ p * y) y = 0 →
      sheared (σ p) x y ∉
        Ioo (S.timeLo (k.toOrderHom 0) p) (S.timeHi (k.toOrderHom (Fin.last e)) p))
    (hzero : ∀ (u : Fin (e + 1)) p, S.cutLo (f.toOrderHom 0) p < 0 →
      0 < S.cutHi (f.toOrderHom (Fin.last a)) p → S.rowLo (g.toOrderHom 0) p < 0 →
      0 < S.rowHi (g.toOrderHom (Fin.last b)) p →
      (0 : ℝ) ∉ Icc (S.timeLo (k.toOrderHom u) p) (S.timeHi (k.toOrderHom u) p)) :
    S.IsPiece f g k := by
  have hfn : ∀ {D' : MovingGrid P (levelLens j ⦋a⦌ ⦋b⦌ ⦋e⦌)} {q : Coord 2 × P → ℝ}
      {t : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))},
      q = exchangeProfile σ → t = saddleLabel S.framing (exchangeCovector P) →
      IsPlanarModel D' (exchangeProfile σ) S.framing → ∃ h : IsPlanarModel D' q S.framing,
        HasPlanarCriticalPoints h t (CriticalData.IsInFiltration (c + 2)) := by
    rintro D' q t rfl rfl h
    refine ⟨h, fun γ ↦ hasCriticalPointsIn_exchange (fun p i l ↦ ?_) γ h _
      fun p ↦ exchangeCovector_pos (hS.bound p)⟩
    rw [S.framing_eq]
    exact hB i l
  obtain ⟨h, hQ⟩ := hfn hS.fn_eq hS.tag_eq (hS.isPlanarModel_part hside hsecond hzero)
  exact ⟨h, hQ, fun i ↦ hS.exists_isSlidable _ (hside i)⟩

end Sheet.IsExchange

end CobordismGeneral.Exchange
