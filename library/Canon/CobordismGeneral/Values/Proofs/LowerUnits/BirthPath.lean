import Canon.CobordismGeneral.Values.Proofs.LowerUnits.BirthProfile
import Canon.CobordismGeneral.Values.Proofs.LowerUnits.MirroredMember

/-!
# The path from the row of a birth in the exchange to the symmetric corner

At either end of the exchange the corner of the row of a birth has the strips of `birthPlane`.  The
intervals of the exchange move to those of a member of a plane grid with the window and the lower
directions of such a member, and then the plane grid and the parabola to those of the symmetric
corner.

## Main definitions

* `CobordismGeneral.Values.IsBirthEnd`: the two ends and the vertices of their corners.
* `CobordismGeneral.Values.birthPlane`, `exchangeBirthGrid`: the strips of the corner.
* `CobordismGeneral.Values.fadingGrid`, `slidingGrid`, `slidingProfile`: the paths.

## Main results

* `CobordismGeneral.Values.isBirthPlane_corner`: the strips are those of the row of a birth.
* `CobordismGeneral.Values.isRegularModel_fading`, `isTransverse_sliding`: the paths are regular.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation
open CobordismLow.Sites (pairProfile)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-! ### The vertices of the plane in `j + 3` directions -/

/-- The two directions of an index read in `j + 3` keep their vertices. -/
theorem planeIndex_plane : ∀ (j : ℕ) (i : Fin (j + 3)) (r : Fin 2), (i : ℕ) = j + r →
    ∀ (k : Fin 2 → SimplexCategory), ((planeIndex j).obj k i).len = (k r).len ∧
      ∀ (k' : Fin 2 → SimplexCategory) (θ : k' ⟶ k) (y : Fin (((planeIndex j).obj k' i).len + 1))
        (x : Fin ((k' r).len + 1)), (x : ℕ) = y →
        (((planeIndex j).map θ i).toOrderHom y : ℕ) = ((θ r).toOrderHom x : ℕ)
  | 0, i, r, h => by
    obtain rfl : i = r.castSucc := Fin.ext (h.trans (Nat.zero_add _))
    intro k
    fin_cases r
    · exact ⟨rfl, fun k' θ y x e ↦ by
        change Fin ((k' 0).len + 1) at y
        obtain rfl : x = y := Fin.ext e
        rfl⟩
    · exact ⟨rfl, fun k' θ y x e ↦ by
        change Fin ((k' 1).len + 1) at y
        obtain rfl : x = y := Fin.ext e
        rfl⟩
  | j + 1, i, r, h => by
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact planeIndex_plane j i r (by simp at h; omega)

/-- The earlier directions keep their vertices. -/
theorem planeIndex_map_far : ∀ (j : ℕ) (i : Fin (j + 3)), (i : ℕ) < j →
    ∀ {k k' : Fin 2 → SimplexCategory} (θ : k' ⟶ k) y,
      (((planeIndex j).map θ i).toOrderHom y : ℕ) = y
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h => by
    induction i using Fin.cases with
    | zero => exact fun _ _ ↦ rfl
    | succ i => exact planeIndex_map_far j i (by simp at h; omega)

variable {P : Type} [TopologicalSpace P] {k k' : Fin 2 → SimplexCategory}

/-- Extended intervals at a vertex of one of the two directions. -/
theorem cellGrid_plane_val (D : MovingGrid P fun r ↦ (k r).len) :
    ∀ (j : ℕ) (i : Fin (j + 3)) (r : Fin 2), (i : ℕ) = j + r →
      ∀ (y : Fin (((planeIndex j).obj k i).len + 1)) (x : Fin ((k r).len + 1)), (x : ℕ) = y →
      (cellGrid D j).lo i y = D.lo r x ∧ (cellGrid D j).hi i y = D.hi r x
  | 0, i, r, h => by
    obtain rfl : i = r.castSucc := Fin.ext (h.trans (Nat.zero_add _))
    fin_cases r
    · intro y x e
      change Fin ((k 0).len + 1) at y
      obtain rfl : x = y := Fin.ext e
      exact ⟨rfl, rfl⟩
    · intro y x e
      change Fin ((k 1).len + 1) at y
      obtain rfl : x = y := Fin.ext e
      exact ⟨rfl, rfl⟩
  | j + 1, i, r, h => by
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact cellGrid_plane_val D j i r (by simp at h; omega)

/-- Extended intervals at a vertex of an earlier direction. -/
theorem cellGrid_far (D : MovingGrid P fun r ↦ (k r).len) :
    ∀ (j : ℕ) (i : Fin (j + 3)), (i : ℕ) < j → ∀ y p,
      ((cellGrid D j).lo i y p = if (y : ℕ) = 0 then -8 else 7) ∧
        ((cellGrid D j).hi i y p = if (y : ℕ) = 0 then -7 else 8)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h => by
    induction i using Fin.cases with
    | zero =>
      intro y p
      change Fin 2 at y
      fin_cases y <;> exact ⟨rfl, rfl⟩
    | succ i => exact cellGrid_far D j i (by simp at h; omega)

/-- Intervals which have at the vertices of the two directions those of a plane grid. -/
def AgreesOnPlane {j : ℕ} (E : MovingGrid P fun r ↦ ((planeIndex j).obj k r).len)
    (D : MovingGrid P fun r ↦ (k r).len) : Prop :=
  ∀ (i : Fin (j + 3)) (r : Fin 2), (i : ℕ) = j + r →
    ∀ (y : Fin (((planeIndex j).obj k i).len + 1)) (x : Fin ((k r).len + 1)), (x : ℕ) = y →
    ∀ p, E.lo i y p = D.lo r x p ∧ E.hi i y p = D.hi r x p

variable {j : ℕ}

/-- Their faces agree with its faces. -/
theorem AgreesOnPlane.planeFace {E : MovingGrid P fun r ↦ ((planeIndex j).obj k r).len}
    {D : MovingGrid P fun r ↦ (k r).len} (h : AgreesOnPlane E D) (θ : k' ⟶ k) :
    AgreesOnPlane (planeFace E θ) (D.reindex fun r ↦ (θ r).toOrderHom) := fun i r hi y x hxy p ↦
  h i r hi _ _ ((planeIndex_plane j i r hi k).2 k' θ y x hxy).symm p

/-- Their spans and strips in the two directions are its. -/
theorem AgreesOnPlane.plane {E : MovingGrid P fun r ↦ ((planeIndex j).obj k r).len}
    {D : MovingGrid P fun r ↦ (k r).len} (h : AgreesOnPlane E D) (i : Fin (j + 3)) (r : Fin 2)
    (hi : (i : ℕ) = j + r) :
    (∀ p, E.lo i 0 p = D.lo r 0 p ∧ E.hi i (Fin.last _) p = D.hi r (Fin.last _) p) ∧
      ∀ y, ∃ x, ∀ p, E.lo i y p = D.lo r x p ∧ E.hi i y p = D.hi r x p := by
  have hlen := (planeIndex_plane j i r hi k).1
  refine ⟨fun p ↦ ⟨(h i r hi 0 0 rfl p).1, (h i r hi _ _ ?_ p).2⟩,
    fun y ↦ ⟨⟨y, hlen ▸ y.isLt⟩, h i r hi y _ rfl⟩⟩
  simpa using hlen.symm

/-! ### The corner of the row at an end -/

/-- An end of the exchange and the vertices of the corner of its row of a birth. -/
def IsBirthEnd (ε : ℝ) (θ : Local.pairIndex ⟶ Local.pairIndex) : Prop :=
  ε = 1 ∧ θ = 𝟙 _ ∨ ε = -1 ∧ θ = shiftVertices

/-- An end is a sign. -/
theorem IsBirthEnd.sign {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex} (h : IsBirthEnd ε θ) :
    ε = 1 ∨ ε = -1 :=
  h.imp And.left And.left

/-- Its absolute value is one. -/
theorem IsBirthEnd.abs_eq {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex} (h : IsBirthEnd ε θ) :
    |ε| = 1 := by
  rcases h.sign with rfl | rfl <;> norm_num

/-- The vertices of the corner at an end. -/
theorem IsBirthEnd.vertices {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex}
    (h : IsBirthEnd ε θ) :
    (∀ y : Fin 3, ((θ 1).toOrderHom y : ℕ) = y) ∧
      ((ε = 1 ∧ ∀ y : Fin 4, ((θ 0).toOrderHom y : ℕ) = y) ∨
        ε = -1 ∧ ∀ y : Fin 4, ((θ 0).toOrderHom y : ℕ) = y - 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ ↦ rfl, Or.inl ⟨rfl, fun _ ↦ rfl⟩⟩
  · exact ⟨fun _ ↦ rfl, Or.inr ⟨rfl,
      (by decide : ∀ y : Fin 4, (shiftCuts.toOrderHom y : ℕ) = (y : ℕ) - 1)⟩⟩

variable {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex}

/-- The strips of the exchange at an end in the plane. -/
def birthPlane (hε : |ε| ≤ 1) : MovingGrid PUnit fun r ↦ (Local.pairIndex r).len :=
  let E : MovingGrid PUnit fun r ↦ ((planeIndex 0).obj Local.pairIndex r).len :=
    exchangeGrid (j := 0) _ (ContinuousMap.const PUnit ε) fun _ ↦ hε
  { lo := fun r ↦ match r with
      | 0 => E.lo 0
      | 1 => E.lo 1
    hi := fun r ↦ match r with
      | 0 => E.hi 0
      | 1 => E.hi 1
    lo_lt_hi := fun r ↦ match r with
      | 0 => E.lo_lt_hi 0
      | 1 => E.lo_lt_hi 1
    monotone_lo := fun r ↦ match r with
      | 0 => E.monotone_lo 0
      | 1 => E.monotone_lo 1
    monotone_hi := fun r ↦ match r with
      | 0 => E.monotone_hi 0
      | 1 => E.monotone_hi 1 }

/-- **The intervals of the exchange at an end over the vertices of its corner.** -/
abbrev exchangeBirthGrid (j : ℕ) (hε : |ε| ≤ 1) (θ : Local.pairIndex ⟶ Local.pairIndex) :
    MovingGrid PUnit fun r ↦ ((planeIndex j).obj Local.pairIndex r).len :=
  planeFace (exchangeGrid (fun r ↦ ((planeIndex j).obj Local.pairIndex r).len)
    (ContinuousMap.const PUnit ε) fun _ ↦ hε) θ

/-- They agree with the strips in the plane. -/
theorem agreesOnPlane_exchangeBirthGrid (hε : |ε| ≤ 1) :
    AgreesOnPlane (exchangeBirthGrid j hε θ)
      ((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom) := by
  refine AgreesOnPlane.planeFace (fun i r hi y x hxy p ↦ ?_) θ
  fin_cases r <;>
    simp [birthPlane, exchangeGrid, stripGrid, directionStrips, hxy, show (i : ℕ) = _ from hi]

/-- A strip of the first direction over a vertex of the corner. -/
theorem birth_strips (h : IsBirthEnd ε θ) {hε : |ε| ≤ 1} {x : Fin 4} (hx : x ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).lo 0 x ⟨⟩)
      (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).hi 0 x ⟨⟩)) :
    (x = 2 ∧ ε * t ∈ Icc (13 / 32 : ℝ) (7 / 16)) ∨ ε * t ∈ Icc (-(1 / 1024) : ℝ) (1 / 1024) ∨
      ε * t ∈ Icc (7 / 2 : ℝ) (9 / 2) := by
  simp only [MovingGrid.reindex, birthPlane, exchangeGrid, stripGrid, directionStrips,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, mem_Icc] at ht
  rcases h.vertices.2 with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at ht <;> fin_cases x
  all_goals first
    | exact absurd rfl hx
    | (norm_num [leftCuts, rightCuts, Strips.four] at ht
       first
        | (refine Or.inr (Or.inl ?_); constructor <;> linarith [ht.1, ht.2])
        | (refine Or.inl ⟨rfl, ?_⟩; constructor <;> linarith [ht.1, ht.2])
        | (refine Or.inr (Or.inr ?_); constructor <;> linarith [ht.1, ht.2]))

/-- A strip of the second direction over a vertex of the corner. -/
theorem birth_rows (h : IsBirthEnd ε θ) {hε : |ε| ≤ 1} {x : Fin 3} (hx : x ≠ 2) {t : ℝ}
    (ht : t ∈ Icc (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).lo 1 x ⟨⟩)
      (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).hi 1 x ⟨⟩)) :
    t ∈ Icc (-2 : ℝ) (-(1 / 32)) ∧ (x = 0 ∧ t ≤ -1 ∨ x = 1 ∧ -(1 / 16) ≤ t) := by
  simp only [MovingGrid.reindex, birthPlane, exchangeGrid, stripGrid, directionStrips,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, mem_Icc] at ht
  rw [h.vertices.1] at ht
  rcases h.sign with rfl | rfl <;> fin_cases x
  all_goals first
    | exact absurd rfl hx
    | (norm_num [exchangeRows, Strips.four] at ht
       refine ⟨⟨?_, ?_⟩, ?_⟩
       · linarith [ht.1]
       · linarith [ht.2]
       · first
          | exact Or.inl ⟨rfl, by linarith [ht.2]⟩
          | exact Or.inr ⟨rfl, by linarith [ht.1]⟩)

/-- **The strips of a coloured face of the corner are those of the row of a birth.** -/
theorem isBirthPlane_corner (h : IsBirthEnd ε θ) (hε : |ε| ≤ 1) {d : Local.Index 2}
    (z : Local.Index.mk 1 Local.pairIndex ⟶ d) (hz : Local.face z ∈ Local.pairCorner)
    (hl : (colour z).isSome) :
    IsBirthPlane ε (faceGrid ((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom) z) := by
  obtain ⟨h₀, h₁, h₂⟩ := vertexMap_of_mem_pairCorner z hz hl
  set F := (birthPlane hε).reindex fun r ↦ (θ r).toOrderHom
  have hbetween : ∀ (p : PUnit) t, t ∈ (faceGrid F z).span p → ∀ r,
      F.lo r (Local.vertexMap z r 0) ⟨⟩ < t r ∧
        t r < F.hi r (Local.vertexMap z r (Fin.last _)) ⟨⟩ := fun p t ht r ↦ ht r
  have hfirst : ∀ y, ∀ x ∈ Icc (F.lo 0 (Local.vertexMap z 0 y) ⟨⟩)
      (F.hi 0 (Local.vertexMap z 0 y) ⟨⟩), ε * x ∈ Icc (-(1 / 1024) : ℝ) (9 / 2) := fun y x hx ↦ by
    rcases birth_strips h (h₀ y) hx with ⟨-, e⟩ | e | e <;>
      constructor <;> linarith [e.1, e.2]
  have hsecond : ∀ y, ∀ x ∈ Icc (F.lo 1 (Local.vertexMap z 1 y) ⟨⟩)
      (F.hi 1 (Local.vertexMap z 1 y) ⟨⟩), x ∈ Icc (-2 : ℝ) (-(1 / 32)) := fun y x hx ↦
    (birth_rows h (h₁ y) hx).1
  refine ⟨fun p t ht ↦ ⟨?_, ?_⟩, fun y p t ht hy ↦ ?_, fun y p t ht hy ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := hbetween p t ht 0
    have a := hfirst 0 _ ⟨le_rfl, (F.lo_lt_hi 0 _ _).le⟩
    have b := hfirst (Fin.last _) _ ⟨(F.lo_lt_hi 0 _ _).le, le_rfl⟩
    rcases h.sign with rfl | rfl <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
  · obtain ⟨e₁, e₂⟩ := hbetween p t ht 1
    have a := hsecond 0 _ ⟨le_rfl, (F.lo_lt_hi 1 _ _).le⟩
    have b := hsecond (Fin.last _) _ ⟨(F.lo_lt_hi 1 _ _).le, le_rfl⟩
    constructor <;> linarith [a.1, b.2]
  · rcases birth_strips (hε := hε) h (h₀ y) hy with ⟨hx, e⟩ | e | e
    · refine Or.inr (Or.inr ⟨e, ?_⟩)
      have hr := h₂.resolve_left fun h₂ ↦ h₂ y hx
      obtain ⟨e₁, -⟩ := hbetween p t ht 1
      have := birth_rows h (h₁ 0) ⟨le_rfl, (F.lo_lt_hi 1 (Local.vertexMap z 1 0) ⟨⟩).le⟩
      rcases this.2 with ⟨e', -⟩ | ⟨-, e'⟩
      · exact absurd e' (hr 0)
      · linarith
    · exact Or.inl e.2
    · exact Or.inr (Or.inl e.1)
  · exact (birth_rows (hε := hε) h (h₁ y) hy).2.imp And.right And.right

/-! ### Removing the factor and the shear -/

/-- The factor moves to one in the first half. -/
def fadingFactor : C(I, ℝ) := ⟨fun t ↦ min (2 * (t : ℝ)) 1, by fun_prop⟩

/-- The rest of the data move in the second half. -/
def fadingTime : C(I, I) :=
  ⟨fun t ↦ ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩,
    by fun_prop⟩

/-- The shear then goes away. -/
def fadingShear : C(I, ℝ) := ⟨fun t ↦ 3 / 16 * (1 - (fadingTime t : ℝ)), by fun_prop⟩

/-- The intervals of the exchange moving to those of a plane grid. -/
def fadingGrid (j : ℕ) (hε : |ε| ≤ 1) (θ : Local.pairIndex ⟶ Local.pairIndex) :
    MovingGrid I fun r ↦ ((planeIndex j).obj Local.pairIndex r).len :=
  ((exchangeBirthGrid j hε θ).mix
    (cellGrid ((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom) j)).comap
      ⟨fun t ↦ (⟨⟩, fadingTime t), by fun_prop⟩

/-- In the plane they do not move. -/
theorem agreesOnPlane_fadingGrid (hε : |ε| ≤ 1) :
    AgreesOnPlane (fadingGrid j hε θ)
      (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).comap
        (ContinuousMap.const I ⟨⟩)) := fun i r hi y x hxy p ↦ by
  obtain ⟨e₁, e₂⟩ := agreesOnPlane_exchangeBirthGrid (θ := θ) hε i r hi y x hxy ⟨⟩
  obtain ⟨f₁, f₂⟩ := cellGrid_plane_val ((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom) j i r hi
    y x hxy
  simp only [fadingGrid, MovingGrid.comap, MovingGrid.mix, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, e₁, e₂, f₁, f₂]
  constructor <;> ring

variable {c : ℕ}

/-- **The models on the way.** -/
theorem isRegularModel_fading (h : IsBirthEnd ε θ) (hε : |ε| ≤ 1) (hc : c ≤ j + 1)
    (B : C(I, FramingSpace (c + 2) (j + 3))) {d : Local.Index 2}
    (z : Local.Index.mk 1 Local.pairIndex ⟶ d) (hz : Local.face z ∈ Local.pairCorner)
    (hl : (colour z).isSome) :
    IsRegularModel (planeFace (fadingGrid j hε θ) z.2.unop)
      (birthProfile ε fadingFactor fadingShear) B := by
  have hD := isBirthPlane_corner h hε z hz hl
  refine isRegularModel_birthProfile h.sign hc
    (D₀ := faceGrid (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).comap
      (ContinuousMap.const I ⟨⟩)) z)
    ((agreesOnPlane_fadingGrid hε).planeFace z.2.unop).plane
    ⟨fun p t ht ↦ hD.span ⟨⟩ t ht, fun y p t ht hy ↦ hD.first y ⟨⟩ t ht hy,
      fun y p t ht hy ↦ hD.second y ⟨⟩ t ht hy⟩ fun t ↦ ?_
  let E := exchangeGrid (fun r ↦ ((planeIndex j).obj Local.pairIndex r).len)
    (ContinuousMap.const PUnit ε) fun _ ↦ hε
  have hσ : ∀ p, |ContinuousMap.const PUnit ε p| ≤ 1 := fun _ ↦ hε
  have hlast : ∀ y, -(1 / 10000) ≤ E.lo (Fin.last (j + 2)) y ⟨⟩ ∧
      E.hi (Fin.last (j + 2)) y ⟨⟩ ≤ 1 / 10000 := fun y ↦ by
    obtain ⟨e₁, e₂⟩ := stripGrid_last (A := leftCuts) (A' := rightCuts) (Bs := exchangeRows)
      (hσ := hσ) (k := fun r ↦ ((planeIndex j).obj Local.pairIndex r).len) y ⟨⟩
    exact ⟨(lastStrips_bounds _).1.trans e₁.ge, e₂.le.trans (lastStrips_bounds _).2.1⟩
  have hfar : ∀ i : Fin (j + 3), (i : ℕ) < j → ∀ y,
      E.lo i y ⟨⟩ = (if (y : ℕ) = 0 then -21 else 20) ∧
        E.hi i y ⟨⟩ = (if (y : ℕ) = 0 then -20 else 21) := fun i hi y ↦ by
    obtain ⟨e₁, e₂⟩ := stripGrid_eq_of_ne (A := leftCuts) (A' := rightCuts) (Bs := exchangeRows)
      (hσ := hσ)
      (k := fun r ↦ ((planeIndex j).obj Local.pairIndex r).len) hi.ne y ⟨⟩
    rw [directionStrips_of_lt hi] at e₁ e₂
    exact ⟨e₁, e₂⟩
  obtain ⟨ht₀, ht₁⟩ := t.2
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · have hv : (fadingTime t : ℝ) = 0 := max_eq_right (by linarith)
    refine ⟨1 / 10000, 20, Or.inl ⟨?_, ?_, rfl, rfl⟩, ⟨?_, ?_⟩, fun i hi y x hx ↦ ?_⟩
    · simp [fadingShear, hv]
    · exact ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩
    · simpa [planeFace, MovingGrid.reindex, fadingGrid, MovingGrid.comap, MovingGrid.mix, hv]
        using (hlast _).1
    · simpa [planeFace, MovingGrid.reindex, fadingGrid, MovingGrid.comap, MovingGrid.mix, hv]
        using (hlast _).2
    · simp only [planeFace, MovingGrid.reindex, fadingGrid, MovingGrid.comap, MovingGrid.mix,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv, sub_zero, one_mul, zero_mul, add_zero,
        mem_Icc] at hx
      rw [(hfar i hi _).1, (hfar i hi _).2] at hx
      split_ifs at hx
      · exact le_abs.2 (Or.inr (by linarith [hx.2]))
      · exact le_abs.2 (Or.inl hx.1)
  · obtain ⟨hv₀, hv₁⟩ := (fadingTime t).2
    refine ⟨1 / 100, 7, Or.inr ⟨?_, ?_, rfl, rfl⟩, ⟨?_, ?_⟩, fun i hi y x hx ↦ ?_⟩
    · exact min_eq_right (by linarith)
    · change 3 / 16 * (1 - (fadingTime t : ℝ)) ∈ Icc (0 : ℝ) (3 / 16)
      constructor <;> linarith
    · simp only [planeFace, MovingGrid.reindex, fadingGrid, MovingGrid.comap, MovingGrid.mix,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, (cellGrid_last _ j _ _).1]
      nlinarith [(hlast (((planeIndex j).map θ (Fin.last (j + 2))).toOrderHom
        (((planeIndex j).map z.2.unop (Fin.last (j + 2))).toOrderHom 0))).1]
    · simp only [planeFace, MovingGrid.reindex, fadingGrid, MovingGrid.comap, MovingGrid.mix,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, (cellGrid_last _ j _ _).2]
      nlinarith [(hlast (((planeIndex j).map θ (Fin.last (j + 2))).toOrderHom
        (((planeIndex j).map z.2.unop (Fin.last (j + 2))).toOrderHom (Fin.last _)))).2]
    · simp only [planeFace, MovingGrid.reindex, fadingGrid, MovingGrid.comap, MovingGrid.mix,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_Icc] at hx
      rw [(hfar i hi _).1, (hfar i hi _).2, (cellGrid_far _ j i hi _ _).1,
        (cellGrid_far _ j i hi _ _).2, planeIndex_map_far j i hi θ] at hx
      split_ifs at hx
      · exact le_abs.2 (Or.inr (by linarith [hx.2]))
      · exact le_abs.2 (Or.inl (by linarith [hx.1]))

/-! ### Sliding to the symmetric corner -/

/-- The strips of the corner moving to the symmetric ones. -/
def slidingGrid (hε : |ε| ≤ 1) (θ : Local.pairIndex ⟶ Local.pairIndex) :
    MovingGrid I fun r ↦ (Local.pairIndex r).len :=
  (((birthPlane hε).reindex fun r ↦ (θ r).toOrderHom).mix symmetricGrid).comap
    ⟨fun t ↦ (⟨⟩, t), by fun_prop⟩

/-- The parabola moving to the symmetric one. -/
def slidingProfile (ε : ℝ) (x : ℝ × I) : ℝ :=
  x.1 ^ 2 - (1 - (x.2 : ℝ)) * ε * x.1 - 6 / 5 * x.2

/-- The sliding parabola is smooth. -/
theorem isSmoothAlongFibres_slidingProfile (ε : ℝ) :
    IsSmoothAlongFibres (slidingProfile ε) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦ z.1 ^ 2 - (1 - z.2) * ε * z.1 - 6 / 5 * z.2) (by fun_prop)
    (φ := fun t : I ↦ (t : ℝ)) continuous_subtype_val _

/-- A strip of the moving first direction over a vertex of the corner. -/
theorem sliding_strips (h : IsBirthEnd ε θ) {hε : |ε| ≤ 1} {x : Fin 4} (hx : x ≠ 0) {t : ℝ}
    {v : I} (ht : t ∈ Icc ((slidingGrid hε θ).lo 0 x v) ((slidingGrid hε θ).hi 0 x v)) :
    (x = 2 ∧ ε * t ∈ Icc (13 / 32 * (1 - (v : ℝ)) - v / 64) (7 / 16 * (1 - v) + v / 64)) ∨
      ε * t ∈ Icc (-(1 / 1024) * (1 - (v : ℝ)) - 2 * v) (1 / 1024 * (1 - v) - 3 / 2 * v) ∨
      ε * t ∈ Icc (7 / 2 * (1 - (v : ℝ)) + 3 / 2 * v) (9 / 2 * (1 - v) + 2 * v) := by
  simp only [slidingGrid, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex, birthPlane,
    exchangeGrid, stripGrid, directionStrips, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, symmetricGrid, Sites.Exchange.boxGrid, mem_Icc] at ht
  rcases h.vertices.2 with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at ht <;> fin_cases x
  all_goals first
    | exact absurd rfl hx
    | (norm_num [leftCuts, rightCuts, Strips.four] at ht
       first
        | (refine Or.inr (Or.inl ?_); constructor <;> linarith [ht.1, ht.2])
        | (refine Or.inl ⟨rfl, ?_⟩; constructor <;> linarith [ht.1, ht.2])
        | (refine Or.inr (Or.inr ?_); constructor <;> linarith [ht.1, ht.2]))

/-- A strip of the moving second direction over a vertex of the corner. -/
theorem sliding_rows (h : IsBirthEnd ε θ) {hε : |ε| ≤ 1} {x : Fin 3} (hx : x ≠ 2) {t : ℝ}
    {v : I} (ht : t ∈ Icc ((slidingGrid hε θ).lo 1 x v) ((slidingGrid hε θ).hi 1 x v)) :
    t ∈ Icc (-3 : ℝ) (-(1 / 32) * (1 - (v : ℝ)) + v / 8) ∧
      (x = 0 ∧ t ≤ -1 - v ∨ x = 1 ∧ -(1 / 16) * (1 - (v : ℝ)) + v / 16 ≤ t) := by
  simp only [slidingGrid, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex, birthPlane,
    exchangeGrid, stripGrid, directionStrips, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, symmetricGrid, Sites.Exchange.boxGrid, mem_Icc] at ht
  obtain ⟨hv₀, hv₁⟩ := v.2
  rw [h.vertices.1] at ht
  rcases h.sign with rfl | rfl <;> fin_cases x
  all_goals first
    | exact absurd rfl hx
    | (norm_num [exchangeRows, Strips.four] at ht
       refine ⟨⟨?_, ?_⟩, ?_⟩
       · linarith [ht.1]
       · linarith [ht.2]
       · first
          | exact Or.inl ⟨rfl, by linarith [ht.2]⟩
          | exact Or.inr ⟨rfl, by linarith [ht.1]⟩)

/-- **The faces of the corner stay transverse while they slide.** -/
theorem isTransverse_sliding (h : IsBirthEnd ε θ) (hε : |ε| ≤ 1) {d : Local.Index 2}
    (z : Local.Index.mk 1 Local.pairIndex ⟶ d) (hz : Local.face z ∈ Local.pairCorner)
    (hl : (colour z).isSome) :
    IsTransverse (faceGrid (slidingGrid hε θ) z) (slidingProfile ε) := by
  obtain ⟨h₀, h₁, h₂⟩ := vertexMap_of_mem_pairCorner z hz hl
  have hε2 : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  have hform : ∀ Y (v : I), slidingProfile ε (Y, v) =
      (ε * Y) ^ 2 - (1 - (v : ℝ)) * (ε * Y) - 6 / 5 * v := fun Y v ↦ by
    rw [slidingProfile, mul_pow, sq ε, hε2]
    ring
  have hspan : ∀ v t, t ∈ (faceGrid (slidingGrid hε θ) z).span v →
      |t 0| ≤ 5 ∧ t 1 ∈ Icc (-3 : ℝ) (1 / 8) ∧ t 1 ≤ -(1 / 32) * (1 - (v : ℝ)) + v / 8 := by
    intro v t ht
    obtain ⟨hv₀, hv₁⟩ := v.2
    obtain ⟨e₀, e₁⟩ : (slidingGrid hε θ).lo 0 (Local.vertexMap z 0 0) v < t 0 ∧
        t 0 < (slidingGrid hε θ).hi 0 (Local.vertexMap z 0 (Fin.last _)) v := ht 0
    obtain ⟨e₂, e₃⟩ : (slidingGrid hε θ).lo 1 (Local.vertexMap z 1 0) v < t 1 ∧
        t 1 < (slidingGrid hε θ).hi 1 (Local.vertexMap z 1 (Fin.last _)) v := ht 1
    have a := sliding_strips h (h₀ 0) (v := v) ⟨le_rfl, ((slidingGrid hε θ).lo_lt_hi 0 _ v).le⟩
    have b := sliding_strips h (h₀ (Fin.last _)) (v := v)
      ⟨((slidingGrid hε θ).lo_lt_hi 0 _ v).le, le_rfl⟩
    have c := (sliding_rows h (h₁ 0) (v := v)
      ⟨le_rfl, ((slidingGrid hε θ).lo_lt_hi 1 _ v).le⟩).1
    have d := (sliding_rows h (h₁ (Fin.last _)) (v := v)
      ⟨((slidingGrid hε θ).lo_lt_hi 1 _ v).le, le_rfl⟩).1
    refine ⟨?_, ⟨by linarith [c.1], by linarith [d.2]⟩, by linarith [d.2]⟩
    rw [abs_le]
    rcases h.sign with rfl | rfl <;> rcases a with ⟨-, a⟩ | a | a <;>
      rcases b with ⟨-, b⟩ | b | b <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨fun y v t ht hy ↦ ?_, fun y v t ht hy hd ↦ ?_, fun v t ht ↦ ?_⟩
  · obtain ⟨-, ⟨hb₀, -⟩, hb⟩ := hspan v t ht
    obtain ⟨hv₀, hv₁⟩ := v.2
    rw [hform]
    rcases sliding_strips h (h₀ y) hy with ⟨hx, e₀, e₁⟩ | ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · have hr := h₂.resolve_left fun h₂ ↦ h₂ y hx
      have c := (sliding_rows h (h₁ 0) (v := v)
        ⟨le_rfl, ((slidingGrid hε θ).lo_lt_hi 1 (Local.vertexMap z 1 0) v).le⟩).2
      have htb := (ht 1).1
      rcases c with ⟨e', -⟩ | ⟨-, e'⟩
      · exact absurd e' (hr 0)
      · refine le_abs.2 (Or.inl ?_)
        have hlow : -(1 / 16) * (1 - (v : ℝ)) + v / 16 ≤ t 1 := e'.trans htb.le
        nlinarith [mul_nonneg (sub_nonneg.2 e₀) (sub_nonneg.2 e₁),
          mul_nonneg hv₀ (sub_nonneg.2 hv₁)]
    · refine le_abs.2 (Or.inr ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 e₀) (sub_nonneg.2 e₁),
        mul_nonneg hv₀ (sub_nonneg.2 hv₁), mul_nonneg (sub_nonneg.2 e₁) (sub_nonneg.2 hv₁),
        sq_nonneg (ε * t 0 + 3 / 2 * v)]
    · refine le_abs.2 (Or.inr ?_)
      nlinarith [mul_le_mul e₀ (show 3 / 2 * (v : ℝ) + 5 / 2 * (1 - v) ≤ ε * t 0 - (1 - v) by
        linarith) (by linarith) (by linarith), mul_nonneg hv₀ (sub_nonneg.2 hv₁)]
  · obtain ⟨hv₀, hv₁⟩ := v.2
    have hd' : 2 * t 0 - (1 - (v : ℝ)) * ε = 0 := by
      have h' : HasDerivAt (fun X ↦ X ^ 2 - (1 - (v : ℝ)) * ε * X - 6 / 5 * (v : ℝ))
          (2 * t 0 - (1 - (v : ℝ)) * ε) (t 0) :=
        (((hasDerivAt_pow 2 (t 0)).sub ((hasDerivAt_id' (t 0)).const_mul
          ((1 - (v : ℝ)) * ε))).sub_const (6 / 5 * (v : ℝ))).congr_deriv (by simp)
      exact h'.deriv.symm.trans hd
    have hY : ε * t 0 = (1 - (v : ℝ)) / 2 := by
      linear_combination (ε / 2) * hd' + (1 - (v : ℝ)) / 2 * hε2
    rw [hform, hY]
    rcases (sliding_rows h (h₁ y) hy).2 with ⟨-, hb⟩ | ⟨-, hb⟩
    · refine le_abs.2 (Or.inr ?_)
      nlinarith [mul_nonneg hv₀ (sub_nonneg.2 hv₁)]
    · refine le_abs.2 (Or.inl ?_)
      nlinarith [mul_nonneg hv₀ (sub_nonneg.2 hv₁)]
  · obtain ⟨h0, ⟨hb₀, hb₁⟩, -⟩ := hspan v t ht
    obtain ⟨hv₀, hv₁⟩ := v.2
    obtain ⟨h0₁, h0₂⟩ := abs_le.1 h0
    rw [hform, abs_le]
    rcases h.sign with rfl | rfl <;> constructor <;> nlinarith [mul_nonneg hv₀ (sub_nonneg.2 hv₁)]

end CobordismGeneral.Values

end
