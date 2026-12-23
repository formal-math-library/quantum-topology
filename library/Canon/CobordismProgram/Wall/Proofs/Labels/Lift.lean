import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Moved
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MoveDeformation
import Canon.CobordismLow.Structured.Proofs.Generic.SmallMove
import Canon.CobordismProgram.Wall.Proofs.Labels.WallFamily
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary
import Canon.Lemmas.CobordismLow.Plateau

/-!
# Moves of the wall lifted to the family

A change of the coordinates of the wall which keeps its first position, that is the first time of
the family, is lifted to a change of the coordinates of the family which does not change the first
coordinate, cut off away from the wall.  A lifted move keeps the wall and moves it by the given
move.  So small moves of the wall are made by deformations through families with a wall.

## Main definitions

* `CobordismProgram.Wall.liftChange`: the lifted change.

## Main results

* `CobordismProgram.Wall.IsWalled.moveField`: a lifted move moves the wall.
* `CobordismProgram.Wall.exists_liftedMove`: small moves of the wall are made by deformations.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismGeneral.FramedFunctions (Coords)
open CobordismLow (plateau contDiff_plateau plateau_eq_one plateau_eq_zero plateau_mem_Icc)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (Move IsChartBound exists_smallMove)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open CobordismProgram.Folded (wallPlace wallLift wallSet wallFrame wallPlace_apply wallLift_apply
  wallPlace_wallLift wallLift_wallPlace wallLift_wallFrame fst_wallLift_zero)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Wall

variable {n N : ℕ}

/-- The first coordinates of the place of the wall under given first coordinates. -/
def wallPlaceChart (n N : ℕ) : Coords (n + 1) (N + 1) →L[ℝ] Coords n (N + 1) :=
  (projLinear n (N + 1)).comp ((wallPlace n).comp (inclLinear (n + 1) (N + 1)))

/-- The first coordinates over given ones of the wall. -/
theorem wallLiftChart_apply (e : Coords n (N + 1)) :
    wallLiftChart n N e = (Function.update e.1 0 0, Fin.cons (e.1 0) e.2) := by
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [wallLiftChart, projLinear, inclLinear, wallLift_apply]
    · simp [wallLiftChart, projLinear, inclLinear, wallLift_apply, hj,
        show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h), show (j : ℕ) ≤ N from Nat.lt_succ_iff.1 j.2]
  · simp [wallLiftChart, projLinear, inclLinear, wallLift_apply]

/-- The first coordinates of the wall under given ones. -/
theorem wallPlaceChart_apply (e : Coords (n + 1) (N + 1)) :
    wallPlaceChart n N e = (Function.update e.1 0 (e.2 0), Fin.tail e.2) := by
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [wallPlaceChart, projLinear, inclLinear, wallPlace_apply]
    · simp [wallPlaceChart, projLinear, inclLinear, wallPlace_apply, hj,
        show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h), show (j : ℕ) ≤ N from Nat.lt_succ_iff.1 j.2]
  · simp [wallPlaceChart, projLinear, inclLinear, wallPlace_apply]

/-- Lifted coordinates lie over the given ones. -/
theorem wallPlaceChart_wallLiftChart (e : Coords n (N + 1)) :
    wallPlaceChart n N (wallLiftChart n N e) = e := by
  simp [wallPlaceChart_apply, wallLiftChart_apply]

/-- Lifting commutes with taking the first coordinates. -/
theorem projLinear_wallLift (e : Ambient n) :
    projLinear (n + 1) (N + 1) (wallLift n e) = wallLiftChart n N (projLinear n (N + 1) e) := by
  rw [wallLiftChart_apply]
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [projLinear, wallLift_apply]
    · simp [projLinear, wallLift_apply, hj, show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
  · simp [projLinear, wallLift_apply]

/-- Lifting commutes with including the first coordinates. -/
theorem inclLinear_wallLiftChart (e : Coords n (N + 1)) :
    inclLinear (n + 1) (N + 1) (wallLiftChart n N e) = wallLift n (inclLinear n (N + 1) e) := by
  have h := congrArg Prod.fst (inclPoint_wallLiftChart (l := 0) (e, stdSimplex.vertex 0))
  simpa [inclPoint_eq] using h

/-- The change of the coordinates of a family lifted from one of the coordinates of the wall, cut
off by a function of the first coordinate. -/
def liftChange {P : Type} (χ : ℝ → ℝ) (g : Coords n (N + 1) × P → Coords n (N + 1))
    (q : Coords (n + 1) (N + 1) × P) : Coords (n + 1) (N + 1) :=
  χ (q.1.1 0) • wallLiftChart n N (g (wallPlaceChart n N q.1, q.2))

/-- A lifted change does not change the first coordinate. -/
theorem liftChange_fst_zero {P : Type} (χ : ℝ → ℝ)
    (g : Coords n (N + 1) × P → Coords n (N + 1)) (q : Coords (n + 1) (N + 1) × P) :
    (liftChange χ g q).1 0 = 0 := by
  simp [liftChange, wallLiftChart_apply]

/-- At the wall a lifted change is the given one. -/
theorem liftChange_wallLiftChart {P : Type} {χ : ℝ → ℝ} (hχ : χ 0 = 1)
    (g : Coords n (N + 1) × P → Coords n (N + 1)) (e : Coords n (N + 1)) (s : P) :
    liftChange χ g (wallLiftChart n N e, s) = wallLiftChart n N (g (e, s)) := by
  simp [liftChange, wallPlaceChart_wallLiftChart,
    show (wallLiftChart n N e).1 0 = 0 by simp [wallLiftChart_apply], hχ]

/-- A lift of a smooth change is smooth. -/
theorem isSmoothAlongFibres_liftChange {P : Type} [TopologicalSpace P] {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {g : Coords n (N + 1) × P → Coords n (N + 1)}
    (hg : IsSmoothAlongFibres g univ) : IsSmoothAlongFibres (liftChange χ g) univ :=
  HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff (g := fun e : Coords (n + 1) (N + 1) ↦ χ (e.1 0))
      (hχ.comp ((contDiff_apply ℝ ℝ (0 : Fin (N + 1))).comp contDiff_fst)))
    ((hg.comp (IsSmoothAlongFibres.of_contDiff (wallPlaceChart n N).contDiff) isOpen_univ
      isOpen_univ fun _ _ ↦ trivial).comp_left (wallLiftChart n N))

variable {L : Type} [TopologicalSpace L] {m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- **A lifted move moves the wall.** A move by a lifted change keeps the wall, and the new wall
is the old one moved by the given move. -/
theorem IsWalled.moveField (hx : IsWalled x) {χ : ℝ → ℝ} (hχ : χ 0 = 1)
    {F : Move n (N + 1) (TopologicalSimplex b.len)}
    {F' : Move (n + 1) (N + 1) (TopologicalSimplex b.len)} (hF : F.Fits (wallFamily hx).1)
    (hF' : F'.Fits x.1) (hc : F'.change = liftChange χ F.change)
    (hg : ∀ q, (F.change q).1 0 = 0) :
    ∃ hy : IsWalled (Move.moveField x hF'),
      wallFamily hy = Move.moveField (wallFamily hx) hF := by
  have happ : ∀ q : Point n b.len, F'.apply (wallLift n q.1, q.2) =
      (wallLift n (F.apply q).1, q.2) := fun q ↦ by
    refine Prod.ext ?_ rfl
    change wallLift n q.1 + inclLinear (n + 1) (N + 1) (F'.change _) = _
    rw [hc, projLinear_wallLift, liftChange_wallLiftChart hχ, inclLinear_wallLiftChart, ← map_add]
    rfl
  have hd : ∀ (e : Coords n (N + 1)) (s : TopologicalSimplex b.len) (v : Coords n (N + 1)),
      fibreDeriv F'.change (wallLiftChart n N e, s) (wallLiftChart n N v) =
        wallLiftChart n N (fibreDeriv F.change (e, s) v) := fun e s v ↦ by
    have h₁ : HasFDerivAt (fun e ↦ F'.change (wallLiftChart n N e, s))
        ((fibreDeriv F'.change (wallLiftChart n N e, s)).comp (wallLiftChart n N)) e :=
      HasFDerivAt.comp (g := fun e ↦ F'.change (e, s)) e
        (F'.isSmoothAlongFibres.hasFDerivAt (q := (_, s)) trivial) (wallLiftChart n N).hasFDerivAt
    have h₂ : HasFDerivAt (fun e ↦ F'.change (wallLiftChart n N e, s))
        ((wallLiftChart n N).comp (fibreDeriv F.change (e, s))) e := by
      simpa only [Function.comp_def, hc, liftChange_wallLiftChart hχ] using
        (wallLiftChart n N).hasFDerivAt.comp e
          (F.isSmoothAlongFibres.hasFDerivAt (q := (e, s)) trivial)
    exact DFunLike.congr_fun (h₁.unique h₂) v
  have htan : ∀ (q : Point n b.len) (v : Ambient n),
      F'.tangentMap (wallLift n q.1, q.2) (wallLift n v) = wallLift n (F.tangentMap q v) :=
    fun q v ↦ by
      simp only [Move.tangentMap, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, projLinear_wallLift, hd, inclLinear_wallLiftChart, map_add]
  have hkeep : ∀ (p : Point (n + 1) b.len) (v : Ambient (n + 1)),
      (F'.apply p).1.1 0 = p.1.1 0 ∧ (F'.tangentMap p v).1 0 = v.1 0 := fun p v ↦ by
    have h0 : ∀ q, (F'.change q).1 0 = 0 := fun q ↦ by rw [hc]; exact liftChange_fst_zero χ _ q
    let π₀ : Coords (n + 1) (N + 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (N + 1))).comp (ContinuousLinearMap.fst ℝ _ _)
    have hd0 : ∀ q w, (fibreDeriv F'.change q w).1 0 = 0 := fun q w ↦ by
      have h₁ : HasFDerivAt (fun e ↦ π₀ (F'.change (e, q.2)))
          (π₀.comp (fibreDeriv F'.change q)) q.1 :=
        π₀.hasFDerivAt.comp q.1 (F'.isSmoothAlongFibres.hasFDerivAt (q := q) trivial)
      have h₂ : HasFDerivAt (fun e ↦ π₀ (F'.change (e, q.2)))
          (0 : Coords (n + 1) (N + 1) →L[ℝ] ℝ) q.1 := by
        simpa [π₀, h0] using hasFDerivAt_const (0 : ℝ) q.1
      exact DFunLike.congr_fun (h₁.unique h₂) w
    constructor
    · change p.1.1 0 + (inclLinear (n + 1) (N + 1) (F'.change _)).1 0 = _
      simp [inclLinear, h0]
    · simp [Move.tangentMap, inclLinear, hd0]
  -- a point of the moved wall comes from one of the wall
  have hold : ∀ p (hp : p ∈ (Move.moveField x hF').family.total), p.1.1 0 = 0 →
      ∃ q : (wallFamily hx).family.total,
        hF'.oldPoint ⟨p, hp⟩ = wallPoint hx q ∧ (wallLift n (F.apply q.1).1, q.1.2) = p := by
    intro p hp h0
    let p₀ := hF'.oldPoint ⟨p, hp⟩
    have hap : F'.apply p₀.1 = p := F'.homeo.apply_symm_apply p
    have h0' : p₀.1.1.1 0 = 0 := ((hkeep p₀.1 0).1).symm.trans (by rw [hap]; exact h0)
    have hq : ((wallPlace n p₀.1.1, p₀.1.2) : Point n b.len) ∈ (wallFamily hx).family.total := by
      change _ ∈ (wallBordism hx).total
      rw [total_wallBordism]
      change (wallLift n (wallPlace n p₀.1.1), p₀.1.2) ∈ x.family.total
      rw [wallLift_wallPlace h0']
      exact p₀.2
    have he : p₀ = wallPoint hx ⟨_, hq⟩ :=
      Subtype.ext (Prod.ext (wallLift_wallPlace h0').symm rfl)
    exact ⟨⟨_, hq⟩, he, (happ _).symm.trans ((congrArg F'.apply (Subtype.ext_iff.1 he)).symm.trans
      hap)⟩
  have hy : IsWalled (Move.moveField x hF') := by
    refine ⟨fun p h0 ↦ ?_, fun i j p hij h0 c w ↦ ?_⟩
    · obtain ⟨q, hq, -⟩ := hold p.1 p.2 h0
      change 0 < (F'.tangentMap (hF'.oldPoint p).1
        ((value x (hF'.oldPoint p)).1 (Fin.last n))).1 0
      rw [(hkeep _ _).2, show hF'.oldPoint p = wallPoint hx q from hq]
      exact hx.inward _ (wallPoint_fst_zero hx q)
    · obtain ⟨q, hq, hqp⟩ := hold p.1 p.2 h0
      have hpt := wallPoint_fst_zero hx q
      induction i using Fin.cases with
      | zero =>
        refine absurd ?_ (hx.notMem_first (wallPoint hx q) hpt j)
        have ht : (wallLift n (F.apply q.1).1).2 0 = (wallLift n q.1.1).2 0 := by
          simp [wallLift_apply, Move.apply, inclLinear, hg]
        have hij' : p.1.1.2 0 ∈ Icc ((x.family.intervals 0).lo j p.1.2)
            ((x.family.intervals 0).hi j p.1.2) := hij
        rw [← hqp] at hij'
        change (wallLift n (F.apply q.1).1).2 0 ∈ _ at hij'
        rw [ht] at hij'
        exact hij'
      | succ i =>
        obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
        have hqi : (F.apply q.1).1.2 i ∈ Icc ((x.family.intervals i.succ).lo j q.1.2)
            ((x.family.intervals i.succ).hi j q.1.2) := by
          have hij' : p.1.1.2 i.succ ∈ Icc ((x.family.intervals i.succ).lo j p.1.2)
              ((x.family.intervals i.succ).hi j p.1.2) := hij
          rw [← hqp] at hij'
          simpa [wallLift_apply] using hij'
        let vl := (value x (wallPoint hx q)).1 (Fin.last n)
        have hh : 0 < vl.1 0 := hx.inward _ hpt
        let r := c / vl.1 0
        obtain ⟨u, ⟨v, hv, rfl⟩, huw⟩ := hF.submersive β q.1 hβ i j hqi
          fun j ↦ w j.succ - r * (F'.tangentMap (wallPoint hx q).1 vl).2 j.succ
        refine ⟨F'.tangentMap (wallPoint hx q).1 (wallLift n v + r • vl), ?_, ?_, fun i' hi' ↦ ?_⟩
        · change _ ∈ verticalTangent hF'.moveFamily.total p.1
          rw [hF'.total_moveFamily, ← hqp, ← happ,
            show ((wallLift n q.1.1, q.1.2) : Point (n + 1) b.len) = (wallPoint hx q).1 from rfl,
            ← F'.map_verticalTangent hF'.chart.zero hF'.chart.total (wallPoint hx q).2]
          refine Submodule.mem_map_of_mem (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _
            (((x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible
              (wallPoint hx q)).2 _)))
          exact (mem_verticalTangent_wallBordism hx q.2 v).1
            ((BordismFamily.verticalTangent_part (wallBordism hx) hβ).le hv)
        · rw [(hkeep _ _).2]
          simp [fst_wallLift_zero, r, hh.ne']
        · obtain ⟨i₁, rfl⟩ : ∃ i₁, i' = Fin.succ i₁ :=
            Fin.exists_succ_eq.2 (fun h ↦ by subst h; exact absurd hi' (by simp)) |>.imp
              fun _ ↦ Eq.symm
          have := huw i₁ (Fin.succ_le_succ_iff.1 hi')
          rw [map_add, map_smul, show (wallPoint hx q).1 = (wallLift n q.1.1, q.1.2) from rfl,
            htan]
          simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (F.tangentMap q.1 v).2 i₁ = w i₁.succ - r * (F'.tangentMap
            (wallLift n q.1.1, q.1.2) vl).2 i₁.succ at this
          rw [show (wallLift n (F.tangentMap q.1 v)).2 i₁.succ = (F.tangentMap q.1 v).2 i₁ by
            simp [wallLift_apply], this]
          ring
  refine ⟨hy, ?_⟩
  have hfam : (wallFamily hy).family = (Move.moveField (wallFamily hx) hF).family := by
    refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun q ↦ ?_)
    change (wallLift n q.1, q.2) ∈ F'.apply '' x.family.part β ↔
      q ∈ F.apply '' wallSet (x.family.part β)
    constructor
    · rintro ⟨p, hp, hpq⟩
      have h0 : p.1.1 0 = 0 := ((hkeep p 0).1).symm.trans (by rw [hpq]; exact fst_wallLift_zero _)
      refine ⟨(wallPlace n p.1, p.2), ?_, ?_⟩
      · change (wallLift n (wallPlace n p.1), p.2) ∈ x.family.part β
        rwa [wallLift_wallPlace h0]
      · have h := happ (wallPlace n p.1, p.2)
        rw [wallLift_wallPlace h0, hpq] at h
        refine Prod.ext ?_ (congrArg Prod.snd h).symm
        have := congrArg (fun z : Point (n + 1) b.len ↦ wallPlace n z.1) h
        simpa [wallPlace_wallLift] using this.symm
    · rintro ⟨q', hq', rfl⟩
      exact ⟨_, hq', happ q'⟩
  refine StructuredFamily.eq_of_value_eq hfam fun q hq hq' ↦ ?_
  obtain ⟨q₀, hq₀, hqq⟩ := hold _ (wallPoint hy ⟨q, hq⟩).2 (wallPoint_fst_zero hy ⟨q, hq⟩)
  have heq : F.apply q₀.1 = q := by
    refine Prod.ext ?_ (congrArg (fun z : Point (n + 1) b.len ↦ z.2) hqq :)
    simpa [wallPoint, wallPlace_wallLift] using
      congrArg (fun z : Point (n + 1) b.len ↦ wallPlace n z.1) hqq
  have ho : hF.oldPoint ⟨q, hq'⟩ = q₀ := Subtype.ext (F.homeo.symm_apply_eq.2 heq.symm)
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · have hh : ((value x (wallPoint hx q₀)).1 (Fin.last n)).1 0 ≠ 0 :=
      (hx.inward _ (wallPoint_fst_zero hx q₀)).ne'
    refine Function.LeftInverse.injective (wallPlace_wallLift (n := n)) ?_
    change wallLift n (wallFrame ((F'.tangentMap (hF'.oldPoint (wallPoint hy ⟨q, hq⟩)).1) ∘
        (value x (hF'.oldPoint (wallPoint hy ⟨q, hq⟩))).1) i) =
      wallLift n (F.tangentMap (hF.oldPoint ⟨q, hq'⟩).1
        (wallFrame (value x (wallPoint hx (hF.oldPoint ⟨q, hq'⟩))).1 i))
    rw [show hF'.oldPoint (wallPoint hy ⟨q, hq⟩) = wallPoint hx q₀ from hq₀, ho,
      wallLift_wallFrame (by rw [Function.comp_apply, (hkeep _ _).2]; exact hh), ← htan,
      wallLift_wallFrame hh]
    simp only [Function.comp_apply, (hkeep _ _).2, map_sub, map_smul]
    rfl
  · change (value x (hF'.oldPoint (wallPoint hy ⟨q, hq⟩))).2 =
      (value x (wallPoint hx (hF.oldPoint ⟨q, hq'⟩))).2
    rw [show hF'.oldPoint (wallPoint hy ⟨q, hq⟩) = wallPoint hx q₀ from hq₀, ho]

/-- **Small moves of the wall.** A change of the coordinates of the wall, small and supported over
times inside the box of the family and over parameters away from the boundary, which keeps the
first position, is made by a deformation through families with a wall fixing the boundary. -/
theorem exists_liftedMove (hx : IsWalled x) (hN : IsChartBound x.family (N + 1))
    (hNw : IsChartBound (wallFamily hx).family (N + 1))
    {T : Set (Coords n (N + 1) × TopologicalSimplex b.len)} (hT : IsCompact T)
    (hTbox : ∀ q ∈ T, (Fin.cons (q.1.1 0) q.1.2, q.2) ∈ x.family.intervals.box) :
    ∃ ε > 0, ∀ g : Coords n (N + 1) × TopologicalSimplex b.len → Coords n (N + 1),
      IsSmoothAlongFibres g univ → (∀ q ∉ T, g q = 0) →
      (∀ q, ‖g q‖ ≤ ε ∧ ‖fibreDeriv g q‖ ≤ ε) → (∀ q, (g q).1 0 = 0) →
      ∀ P₁ : Set (TopologicalSimplex b.len), IsCompact P₁ → (∀ s ∈ P₁, ∀ j, s j ≠ 0) →
        (∀ q, g q ≠ 0 → q.2 ∈ P₁) →
        ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b) (hy : IsWalled y)
          (G : Deformation x y) (F : Move n (N + 1) (TopologicalSimplex b.len))
          (hF : F.Fits (wallFamily hx).1), F.change = g ∧ G.KeepsOver IsWalled univ ∧
          G.FixesOver {s | ∃ j, s j = 0} ∧ IsChartBound y.family (N + 1) ∧
          wallFamily hy = Move.moveField (wallFamily hx) hF := by
  -- the cut-off near the wall
  let χ : ℝ → ℝ := plateau (-2) (-1) 1 2
  have hχ : ContDiff ℝ ∞ χ := contDiff_plateau
  have hχ1 : χ 0 = 1 := plateau_eq_one (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hχ0 : ∀ t, t ∉ Icc (-2 : ℝ) 2 → χ t = 0 := fun t ht ↦
    plateau_eq_zero (by norm_num) (by norm_num) fun h ↦ ht (Ioo_subset_Icc_self h)
  obtain ⟨C, hC⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    ((HasCompactSupport.intro isCompact_Icc hχ0).deriv)
  let T' : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len) :=
    {q | q.1.1 0 ∈ Icc (-2 : ℝ) 2 ∧ (wallPlaceChart n N q.1, q.2) ∈ T}
  have hT' : IsCompact T' := by
    refine ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod hT |>.image
      (f := fun z : ℝ × (Coords n (N + 1) × TopologicalSimplex b.len) ↦
        ((wallLiftChart n N z.2.1 + z.1 • (Pi.single 0 1, 0), z.2.2) :
          Coords (n + 1) (N + 1) × TopologicalSimplex b.len)) (by fun_prop)).of_isClosed_subset
      ((isClosed_Icc.preimage (by fun_prop)).inter (hT.isClosed.preimage (by fun_prop)))
      fun q hq ↦ ⟨(q.1.1 0, (wallPlaceChart n N q.1, q.2)), hq, Prod.ext ?_ rfl⟩
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · rcases eq_or_ne j 0 with rfl | hj <;>
        simp [wallLiftChart_apply, wallPlaceChart_apply, *]
    · simp [wallLiftChart_apply, wallPlaceChart_apply]
  obtain ⟨ε', hε', hsmall'⟩ := exists_smallMove x.family hN hT' fun q hq ↦ by
    simpa [wallPlaceChart_apply] using hTbox _ hq.2
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_smallMove (wallFamily hx).family hNw hT fun q hq i ↦ by
    have h := hTbox q hq i.succ
    simp only [Fin.cons_succ] at h
    exact h
  let π₀ : Coords (n + 1) (N + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (N + 1))).comp (ContinuousLinearMap.fst ℝ _ _)
  let B : ℝ := ‖wallLiftChart n N‖ * ‖wallPlaceChart n N‖ + |C| * ‖π₀‖ * ‖wallLiftChart n N‖ +
    ‖wallLiftChart n N‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨min ε₀ (ε' / B), lt_min hε₀ (div_pos hε' hB), fun g hg hgT hgε hg0 P₁ hP₁ hbd hgP ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))) hP₁.isClosed
    (Set.disjoint_left.2 fun s hs hs' ↦ hs.elim (hbd s hs'))
  let ramp : ℝ → ℝ := fun r ↦ min 1 (max 0 r)
  have hramp : ∀ r, |ramp r| ≤ 1 := fun r ↦
    abs_le.2 ⟨neg_one_lt_zero.le.trans (le_min zero_le_one (le_max_left _ _)), min_le_left _ _⟩
  let gu : Coords n (N + 1) × (TopologicalSimplex b.len × ℝ) → Coords n (N + 1) := fun q ↦
    ramp q.2.2 • g (q.1, q.2.1)
  have hgu : IsSmoothAlongFibres gu univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff_param (g := fun v : Coords n (N + 1) × ℝ ↦ v.2) contDiff_snd
      (show Continuous fun w : TopologicalSimplex b.len × ℝ ↦ ramp w.2 by fun_prop) univ)
    ((hg.pullback (g := fun w : TopologicalSimplex b.len × ℝ ↦ w.1) continuous_fst).mono
      (by simp))
  have hguε : ∀ q, ‖gu q‖ ≤ min ε₀ (ε' / B) ∧ ‖fibreDeriv gu q‖ ≤ min ε₀ (ε' / B) := fun q ↦ by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).1
    · have hd : fibreDeriv gu q = ramp q.2.2 • fibreDeriv g (q.1, q.2.1) :=
        fderiv_fun_const_smul
          ((hg.hasFDerivAt (q := (q.1, q.2.1)) trivial).differentiableAt) (ramp q.2.2)
      rw [hd, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).2
  let pr : C(TopologicalSimplex b.len × ℝ, TopologicalSimplex b.len) :=
    ⟨Prod.fst, continuous_fst⟩
  obtain ⟨Fu, hFu, hfit⟩ := hsmall pr gu hgu
    (fun q hq ↦ by simp [gu, hgT (q.1, q.2.1) hq])
    (fun q ↦ (hguε q).1.trans (min_le_left _ _)) fun q ↦ (hguε q).2.trans (min_le_left _ _)
  have hBε : B * min ε₀ (ε' / B) ≤ ε' := by
    rw [← le_div_iff₀' hB]
    exact min_le_right _ _
  have hχabs : ∀ t, |χ t| ≤ 1 := fun t ↦
    abs_le.2 ⟨neg_one_lt_zero.le.trans plateau_mem_Icc.1, plateau_mem_Icc.2⟩
  have hlift : ∀ q, ‖liftChange χ gu q‖ ≤ B * min ε₀ (ε' / B) ∧
      ‖fibreDeriv (liftChange χ gu) q‖ ≤ B * min ε₀ (ε' / B) := fun q ↦ by
    set e := min ε₀ (ε' / B)
    have he : 0 ≤ e := (lt_min hε₀ (div_pos hε' hB)).le
    obtain ⟨h₁, h₂⟩ := hguε (wallPlaceChart n N q.1, q.2)
    have hΨ : ‖wallLiftChart n N (gu (wallPlaceChart n N q.1, q.2))‖ ≤ ‖wallLiftChart n N‖ * e :=
      ((wallLiftChart n N).le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    refine ⟨?_, ?_⟩
    · rw [liftChange, norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχabs _)).trans (hΨ.trans
        (mul_le_mul_of_nonneg_right ?_ he))
      have := mul_nonneg (norm_nonneg (wallLiftChart n N)) (norm_nonneg (wallPlaceChart n N))
      have := mul_nonneg (mul_nonneg (abs_nonneg C) (norm_nonneg π₀))
        (norm_nonneg (wallLiftChart n N))
      simp only [B]
      linarith
    · have hd := ((hχ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q.1
        π₀.hasFDerivAt).smul ((wallLiftChart n N).hasFDerivAt.comp q.1
          ((hgu.hasFDerivAt (q := (wallPlaceChart n N q.1, q.2)) trivial).comp q.1
            (wallPlaceChart n N).hasFDerivAt))
      rw [show fibreDeriv (liftChange χ gu) q = _ from hd.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hcomp : ‖(wallLiftChart n N).comp ((fibreDeriv gu
          (wallPlaceChart n N q.1, q.2)).comp (wallPlaceChart n N))‖ ≤
            ‖wallLiftChart n N‖ * (e * ‖wallPlaceChart n N‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (norm_nonneg _))
      have hdχ : |deriv χ (π₀ q.1)| ≤ |C| :=
        ((Real.norm_eq_abs _).symm.trans_le (hC _)).trans (le_abs_self C)
      refine (add_le_add (mul_le_mul (hχabs _) hcomp (norm_nonneg _) zero_le_one) (mul_le_mul
        (mul_le_mul_of_nonneg_right hdχ (norm_nonneg π₀)) hΨ (norm_nonneg _) (by positivity))
        ).trans ?_
      calc 1 * (‖wallLiftChart n N‖ * (e * ‖wallPlaceChart n N‖)) +
            |C| * ‖π₀‖ * (‖wallLiftChart n N‖ * e)
        _ ≤ B * e := by
            simp only [B]
            nlinarith [mul_nonneg (norm_nonneg (wallLiftChart n N)) he]
  obtain ⟨Fu', hFu', hfit'⟩ := hsmall' pr (liftChange χ gu) (isSmoothAlongFibres_liftChange hχ hgu)
    (fun q hq ↦ by
      by_cases h : q.1.1 0 ∈ Icc (-2 : ℝ) 2
      · simp [liftChange, gu, hgT (wallPlaceChart n N q.1, q.2.1) fun h' ↦ hq ⟨h, h'⟩]
      · simp [liftChange, hχ0 _ h])
    (fun q ↦ (hlift q).1.trans hBε) fun q ↦ (hlift q).2.trans hBε
  obtain ⟨G, hG, hGfix⟩ := CobordismLow.Tower.exists_moveDeformation x Fu'
    (fun e s ↦ by simp [hFu', liftChange, gu, ramp]) hfit' θ
  have hwall : ∀ (a : SimplexCategory)
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × ℝ)),
      ∃ hy : IsWalled (Move.moveField (pullField (pr.comp w) x) (hfit' a w)),
        wallFamily hy = Move.moveField (wallFamily (hx.pullField (pr.comp w))) (hfit a w) :=
    fun a w ↦ (hx.pullField (pr.comp w)).moveField hχ1 (hfit a w) (hfit' a w)
      (funext fun q ↦ by
        change Fu'.change _ = liftChange χ (fun q ↦ Fu.change _) q
        rw [hFu', hFu]
        rfl)
      fun q ↦ by
        change (Fu.change _).1 0 = 0
        rw [hFu]
        simp [gu, hg0]
  let w := CobordismLow.Tower.scaledValues θ (ContinuousMap.id _)
    (ContinuousMap.const (TopologicalSimplex b.len) (1 : unitInterval))
  have hchange : (Fu.pull w).change = g := funext fun q ↦ by
    change Fu.change (q.1, (q.2, ((1 : unitInterval) : ℝ) • θ q.2)) = g q
    rw [hFu]
    by_cases hq : g q = 0
    · simp [gu, hq]
    · simp [gu, ramp, hθ1 (hgP q hq)]
  have hxe : pullField (ContinuousMap.id _) x = x :=
    StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  have key : ∀ (x' : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b), x' = x →
      ∀ (hx' : IsWalled x') (h : (Fu.pull w).Fits (wallFamily hx').1),
        ∃ h₀ : (Fu.pull w).Fits (wallFamily hx).1,
          Move.moveField (wallFamily hx') h = Move.moveField (wallFamily hx) h₀ := by
    rintro _ rfl hx' h
    exact ⟨h, rfl⟩
  obtain ⟨hF, heq⟩ := key _ hxe (hx.pullField _) (hfit b w)
  obtain ⟨hy, hyw⟩ := hwall b w
  refine ⟨_, hy, G, Fu.pull w, hF, hchange, fun s _ r ↦ ?_, fun s hs Q hQ ↦
    hGfix Q {s} (fun t ht ↦ hθ0 ((mem_singleton_iff.1 ht).symm ▸ hs))
      fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ,
    CobordismGeneral.FramedFunctions.isChartBound_moveFamily (hfit' b w), hyw.trans heq⟩
  change IsWalled (G.family _ _ _)
  rw [hG]
  exact (hwall _ _).1

end CobordismProgram.Wall
