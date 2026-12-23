import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightData
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightRetarget
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StandardSweep

/-!
# Straight data with two critical points become the long box

The two last directions of straight data with two critical points in each member follow the paths
of dimension two to the cubic with the same critical points and on to the standard cubic over the
long box, the lower intervals following them.  Then the lower intervals move linearly to those of
the cube, on their sides of zero.  The framing and the colour are kept.

## Main definitions

* `CobordismGeneral.Generation.StraightData.retarget`: new last two directions, the lower ones
  following.
* `CobordismGeneral.Generation.StraightData.normalised`, `standardised`, `boxed`: the three paths.
* `CobordismGeneral.Generation.StraightData.IsSideMap`: the sides of the intervals.
* `CobordismGeneral.Generation.StraightData.boxData`: the standard cubic over the cube times the
  long box.

## Main results

* `CobordismGeneral.Generation.StraightData.family_normalised_zero`, `family_standardised_zero`,
  `family_boxed_zero`, `family_boxed_one`: the ends of the paths.
* `CobordismGeneral.Generation.StraightData.hasTwoCriticalPoints_normalised`,
  `hasTwoCriticalPoints_standardised`, `hasTwoCriticalPoints_boxed`: two critical points all the
  way.
-/

open CategoryTheory Set Function Canon Canon.Bordism HigherCat CobordismLow CobordismLow.Sites
open CobordismLow.Local (longVertices unitIndex)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {j i m : ℕ}
  {k : Fin (j + 2) → ℕ}

/-- The parameters at a time. -/
def atTime (t : I) : C(P, P × I) := (ContinuousMap.id P).prodMk (ContinuousMap.const P t)

/-- The parameters at a time keep their place. -/
@[simp]
theorem atTime_apply (t : I) (s : P) : atTime t s = (s, t) :=
  rfl

/-- The intervals of a lower direction of the cube times the long box. -/
theorem longCubeGrid_lower : ∀ (j : ℕ) (r : Fin (j + 2)), (r : ℕ) < j → ∀ (x : Fin 2) (s : P),
    (longCubeGrid P j).lo r x s = (![-9, 8] : Fin 2 → ℝ) x ∧
      (longCubeGrid P j).hi r x s = (![-8, 9] : Fin 2 → ℝ) x
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, r, h, x, s => by
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact longCubeGrid_lower j r (by simp at h; omega) x s

/-- The intervals of the cube times the long box do not depend on the parameters. -/
theorem longCubeGrid_eq (s : P) (q : Q) : ∀ (j : ℕ) (r : Fin (j + 2)) (x : Fin 2),
    (longCubeGrid P j).lo r x s = (longCubeGrid Q j).lo r x q ∧
      (longCubeGrid P j).hi r x s = (longCubeGrid Q j).hi r x q
  | 0, _, _ => ⟨rfl, rfl⟩
  | j + 1, r, x => by
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact longCubeGrid_eq s q j r x

/-- The two last directions of the cube times the long box are the long box. -/
theorem longCubeGrid_last (j : ℕ) (r : Fin 2) (x : Fin 2) :
    (longCubeGrid P j).lo (lastDirections j r) x = (longGrid P).lo r x ∧
      (longCubeGrid P j).hi (lastDirections j r) x = (longGrid P).hi r x := by
  have h : ((lastDirections j r : Fin (j + 2)) : ℕ) = j + (r : ℕ) := by
    fin_cases r <;> simp [lastDirections]
  exact prefixGrid_cubeBox_last (pairGrid P) longVertices j (lastDirections j r) r h x

namespace StraightData

variable (X : StraightData P k m i)

/-- New last two directions, the lower ones following. -/
def retarget (φ : C(Q, P)) {G : MovingGrid Q fun r ↦ k (lastDirections j r)} {ν : ℝ × Q → ℝ}
    {p q : C(Q, ℝ)} (hG : IsStraightFold G ν p q) : StraightData Q k m i where
  grid := X.straight.retargetGrid φ hG
  profile := ν
  left := p
  right := q
  framing := X.framing.comp φ
  colour := X.colour
  one_le := X.one_le
  le_top := X.le_top
  straight := X.straight.isStraightBirth_retarget φ hG X.one_le

/-- The last two directions are the new ones. -/
@[simp]
theorem lastTwoGrid_retarget (φ : C(Q, P)) {G : MovingGrid Q fun r ↦ k (lastDirections j r)}
    {ν : ℝ × Q → ℝ} {p q : C(Q, ℝ)} (hG : IsStraightFold G ν p q) :
    lastTwoGrid (X.retarget φ hG).grid = G :=
  lastTwoGrid_replaceLastTwo _ _

/-- A lower interval keeps its side of zero. -/
theorem retarget_pos_iff (φ : C(Q, P)) {G : MovingGrid Q fun r ↦ k (lastDirections j r)}
    {ν : ℝ × Q → ℝ} {p q : C(Q, ℝ)} (hG : IsStraightFold G ν p q) {r : Fin (j + 2)}
    (hr : (r : ℕ) < j) (c : Fin (k r + 1)) (z : Q) :
    0 < (X.retarget φ hG).grid.lo r c z ↔ 0 < X.grid.lo r c (φ z) := by
  change 0 < (X.straight.retargetGrid φ hG).lo r c z ↔ _
  rw [(X.straight.retargetGrid_lower φ hG hr c z).1]
  exact mul_pos_iff_of_pos_left (X.straight.retargetRate_pos φ hG z)

/-- Where the new last two directions are the old ones the families are the old ones. -/
theorem family_retarget [T2Space P] [T2Space Q] {a : SimplexCategory} (φ : C(Q, P))
    {G : MovingGrid Q fun r ↦ k (lastDirections j r)} {ν : ℝ × Q → ℝ} {p q : C(Q, ℝ)}
    (hG : IsStraightFold G ν p q) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (g : C(Canon.TopologicalSimplex a.len, P)) (hg : ∀ s, φ (g' s) = g s)
    (hlast : ∀ r c s, G.lo r c (g' s) = (lastTwoGrid X.grid).lo r c (g s) ∧
      G.hi r c (g' s) = (lastTwoGrid X.grid).hi r c (g s))
    (hν : ∀ x s, ν (x, g' s) = X.profile (x, g s)) :
    (X.retarget φ hG).family g' = X.family g := by
  have he : ∀ s, valueExcess G ν (g' s) = valueExcess (lastTwoGrid X.grid) X.profile (φ (g' s)) :=
    fun s ↦ by
      have e₀ := (hlast 0 0 s).1
      have e₁ := (hlast 0 (Fin.last _) s).2
      have e₂ := (hlast 1 0 s).1
      simp only [valueExcess, hg, hν]
      rw [e₀, e₁, e₂]
  have hgrid : ∀ r c s, (X.retarget φ hG).grid.lo r c (g' s) = X.grid.lo r c (g s) ∧
      (X.retarget φ hG).grid.hi r c (g' s) = X.grid.hi r c (g s) := fun r c s ↦ by
    induction r using lastTwoCases with
    | top₁ =>
      have h := hlast 1 c s
      rw [← X.lastTwoGrid_retarget φ hG] at h
      exact h
    | top₀ =>
      have h := hlast 0 c s
      rw [← X.lastTwoGrid_retarget φ hG] at h
      exact h
    | below r =>
      have h := X.straight.retargetGrid_eq φ hG (r := r.castSucc.castSucc) r.2 c (he s)
      rw [hg] at h
      exact h
  exact (X.retarget φ hG).family_congr g' X g rfl
    (funext fun r ↦ IntervalFamily.ext (funext₂ fun c s ↦ (hgrid r c s).1)
      (funext₂ fun c s ↦ (hgrid r c s).2))
    (fun x s ↦ (hν x s).symm) fun s ↦ (congrArg X.framing (hg s)).symm

variable (h2 : HasTwoCriticalPoints X.profile X.left X.right)

/-- The path to the cubic with the same critical points. -/
def normalised : StraightData (P × I) k m i :=
  X.retarget ContinuousMap.fst (X.straight.fold.isStraightFold_normal h2)

/-- The way on to the standard cubic over the long box. -/
def standardised : StraightData (P × I) k m i :=
  ((X.normalised h2).comap (atTime 1)).retarget ContinuousMap.fst
    (X.straight.fold.isStraightFold_standard h2)

/-- The path to the cubic keeps two critical points. -/
theorem hasTwoCriticalPoints_normalised :
    HasTwoCriticalPoints (X.normalised h2).profile (X.normalised h2).left (X.normalised h2).right :=
  X.straight.fold.hasTwoCriticalPoints_normal h2

/-- The way on keeps two critical points. -/
theorem hasTwoCriticalPoints_standardised :
    HasTwoCriticalPoints (X.standardised h2).profile (X.standardised h2).left
      (X.standardised h2).right :=
  X.straight.fold.hasTwoCriticalPoints_standard h2

/-- The sides of the intervals of straight data with two critical points: of zero in the lower
directions, and of the fold in the two last ones. -/
structure IsSideMap (θ : ∀ r, Fin (k r + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)) : Prop where
  /-- The side of zero. -/
  lower : ∀ r : Fin (j + 2), (r : ℕ) < j → ∀ c s, θ r c = 1 ↔ 0 < X.grid.lo r c s
  /-- The side of the fold. -/
  first : ∀ c s, θ (Fin.last j).castSucc c = 1 ↔
    X.right s ≤ X.grid.lo (Fin.last j).castSucc c s
  /-- The side of the upper critical value. -/
  second : ∀ c s, θ (Fin.last (j + 1)) c = 1 ↔
    X.profile (X.straight.fold.lowerCritical h2 s, s) < X.grid.lo (Fin.last (j + 1)) c s

variable {θ : ∀ r, Fin (k r + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}

variable {X} in
/-- The intervals of the cube times the long box on the given sides. -/
def boxGrid (θ : ∀ r, Fin (k r + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)) : MovingGrid P k :=
  (longCubeGrid P j).reindex θ

/-- The sides in the two last directions. -/
def lastSides (θ : ∀ r, Fin (k r + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)) (r : Fin 2) :
    Fin (k (lastDirections j r) + 1) →o Fin ((unitIndex r).len + 1) :=
  match r with
  | 0 => θ (Fin.last j).castSucc
  | 1 => θ (Fin.last (j + 1))

variable {X} in
/-- The two last directions are the long box. -/
theorem lastTwoGrid_boxGrid :
    lastTwoGrid (boxGrid (P := P) θ) = (longGrid P).reindex (lastSides θ) := by
  refine MovingGrid.ext_ends (funext₂ fun r c ↦ ?_) (funext₂ fun r c ↦ ?_)
  all_goals
    match r with
    | 0 => first | exact (longCubeGrid_last j 0 _).1 | exact (longCubeGrid_last j 0 _).2
    | 1 => first | exact (longCubeGrid_last j 1 _).1 | exact (longCubeGrid_last j 1 _).2

variable {h2} (hθ : X.IsSideMap h2 θ)
include hθ

/-- The standard cubic over the box is straight. -/
theorem isStraightFold_boxGrid : IsStraightFold (lastTwoGrid (boxGrid (P := P) θ))
    (fun z ↦ pairProfile 0 z.1) (ContinuousMap.const P (-3)) (ContinuousMap.const P 3) := by
  rw [lastTwoGrid_boxGrid]
  exact X.straight.fold.isStraightFold_standardEnd h2 (lastSides θ) (fun s c ↦ hθ.first c s)
    fun s c ↦ hθ.second c s

/-- **The standard cubic over the cube times the long box is straight.** -/
theorem isStraightBirth_boxGrid : IsStraightBirth i (boxGrid (P := P) θ)
    (fun z ↦ pairProfile 0 z.1) (ContinuousMap.const P (-3)) (ContinuousMap.const P 3) where
  fold := X.isStraightFold_boxGrid hθ
  centre r hr s := by
    obtain ⟨h₀, h₁⟩ := X.straight.centre r hr s
    have e₀ : θ r 0 = 0 := by
      have hne : θ r 0 ≠ 1 := fun e ↦ ((hθ.lower r hr 0 s).1 e).not_gt h₀
      generalize θ r 0 = e at hne
      change Fin 2 at e
      fin_cases e <;> simp at hne ⊢
    have e₁ : θ r (Fin.last _) = 1 := (hθ.lower r hr _ s).2
      ((X.straight.side hr _ s).resolve_left h₁.not_gt)
    change (longCubeGrid P j).lo r (θ r 0) s < 0 ∧ 0 < (longCubeGrid P j).hi r (θ r (Fin.last _)) s
    rw [e₀, e₁, (longCubeGrid_lower j r hr 0 s).1, (longCubeGrid_lower j r hr 1 s).2]
    norm_num
  untimed r hr c s := by
    have hr' : (r : ℕ) < j := by have := X.one_le; omega
    change (0 : ℝ) ∉ Icc ((longCubeGrid P j).lo r (θ r c) s) ((longCubeGrid P j).hi r (θ r c) s)
    rw [(longCubeGrid_lower j r hr' (θ r c) s).1, (longCubeGrid_lower j r hr' (θ r c) s).2]
    generalize θ r c = e
    change Fin 2 at e
    fin_cases e <;> norm_num
  row r hr _ c s t ht x hx := by
    change t ∈ Icc ((longCubeGrid P j).lo r (θ r c) s) ((longCubeGrid P j).hi r (θ r c) s) at ht
    rw [(longCubeGrid_lower j r hr (θ r c) s).1, (longCubeGrid_lower j r hr (θ r c) s).2] at ht
    have ht' : 64 ≤ t ^ 2 := by
      generalize θ r c = e at ht
      change Fin 2 at e
      fin_cases e <;> simp at ht <;> nlinarith [ht.1, ht.2]
    rw [lastTwoGrid_boxGrid] at hx ⊢
    have b₀ := fun y ↦ (pairGrid_bounds (P := P) (longVertices 0 y) 0 s).1
    have b₁ := fun y ↦ (pairGrid_bounds (P := P) 0 (longVertices 1 y) s).2
    have hμ := pairProfile_le le_rfl zero_le_one (X := x)
      ⟨(b₀ _).1.trans hx.1.le, hx.2.le.trans (b₀ _).2⟩
    have hw : (-3 : ℝ) ≤ ((longGrid P).reindex (lastSides θ)).lo 1 0 s := (b₁ _).1
    linarith

/-- The standard cubic over the cube times the long box, with the framing and the colour of the
data. -/
def boxData : StraightData P k m i where
  grid := boxGrid θ
  profile z := pairProfile 0 z.1
  left := ContinuousMap.const P (-3)
  right := ContinuousMap.const P 3
  framing := X.framing
  colour := X.colour
  one_le := X.one_le
  le_top := X.le_top
  straight := X.isStraightBirth_boxGrid hθ

omit hθ in
/-- At the end of the way on the lower intervals are on their sides. -/
theorem standardised_pos_iff {r : Fin (j + 2)} (hr : (r : ℕ) < j) (c : Fin (k r + 1)) (s : P) :
    0 < (X.standardised h2).grid.lo r c (s, 1) ↔ 0 < X.grid.lo r c s :=
  (((X.normalised h2).comap (atTime 1)).retarget_pos_iff ContinuousMap.fst
    (X.straight.fold.isStraightFold_standard h2) hr c (s, 1)).trans
      (X.retarget_pos_iff ContinuousMap.fst (X.straight.fold.isStraightFold_normal h2) hr c (s, 1))

/-- The end of the way on has the two last directions of the box. -/
theorem lastTwoGrid_standardised_one :
    lastTwoGrid ((X.standardised h2).grid.comap (atTime 1)) = lastTwoGrid (boxGrid (P := P) θ) := by
  have e : lastTwoGrid ((X.standardised h2).grid.comap (atTime 1)) =
      (X.straight.fold.standardGrid h2).comap (atTime 1) := by
    rw [← ((X.normalised h2).comap (atTime 1)).lastTwoGrid_retarget ContinuousMap.fst
      (X.straight.fold.isStraightFold_standard h2)]
    rfl
  rw [e, lastTwoGrid_boxGrid]
  refine MovingGrid.ext_ends (funext₂ fun r c ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext₂ fun r c ↦ ContinuousMap.ext fun s ↦ ?_)
  · exact (X.straight.fold.standardGrid_one h2 (lastSides θ) s (fun c ↦ hθ.first c s)
      (fun c ↦ hθ.second c s) r c).1
  · exact (X.straight.fold.standardGrid_one h2 (lastSides θ) s (fun c ↦ hθ.first c s)
      (fun c ↦ hθ.second c s) r c).2

omit hθ in
/-- The end of the way on is straight for the standard cubic. -/
theorem isStraightBirth_standardised_one :
    IsStraightBirth i ((X.standardised h2).grid.comap (atTime 1)) (fun z ↦ pairProfile 0 z.1)
      (ContinuousMap.const P (-3)) (ContinuousMap.const P 3) := by
  have h := ((X.standardised h2).comap (atTime 1)).straight
  have e₁ : (X.standardised h2).left.comp (atTime (P := P) 1) = ContinuousMap.const P (-3) :=
    ContinuousMap.ext fun s ↦ (X.straight.fold.standardCrossing_one h2 s).1
  have e₂ : (X.standardised h2).right.comp (atTime (P := P) 1) = ContinuousMap.const P 3 :=
    ContinuousMap.ext fun s ↦ (X.straight.fold.standardCrossing_one h2 s).2
  have e₃ : (fun z : ℝ × P ↦ (X.standardised h2).profile (z.1, atTime 1 z.2)) =
      fun z ↦ pairProfile 0 z.1 :=
    funext fun z ↦ X.straight.fold.standardProfile_one h2 z.1 z.2
  simp only [comap] at h
  rwa [e₁, e₂, e₃] at h

/-- The linear way of the lower intervals to those of the cube. -/
def boxed : StraightData (P × I) k m i where
  grid := ((X.standardised h2).grid.comap (atTime 1)).mix (boxGrid θ)
  profile z := pairProfile 0 z.1
  left := (ContinuousMap.const P (-3)).comp ⟨Prod.fst, continuous_fst⟩
  right := (ContinuousMap.const P 3).comp ⟨Prod.fst, continuous_fst⟩
  framing := X.framing.comp ContinuousMap.fst
  colour := X.colour
  one_le := X.one_le
  le_top := X.le_top
  straight := (X.isStraightBirth_standardised_one (h2 := h2)).mix X.one_le
    (X.isStraightBirth_boxGrid hθ)
    (X.lastTwoGrid_standardised_one hθ).symm fun r hr c s ↦ by
      refine (X.standardised_pos_iff hr c s).trans ((hθ.lower r hr c s).symm.trans ?_)
      change _ ↔ 0 < (longCubeGrid P j).lo r (θ r c) s
      rw [(longCubeGrid_lower j r hr (θ r c) s).1]
      generalize θ r c = e
      change Fin 2 at e
      fin_cases e <;> norm_num

/-- The linear way keeps two critical points. -/
theorem hasTwoCriticalPoints_boxed :
    HasTwoCriticalPoints (X.boxed hθ).profile (X.boxed hθ).left (X.boxed hθ).right := fun s ↦
  ⟨0, ⟨show (-3 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 3 by norm_num⟩, by
    change deriv (pairProfile 0) 0 < 0
    rw [(iteratedDeriv_pairProfile 0 0).1]
    norm_num⟩

/-! ### The ends of the paths -/

variable [T2Space P] {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

omit hθ in
/-- The first path starts at the data. -/
theorem family_normalised_zero :
    (X.normalised h2).family ((atTime 0).comp g) = X.family g :=
  X.family_retarget _ _ _ g (fun _ ↦ rfl)
    (fun r c s ↦ X.straight.fold.normalGrid_zero h2 r c (g s))
    fun x s ↦ X.straight.fold.normalProfile_zero h2 x (g s)

omit hθ in
/-- The second path starts where the first ends. -/
theorem family_standardised_zero :
    (X.standardised h2).family ((atTime 0).comp g) = (X.normalised h2).family ((atTime 1).comp g) :=
  (((X.normalised h2).comap (atTime 1)).family_retarget _ _ _ g (fun _ ↦ rfl)
    (fun r c s ↦ by
      have e := congrArg (fun G : MovingGrid (P × I) fun r ↦ k (lastDirections j r) ↦
        (G.lo r c (g s, 1), G.hi r c (g s, 1)))
        (X.lastTwoGrid_retarget ContinuousMap.fst (X.straight.fold.isStraightFold_normal h2))
      obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 e
      obtain ⟨s₀, s₁⟩ := X.straight.fold.standardGrid_zero h2 r c (g s)
      exact ⟨s₀.trans h₀.symm, s₁.trans h₁.symm⟩)
    fun x s ↦ X.straight.fold.standardProfile_zero h2 x (g s)).trans
      ((X.normalised h2).family_comap (atTime 1) g)

/-- The third path starts where the second ends. -/
theorem family_boxed_zero :
    (X.boxed hθ).family ((atTime 0).comp g) = (X.standardised h2).family ((atTime 1).comp g) := by
  refine (X.boxed hθ).family_congr _ (X.standardised h2) _ rfl
    (funext fun r ↦ IntervalFamily.ext (funext₂ fun c s ↦ ?_) (funext₂ fun c s ↦ ?_))
    (fun x s ↦ X.straight.fold.standardProfile_one h2 x (g s)) fun _ ↦ rfl
  all_goals simp [boxed, MovingGrid.mix, MovingGrid.grid, MovingGrid.comap]

/-- **The last path ends at the standard cubic over the cube times the long box.** -/
theorem family_boxed_one :
    (X.boxed hθ).family ((atTime 1).comp g) = (X.boxData hθ).family g := by
  refine (X.boxed hθ).family_congr _ (X.boxData hθ) _ rfl
    (funext fun r ↦ IntervalFamily.ext (funext₂ fun c s ↦ ?_) (funext₂ fun c s ↦ ?_))
    (fun _ _ ↦ rfl) fun _ ↦ rfl
  all_goals simp [boxed, boxData, MovingGrid.mix, MovingGrid.grid]

end StraightData

end CobordismGeneral.Generation
