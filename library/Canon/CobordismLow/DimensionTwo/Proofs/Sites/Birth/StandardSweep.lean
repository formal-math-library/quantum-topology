import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Contract
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Standard

/-!
# Straight data with two critical points deform to the long box

Straight folds with two critical points in each member, with frames and labels constant on each
member and aligned with every fold, follow the path to the cubic and on to the standard cubic.
When they are natural in the simplices of a simplicial set this is a deformation, through straight
data with two critical points, of the map they give to the map of the standard cubics over the
long box read along the sides of the intervals.

## Main definitions

* `CobordismLow.Sites.IsStraightFold.normalData`, `standardData`: the data on the two paths.

## Main results

* `CobordismLow.Sites.IsStraightFold.isStraightFold_standardEnd`: the end is straight.
* `CobordismLow.Sites.isHomotopic_standard`: the two maps are homotopic.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow

/-- Grids with the same ends are equal. -/
theorem MovingGrid.ext_ends {P : Type*} [TopologicalSpace P] {n : ℕ} {k : Fin n → ℕ}
    {D D' : MovingGrid P k} (hlo : D.lo = D'.lo) (hhi : D.hi = D'.hi) : D = D' := by
  cases D
  cases D'
  subst hlo hhi
  rfl

namespace Sites

namespace IsStraightFold

variable {P P' R : Type} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace R]
  {k : Fin 2 → ℕ} {m : ℕ} {ε : ℝ} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
  (h : IsStraightFold D μ p q) (h2 : HasTwoCriticalPoints μ p q) (A : PairData R ε)
  (hε : ε = 1 ∨ ε = -1) (o : Fin m) (b : C(P, R))

/-- The data on the path to the cubic. -/
abbrev normalData : BirthData (P × I) k m ε :=
  BirthData.ofPair A hε (h.isStraightFold_normal h2) o (b.comp ⟨Prod.fst, continuous_fst⟩)

/-- The data on the way from the cubic to the standard cubic. -/
abbrev standardData : BirthData (P × I) k m ε :=
  BirthData.ofPair A hε (h.isStraightFold_standard h2) o (b.comp ⟨Prod.fst, continuous_fst⟩)

include h2 in
/-- **The standard cubic over the long box is straight.** -/
theorem isStraightFold_standardEnd
    (θ : ∀ r, Fin (k r + 1) →o Fin ((Local.unitIndex r).len + 1))
    (h₀ : ∀ s j, θ 0 j = 1 ↔ q s ≤ D.lo 0 j s)
    (h₁ : ∀ s j, θ 1 j = 1 ↔ μ (h.lowerCritical h2 s, s) < D.lo 1 j s) :
    IsStraightFold ((longGrid P).reindex θ) (fun z ↦ pairProfile 0 z.1) (ContinuousMap.const P (-3))
      (ContinuousMap.const P 3) := by
  let e : C(P, P × I) := (ContinuousMap.id P).prodMk (ContinuousMap.const P 1)
  have hlo : ∀ r j s, (h.standardGrid h2).lo r j (s, 1) = ((longGrid P).reindex θ).lo r j s :=
    fun r j s ↦ (h.standardGrid_one h2 θ s (h₀ s) (h₁ s) r j).1
  have hhi : ∀ r j s, (h.standardGrid h2).hi r j (s, 1) = ((longGrid P).reindex θ).hi r j s :=
    fun r j s ↦ (h.standardGrid_one h2 θ s (h₀ s) (h₁ s) r j).2
  have hD : (h.standardGrid h2).comap e = (longGrid P).reindex θ := MovingGrid.ext_ends
    (funext₂ fun r j ↦ ContinuousMap.ext (hlo r j)) (funext₂ fun r j ↦ ContinuousMap.ext (hhi r j))
  have := (h.isStraightFold_standard h2).comap e
  rwa [hD, show (fun z : ℝ × P ↦ h.standardProfile h2 (z.1, e z.2)) = fun z ↦ pairProfile 0 z.1
      from funext fun z ↦ h.standardProfile_one h2 z.1 z.2,
    show (⟨h.standardLower h2, h.continuous_standardLower h2⟩ : C(P × I, ℝ)).comp e =
      ContinuousMap.const P (-3) from ContinuousMap.ext fun s ↦ (h.standardCrossing_one h2 s).1,
    show (⟨h.standardUpper h2, h.continuous_standardUpper h2⟩ : C(P × I, ℝ)).comp e =
      ContinuousMap.const P 3 from ContinuousMap.ext fun s ↦ (h.standardCrossing_one h2 s).2]
    at this

variable [T2Space P] {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The path to the cubic starts at the data. -/
theorem family_normalData_zero :
    (h.normalData h2 A hε o b).family (g.prodMk (ContinuousMap.const _ 0)) =
      (BirthData.ofPair A hε h o b).family g :=
  (h.normalData h2 A hε o b).family_congr _ (BirthData.ofPair A hε h o b) g rfl
    (funext fun r ↦ IntervalFamily.ext
      (funext₂ fun j s ↦ (h.normalGrid_zero h2 r j (g s)).1)
      (funext₂ fun j s ↦ (h.normalGrid_zero h2 r j (g s)).2))
    (fun x s ↦ (h.normalProfile_zero h2 x (g s)).symm) fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- The way on starts at the end of the path to the cubic. -/
theorem family_standardData_zero :
    (h.standardData h2 A hε o b).family (g.prodMk (ContinuousMap.const _ 0)) =
      (h.normalData h2 A hε o b).family (g.prodMk (ContinuousMap.const _ 1)) :=
  (h.standardData h2 A hε o b).family_congr _ (h.normalData h2 A hε o b) _ rfl
    (funext fun r ↦ IntervalFamily.ext
      (funext₂ fun j s ↦ (h.standardGrid_zero h2 r j (g s)).1)
      (funext₂ fun j s ↦ (h.standardGrid_zero h2 r j (g s)).2))
    (fun x s ↦ (h.standardProfile_zero h2 x (g s)).symm) fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- The way ends at the standard cubic over the long box. -/
theorem family_standardData_one
    (θ : ∀ r, Fin (k r + 1) →o Fin ((Local.unitIndex r).len + 1))
    (h₀ : ∀ s j, θ 0 j = 1 ↔ q s ≤ D.lo 0 j s)
    (h₁ : ∀ s j, θ 1 j = 1 ↔ μ (h.lowerCritical h2 s, s) < D.lo 1 j s) :
    (h.standardData h2 A hε o b).family (g.prodMk (ContinuousMap.const _ 1)) =
      (BirthData.ofPair A hε (h.isStraightFold_standardEnd h2 θ h₀ h₁) o b).family g :=
  (h.standardData h2 A hε o b).family_congr _ _ _ rfl
    (funext fun r ↦ IntervalFamily.ext
      (funext₂ fun j s ↦ (h.standardGrid_one h2 θ (g s) (h₀ _) (h₁ _) r j).1)
      (funext₂ fun j s ↦ (h.standardGrid_one h2 θ (g s) (h₀ _) (h₁ _) r j).2))
    (fun x s ↦ (h.standardProfile_one h2 x (g s)).symm) fun _ _ _ ↦ ⟨rfl, rfl⟩

end IsStraightFold

section Sweep

variable {d : Local.Index 2} {K : SSet.{0}} {R : Type} [TopologicalSpace R] {ε : ℝ}
  (A : PairData R ε) (hε : ε = 1 ∨ ε = -1)
  (D : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len) fun i ↦ (d.2.unop i).len)
  (μ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → ℝ × Canon.TopologicalSimplex L.unop.len → ℝ)
  (p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (b : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, R))
  (o : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → Fin (Bridge.toCanonGamma.obj d.1).card)
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsStraightFold (D x) (μ x) (p x) (q x))
  (h2 : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), HasTwoCriticalPoints (μ x) (p x) (q x))

/-- Straight data over each simplex natural in the simplices. -/
structure IsNaturalFold : Prop where
  /-- The intervals are natural. -/
  grid : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    D (K.map f x) = (D x).comap (Canon.TopologicalSimplex.map f.unop)
  /-- The critical values are natural. -/
  profile : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) (X : ℝ)
    (s : Canon.TopologicalSimplex L'.unop.len),
      μ (K.map f x) (X, s) = μ x (X, Canon.TopologicalSimplex.map f.unop s)
  /-- The lower first times are natural. -/
  lower : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      p (K.map f x) s = p x (Canon.TopologicalSimplex.map f.unop s)
  /-- The upper first times are natural. -/
  upper : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      q (K.map f x) s = q x (Canon.TopologicalSimplex.map f.unop s)
  /-- The parameters of frames and labels are natural. -/
  parameter : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      b (K.map f x) s = b x (Canon.TopologicalSimplex.map f.unop s)
  /-- The colour is natural. -/
  colour : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L), o (K.map f x) = o x

variable (hn : IsNaturalFold D μ p q b o)
include hn

/-- The deformation along the paths to the cubics. -/
def normalSweep : Sweep K ((fieldBord labelType).obj d) :=
  Sweep.ofBirthData (fun _ x ↦ (h x).normalData (h2 x) A hε (o x) (b x)) fun L L' f x n w ↦ by
    set φ := Canon.TopologicalSimplex.map f.unop
    have hlo : ∀ r j s, (D (K.map f x)).lo r j s = (D x).lo r j (φ s) := fun r j s ↦ by
      rw [hn.grid f x]; rfl
    have hhi : ∀ r j s, (D (K.map f x)).hi r j s = (D x).hi r j (φ s) := fun r j s ↦ by
      rw [hn.grid f x]; rfl
    refine BirthData.family_congr _ w _ _ (hn.colour f x) (funext fun r ↦ IntervalFamily.ext
      (funext₂ fun j s ↦ ?_) (funext₂ fun j s ↦ ?_)) (fun X s ↦ ?_) fun u s _ ↦ ?_
    · exact ((h x).normalGrid_comap (h2 x) (h _) (h2 _) φ (hn.profile f x) (hn.lower f x)
        (hn.upper f x) hlo hhi (w s) r j).1
    · exact ((h x).normalGrid_comap (h2 x) (h _) (h2 _) φ (hn.profile f x) (hn.lower f x)
        (hn.upper f x) hlo hhi (w s) r j).2
    · exact (((h x).normalProfile_comap (h2 x) (h _) (h2 _) φ (hn.profile f x) (hn.lower f x)
        (hn.upper f x) (w s)).1 X).symm
    · exact ⟨(congrArg A.frame (hn.parameter f x (w s).1)).symm,
        (congrArg A.label (hn.parameter f x (w s).1)).symm⟩

/-- The deformation along the ways to the standard cubic. -/
def standardSweep : Sweep K ((fieldBord labelType).obj d) :=
  Sweep.ofBirthData (fun _ x ↦ (h x).standardData (h2 x) A hε (o x) (b x)) fun L L' f x n w ↦ by
    set φ := Canon.TopologicalSimplex.map f.unop
    have hlo : ∀ r j s, (D (K.map f x)).lo r j s = (D x).lo r j (φ s) := fun r j s ↦ by
      rw [hn.grid f x]; rfl
    have hhi : ∀ r j s, (D (K.map f x)).hi r j s = (D x).hi r j (φ s) := fun r j s ↦ by
      rw [hn.grid f x]; rfl
    have e := fun s ↦ (h x).standard_comap (h2 x) (h _) (h2 _) φ (hn.profile f x) (hn.lower f x)
      (hn.upper f x) hlo hhi (w s)
    exact BirthData.family_congr _ w _ _ (hn.colour f x) (funext fun r ↦ IntervalFamily.ext
      (funext₂ fun j s ↦ ((e s).2.2.2 r j).1) (funext₂ fun j s ↦ ((e s).2.2.2 r j).2))
      (fun X s ↦ ((e s).1 X).symm) fun u s _ ↦
        ⟨(congrArg A.frame (hn.parameter f x (w s).1)).symm,
          (congrArg A.label (hn.parameter f x (w s).1)).symm⟩

/-- **Straight data with two critical points deform to the long box**, inside any subcomplex
containing all straight data with two critical points. -/
theorem isHomotopic_standard (S : ((fieldBord labelType).obj d).Subcomplex)
    (hS : ∀ {P : Type} [TopologicalSpace P] [T2Space P]
      (X : BirthData P (fun i ↦ (d.2.unop i).len) (Bridge.toCanonGamma.obj d.1).card ε)
      (p q : C(P, ℝ)), IsStraightFold X.grid X.profile p q → HasTwoCriticalPoints X.profile p q →
        ∀ (n : ℕ) (g : C(Canon.TopologicalSimplex n, P)),
          X.family (a := ⦋n⦌) g ∈ S.obj (op ⦋n⦌))
    (u v : K ⟶ (S : SSet.{0}))
    (hu : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L), (u.app L x).1 =
      (BirthData.ofPair A hε (h x) (o x) (b x)).family (a := ⦋L.unop.len⦌) (ContinuousMap.id _))
    (θ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((Local.unitIndex r).len + 1))
    (h₀ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s j, θ x 0 j = 1 ↔ q x s ≤ (D x).lo 0 j s)
    (h₁ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s j,
      θ x 1 j = 1 ↔ μ x ((h x).lowerCritical (h2 x) s, s) < (D x).lo 1 j s)
    (hv : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L), (v.app L x).1 =
      (BirthData.ofPair A hε ((h x).isStraightFold_standardEnd (h2 x) (θ x) (h₀ x) (h₁ x)) (o x)
        (b x)).family (a := ⦋L.unop.len⦌) (ContinuousMap.id _)) :
    Canon.IsHomotopic u v := by
  let N := (normalSweep A hε D μ p q b o h h2 hn).lift S fun L x n w ↦
    hS _ _ _ ((h x).isStraightFold_normal (h2 x)) ((h x).hasTwoCriticalPoints_normal (h2 x)) n w
  let T := (standardSweep A hε D μ p q b o h h2 hn).lift S fun L x n w ↦
    hS _ _ _ ((h x).isStraightFold_standard (h2 x)) ((h x).hasTwoCriticalPoints_standard (h2 x)) n w
  refine (N.isHomotopic_finish (u := u) fun L x ↦ Subtype.ext ?_).trans
    (T.isHomotopic (fun L x ↦ Subtype.ext ?_) fun L x ↦ Subtype.ext ?_)
  · exact ((h x).family_normalData_zero (h2 x) A hε (o x) (b x) (ContinuousMap.id _)).trans
      (hu L x).symm
  · exact (h x).family_standardData_zero (h2 x) A hε (o x) (b x) (ContinuousMap.id _)
  · exact ((h x).family_standardData_one (h2 x) A hε (o x) (b x) (ContinuousMap.id _) (θ x) (h₀ x)
      (h₁ x)).trans (hv L x).symm

end Sweep

end Sites

end CobordismLow
