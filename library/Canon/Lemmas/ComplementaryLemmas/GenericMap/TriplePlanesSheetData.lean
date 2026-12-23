/-
Sheet data for three fold planes that cross at one point.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FoldOver
import Canon.Lemmas.ComplementaryLemmas.GenericMap.TriplePlanes
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSheetData

/-!
# Sheet data for three fold planes that cross at one point

The slab `ℝ² × I` is one chart of three crossing folds for the graphic of
`ComplementaryLemmas.TriplePlanes`, and for every finite set `S` it carries sheet data with the sheets `S`
below the three planes and one pair more above each plane.

* `ComplementaryLemmas.TriplePlanes.isModelNbhd`: the slab is a normal-coordinate neighbourhood for the
  folds `0`, `u` and `2 u + v`.
* `ComplementaryLemmas.TriplePlanes.sheetData3D`: the sheet data.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TriplePlanes

open GenericMap
open GenericMap.SelfCrossing (slab convex_slab mk_eq_mk_of_mem)

/-- The height of a point above a plane. -/
def height (k : Fin 3) (y : Fin 3 → ℝ) : ℝ := y 0 - (slope k * y 1 + shift (y 2) k)

theorem continuous_height (k : Fin 3) : Continuous (height k) := by
  have hc (i : Fin 3) : Continuous fun y : Fin 3 → ℝ => y i := continuous_apply i
  exact (hc 0).sub ((continuous_const.mul (hc 1)).add
    (continuous_const.mul ((hc 2).sub continuous_const)))

theorem mem_plane_iff {k : Fin 3} {y : Fin 3 → ℝ} (hy : y ∈ slab) :
    y ∈ plane k ↔ height k y = 0 :=
  ⟨fun h => sub_eq_zero.2 h.1, fun h => ⟨sub_eq_zero.1 h, hy.2⟩⟩

/-- The height above a plane grows with the first coordinate. -/
theorem height_add (k : Fin 3) (y : Fin 3 → ℝ) (r : ℝ) :
    height k (y + r • Pi.single 0 1) = height k y + r := by
  simp [height]
  ring

/-! ### The crossings -/

theorem iUnion_arc : (⋃ a, graphic.arc a) = ∅ := iUnion_eq_empty.2 fun a => Empty.elim a

theorem coe_point : (graphic.point : Set (Fin 3 → ℝ)) = ∅ := Finset.coe_empty

/-- The graphic is the union of the three planes. -/
theorem locus_eq : graphic.locus = ⋃ k, plane k := by
  rw [Graphic3D.locus, iUnion_arc, coe_point, union_empty, union_empty]
  rfl

/-- Two branches cross exactly in the points of two planes. -/
theorem mem_crossing_two {p : Fin 3 → ℝ} :
    p ∈ graphic.crossing 2 ↔ ∃ k l, k ≠ l ∧ p ∈ plane k ∩ plane l := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨k, hk, e, -⟩ := exists_of_isLocalBranchAt (hg 0)
    obtain ⟨l, hl, e', -⟩ := exists_of_isLocalBranchAt (hg 1)
    exact ⟨k, l, fun hkl => h (show (0 : Fin 2) ≠ 1 by decide) (by rw [e, e', hkl]), hk, hl⟩
  · rintro ⟨k, l, hkl, hk, hl⟩
    refine ⟨![branch k, branch l], fun i => ?_, ?_⟩
    · fin_cases i
      exacts [isLocalBranchAt hk, isLocalBranchAt hl]
    · have h : branchSlope k ≠ branchSlope l := branchSlope_injective.ne hkl
      rw [← (hasFDerivAt_branch k (p 1, p 2)).fderiv,
        ← (hasFDerivAt_branch l (p 1, p 2)).fderiv] at h
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h, h.symm, absurd rfl hij]

/-- The smooth part of a plane: its points on no other plane. -/
theorem mem_smoothFold_iff {s : graphic.Sheet} {p : Fin 3 → ℝ} :
    p ∈ graphic.smoothFold s ↔ p ∈ plane s ∧ ∀ k ≠ s, p ∉ plane k := by
  have hcl : IsClosed (graphic.crossing 2) := by
    have h : graphic.crossing 2 = ⋃ k, ⋃ l, ⋃ (_ : k ≠ l), plane k ∩ plane l := by
      ext p
      simp only [mem_crossing_two, mem_iUnion, exists_prop]
    rw [h]
    exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun l =>
      isClosed_iUnion_of_finite fun _ => (isClosed_plane k).inter (isClosed_plane l)
  rw [Graphic3D.smoothFold, hcl.closure_eq, iUnion_arc, coe_point, union_empty, union_empty]
  refine and_congr_right fun hs => ?_
  rw [mem_crossing_two]
  constructor
  · exact fun h k hk hp => h ⟨k, s, hk, hp, hs⟩
  · rintro h ⟨k, l, hkl, hk, hl⟩
    by_cases hks : k = s
    · exact h l (fun h => hkl (hks.trans h.symm)) hl
    · exact h k hks hk

/-- The slab is a chart of three crossing folds. -/
theorem kindIn_slab : graphic.kindIn slab = .folds 3 := by
  classical
  unfold Graphic3D.kindIn
  rw [if_neg, if_neg, if_neg, if_pos]
  · have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine ⟨![0, 0, 1 / 2], ⟨mem_univ _, h2⟩, branch, fun k => isLocalBranchAt ⟨?_, h2⟩,
      fun k l hkl => ?_⟩
    · simp [shift]
    · beta_reduce
      rw [(hasFDerivAt_branch k _).fderiv, (hasFDerivAt_branch l _).fderiv]
      exact branchSlope_injective.ne hkl
  · rintro (⟨a, -⟩ | ⟨p, -⟩)
    · exact Empty.elim a
    · exact (Finset.notMem_empty _ p.2).elim
  · rintro ⟨-, a, -⟩
    exact Empty.elim a
  · rintro ⟨p, -⟩
    exact (Finset.notMem_empty _ p.2).elim

/-! ### The eight regions -/

/-- On which side of the three planes a point lies: `true` above. -/
def side (y : Fin 3 → ℝ) (k : Fin 3) : Bool := decide (0 < height k y)

/-- The part of the slab on given sides of the planes. -/
def octant (b : Fin 3 → Bool) : Set (Fin 3 → ℝ) :=
  {y ∈ slab | (∀ k, height k y ≠ 0) ∧ side y = b}

/-- Off the planes the heights do not vanish. -/
theorem height_ne_zero {y : Fin 3 → ℝ} (hy : y ∈ slab \ graphic.locus) (k : Fin 3) :
    height k y ≠ 0 := fun h => hy.2 (locus_eq ▸ mem_iUnion.2 ⟨k, (mem_plane_iff hy.1).2 h⟩)

theorem octant_subset (b : Fin 3 → Bool) : octant b ⊆ slab \ graphic.locus := fun y hy =>
  ⟨hy.1, fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (locus_eq ▸ h)
    exact hy.2.1 k ((mem_plane_iff hy.1).1 hk)⟩

theorem mem_octant_side {y : Fin 3 → ℝ} (hy : y ∈ slab \ graphic.locus) : y ∈ octant (side y) :=
  ⟨hy.1, height_ne_zero hy, rfl⟩

theorem convex_octant (b : Fin 3 → Bool) : Convex ℝ (octant b) := by
  rintro x ⟨hx, hx0, hxb⟩ y ⟨hy, hy0, hyb⟩ a c ha hc hac
  have h (k : Fin 3) : height k (a • x + c • y) = a * height k x + c * height k y := by
    simp only [height, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (speed k * (1 / 2)) * (-hac)
  have hpos : ∀ k, 0 < height k x ↔ 0 < height k y := fun k =>
    decide_eq_decide.1 (congrFun (hxb.trans hyb.symm) k)
  have key (k : Fin 3) : height k (a • x + c • y) ≠ 0 ∧
      (0 < height k (a • x + c • y) ↔ 0 < height k x) := by
    rw [h]
    rcases (hx0 k).lt_or_gt with hk | hk
    · have hk' := (hy0 k).lt_of_le (not_lt.1 fun hk' => hk.not_gt ((hpos k).2 hk'))
      have h1 : a * height k x + c * height k y < 0 := convex_Iio (0 : ℝ) hk hk' ha hc hac
      exact ⟨h1.ne, iff_of_false h1.not_gt hk.not_gt⟩
    · have h1 : 0 < a * height k x + c * height k y :=
        convex_Ioi (0 : ℝ) hk ((hpos k).1 hk) ha hc hac
      exact ⟨h1.ne', iff_of_true h1 hk⟩
  exact ⟨convex_slab hx hy ha hc hac, fun k => (key k).1,
    hxb ▸ funext fun k => decide_eq_decide.2 (key k).2⟩

/-- Off the planes the sides do not change. -/
theorem continuous_side : Continuous fun y : ↥(slab \ graphic.locus) => side y := by
  refine continuous_pi fun k => (continuous_bool_rng true).2 ?_
  have hk : Continuous fun y : ↥(slab \ graphic.locus) => height k y :=
    (continuous_height k).comp continuous_subtype_val
  constructor
  · convert isClosed_le (continuous_const (y := (0 : ℝ))) hk using 1
    ext y
    simp only [side, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
    exact ⟨le_of_lt, fun hy => lt_of_le_of_ne hy (height_ne_zero y.2 k).symm⟩
  · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hk using 1
    ext y
    simp [side]

/-- The number `1/8` or `-1/8`. -/
def eighth (b : Bool) : ℝ := if b then 1 / 8 else -1 / 8

/-- A point of the region on given sides. -/
def base (b : Fin 3 → Bool) : Fin 3 → ℝ :=
  ![eighth (b 0), eighth (b 0) - eighth (b 1),
    1 / 2 - eighth (b 0) + 2 * eighth (b 1) - eighth (b 2)]

theorem base_mem (b : Fin 3 → Bool) : base b ∈ octant b := by
  have h (k : Fin 3) : height k (base b) = eighth (b k) := by
    fin_cases k <;> simp [height, base, slope, shift, speed]
    ring
  have h8 (c : Bool) : eighth c ∈ Icc (-1 / 8 : ℝ) (1 / 8) := by
    cases c <;> norm_num [eighth]
  refine ⟨⟨mem_univ _, ?_⟩, fun k => ?_, funext fun k => ?_⟩
  · change 1 / 2 - eighth (b 0) + 2 * eighth (b 1) - eighth (b 2) ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [(h8 (b 0)).1, (h8 (b 0)).2, (h8 (b 1)).1, (h8 (b 1)).2,
      (h8 (b 2)).1, (h8 (b 2)).2]
  · rw [h]
    cases b k <;> norm_num [eighth]
  · rw [side, h]
    cases b k <;> norm_num [eighth]

/-- The regions are named by the sides of the planes on which they lie. -/
def sideEquiv : ConnectedComponents ↥(slab \ graphic.locus) ≃ (Fin 3 → Bool) where
  toFun := continuous_side.connectedComponentsLift
  invFun := fun b => .mk ⟨base b, octant_subset b (base_mem b)⟩
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact mk_eq_mk_of_mem (convex_octant (side q)).isPreconnected (octant_subset _) (base_mem _)
      (mem_octant_side q.2)
  right_inv := fun b => (base_mem b).2.2

/-- The sides of the region next to a point of a plane, on the side `σ` of it. -/
theorem sideEquiv_of_isSideAt {C : ConnectedComponents ↥(slab \ graphic.locus)} {p : Fin 3 → ℝ}
    {σ : ℤˣ} (hC : IsSideAt C p σ) (k : Fin 3) :
    sideEquiv C k = if height k p = 0 then decide (σ = 1) else side p k := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), height k p ≠ 0 → s < |height k p| :=
    eventually_imp_distrib_left.2 fun h => nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 h))
  obtain ⟨s, ⟨⟨h, rfl⟩, hs'⟩, hs⟩ := ((hC.and hsmall).and self_mem_nhdsWithin).exists
  have hs : (0 : ℝ) < s := hs
  change decide (0 < height k (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1)) = _
  rw [height_add]
  split_ifs with hp
  · rw [hp, zero_add]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [hs]
    · simp [hs.le]
  · have hs' := hs' hp
    rw [side, decide_eq_decide]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases lt_or_gt_of_ne hp with h0 | h0 <;>
      simp only [abs_of_neg, abs_of_pos, h0] at hs' <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;>
      constructor <;> intro h1 <;> linarith

/-! ### The sheets -/

/-- Sheet data `(S, T₀, T₁, T₂)` of three crossing folds, with `Bool` for the pairs. -/
def sheets (S : Type) [Finite S] : FoldsSheetData 3 :=
  { S := S, T := fun _ => Bool, card_T := fun _ => by simp }

/-- The sheet datum of the slab as one chart of three crossing folds. -/
def sheetData (S : Type) [Finite S] :
    SheetData graphic.locus graphic.kindIn (fun _ : Unit => slab) where
  loc := fun _ => .folds (sheets S)
  kind_loc := fun _ => kindIn_slab.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- The sides of the region below a smooth point of the plane `s`. -/
def below (s : Fin 3) (p : Fin 3 → ℝ) (k : Fin 3) : Bool := decide (k ≠ s ∧ 0 < height k p)

theorem height_eq_zero_iff {s : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ slab ∩ graphic.smoothFold s)
    (k : Fin 3) : height k p = 0 ↔ k = s := by
  obtain ⟨h1, h2⟩ := mem_smoothFold_iff.1 hp.2
  rw [← mem_plane_iff hp.1]
  exact ⟨fun h => by_contra fun hk => h2 k hk h, fun h => h ▸ h1⟩

theorem continuous_below (s : Fin 3) :
    Continuous fun p : ↥(slab ∩ graphic.smoothFold s) => below s p := by
  refine continuous_pi fun k => (continuous_bool_rng true).2 ?_
  have hk : Continuous fun y : ↥(slab ∩ graphic.smoothFold s) => height k y :=
    (continuous_height k).comp continuous_subtype_val
  by_cases hks : k = s
  · simp [below, hks, isClopen_empty]
  constructor
  · convert isClosed_le (continuous_const (y := (0 : ℝ))) hk using 1
    ext y
    simp only [below, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
    exact ⟨fun h => h.2.le, fun h =>
      ⟨hks, lt_of_le_of_ne h fun h' => hks ((height_eq_zero_iff y.2 k).1 h'.symm)⟩⟩
  · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hk using 1
    ext y
    simp [below, hks]

/-- The region below a smooth point of a plane. -/
theorem sideEquiv_lower {s : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ slab ∩ graphic.smoothFold s)
    {C : ConnectedComponents ↥(slab \ graphic.locus)} (hC : IsSideAt C p (-1)) :
    sideEquiv C = below s p := by
  funext k
  rw [sideEquiv_of_isSideAt hC, below]
  rcases eq_or_ne k s with rfl | h
  · simp [(height_eq_zero_iff hp k).2 rfl]
  · simp [(height_eq_zero_iff hp k).not.2 h, h, side]

/-- The region above a smooth point of a plane. -/
theorem sideEquiv_upper {s : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ slab ∩ graphic.smoothFold s)
    {C : ConnectedComponents ↥(slab \ graphic.locus)} (hC : IsSideAt C p 1) :
    sideEquiv C = fun k => below s p k || decide (k = s) := by
  funext k
  rw [sideEquiv_of_isSideAt hC, below]
  rcases eq_or_ne k s with rfl | h
  · simp [(height_eq_zero_iff hp k).2 rfl]
  · simp [(height_eq_zero_iff hp k).not.2 h, h, side]

/-- The wall of each of the twelve pieces that make up the smooth parts of the planes. -/
def wall (S : Type) [Finite S] (s : Fin 3)
    (C : ConnectedComponents ↥(slab ∩ graphic.smoothFold s)) :
    (LocalSheetData.folds (sheets S)).Wall :=
  ⟨s, (continuous_below s).connectedComponentsLift C, by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
    exact decide_eq_false fun h => h.1 rfl⟩

/-- The arcs of the chart: each of the twelve pieces is the wall between the regions beside it. -/
def arcData (S : Type) [Finite S] :
    (sheetData S).ArcData graphic.smoothFold graphic.sheetIndex where
  wall := fun _ s C => wall S s C
  lower_side := fun _ _ _ hp _ hC => sideEquiv_lower hp hC
  upper_side := fun _ _ _ hp _ hC => sideEquiv_upper hp hC
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he he' s => congrFun (FoldLine.isInclAt_unique he he') s
  wall_injOn := fun _ _ hx => hx.elim

/-! ### The chart -/

/-- The fold `(x₀² + slope k * x₁ + speed k * x₂, x₁, x₂)` over a plane. -/
def planeFold (k : Fin 3) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  foldOver 1 fun u v => slope k * u + speed k * v

/-- The folds over the planes in the form `0`, `u`, `c u ± v` of a triple crossing. -/
theorem planeFolds_eq : [planeFold 0, planeFold 1, planeFold 2] =
    [foldOver 1 fun _ _ => 0, foldOver 1 fun u _ => u,
      foldOver 1 fun u v => 2 * u + (((1 : ℤˣ) : ℤ) : ℝ) * v] := by
  congr 3 <;> funext x <;> simp [planeFold, foldOver, slope, speed]

/-- The singular values of the fold over a plane. -/
theorem graphic_planeFold (k : Fin 3) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (planeFold k) =
      {y | y 0 = slope k * y 1 + speed k * y 2} :=
  FoldOver.graphic_fold (ε := 1) (g := fun u v => slope k * u + speed k * v) (by fun_prop)

/-- The fold surface of the fold over a plane. -/
theorem foldGraphic_planeFold (k : Fin 3) (ε : ℤˣ) :
    foldGraphic (planeFold k) ε = {y | ε = 1 ∧ y 0 = slope k * y 1 + speed k * y 2} :=
  FoldOver.foldGraphic_fold (ε := 1) (g := fun u v => slope k * u + speed k * v) (by fun_prop) ε

/-- The coordinates centred at the common point of the planes. -/
def chart (y : Fin 3 → ℝ) : Fin 3 → ℝ := y - ![0, 0, 1 / 2]

theorem hasFDerivAt_chart (p : Fin 3 → ℝ) :
    HasFDerivAt chart (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) p :=
  (hasFDerivAt_id p).sub_const _

theorem contDiff_chart : ContDiff ℝ ∞ chart := contDiff_id.sub contDiff_const

theorem isFlagChartAt_chart (p : Fin 3 → ℝ) : IsFlagChartAt chart p where
  contDiffOn := ⟨univ, univ_mem, contDiff_chart.contDiffOn⟩
  hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_chart p⟩
  comp_two := fun _ _ h => congrArg (· - _) h
  comp_one := fun _ _ h _ => congrArg (· - _) h
  pos := fun i => by
    rw [(hasFDerivAt_chart p).fderiv]
    simp

/-- In these coordinates the planes are the models. -/
theorem chart_mem_iff {y : Fin 3 → ℝ} (k : Fin 3) :
    chart y 0 = slope k * chart y 1 + speed k * chart y 2 ↔ height k y = 0 := by
  rw [height, sub_eq_zero]
  simp [chart, shift]

/-- A point lies in the picture of the three models when it lies in that of one of them. -/
theorem mem_models_iff (P : ((Fin 3 → ℝ) → Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    z ∈ ⋃ F ∈ [planeFold 0, planeFold 1, planeFold 2], P F ↔ ∃ k, z ∈ P (planeFold k) := by
  constructor
  · intro h
    obtain ⟨F, hF, hz⟩ := mem_iUnion₂.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    exacts [⟨0, hz⟩, ⟨1, hz⟩, ⟨2, hz⟩]
  · rintro ⟨k, hz⟩
    refine mem_iUnion₂.2 ⟨planeFold k, ?_, hz⟩
    fin_cases k <;> simp

/-- The image of a part of a set. -/
theorem image_inter_eq {α β : Type*} {f : α → β} {A V : Set α} {B : Set β}
    (h : ∀ y ∈ V, y ∈ A ↔ f y ∈ B) : f '' (A ∩ V) = B ∩ f '' V := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(h y hy.2).1 hy.1, y, hy.2, rfl⟩
  · rintro ⟨hz, y, hy, rfl⟩
    exact ⟨y, ⟨(h y hy).2 hz, hy⟩, rfl⟩

/-- The slab is a normal-coordinate neighbourhood of three crossing folds. -/
theorem isModelNbhd :
    IsModelNbhd graphic.locus (fun ε => ⋃ (s) (_ : graphic.sheetIndex s = ε), graphic.sheet s) slab
      [planeFold 0, planeFold 1, planeFold 2] := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨![0, 0, 1 / 2], ⟨mem_univ _, h2⟩, chart, isFlagChartAt_chart _, sub_self _,
    contDiff_chart.contDiffOn, sub_left_injective.injOn, ?_, fun ε => ?_⟩
  · refine image_inter_eq fun y hy => ?_
    rw [locus_eq, mem_iUnion, mem_models_iff]
    refine exists_congr fun k => ?_
    rw [graphic_planeFold, mem_plane_iff hy, mem_ofPred_eq, chart_mem_iff]
  · refine image_inter_eq fun y hy => ?_
    rw [mem_models_iff]
    simp only [mem_iUnion, exists_prop]
    change (∃ k : Fin 3, (1 : ℤˣ) = ε ∧ y ∈ plane k) ↔ _
    refine exists_congr fun k => ?_
    rw [foldGraphic_planeFold, mem_ofPred_eq, chart_mem_iff, ← mem_plane_iff hy, eq_comm (a := ε)]

/-- **The sheet data of the graphic** for the cover of the slab by itself. The hypothesis says that
the three folds `planeFolds_eq` are among the models of a triple crossing. -/
def sheetData3D (S : Type) [Finite S]
    (hS : (LocalKind.folds 3).Model3D [planeFold 0, planeFold 1, planeFold 2]) :
    SheetData3D graphic (fun _ : Unit => slab) :=
  { toSheetData := sheetData S
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quintuple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => convex_slab.contractibleSpace ⟨0, mem_univ _, by simp⟩
    model := fun _ => by
      rw [kindIn_slab]
      exact ⟨_, hS, isModelNbhd⟩
    arcs := arcData S
    middle := fun _ _ _ h => by
      rw [kindIn_slab] at h
      exact nomatch h }

end ComplementaryLemmas.TriplePlanes
