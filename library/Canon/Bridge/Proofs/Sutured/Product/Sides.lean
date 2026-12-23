/-
A product structure of a sutured manifold that is straight on the annuli.
-/
import Canon.Lemmas.Sutured.CollarLift
import Mathlib.Topology.Algebra.Order.Field

/-!
# Straightening a product structure on the annuli

The sides and the top of `R₊ × [-1, 1]` are together a copy of `R₊`: push `R₊` inwards along the
collars by the half height.  So every homeomorphism of this copy that keeps its rim extends to the
product, and a sutured manifold with a product structure has a product homeomorphism that is the
identity on the top and carries the side over the edge point `(z, 1)` to the line `(z, t)` of the
collar, by the rise of the height.

## Main definitions

* `Sutured.SuturedManifold.HasProductStructure`

## Main results

* `Sutured.SuturedManifold.exists_homeomorph_of_rimMotion`
* `Sutured.SuturedManifold.HasProductStructure.exists_homeomorph_sides`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Topology

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

namespace SuturedManifold

theorem rPlus_subset_boundary : γ.rPlus ⊆ (𝓡∂ 3).boundary M := fun _ h =>
  γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h)))

/-- A point of `R₊` in the boundary. -/
def rPlusToBoundary (x : γ.rPlus) : (𝓡∂ 3).boundary M := ⟨x, γ.rPlus_subset_boundary x.2⟩

theorem continuous_rPlusToBoundary : Continuous γ.rPlusToBoundary :=
  continuous_subtype_val.subtype_mk _

/-- The edge distance capped at one, on `R₊`. -/
def rimDist (x : γ.rPlus) : ℝ := min 1 (γ.edgeDist (γ.rPlusToBoundary x))

theorem continuous_rimDist : Continuous γ.rimDist :=
  continuous_const.min (γ.continuous_edgeDist.comp γ.continuous_rPlusToBoundary)

theorem rimDist_mem (x : γ.rPlus) : γ.rimDist x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (γ.edgeDist_nonneg _), min_le_left _ _⟩

theorem rimDist_apply {x : γ.rPlus} {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (h : γ.rPlusToBoundary x = γ.collarToBoundary i (z, t)) : γ.rimDist x = min 1 (t - 1) := by
  have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (h ▸ x.2)
  rw [rimDist, h, edgeDist_apply, abs_of_nonneg (sub_nonneg.2 ht)]
  rcases le_total (t - 1) 8 with h' | h'
  · rw [min_eq_left h']
  · rw [min_eq_right h', min_eq_left (by norm_num), min_eq_left (by linarith)]

/-- A point of `R₊` at rim distance zero is on the edge. -/
theorem exists_edge_of_rimDist_eq_zero {x : γ.rPlus} (h : γ.rimDist x = 0) :
    ∃ i z, (x : M) = γ.collar i (z, 1) := by
  have h0 : γ.edgeDist (γ.rPlusToBoundary x) = 0 := by
    rcases min_choice (1 : ℝ) (γ.edgeDist (γ.rPlusToBoundary x)) with h' | h' <;>
      rw [rimDist, h'] at h
    · exact absurd h one_ne_zero
    · exact h
  obtain ⟨i, z, hz⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
    (by rw [h0]; norm_num)
  rw [h0, add_zero] at hz
  exact ⟨i, z, congrArg Subtype.val hz⟩

theorem shift_mem_rPlus {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : γ.rPlus) :
    (γ.collarLift (shiftPos a) (γ.rPlusToBoundary x) : M) ∈ γ.rPlus := by
  by_cases hy : ∃ i, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, h⟩ := hy
    have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (h ▸ x.2)
    rw [← h, collarLift_apply, collarToBoundary_mem_rPlus_iff]
    linarith [(one_add_le_shiftPos_iff ha.1 (ha.2.trans_lt (by norm_num))).2 ht, ha.1]
  · push Not at hy
    rw [γ.collarLift_of_notMem _ hy]
    exact x.2

theorem unshift_mem_rPlus {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x : γ.rPlus} (h : a ≤ γ.rimDist x) :
    (γ.collarLift (unshiftPos a) (γ.rPlusToBoundary x) : M) ∈ γ.rPlus := by
  by_cases hy : ∃ i, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, h'⟩ := hy
    rw [γ.rimDist_apply h'.symm] at h
    rw [← h', collarLift_apply, collarToBoundary_mem_rPlus_iff,
      one_le_unshiftPos_iff ha.1 (ha.2.trans_lt (by norm_num))]
    linarith [h.trans (min_le_right _ _)]
  · push Not at hy
    rw [γ.collarLift_of_notMem _ hy]
    exact x.2

/-- `R₊` pushed inwards by `a`. -/
def pushIn (a : Icc (0 : ℝ) 1) (x : γ.rPlus) : γ.rPlus :=
  ⟨_, γ.shift_mem_rPlus a.2 x⟩

theorem rPlusToBoundary_pushIn (a : Icc (0 : ℝ) 1) (x : γ.rPlus) :
    γ.rPlusToBoundary (γ.pushIn a x) = γ.collarLift (shiftPos a) (γ.rPlusToBoundary x) := rfl

theorem le_rimDist_pushIn (a : Icc (0 : ℝ) 1) (x : γ.rPlus) :
    (a : ℝ) ≤ γ.rimDist (γ.pushIn a x) := by
  by_cases hy : ∃ i, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, h⟩ := hy
    have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (h ▸ x.2)
    rw [γ.rimDist_apply (i := i) (z := z) (t := shiftPos a t) (by
      rw [rPlusToBoundary_pushIn, ← h, collarLift_apply])]
    refine le_min a.2.2 ?_
    linarith [(one_add_le_shiftPos_iff a.2.1 (a.2.2.trans_lt (by norm_num))).2 ht]
  · push Not at hy
    have h : γ.pushIn a x = x := Subtype.ext (show ((γ.collarLift (shiftPos a)
        (γ.rPlusToBoundary x) : (𝓡∂ 3).boundary M) : M) = x by
      rw [γ.collarLift_of_notMem _ hy]
      rfl)
    rw [h, rimDist, edgeDist, γ.collarValue_of_notMem _ _ hy, min_eq_left (by norm_num)]
    exact a.2.2

theorem continuous_pushIn : Continuous fun p : Icc (0 : ℝ) 1 × γ.rPlus => γ.pushIn p.1 p.2 := by
  have h := γ.continuous_collarLift (Y := Icc (0 : ℝ) 1) (G := fun a => shiftPos a)
    (continuous_shiftPos.comp (continuous_subtype_val.prodMap continuous_id)) (K := 7)
    fun a t ht => shiftPos_of_le ht
  exact (continuous_subtype_val.comp
    (h.comp (continuous_id.prodMap γ.continuous_rPlusToBoundary))).subtype_mk _

theorem unshift_pushIn (a : Icc (0 : ℝ) 1) (x : γ.rPlus) :
    γ.collarLift (unshiftPos a) (γ.rPlusToBoundary (γ.pushIn a x)) = γ.rPlusToBoundary x := by
  rw [rPlusToBoundary_pushIn, collarLift_collarLift]
  exact γ.collarLift_eq_self fun _ _ t _ =>
    unshiftPos_shiftPos a.2.1 (a.2.2.trans_lt (by norm_num)) t

/-- The product interval. -/
abbrev HeightInterval : Type := Icc (-1 : ℝ) 1

/-- Half the height above the bottom. -/
def halfHeight (τ : HeightInterval) : Icc (0 : ℝ) 1 :=
  ⟨((τ : ℝ) + 1) / 2, by linarith [τ.2.1], by linarith [τ.2.2]⟩

theorem continuous_halfHeight : Continuous halfHeight :=
  (by fun_prop : Continuous fun τ : HeightInterval => ((τ : ℝ) + 1) / 2).subtype_mk _

/-- The point of the top or of the sides over the point `x'` of `R₊`. -/
def rimPoint (x' : γ.rPlus) : γ.rPlus × HeightInterval :=
  (⟨γ.collarLift (unshiftPos (γ.rimDist x')) (γ.rPlusToBoundary x'),
      γ.unshift_mem_rPlus (γ.rimDist_mem x') le_rfl⟩,
    ⟨2 * γ.rimDist x' - 1, by linarith [(γ.rimDist_mem x').1], by linarith [(γ.rimDist_mem x').2]⟩)

theorem continuous_unshift :
    Continuous fun p : Icc (0 : ℝ) 1 × (𝓡∂ 3).boundary M =>
      γ.collarLift (unshiftPos p.1) p.2 :=
  γ.continuous_collarLift (G := fun a : Icc (0 : ℝ) 1 => unshiftPos a)
    (continuousOn_unshiftPos.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun p => ⟨⟨lt_of_lt_of_le (by norm_num) p.1.2.1, lt_of_le_of_lt p.1.2.2 (by norm_num)⟩,
        mem_univ _⟩) (K := 7)
    fun a t ht => unshiftPos_of_le a.2.1 (a.2.2.trans_lt (by norm_num)) ht

theorem continuous_rimPoint : Continuous γ.rimPoint := by
  refine ((continuous_subtype_val.comp (γ.continuous_unshift.comp
    ((γ.continuous_rimDist.subtype_mk fun x => γ.rimDist_mem x).prodMk
      γ.continuous_rPlusToBoundary))).subtype_mk _).prodMk ?_
  exact ((continuous_const.mul γ.continuous_rimDist).sub continuous_const).subtype_mk _

theorem rimPoint_injective : Injective γ.rimPoint := by
  intro x y h
  have hd : γ.rimDist x = γ.rimDist y := by
    have := congrArg (fun p => ((p.2 : HeightInterval) : ℝ)) h
    simp only [rimPoint] at this
    linarith
  have h1 : γ.collarLift (unshiftPos (γ.rimDist x)) (γ.rPlusToBoundary x) =
      γ.collarLift (unshiftPos (γ.rimDist y)) (γ.rPlusToBoundary y) :=
    Subtype.ext (congrArg (fun p : γ.rPlus × HeightInterval => (p.1 : M)) h)
  have h2 := congrArg (γ.collarLift (shiftPos (γ.rimDist x))) h1
  have h6 : γ.rimDist x < 6 := (γ.rimDist_mem x).2.trans_lt (by norm_num)
  rw [hd] at h2 h6
  rw [collarLift_collarLift, collarLift_collarLift,
    γ.collarLift_eq_self fun _ _ t _ => shiftPos_unshiftPos (γ.rimDist_mem y).1 h6 t,
    γ.collarLift_eq_self fun _ _ t _ => shiftPos_unshiftPos (γ.rimDist_mem y).1 h6 t] at h2
  exact Subtype.ext (congrArg Subtype.val h2 :)

theorem rimPoint_pushIn {x : γ.rPlus} {τ : HeightInterval}
    (h : γ.rimDist (γ.pushIn (halfHeight τ) x) = halfHeight τ) :
    γ.rimPoint (γ.pushIn (halfHeight τ) x) = (x, τ) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show ((γ.collarLift (unshiftPos _) _ : (𝓡∂ 3).boundary M) : M) = _
    rw [h, γ.unshift_pushIn]
    rfl
  · show 2 * γ.rimDist _ - 1 = (τ : ℝ)
    rw [h]
    show 2 * (((τ : ℝ) + 1) / 2) - 1 = _
    ring

/-- The motion of the product belonging to a motion of `R₊` that keeps the rim. -/
def rimMotion (g : γ.rPlus → γ.rPlus) (p : γ.rPlus × HeightInterval) :
    γ.rPlus × HeightInterval :=
  let x' := γ.pushIn (halfHeight p.2) p.1
  let a : ℝ := (halfHeight p.2 : ℝ) * (γ.rimDist (g x') / γ.rimDist x')
  have ha : a ∈ Icc (0 : ℝ) 1 ∧ a ≤ γ.rimDist (g x') := by
    have h0 := (γ.rimDist_mem (g x')).1
    have hle : a ≤ γ.rimDist (g x') := by
      rcases eq_or_ne (γ.rimDist x') 0 with h | h
      · simp only [a, h, div_zero, mul_zero]
        exact h0
      · have hpos := lt_of_le_of_ne (γ.rimDist_mem x').1 (Ne.symm h)
        have := γ.le_rimDist_pushIn (halfHeight p.2) p.1
        simp only [a, ← mul_div_assoc]
        rw [div_le_iff₀ hpos, mul_comm (γ.rimDist (g x'))]
        exact mul_le_mul_of_nonneg_right this h0
    exact ⟨⟨mul_nonneg (halfHeight p.2).2.1 (div_nonneg h0 (γ.rimDist_mem x').1),
      hle.trans (γ.rimDist_mem _).2⟩, hle⟩
  (⟨_, γ.unshift_mem_rPlus ha.1 ha.2⟩,
    ⟨2 * a - 1, by linarith [ha.1.1], by linarith [ha.1.2]⟩)

/-- The factor by which `rimMotion` scales the height at a point. -/
theorem halfHeight_rimMotion (g : γ.rPlus → γ.rPlus) (p : γ.rPlus × HeightInterval) :
    (halfHeight (γ.rimMotion g p).2 : ℝ) = (halfHeight p.2 : ℝ) *
      (γ.rimDist (g (γ.pushIn (halfHeight p.2) p.1)) /
        γ.rimDist (γ.pushIn (halfHeight p.2) p.1)) := by
  show (2 * _ - 1 + 1) / 2 = _
  ring

theorem pushIn_rimMotion (g : γ.rPlus → γ.rPlus) (p : γ.rPlus × HeightInterval) :
    γ.pushIn (halfHeight (γ.rimMotion g p).2) (γ.rimMotion g p).1 =
      g (γ.pushIn (halfHeight p.2) p.1) := by
  refine Subtype.ext ?_
  show ((γ.collarLift (shiftPos _) (γ.collarLift (unshiftPos _) _) : (𝓡∂ 3).boundary M) : M) = _
  rw [collarLift_collarLift]
  refine congrArg Subtype.val (γ.collarLift_eq_self fun _ _ t _ => ?_)
  simp only [halfHeight_rimMotion]
  refine shiftPos_unshiftPos ?_ ?_ t
  · rw [← halfHeight_rimMotion]
    exact (halfHeight _).2.1
  · rw [← halfHeight_rimMotion]
    exact (halfHeight _).2.2.trans_lt (by norm_num)

theorem continuous_rimMotion {g : γ.rPlus → γ.rPlus} (hg : Continuous g)
    (h0 : ∀ x, γ.rimDist x = 0 → γ.rimDist (g x) = 0) : Continuous (γ.rimMotion g) := by
  set X' : γ.rPlus × HeightInterval → γ.rPlus := fun p => γ.pushIn (halfHeight p.2) p.1
  have hX : Continuous X' := γ.continuous_pushIn.comp
    ((continuous_halfHeight.comp continuous_snd).prodMk continuous_fst)
  set A : γ.rPlus × HeightInterval → ℝ :=
    fun p => (halfHeight p.2 : ℝ) * (γ.rimDist (g (X' p)) / γ.rimDist (X' p))
  have hd : Continuous fun p => γ.rimDist (X' p) := γ.continuous_rimDist.comp hX
  have hd' : Continuous fun p => γ.rimDist (g (X' p)) := γ.continuous_rimDist.comp (hg.comp hX)
  have hh : Continuous fun p : γ.rPlus × HeightInterval => (halfHeight p.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_halfHeight.comp continuous_snd)
  have hA : Continuous A := continuous_iff_continuousAt.2 fun p => by
    rcases eq_or_ne (γ.rimDist (X' p)) 0 with h | h
    · have hval : A p = 0 := by simp [A, h]
      show Tendsto A (𝓝 p) (𝓝 (A p))
      rw [hval]
      refine squeeze_zero (fun q => mul_nonneg (halfHeight q.2).2.1
        (div_nonneg (γ.rimDist_mem _).1 (γ.rimDist_mem _).1)) (fun q => ?_)
        ((hd'.tendsto p).congr' EventuallyEq.rfl |>.trans_eq rfl |> fun h' => by
          rwa [h0 _ h] at h')
      rcases eq_or_ne (γ.rimDist (X' q)) 0 with h' | h'
      · simp only [A, h', div_zero, mul_zero]
        exact (γ.rimDist_mem _).1
      · have hpos := lt_of_le_of_ne (γ.rimDist_mem (X' q)).1 (Ne.symm h')
        simp only [A, ← mul_div_assoc]
        rw [div_le_iff₀ hpos, mul_comm (γ.rimDist (g (X' q)))]
        exact mul_le_mul_of_nonneg_right (γ.le_rimDist_pushIn _ _) (γ.rimDist_mem _).1
    · exact hh.continuousAt.mul (hd'.continuousAt.div hd.continuousAt h)
  have hAmem : ∀ p, A p ∈ Icc (0 : ℝ) 1 := fun p => by
    have := γ.halfHeight_rimMotion g p
    exact (this ▸ (halfHeight (γ.rimMotion g p).2).2 :)
  refine ((continuous_subtype_val.comp (γ.continuous_unshift.comp
    ((hA.subtype_mk hAmem).prodMk
      (γ.continuous_rPlusToBoundary.comp (hg.comp hX))))).subtype_mk _).prodMk ?_
  exact ((continuous_const.mul hA).sub continuous_const).subtype_mk _

theorem rimMotion_rimMotion {g g' : γ.rPlus → γ.rPlus} (hgg : ∀ x, g' (g x) = x)
    (h0 : ∀ x, γ.rimDist (g x) = 0 → γ.rimDist x = 0) (p : γ.rPlus × HeightInterval) :
    γ.rimMotion g' (γ.rimMotion g p) = p := by
  set x' := γ.pushIn (halfHeight p.2) p.1
  have hq := γ.pushIn_rimMotion g p
  have hh : (halfHeight (γ.rimMotion g' (γ.rimMotion g p)).2 : ℝ) = halfHeight p.2 := by
    rw [halfHeight_rimMotion, hq, hgg, halfHeight_rimMotion]
    rcases eq_or_ne (γ.rimDist x') 0 with h | h
    · have := γ.le_rimDist_pushIn (halfHeight p.2) p.1
      rw [h] at this
      simp [le_antisymm this (halfHeight p.2).2.1]
    · have h' : γ.rimDist (g x') ≠ 0 := fun h' => h (h0 _ h')
      show _ * (γ.rimDist (g x') / γ.rimDist x') * (γ.rimDist x' / γ.rimDist (g x')) = _
      rw [mul_assoc, div_mul_div_cancel₀ h, div_self h', mul_one]
  have hτ : (γ.rimMotion g' (γ.rimMotion g p)).2 = p.2 := Subtype.ext (by
    have : (((γ.rimMotion g' (γ.rimMotion g p)).2 : ℝ) + 1) / 2 = ((p.2 : ℝ) + 1) / 2 := hh
    linarith)
  refine Prod.ext ?_ hτ
  have hx := γ.pushIn_rimMotion g' (γ.rimMotion g p)
  rw [hq, hgg, hτ] at hx
  have := congrArg (fun x => γ.collarLift (unshiftPos (halfHeight p.2)) (γ.rPlusToBoundary x)) hx
  simp only [unshift_pushIn] at this
  exact Subtype.ext (congrArg Subtype.val this :)

/-- **A motion of `R₊` keeping the rim extends to the product.**  It acts on the copy of `R₊`
formed by the top and the sides as the motion itself, and on the bottom too. -/
theorem exists_homeomorph_of_rimMotion (g : γ.rPlus ≃ₜ γ.rPlus)
    (h0 : ∀ x, γ.rimDist (g x) = 0 ↔ γ.rimDist x = 0) :
    ∃ G : γ.rPlus × HeightInterval ≃ₜ γ.rPlus × HeightInterval,
      (∀ x', G (γ.rimPoint x') = γ.rimPoint (g x')) ∧
      ∀ p, ((G p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1 := by
  have h0' : ∀ x, γ.rimDist (g.symm x) = 0 ↔ γ.rimDist x = 0 := fun x => by
    conv_rhs => rw [← g.apply_symm_apply x, h0]
  let G : γ.rPlus × HeightInterval ≃ₜ γ.rPlus × HeightInterval :=
    { toFun := γ.rimMotion g
      invFun := γ.rimMotion g.symm
      left_inv := γ.rimMotion_rimMotion g.symm_apply_apply fun x => (h0 x).1
      right_inv := γ.rimMotion_rimMotion g.apply_symm_apply fun x => (h0' x).1
      continuous_toFun := γ.continuous_rimMotion g.continuous fun x => (h0 x).2
      continuous_invFun := γ.continuous_rimMotion g.symm.continuous fun x => (h0' x).2 }
  refine ⟨G, fun x' => ?_, fun p => ?_⟩
  · show γ.rimMotion g _ = _
    set τ : HeightInterval := (γ.rimPoint x').2
    have hd : (halfHeight τ : ℝ) = γ.rimDist x' := by
      show (2 * γ.rimDist x' - 1 + 1) / 2 = _
      ring
    have hx : γ.pushIn (halfHeight τ) (γ.rimPoint x').1 = x' := Subtype.ext (by
      show ((γ.collarLift (shiftPos _) (γ.collarLift (unshiftPos _) _) :
        (𝓡∂ 3).boundary M) : M) = _
      rw [hd, collarLift_collarLift, γ.collarLift_eq_self fun _ _ t _ => shiftPos_unshiftPos
        (γ.rimDist_mem x').1 ((γ.rimDist_mem x').2.trans_lt (by norm_num)) t]
      rfl)
    have hq := γ.pushIn_rimMotion g (γ.rimPoint x')
    rw [hx] at hq
    have ha : (halfHeight (γ.rimMotion g (γ.rimPoint x')).2 : ℝ) = γ.rimDist (g x') := by
      rw [halfHeight_rimMotion, hx, hd]
      rcases eq_or_ne (γ.rimDist x') 0 with h | h
      · simp [h, (h0 x').2 h]
      · field_simp
    rw [← hq, γ.rimPoint_pushIn (by rw [hq, ha])]
  · show ((γ.rimMotion g p).2 : ℝ) = -1 ↔ _
    have h := γ.halfHeight_rimMotion g p
    set x' := γ.pushIn (halfHeight p.2) p.1
    have hh : ∀ τ : HeightInterval, (halfHeight τ : ℝ) = 0 ↔ (τ : ℝ) = -1 := fun τ => by
      show ((τ : ℝ) + 1) / 2 = 0 ↔ _
      constructor <;> intro h <;> linarith
    rw [← hh, ← hh, h, mul_eq_zero, div_eq_zero_iff, h0, or_self, or_iff_left_iff_imp]
    intro h'
    have := γ.le_rimDist_pushIn (halfHeight p.2) p.1
    rw [h'] at this
    exact le_antisymm this (halfHeight p.2).2.1

/-- The position on `R₊` that corresponds to a position on the sides and beyond. -/
def sidePos (t : ℝ) : ℝ :=
  if t ≤ 1 then min t (-5 + 2 * (t + 5) / 3) else
    if t ≤ 2 then riseInv (2 * t - 3) else unshiftPos 1 t

theorem unshiftPos_one_two : unshiftPos 1 2 = 1 := by
  conv_lhs => rw [show (2 : ℝ) = shiftPos 1 1 by rw [shiftPos_one]; norm_num]
  exact unshiftPos_shiftPos zero_le_one (by norm_num) 1

theorem continuous_sidePos : Continuous sidePos := by
  have hu : Continuous (unshiftPos 1) := continuousOn_unshiftPos.comp_continuous
    (continuous_const.prodMk continuous_id) fun t => ⟨by norm_num, mem_univ _⟩
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun t ht => ?_
  · refine Continuous.if_le (continuous_riseInv.comp (by fun_prop)) hu continuous_id
      continuous_const fun t ht => ?_
    subst ht
    rw [unshiftPos_one_two]
    norm_num [riseInv_one]
  · subst ht
    norm_num [riseInv_neg_one]

theorem sidePos_of_le {t : ℝ} (h : 7 ≤ |t|) : sidePos t = t := by
  rcases le_abs.1 h with h' | h'
  · rw [sidePos, if_neg (by linarith), if_neg (by linarith),
      unshiftPos_of_le zero_le_one (by norm_num) h]
  · rw [sidePos, if_pos (by linarith), min_eq_left (by linarith)]

theorem sidePos_shiftPos {t : ℝ} (ht : 1 ≤ t) : sidePos (shiftPos 1 t) = t := by
  have h := (one_add_le_shiftPos_iff (a := 1) zero_le_one (by norm_num)).2 ht
  rcases h.eq_or_lt with h' | h'
  · have : t = 1 := (strictMono_shiftPos zero_le_one (by norm_num)).injective
      (h'.symm.trans (shiftPos_one 1).symm)
    subst this
    rw [shiftPos_one, sidePos, if_neg (by norm_num), if_pos (by norm_num),
      show (2 : ℝ) * (1 + 1) - 3 = 1 by norm_num, riseInv_one]
  · rw [sidePos, if_neg (by linarith), if_neg (by linarith),
      unshiftPos_shiftPos zero_le_one (by norm_num)]

theorem sidePos_one_add {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    sidePos (1 + v) = riseInv (2 * v - 1) := by
  rcases hv.1.eq_or_lt with rfl | hv0
  · rw [sidePos, if_pos (by norm_num)]
    norm_num [riseInv_neg_one]
  · rw [sidePos, if_neg (by linarith), if_pos (by linarith [hv.2])]
    congr 1
    ring

theorem sidePos_mem {t : ℝ} (ht : 1 ≤ t) :
    -1 ≤ sidePos t ∧ (sidePos t = -1 ↔ t = 1) ∧ (2 < t → 1 < sidePos t) ∧
      (t ≤ 2 → sidePos t ≤ 1) := by
  rcases le_or_gt t 2 with h | h
  · have hv : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e : sidePos t = riseInv (2 * (t - 1) - 1) := by
      rw [← sidePos_one_add hv, show 1 + (t - 1) = t by ring]
    refine ⟨e ▸ (riseInv_mem _).1, ?_, fun h' => absurd h' (by linarith),
      fun _ => e ▸ (riseInv_mem _).2⟩
    rw [e, ← riseInv_neg_one]
    exact ⟨fun h' => by
      linarith [strictMonoOn_riseInv.injOn ⟨by linarith, by linarith⟩ ⟨le_rfl, by norm_num⟩ h'],
      fun h' => by rw [h']; norm_num⟩
  · have e : sidePos t = unshiftPos 1 t := by
      rw [sidePos, if_neg (by linarith), if_neg (by linarith)]
    have h1 : 1 < sidePos t := by
      refine lt_of_le_of_ne (e ▸ (one_le_unshiftPos_iff zero_le_one (by norm_num)).2
        (by linarith)) fun h' => ?_
      have := congrArg (shiftPos 1) (h'.trans e)
      rw [shiftPos_one, shiftPos_unshiftPos zero_le_one (by norm_num)] at this
      linarith
    exact ⟨by linarith, iff_of_false (by linarith) (by linarith), fun _ => h1,
      fun h' => absurd h' (by linarith)⟩

theorem sidePos_injOn : InjOn sidePos (Ici 1) := by
  intro s hs t ht h
  obtain ⟨-, -, s1, s2⟩ := sidePos_mem hs
  obtain ⟨-, -, t1, t2⟩ := sidePos_mem ht
  rcases le_or_gt s 2 with a | a <;> rcases le_or_gt t 2 with b | b
  · have ha : s - 1 ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs, by linarith⟩
    have hb : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht, by linarith⟩
    rw [show s = 1 + (s - 1) by ring, show t = 1 + (t - 1) by ring, sidePos_one_add ha,
      sidePos_one_add hb] at h
    linarith [strictMonoOn_riseInv.injOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ h]
  · linarith [s2 a, t1 b]
  · linarith [t2 b, s1 a]
  · rw [sidePos, if_neg (by linarith), if_neg (by linarith), sidePos, if_neg (by linarith),
      if_neg (by linarith)] at h
    simpa [shiftPos_unshiftPos] using congrArg (shiftPos 1) h

/-- A product structure: there are no tori, and a homeomorphism from `R₊ × [-1, 1]` is the identity
on the top and carries the bottom onto `R₋` and the side onto the annuli.  Unlike in a product
sutured manifold, `R₊` may have closed components. -/
def HasProductStructure : Prop :=
  γ.tori = ∅ ∧ ∃ h : γ.rPlus × HeightInterval ≃ₜ M,
    (∀ x, h (x, ⟨1, by norm_num⟩) = x) ∧ h '' {p | (p.2 : ℝ) = -1} = γ.rMinus ∧
      h '' {p | (p.1 : M) ∈ γ.annuli} = γ.annuli

theorem IsProduct.hasProductStructure (hγ : γ.IsProduct) : γ.HasProductStructure :=
  ⟨hγ.1, hγ.2.2⟩

/-- **A product structure straight on the annuli.**  A sutured manifold with a product structure
has a homeomorphism from `R₊ × [-1, 1]` that is the identity on the top, carries the bottom onto
`R₋` and the side over an edge point to the collar line over it, at height `c` to the point with
rise `c`. -/
theorem HasProductStructure.exists_homeomorph_sides (hγ : γ.HasProductStructure) :
    ∃ e : γ.rPlus × HeightInterval ≃ₜ M,
      (∀ x, e (x, ⟨1, by norm_num⟩) = x) ∧ e '' {p | (p.2 : ℝ) = -1} = γ.rMinus ∧
        ∀ i z (x : γ.rPlus) (τ : HeightInterval), (x : M) = γ.collar i (z, 1) →
          e (x, τ) = γ.collar i (z, riseInv τ) := by
  obtain ⟨-, h, htop, hbot, hside⟩ := hγ
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  -- the top and the sides, parametrised by `R₊`, in the given structure and straight
  let k : γ.rPlus → M := fun x => h (γ.rimPoint x)
  let k₁ : γ.rPlus → M := fun x => γ.collarLift sidePos (γ.rPlusToBoundary x)
  set R : Set M := γ.rPlus ∪ γ.annuli
  have hkR : range k = R := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, rfl⟩
      rcases (γ.rimDist_mem x).2.eq_or_lt with hd | hd
      · refine Or.inl ?_
        have e : γ.rimPoint x = ((γ.rimPoint x).1, ⟨1, by norm_num⟩) := Prod.ext rfl (Subtype.ext
          (show 2 * γ.rimDist x - 1 = 1 by rw [hd]; norm_num))
        show h (γ.rimPoint x) ∈ γ.rPlus
        rw [e, htop]
        exact (γ.rimPoint x).1.2
      · refine Or.inr (hside.subset (mem_image_of_mem h ?_))
        have hlt : γ.edgeDist (γ.rPlusToBoundary x) < 1 := by
          rcases min_lt_iff.1 hd with h' | h'
          · exact absurd h' (lt_irrefl _)
          · exact h'
        obtain ⟨i, z, hz⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
          (hlt.trans (by norm_num))
        show ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) ∈ γ.annuli
        rw [rimDist, min_eq_right hlt.le, hz, collarLift_apply]
        refine mem_iUnion.2 ⟨i, (z, _), ?_, rfl⟩
        have he := γ.edgeDist_nonneg (γ.rPlusToBoundary x)
        rw [← hz, ← shiftPos_one, unshiftPos_shiftPos he (by linarith)]
        exact ⟨by norm_num, le_rfl⟩
    · rcases hq with hq | hq
      · have hd := (γ.rimDist_mem (γ.pushIn (halfHeight ⟨1, by norm_num⟩) ⟨q, hq⟩)).2.antisymm
          (le_of_eq_of_le (show (1 : ℝ) = (halfHeight ⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) by
            show (1 : ℝ) = (1 + 1) / 2
            norm_num) (γ.le_rimDist_pushIn _ _))
        refine ⟨γ.pushIn (halfHeight ⟨1, by norm_num⟩) ⟨q, hq⟩, ?_⟩
        show h (γ.rimPoint (γ.pushIn (halfHeight ⟨1, by norm_num⟩) ⟨q, hq⟩)) = q
        rw [γ.rimPoint_pushIn (hd.trans (by show (1 : ℝ) = (1 + 1) / 2; norm_num)), htop]
      · obtain ⟨⟨x, τ⟩, hx, rfl⟩ := hside.symm.subset hq
        obtain ⟨i, ⟨z, t⟩, ht, hxz⟩ := mem_iUnion.1 hx
        have h1 : t = 1 :=
          le_antisymm ht.2 ((γ.mem_rPlus_iff i (z, t)).1 (hxz ▸ x.2))
        subst h1
        refine ⟨γ.pushIn (halfHeight τ) x, ?_⟩
        show h (γ.rimPoint _) = _
        rw [γ.rimPoint_pushIn]
        rw [γ.rimDist_apply (i := i) (z := z) (t := shiftPos (halfHeight τ) 1) (by
          rw [rPlusToBoundary_pushIn, show γ.rPlusToBoundary x = γ.collarToBoundary i (z, 1) from
            Subtype.ext hxz.symm, collarLift_apply]), shiftPos_one, add_sub_cancel_left]
        exact min_eq_right (halfHeight τ).2.2
  have hk₁val : ∀ {x : γ.rPlus} {i z t}, γ.rPlusToBoundary x = γ.collarToBoundary i (z, t) →
      k₁ x = γ.collar i (z, sidePos t) := fun {x i z t} hx => by
    show ((γ.collarLift sidePos _ : (𝓡∂ 3).boundary M) : M) = _
    rw [hx, collarLift_apply]
    rfl
  have hk₁R : range k₁ = R := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, rfl⟩
      by_cases hy : ∃ i, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary i)
      · obtain ⟨i, ⟨z, t⟩, hx⟩ := hy
        have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (hx ▸ x.2)
        rw [hk₁val hx.symm]
        rcases le_or_gt (sidePos t) 1 with h' | h'
        · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨(sidePos_mem ht).1, h'⟩, rfl⟩)
        · exact Or.inl ((γ.mem_rPlus_iff i _).2 h'.le)
      · push Not at hy
        refine Or.inl ?_
        show ((γ.collarLift sidePos _ : (𝓡∂ 3).boundary M) : M) ∈ _
        rw [γ.collarLift_of_notMem _ hy]
        exact x.2
    · rcases hq with hq | hq
      · refine ⟨γ.pushIn ⟨1, by norm_num⟩ ⟨q, hq⟩, ?_⟩
        show ((γ.collarLift sidePos (γ.collarLift (shiftPos 1) _) : (𝓡∂ 3).boundary M) : M) = q
        rw [collarLift_collarLift, γ.collarLift_eq_self]
        · rfl
        · intro i z t ht
          exact sidePos_shiftPos ((γ.collarToBoundary_mem_rPlus_iff i z t).1 (ht ▸ hq))
      · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hq
        have hr := abs_le.1 (Profile.abs_rise_le t)
        have hmem : γ.collar i (z, (Profile.rise t + 3) / 2) ∈ γ.rPlus :=
          (γ.mem_rPlus_iff i _).2 (show (1 : ℝ) ≤ (Profile.rise t + 3) / 2 by linarith)
        refine ⟨⟨_, hmem⟩, ?_⟩
        rw [hk₁val (x := ⟨_, hmem⟩) (i := i) (z := z) (t := (Profile.rise t + 3) / 2)
          (Subtype.ext rfl), show (Profile.rise t + 3) / 2 = 1 + (Profile.rise t + 1) / 2 by ring,
          sidePos_one_add ⟨by linarith, by linarith⟩,
          show 2 * ((Profile.rise t + 1) / 2) - 1 = Profile.rise t by ring, riseInv_rise ht]
  have hkc : Continuous k := h.continuous.comp γ.continuous_rimPoint
  have hk₁c : Continuous k₁ := continuous_subtype_val.comp
    ((γ.continuous_collarLift (Y := Unit) (G := fun _ => sidePos)
      (continuous_sidePos.comp continuous_snd) (K := 7) fun _ _ h => sidePos_of_le h).comp
      ((continuous_const (y := ())).prodMk γ.continuous_rPlusToBoundary))
  have hki : Injective k := h.injective.comp γ.rimPoint_injective
  have hk₁i : Injective k₁ := fun x y hxy => by
    have hxy' : γ.collarLift sidePos (γ.rPlusToBoundary x) =
        γ.collarLift sidePos (γ.rPlusToBoundary y) := Subtype.ext hxy
    by_cases hx : ∃ i, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary i) <;>
      by_cases hy : ∃ i, γ.rPlusToBoundary y ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, s⟩, hs⟩ := hx
      obtain ⟨j, ⟨z', t⟩, ht⟩ := hy
      rw [← hs, ← ht, collarLift_apply, collarLift_apply] at hxy'
      obtain ⟨rfl, hp⟩ := γ.eq_of_collarToBoundary_eq hxy'
      obtain ⟨rfl, hp⟩ := Prod.ext_iff.1 hp
      obtain rfl := sidePos_injOn ((γ.collarToBoundary_mem_rPlus_iff i z s).1 (hs ▸ x.2))
        ((γ.collarToBoundary_mem_rPlus_iff i z t).1 (ht ▸ y.2)) hp
      exact Subtype.ext (congrArg Subtype.val (hs.symm.trans ht) :)
    · obtain ⟨i, ⟨z, s⟩, hs⟩ := hx
      push Not at hy
      rw [← hs, collarLift_apply, γ.collarLift_of_notMem _ hy] at hxy'
      exact absurd ⟨_, hxy'⟩ (hy i)
    · obtain ⟨j, ⟨z', t⟩, ht⟩ := hy
      push Not at hx
      rw [← ht, collarLift_apply, γ.collarLift_of_notMem _ hx] at hxy'
      exact absurd ⟨_, hxy'.symm⟩ (hx j)
    · push Not at hx hy
      rw [γ.collarLift_of_notMem _ hx, γ.collarLift_of_notMem _ hy] at hxy'
      exact Subtype.ext (congrArg Subtype.val hxy' :)
  -- the motion between them
  choose g hg using fun x => (hkR.symm ▸ hk₁R ▸ mem_range_self x : k₁ x ∈ range k)
  have hgc : Continuous g := (hkc.isClosedEmbedding hki).isEmbedding.continuous_iff.2
    (hk₁c.congr fun x => (hg x).symm)
  have hgb : Bijective g := ⟨fun x y hxy => hk₁i (by rw [← hg x, ← hg y, hxy]), fun y => by
    obtain ⟨x, hx⟩ : k y ∈ range k₁ := hk₁R.symm ▸ hkR ▸ mem_range_self y
    exact ⟨x, hki ((hg x).trans hx)⟩⟩
  let g' : γ.rPlus ≃ₜ γ.rPlus :=
    (show Continuous (Equiv.ofBijective g hgb) from hgc).homeoOfEquivCompactToT2
  have hk0 : ∀ y, γ.rimDist y = 0 ↔ k y ∈ γ.rMinus := fun y => by
    rw [← hbot]
    show _ ↔ h (γ.rimPoint y) ∈ h '' _
    rw [h.injective.mem_set_image]
    show _ ↔ 2 * γ.rimDist y - 1 = -1
    constructor <;> intro h <;> linarith
  have hk₁0 : ∀ y, γ.rimDist y = 0 ↔ k₁ y ∈ γ.rMinus := fun y => by
    refine ⟨fun h0 => ?_, fun hm => ?_⟩
    · obtain ⟨i, z, hz⟩ := γ.exists_edge_of_rimDist_eq_zero h0
      rw [hk₁val (i := i) (z := z) (t := 1) (Subtype.ext hz), γ.mem_rMinus_iff]
      exact ((sidePos_mem le_rfl).2.1.2 rfl).le
    · by_cases hy : ∃ i, γ.rPlusToBoundary y ∈ range (γ.collarToBoundary i)
      · obtain ⟨i, ⟨z, t⟩, hz⟩ := hy
        have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (hz ▸ y.2)
        rw [hk₁val hz.symm, γ.mem_rMinus_iff] at hm
        rw [γ.rimDist_apply hz.symm,
          (sidePos_mem ht).2.1.1 (le_antisymm hm (sidePos_mem ht).1)]
        norm_num
      · push Not at hy
        have : k₁ y = y := congrArg Subtype.val (γ.collarLift_of_notMem sidePos hy)
        rw [this] at hm
        exact absurd hm (disjoint_left.1 γ.disjoint_rPlus_rMinus y.2)
  obtain ⟨G, hG, hGb⟩ := γ.exists_homeomorph_of_rimMotion g' fun x => by
    rw [hk0, hk₁0 x, ← hg x]
    rfl
  have hek : ∀ x, (G.trans h) (γ.rimPoint x) = k₁ x := fun x => by
    rw [Homeomorph.trans_apply, hG]
    exact hg x
  refine ⟨G.trans h, fun x => ?_, ?_, fun i z x τ hx => ?_⟩
  · set one : HeightInterval := ⟨1, by norm_num⟩
    have hh : (halfHeight one : ℝ) = 1 := by
      show ((1 : ℝ) + 1) / 2 = 1
      norm_num
    have hd : γ.rimDist (γ.pushIn (halfHeight one) x) = halfHeight one :=
      le_antisymm ((γ.rimDist_mem _).2.trans hh.ge) (γ.le_rimDist_pushIn _ _)
    have := hek (γ.pushIn (halfHeight one) x)
    rw [γ.rimPoint_pushIn hd] at this
    rw [this]
    show ((γ.collarLift sidePos (γ.collarLift (shiftPos _) _) : (𝓡∂ 3).boundary M) : M) = x
    rw [hh, collarLift_collarLift, γ.collarLift_eq_self fun j z' t ht =>
      sidePos_shiftPos ((γ.collarToBoundary_mem_rPlus_iff j z' t).1 (ht ▸ x.2))]
    rfl
  · rw [← hbot]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨G p, (hGb p).2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨G.symm p, ?_, by simp⟩
      show ((G.symm p).2 : ℝ) = -1
      rw [← hGb, G.apply_symm_apply]
      exact hp
  · set x' := γ.pushIn (halfHeight τ) x
    have hb : γ.rPlusToBoundary x' =
        γ.collarToBoundary i (z, 1 + (halfHeight τ : ℝ)) := by
      rw [rPlusToBoundary_pushIn, show γ.rPlusToBoundary x = γ.collarToBoundary i (z, 1) from
        Subtype.ext hx, collarLift_apply, shiftPos_one]
    have hd : γ.rimDist x' = halfHeight τ := by
      rw [γ.rimDist_apply hb, add_sub_cancel_left]
      exact min_eq_right (halfHeight τ).2.2
    have := hek x'
    rw [γ.rimPoint_pushIn hd, hk₁val hb, sidePos_one_add (halfHeight τ).2] at this
    rw [this]
    congr 3
    show 2 * (((τ : ℝ) + 1) / 2) - 1 = _
    ring

end SuturedManifold

end Sutured
