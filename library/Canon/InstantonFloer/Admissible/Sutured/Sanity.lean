/-
Tests for the curves in the closures of sutured manifolds.
-/
import Mathlib.Tactic
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.Manifold.Astroid
import Canon.Sutured.Closure.Sanity
import Canon.Sutured.Models.ClosureLoops

/-!
# Tests for the curves in closures

In the closure of the ball on `S¹ × T²` a circle over a point off the disc is a standard curve,
two of them are transverse but not odd, three are odd but not standard, and a circle over a point
of the disc is odd but leaves the product piece.  The meridian in the surface is not transverse.
A connected transverse curve is a circle, and a circle with cusps is no curve.
-/

noncomputable section

namespace InstantonFloer.Admissible.SuturedSanity

open scoped Manifold ContDiff
open Set Topology Module Manifold Sutured.Test

attribute [local instance] finrank_real_complex_fact'

/-- The point `(exp π, exp t)` of the torus. -/
def torusPoint (t : ℝ) : DiscComplement torusPlane :=
  torusMeridian (Circle.exp t)

theorem torusPoint_injOn {s t : ℝ} (hs : |s| < 2) (ht : |t| < 2)
    (h : (torusPoint s : TorusOverHalfSpace) = torusPoint t) : s = t :=
  exp_injOn_abs_lt hs ht (congrArg Prod.snd (TorusOverHalfSpace.ofProd.injective h))

theorem torus_surface : torusClosure.surface =
    {y : CircleTimes TorusOverHalfSpace | (circleTimesCoord y).1 = Circle.exp Real.pi} :=
  surface_ballClosure isOpenEmbedding_torusPlane contMDiff_torusPlane
    Surface.isOfType_torusOverHalfSpace isPlanarAt_torusOverHalfSpace _
    exists_torusOrientation_ball.choose_spec

theorem torus_dual : torusClosure.dual = ballDual := rfl

/-- The loops over different points of the torus make a transverse curve. -/
theorem isTransverseCurve_loops {n : ℕ} (p : Fin n → TorusOverHalfSpace)
    (hp : Function.Injective p) :
    IsTransverseCurve (𝓡∂ 3) torusClosure.dual (⋃ k, range (productLoop (p k))) := by
  refine ⟨n, fun k => productLoop (p k), fun k => isEmbedding_productLoop _,
    fun k l h => disjoint_productLoop (hp.ne h), rfl, fun k t => ?_⟩
  refine ⟨mfderiv_productLoop_ne_zero _ t, fun _ h => ?_⟩
  have h1 := angularForm_productLoop (p k) t
  rw [torus_dual] at h
  exact inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (h1.symm.trans h)

theorem loops_inter_surface {n : ℕ} (p : Fin n → TorusOverHalfSpace) :
    (⋃ k, range (productLoop (p k))) ∩ torusClosure.surface =
      range fun k => circleTimesMk (Circle.exp Real.pi, p k) := by
  rw [torus_surface, iUnion_inter, range_eq_iUnion]
  exact iUnion_congr fun k => productLoop_inter_level (p k)

theorem ncard_loops_inter_surface {n : ℕ} (p : Fin n → TorusOverHalfSpace)
    (hp : Function.Injective p) :
    ((⋃ k, range (productLoop (p k))) ∩ torusClosure.surface).ncard = n := by
  rw [loops_inter_surface, ncard_range_of_injective
    fun k l h => hp (congrArg Prod.snd (circleTimesMk_injective h)), Nat.card_fin]

/-- The circle over the point `(exp π, 1)`. -/
def crossingCircle : Set (CircleTimes TorusOverHalfSpace) :=
  range (productLoop (torusPoint 0 : TorusOverHalfSpace))

theorem crossingCircle_eq :
    crossingCircle = ⋃ k : Fin 1, range (productLoop ((fun _ : Fin 1 => (torusPoint 0 :
      TorusOverHalfSpace)) k)) :=
  (iUnion_const (ι := Fin 1) _).symm

/-- The loop over a point off the disc is the image of its segment. -/
theorem range_productLoop_eq_image (s : DiscComplement torusPlane) :
    range (productLoop (s : TorusOverHalfSpace)) = torusClosure.inclT '' {p | p.2 = s} := by
  apply subset_antisymm
  · intro y hy
    obtain ⟨⟨t, u⟩, rfl⟩ := range_productLoop_subset_sideInclusion s hy
    have h2 : (circleTimesCoord (sideInclusion torusPlane (t, u))).2 =
        (s : TorusOverHalfSpace) := by
      rw [range_productLoop] at hy
      exact hy
    exact ⟨(t, u), Subtype.ext (by simpa [sideInclusion] using h2), rfl⟩
  · rintro _ ⟨⟨t, u⟩, rfl, rfl⟩
    exact ⟨Circle.exp (Real.pi * (t : ℝ)), rfl⟩

/-- The two ends of a segment are identified. -/
theorem inclT_ends (s : DiscComplement torusPlane) :
    torusClosure.inclT (⟨1, by norm_num⟩, s) = torusClosure.inclT (⟨-1, by norm_num⟩, s) := by
  show circleTimesMk (Circle.exp (Real.pi * (1 : ℝ)), (s : TorusOverHalfSpace)) =
    circleTimesMk (Circle.exp (Real.pi * (-1 : ℝ)), (s : TorusOverHalfSpace))
  rw [exp_pi_mul_eq_exp_pi (one_pow 2), exp_pi_mul_eq_exp_pi (neg_one_sq)]

/-- The point `(exp π, 1)` is off the boundary of the auxiliary surface. -/
theorem torusPoint_zero_notMem :
    (torusPoint 0 : torusClosure.T) ∉ TopManifold.boundary 2 torusClosure.T := fun hmem => by
  rw [torusClosure.boundary_eq] at hmem
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 hmem
  exact meridian_notMem_range (Circle.exp 0) ⟨z, congrArg Subtype.val hz⟩

/-- The circle over a point off the disc is a standard curve of the closure on `S¹ × T²`. -/
theorem isStandardCurve_crossingCircle : IsStandardCurve torusClosure crossingCircle := by
  refine ⟨?_, torusPoint 0, torusPoint_zero_notMem, inclT_ends _, range_productLoop_eq_image _⟩
  rw [crossingCircle_eq]
  exact isTransverseCurve_loops _ (Function.injective_of_subsingleton _)

/-- So it may be used for the closure. -/
theorem isOddCurve_crossingCircle : IsOddCurve torusClosure crossingCircle :=
  isStandardCurve_crossingCircle.isOddCurve

theorem injective_two : Function.Injective fun k : Fin 2 => (torusPoint k : TorusOverHalfSpace) :=
  fun k l h => by
    have := torusPoint_injOn (s := (k : ℕ)) (t := (l : ℕ)) (by fin_cases k <;> norm_num)
      (by fin_cases l <;> norm_num) h
    exact Fin.ext (by exact_mod_cast this)

/-- Two circles are transverse, meet the surface twice and are not odd. -/
theorem not_isOddCurve_two :
    IsTransverseCurve (𝓡∂ 3) torusClosure.dual
        (⋃ k : Fin 2, range (productLoop (torusPoint k : TorusOverHalfSpace))) ∧
      ¬ IsOddCurve torusClosure
        (⋃ k : Fin 2, range (productLoop (torusPoint k : TorusOverHalfSpace))) ∧
      ¬ IsStandardCurve torusClosure
        (⋃ k : Fin 2, range (productLoop (torusPoint k : TorusOverHalfSpace))) := by
  refine ⟨isTransverseCurve_loops _ injective_two, fun h => ?_, fun h => ?_⟩
  · exact absurd (ncard_loops_inter_surface _ injective_two ▸ h.2) (by decide)
  · exact absurd (ncard_loops_inter_surface _ injective_two ▸ h.isOddCurve.2) (by decide)

theorem injective_three :
    Function.Injective fun k : Fin 3 => (torusPoint ((k : ℕ) - 1 : ℝ) : TorusOverHalfSpace) :=
  fun k l h => by
    have := torusPoint_injOn (s := ((k : ℕ) : ℝ) - 1) (t := ((l : ℕ) : ℝ) - 1)
      (by fin_cases k <;> norm_num) (by fin_cases l <;> norm_num) h
    exact Fin.ext (by exact_mod_cast (sub_left_inj.1 this))

/-- Three circles are odd and not standard. -/
theorem isOddCurve_three :
    IsOddCurve torusClosure
        (⋃ k : Fin 3, range (productLoop (torusPoint ((k : ℕ) - 1 : ℝ) : TorusOverHalfSpace))) ∧
      ¬ IsStandardCurve torusClosure
        (⋃ k : Fin 3, range (productLoop (torusPoint ((k : ℕ) - 1 : ℝ) : TorusOverHalfSpace))) := by
  refine ⟨⟨isTransverseCurve_loops _ injective_three, ?_⟩, fun h => ?_⟩
  · rw [ncard_loops_inter_surface _ injective_three]; decide
  · obtain ⟨t₀, e⟩ := h.exists_inter_surface
    have h1 := ncard_loops_inter_surface _ injective_three
    rw [e, ncard_singleton] at h1
    norm_num at h1

/-- The circle over the centre of the disc is odd, and not standard: it runs through the ball. -/
theorem isOddCurve_centre :
    IsOddCurve torusClosure (range (productLoop (torusPlane 0))) ∧
      ¬ IsStandardCurve torusClosure (range (productLoop (torusPlane 0))) := by
  have e : range (productLoop (torusPlane 0)) =
      ⋃ k : Fin 1, range (productLoop ((fun _ : Fin 1 => torusPlane 0) k)) :=
    (iUnion_const (ι := Fin 1) _).symm
  refine ⟨?_, fun h => ?_⟩
  · rw [e]
    exact ⟨isTransverseCurve_loops _ (Function.injective_of_subsingleton _), by
      rw [ncard_loops_inter_surface _ (Function.injective_of_subsingleton _)]; exact odd_one⟩
  · obtain ⟨-, t₀, -, -, e⟩ := h
    obtain ⟨⟨t, y⟩, -, hy⟩ := e.le (mem_range_self (f := productLoop (torusPlane 0)) 1)
    exact mem_discComplement.1 y.2 0 (by simp)
      (congrArg Prod.snd (circleTimesMk_injective hy)).symm

/-- Some closure of the ball has a curve with one crossing that is odd and transverse but not
standard. -/
theorem exists_odd_nonstandard :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : Sutured.SuturedManifold o) (C : γ.Closure oZ) (w : Set Z),
      (w ∩ C.surface).ncard = 1 ∧ IsOddCurve C w ∧ IsTransverseCurve (𝓡∂ 3) C.dual w ∧
        ¬ IsStandardCurve C w := by
  refine ⟨ClosedBall 3, CircleTimes TorusOverHalfSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, _, ballSutured, torusClosure,
    range (productLoop (torusPlane 0)), ?_, isOddCurve_centre.1, isOddCurve_centre.1.1,
    isOddCurve_centre.2⟩
  rw [torus_surface, productLoop_inter_level, ncard_singleton]

/-- Some closure of the ball has a transverse curve in the product piece with one crossing, the
image of the segment over a point of the boundary, which is not standard. -/
theorem exists_rim_nonstandard :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : Sutured.SuturedManifold o) (C : γ.Closure oZ) (t₀ : C.T),
      IsTransverseCurve (𝓡∂ 3) C.dual (C.inclT '' {p | p.2 = t₀}) ∧
        (C.inclT '' {p | p.2 = t₀} ∩ C.surface).ncard = 1 ∧
        C.inclT (⟨1, by norm_num⟩, t₀) = C.inclT (⟨-1, by norm_num⟩, t₀) ∧
        C.inclT '' {p | p.2 = t₀} ⊆ range C.inclT ∧
        ¬ IsStandardCurve C (C.inclT '' {p | p.2 = t₀}) := by
  let s : DiscComplement torusPlane := discRim isOpenEmbedding_torusPlane 1
  have e : torusClosure.inclT '' {p | p.2 = s} =
      ⋃ k : Fin 1, range (productLoop ((fun _ : Fin 1 => (s : TorusOverHalfSpace)) k)) :=
    (range_productLoop_eq_image s).symm.trans (iUnion_const (ι := Fin 1) _).symm
  refine ⟨ClosedBall 3, CircleTimes TorusOverHalfSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, _, ballSutured, torusClosure, s, ?_, ?_, inclT_ends s,
    image_subset_range _ _, ?_⟩
  · rw [e]; exact isTransverseCurve_loops _ (Function.injective_of_subsingleton _)
  · rw [e]; exact ncard_loops_inter_surface _ (Function.injective_of_subsingleton _)
  · rintro ⟨-, t₁, ht₁, -, h⟩
    obtain ⟨⟨t, u⟩, rfl, hy⟩ := h.le ⟨(⟨0, by norm_num⟩, s), rfl, rfl⟩
    refine ht₁ ?_
    rw [show u = s from Subtype.ext (congrArg Prod.snd (circleTimesMk_injective hy))]
    rw [torusClosure.boundary_eq]
    exact mem_iUnion.2 ⟨(0 : Fin 1), 1, rfl⟩

/-- No circles make a transverse curve, which is neither odd nor standard. -/
theorem not_isOddCurve_empty :
    IsTransverseCurve (𝓡∂ 3) torusClosure.dual (∅ : Set (CircleTimes TorusOverHalfSpace)) ∧
      ¬ IsOddCurve torusClosure ∅ ∧ ¬ IsStandardCurve torusClosure ∅ := by
  refine ⟨⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, by simp, fun k => k.elim0⟩,
    fun h => ?_, fun h => ?_⟩
  · simpa using h.2
  · simpa using h.isOddCurve.2

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]

/-- A non-empty set in the fibre over `1` is not transverse to it. -/
theorem not_isTransverseCurve_in_fibre {θ : Y → ℂ} (hθ : MDifferentiable I 𝓘(ℝ, ℂ) θ) {w : Set Y}
    (hw : w.Nonempty) (h1 : ∀ y ∈ w, θ y = 1) : ¬ IsTransverseCurve I θ w := by
  rintro ⟨n, c, -, -, rfl, hv⟩
  obtain ⟨y, hy⟩ := hw
  obtain ⟨k, -⟩ := mem_iUnion.1 hy
  have hmem : ∀ r : ℝ, θ (c k (Circle.exp r)) = 1 := fun r =>
    h1 _ (mem_iUnion.2 ⟨k, mem_range_self _⟩)
  have hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun r : ℝ => c k (Circle.exp r) :=
    (c k).contMDiff.comp contMDiff_circleExp
  refine (hv k 0).2 (hmem 0) ?_
  have h := DFunLike.congr_fun
    (mfderiv_comp (0 : ℝ) (hθ _) (hg.mdifferentiableAt (by simp))) (1 : ℝ)
  have hc : (θ ∘ fun r : ℝ => c k (Circle.exp r)) = fun _ => (1 : ℂ) := funext hmem
  rw [hc, mfderiv_const] at h
  have h0 : mvfderiv I θ (c k (Circle.exp 0))
      (mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => c k (Circle.exp r)) 0 (1 : ℝ)) = 0 := h.symm
  rw [angularForm_apply, h0]
  simp

/-- A transverse curve is compact, and if connected it is a circle. -/
theorem transverseCurve_circle [T2Space Y] {θ : Y → ℂ} {w : Set Y} (h : IsTransverseCurve I θ w) :
    IsCompact w ∧ (IsConnected w → Nonempty (Circle ≃ₜ w)) := by
  obtain ⟨n, c, he, hd, rfl, -⟩ := h
  refine ⟨isCompact_iUnion fun k => isCompact_range (c k).contMDiff.continuous, fun hw => ?_⟩
  obtain ⟨y, hy⟩ := hw.nonempty
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  have hcl : ∀ l, IsClosed (range (c l)) := fun l =>
    (isCompact_range (c l).contMDiff.continuous).isClosed
  have hsub : (⋃ l, range (c l)) ⊆ range (c k) := by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 hw.isPreconnected (range (c k))
      (⋃ l : {l // l ≠ k}, range (c l)) (hcl k) (isClosed_iUnion_of_finite fun l => hcl l) ?_ ?_
        |>.resolve_right fun hr => ?_
    · refine iUnion_subset fun l => ?_
      rcases eq_or_ne l k with rfl | hl
      · exact subset_union_left
      · exact (subset_iUnion (fun l : {l // l ≠ k} => range (c l)) ⟨l, hl⟩).trans subset_union_right
    · refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨-, hk', hl'⟩ := hz
      obtain ⟨l, hl⟩ := mem_iUnion.1 hl'
      exact disjoint_left.1 (hd l.2) hl hk'
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hr (mem_iUnion.2 ⟨k, hk⟩))
      exact disjoint_left.1 (hd l.2) hl hk
  exact ⟨(he k).toHomeomorph.trans
    (Homeomorph.setCongr (subset_antisymm (subset_iUnion (fun l => range (c l)) k) hsub))⟩

end General

/-- The meridian in the surface of the closure is not transverse to it. -/
theorem not_isTransverseCurve_meridian :
    ¬ IsTransverseCurve (𝓡∂ 3) torusClosure.dual
      (range fun z : Circle => circleTimesMk (Circle.exp Real.pi,
        (TorusOverHalfSpace.ofProd (Circle.exp Real.pi, z) : TorusOverHalfSpace))) := by
  refine not_isTransverseCurve_in_fibre (torusClosure.contMDiff_dual.mdifferentiable (by simp))
    (range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact (torusClosure.dual_eq_one _).2 (by
    show _ ∈ torusClosure.surface
    rw [torus_surface]
    simp)

/-- One point is no curve. -/
theorem not_isTransverseCurve_point (y : CircleTimes TorusOverHalfSpace) :
    ¬ IsTransverseCurve (𝓡∂ 3) torusClosure.dual {y} := fun h => by
  obtain ⟨f⟩ := (transverseCurve_circle h).2 isConnected_singleton
  exact absurd (f.injective (Subsingleton.elim (f 1) (f (Circle.exp Real.pi))))
    (fun e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((Circle.exp_zero).trans e)
      have : (0 : ℝ) = Real.pi * (1 + 2 * m) := by rw [hm]; ring
      have h2 : (1 + 2 * m : ℤ) = 0 := by
        exact_mod_cast (mul_eq_zero.1 this.symm).resolve_left Real.pi_ne_zero
      omega)

/-- A curve with cusps is no closed curve: the astroid is transverse to no fibre. -/
theorem not_isTransverseCurve_astroid (θ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    ¬ IsTransverseCurve (𝓡 3) θ (range astroid) := fun ⟨_, _, _, _, hw, h⟩ =>
  let ⟨k, t, e⟩ := exists_mfderiv_eq_zero_of_range_astroid hw
  (h k t).1 e

end InstantonFloer.Admissible.SuturedSanity

end
