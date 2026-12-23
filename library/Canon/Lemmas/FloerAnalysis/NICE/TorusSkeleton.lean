/-
Maps of the two-sphere into the skeleta of a torus.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The second homotopy set of the skeleta of a torus

The `d`-skeleton of the torus `(S¹)ⁿ`, with the cells of the circle at the point one, consists of
the tuples with at most `d` coordinates different from one.  A map of the two-sphere into it lifts
to `ℝⁿ`; the cone over the lift, perturbed to a smooth map in general position, stays away from
the tuples with more than `d` coordinates minus one when `3 ≤ d`, and these tuples are all one has
to remove from the torus for it to retract onto the skeleton.  So the map is null-homotopic.

The sphere is the unit sphere of `ℂ × ℝ` for the maximum norm, the boundary of the cylinder.

## Main definitions

* `FloerAnalysis.torusSkeleton n d`: the tuples with at most `d` coordinates other than one.

## Main results

* `FloerAnalysis.exists_sphere_lift`: maps of the sphere to the circle have real lifts.
* `FloerAnalysis.exists_retraction_torusSkeleton`: the retraction.
* `FloerAnalysis.nullhomotopic_torusSkeleton`: the maps of the sphere are null-homotopic when
  `3 ≤ d` or `n ≤ d`.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- The `d`-skeleton of the torus `(S¹)ⁿ`: the tuples with at most `d` coordinates other than
one. -/
def torusSkeleton (n d : ℕ) : Set (Fin n → Circle) :=
  {a | {i | a i ≠ 1}.ncard ≤ d}

/-! ### The sphere as a disc with its boundary collapsed -/

/-- The plane onto the boundary of the cylinder: the disc of radius `1 / 3` to the top, the ring
up to radius `2 / 3` to the side and the rest to the bottom, the points of modulus at least one
to its centre. -/
private def collapse (z : ℂ) : ℂ × ℝ :=
  (((max 0 (min 1 (3 - 3 * ‖z‖)) / max ‖z‖ (1 / 3) : ℝ) : ℂ) * z,
    max (-1) (min 1 (3 - 6 * ‖z‖)))

private theorem continuous_collapse : Continuous collapse := by
  unfold collapse
  fun_prop (disch := intro z; positivity)

private theorem norm_collapse (z : ℂ) : ‖collapse z‖ = 1 := by
  have h0 := norm_nonneg z
  have hm : (0 : ℝ) < max ‖z‖ (1 / 3) := by positivity
  have hnn : 0 ≤ max 0 (min 1 (3 - 3 * ‖z‖)) / max ‖z‖ (1 / 3) := by positivity
  rw [collapse, Prod.norm_mk, norm_mul, Complex.norm_of_nonneg hnn, Real.norm_eq_abs]
  rcases le_total ‖z‖ (1 / 3) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith : (1 : ℝ) ≤ 3 - 3 * ‖z‖),
      max_eq_right zero_le_one,
      min_eq_left (by linarith : (1 : ℝ) ≤ 3 - 6 * ‖z‖), max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
      abs_one]
    exact max_eq_right (by rw [div_mul_eq_mul_div, div_le_one (by norm_num)]; linarith)
  rw [max_eq_left h, div_mul_eq_mul_div,
    mul_div_assoc, div_self (by linarith : ‖z‖ ≠ 0), mul_one]
  rcases le_total ‖z‖ (2 / 3) with h' | h'
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3 - 3 * ‖z‖), max_eq_right zero_le_one,
      min_eq_right (by linarith : 3 - 6 * ‖z‖ ≤ 1),
      max_eq_right (by linarith : (-1 : ℝ) ≤ 3 - 6 * ‖z‖)]
    exact max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [min_eq_right (by linarith : 3 - 6 * ‖z‖ ≤ 1),
      max_eq_left (by linarith : 3 - 6 * ‖z‖ ≤ (-1 : ℝ)), abs_neg, abs_one]
    exact max_eq_right (max_le zero_le_one (min_le_left _ _))

private theorem collapse_of_one_le {z : ℂ} (h : 1 ≤ ‖z‖) : collapse z = (0, -1) := by
  rw [collapse, min_eq_right (by linarith : 3 - 3 * ‖z‖ ≤ 1),
    max_eq_left (by linarith : 3 - 3 * ‖z‖ ≤ (0 : ℝ)),
    min_eq_right (by linarith : 3 - 6 * ‖z‖ ≤ 1),
    max_eq_left (by linarith : 3 - 6 * ‖z‖ ≤ (-1 : ℝ))]
  simp

private theorem collapse_eq {z z' : ℂ} (h : collapse z = collapse z') (hne : z ≠ z') :
    1 ≤ ‖z‖ ∧ 1 ≤ ‖z'‖ := by
  have h₁ := congrArg (fun q => ‖q.1‖) h
  have h₂ := congrArg Prod.snd h
  have h₃ := congrArg Prod.fst h
  have hc : ∀ u : ℂ, 0 ≤ max 0 (min 1 (3 - 3 * ‖u‖)) / max ‖u‖ (1 / 3) := fun u => by positivity
  simp only [collapse, norm_mul, Complex.norm_of_nonneg (hc _)] at h₁ h₂ h₃
  have key : ‖z‖ = ‖z'‖ → 1 ≤ ‖z‖ := fun he => by
    by_contra hlt
    rw [he] at h₃
    refine hne (mul_left_cancel₀ ?_ h₃)
    simp only [ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, not_or]
    exact ⟨ne_of_gt (lt_max_of_lt_right (lt_min one_pos (by linarith))),
      ne_of_gt (lt_max_of_lt_right (by norm_num))⟩
  have hlow : ∀ u v : ℂ, ‖u‖ ≤ 1 / 3 → max (-1) (min 1 (3 - 6 * ‖u‖)) =
      max (-1) (min 1 (3 - 6 * ‖v‖)) → ‖v‖ ≤ 1 / 3 := fun u v hu he => by
    rw [min_eq_left (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at he
    by_contra hv
    linarith [max_lt (by norm_num : (-1 : ℝ) < 1)
      ((min_le_right (1 : ℝ) (3 - 6 * ‖v‖)).trans_lt (by linarith : 3 - 6 * ‖v‖ < 1))]
  by_cases hz : ‖z‖ ≤ 1 / 3
  · have hz' := hlow z z' hz h₂
    rw [max_eq_right hz, max_eq_right hz', min_eq_left (by linarith : 1 ≤ 3 - 3 * ‖z‖),
      min_eq_left (by linarith : 1 ≤ 3 - 3 * ‖z'‖)] at h₃
    exact absurd (mul_left_cancel₀ (by norm_num) h₃) hne
  have hz' : ¬‖z'‖ ≤ 1 / 3 := fun hz' => hz (hlow z' z hz' h₂.symm)
  push Not at hz hz'
  rw [min_eq_right (by linarith : 3 - 6 * ‖z‖ ≤ 1),
    min_eq_right (by linarith : 3 - 6 * ‖z'‖ ≤ 1)] at h₂
  by_cases hm : ‖z‖ < 2 / 3
  · rw [max_eq_right (by linarith)] at h₂
    rcases max_cases (-1) (3 - 6 * ‖z'‖) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h₂
    · linarith
    · linarith [key (by linarith)]
  push Not at hm
  rw [max_eq_left (by linarith)] at h₂
  have hm' : 2 / 3 ≤ ‖z'‖ := by linarith [le_max_right (-1 : ℝ) (3 - 6 * ‖z'‖)]
  rw [max_eq_left hz.le, max_eq_left hz'.le, min_eq_right (by linarith),
    min_eq_right (by linarith), div_mul_cancel₀ _ (by linarith), div_mul_cancel₀ _ (by linarith)]
    at h₁
  rcases max_cases 0 (3 - 3 * ‖z‖) with ⟨he, hl⟩ | ⟨he, hl⟩ <;> rw [he] at h₁ <;>
    rcases max_cases 0 (3 - 3 * ‖z'‖) with ⟨he', hl'⟩ | ⟨he', hl'⟩ <;> rw [he'] at h₁
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨key (by linarith), (key (by linarith)).trans (by linarith)⟩

private theorem exists_collapse {q : ℂ × ℝ} (hq : ‖q‖ = 1) :
    ∃ z ∈ closedBall (0 : ℂ) 1, collapse z = q := by
  obtain ⟨w, h⟩ := q
  have hw : ‖w‖ ≤ 1 := hq ▸ norm_fst_le (w, h)
  have hh : |h| ≤ 1 := hq ▸ norm_snd_le (w, h)
  have hmax : max ‖w‖ |h| = 1 := hq
  rw [abs_le] at hh
  rcases eq_or_lt_of_le hh.2 with rfl | htop
  · refine ⟨((1 / 3 : ℝ) : ℂ) * w, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg w]
    have hn : ‖((1 / 3 : ℝ) : ℂ) * w‖ ≤ 1 / 3 := by
      rw [norm_mul, Complex.norm_of_nonneg (by norm_num)]; linarith
    rw [collapse, max_eq_right hn, min_eq_left (by linarith), max_eq_right zero_le_one,
      min_eq_left (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    push_cast
    simp
  rcases eq_or_lt_of_le hh.1 with rfl | hbot
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨1, by simp, collapse_of_one_le (by simp)⟩
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    refine ⟨(((3 - ‖w‖) / 3 / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul,
        Complex.norm_of_nonneg (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
      linarith
    have hn : ‖(((3 - ‖w‖) / 3 / ‖w‖ : ℝ) : ℂ) * w‖ = (3 - ‖w‖) / 3 := by
      rw [norm_mul, Complex.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    rw [collapse, hn, max_eq_left (by linarith : 1 / 3 ≤ (3 - ‖w‖) / 3),
      min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith), max_eq_left (by linarith)]
    refine Prod.ext ?_ rfl
    rw [← mul_assoc, ← Complex.ofReal_mul,
      div_mul_div_cancel₀ (by linarith : (3 - ‖w‖) / 3 ≠ 0),
      show (3 - 3 * ((3 - ‖w‖) / 3)) = ‖w‖ by ring, div_self hpos.ne']
    simp
  have hw1 : ‖w‖ = 1 := by
    rcases max_cases ‖w‖ |h| with ⟨he, -⟩ | ⟨he, -⟩
    · exact he ▸ hmax
    · have : |h| < 1 := abs_lt.2 ⟨hbot, htop⟩
      linarith [he ▸ hmax]
  refine ⟨(((3 - h) / 6 : ℝ) : ℂ) * w, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (by linarith), hw1]
    linarith
  have hn : ‖(((3 - h) / 6 : ℝ) : ℂ) * w‖ = (3 - h) / 6 := by
    rw [norm_mul, Complex.norm_of_nonneg (by linarith), hw1, mul_one]
  rw [collapse, hn, max_eq_left (by linarith : 1 / 3 ≤ (3 - h) / 6),
    min_eq_left (by linarith), max_eq_right zero_le_one,
    min_eq_right (by linarith), max_eq_right (by linarith), ← mul_assoc, ← Complex.ofReal_mul,
    one_div, inv_mul_cancel₀ (by linarith : (3 - h) / 6 ≠ 0)]
  refine Prod.ext (by simp) ?_
  show 3 - 6 * ((3 - h) / 6) = h
  ring

/-- A map of the two-sphere to the circle has a continuous real lift. -/
theorem exists_sphere_lift (f : C(sphere (0 : ℂ × ℝ) 1, Circle)) :
    ∃ F : C(sphere (0 : ℂ × ℝ) 1, ℝ), ∀ x, Circle.exp (F x) = f x := by
  have hmem : ∀ z, collapse z ∈ sphere (0 : ℂ × ℝ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (norm_collapse z)
  let π₀ : C(ℂ, sphere (0 : ℂ × ℝ) 1) :=
    ⟨fun z => ⟨collapse z, hmem z⟩, continuous_collapse.subtype_mk hmem⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp π₀) 0 (Complex.arg (f (π₀ 0) : ℂ)) (Circle.exp_arg _)
  have hG' : ∀ z, Circle.exp (G z) = f (π₀ z) := congrFun hG
  let outer : ℝ × ℝ → ℂ := fun p => ((max 1 p.1 : ℝ) : ℂ) * Circle.exp p.2
  have hout : Continuous outer := by fun_prop
  have hconst : ∀ z : ℂ, 1 ≤ ‖z‖ → G z = G 1 := by
    intro z hz
    have key := Circle.isCoveringMap_exp.const_of_comp (g := fun p => G (outer p))
      (G.continuous.comp hout) (fun a a' => by
        have : ∀ p, π₀ (outer p) = ⟨(0, -1), by simp⟩ := fun p => Subtype.ext <|
          collapse_of_one_le (by simp [outer, abs_of_pos (lt_max_of_lt_left one_pos)])
        rw [hG', hG', this, this]) (‖z‖, z.arg) (1, 0)
    simpa [outer, max_eq_right hz, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] using key
  have hfib : ∀ z z', π₀ z = π₀ z' → G z = G z' := by
    intro z z' h
    have h' : collapse z = collapse z' := congrArg Subtype.val h
    by_cases hz : z = z'
    · rw [hz]
    suffices 1 ≤ ‖z‖ ∧ 1 ≤ ‖z'‖ by rw [hconst z this.1, hconst z' this.2]
    exact collapse_eq h' hz
  let π₁ : closedBall (0 : ℂ) 1 → sphere (0 : ℂ × ℝ) 1 := fun z => π₀ z
  have hπ₁ : Continuous π₁ := π₀.continuous.comp continuous_subtype_val
  have hsurj : Function.Surjective π₁ := fun x => by
    obtain ⟨z, hz, he⟩ := exists_collapse (mem_sphere_zero_iff_norm.1 x.2)
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  choose s hs using hsurj
  refine ⟨⟨fun x => G (s x), (hπ₁.isClosedMap.isQuotientMap hπ₁
    fun y => ⟨s y, hs y⟩).continuous_iff.2 ?_⟩,
    fun x => ?_⟩
  · have : (fun x => G (s x)) ∘ π₁ = fun z => G z.1 := funext fun z => hfib _ _ (hs (π₁ z))
    rw [this]
    exact G.continuous.comp continuous_subtype_val
  · exact (hG' _).trans (congrArg f (hs x))

/-! ### The retraction of the torus without the dual skeleton -/

/-- A point of the circle moved towards one: those within the proportion `m` of half a turn to
one, minus one to itself. -/
private def shrink (m : ℝ) (a : Circle) : Circle :=
  if 0 ≤ (a : ℂ).im then Circle.exp (π * (max (Real.arccos (a : ℂ).re / π - m) 0 / (1 - m)))
  else (Circle.exp (π * (max (Real.arccos (a : ℂ).re / π - m) 0 / (1 - m))))⁻¹

private theorem exp_arccos_re {a : Circle} (h : 0 ≤ (a : ℂ).im) :
    Circle.exp (Real.arccos (a : ℂ).re) = a := by
  have := Complex.arg_of_im_nonneg_of_ne_zero h (Circle.coe_ne_zero a)
  rw [Circle.norm_coe, div_one] at this
  exact this ▸ Circle.exp_arg a

private theorem shrink_zero (a : Circle) : shrink 0 a = a := by
  have e : π * (max (Real.arccos (a : ℂ).re / π - 0) 0 / (1 - 0)) = Real.arccos (a : ℂ).re := by
    rw [sub_zero, sub_zero, max_eq_left (div_nonneg (arccos_nonneg _) pi_pos.le), div_one,
      mul_div_cancel₀ _ pi_ne_zero]
  rw [shrink, e]
  split_ifs with h
  · exact exp_arccos_re h
  · apply inv_injective
    rw [inv_inv]
    simpa using exp_arccos_re (a := a⁻¹) (by simpa [Circle.coe_inv_eq_conj] using (not_le.1 h).le)

private theorem shrink_eq_one {m : ℝ} {a : Circle} (h : Real.arccos (a : ℂ).re / π ≤ m) :
    shrink m a = 1 := by
  simp [shrink, max_eq_right (sub_nonpos.2 h)]

private theorem continuous_shrink {X : Type*} [TopologicalSpace X] {m : X → ℝ} {a : X → Circle}
    (hm : Continuous m) (ha : Continuous a) (h₀ : ∀ x, 0 ≤ m x) (h₁ : ∀ x, m x < 1) :
    Continuous fun x => shrink (m x) (a x) := by
  have hv : Continuous fun x =>
      Circle.exp (π * (max (Real.arccos (a x : ℂ).re / π - m x) 0 / (1 - m x))) :=
    Circle.exp.continuous.comp <| continuous_const.mul <|
      ((((Real.continuous_arccos.comp (Complex.continuous_re.comp
        (continuous_subtype_val.comp ha))).div_const π).sub hm).max continuous_const).div
        (continuous_const.sub hm) fun x => (sub_pos.2 (h₁ x)).ne'
  refine Continuous.if_le hv hv.inv continuous_const (Complex.continuous_im.comp
    (continuous_subtype_val.comp ha)) fun x hx => ?_
  have hre : (a x : ℂ).re = 1 ∨ (a x : ℂ).re = -1 := by
    have := Circle.normSq_coe (a x)
    rw [Complex.normSq_apply, ← hx, mul_zero, add_zero] at this
    exact mul_self_eq_one_iff.1 this
  rcases hre with hre | hre
  · simp [hre, max_eq_right (neg_nonpos.2 (h₀ x))]
  · rw [hre, arccos_neg_one, div_self pi_ne_zero, max_eq_left (sub_nonneg.2 (h₁ x).le),
      div_self (sub_pos.2 (h₁ x)).ne', mul_one]
    apply Subtype.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]

variable {n d : ℕ}

/-- Which coordinates are far from one, as the least over `d` coordinates left out of the
greatest distance of the others. -/
private def level (d : ℕ) (a : Fin n → Circle) : ℝ :=
  (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ d).inf' ⟨∅, by simp⟩ fun S =>
    ‖fun i => if i ∈ S then (0 : ℝ) else Real.arccos (a i : ℂ).re / π‖

private theorem continuous_level : Continuous (level d : (Fin n → Circle) → ℝ) :=
  Continuous.finset_inf'_apply _ fun S _ => Continuous.norm <| continuous_pi fun i => by
    by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false] <;> fun_prop

private theorem level_nonneg (a : Fin n → Circle) : 0 ≤ level d a :=
  Finset.le_inf' _ _ fun _ _ => norm_nonneg _

private theorem arccos_div_pi_mem (a : Circle) :
    0 ≤ Real.arccos (a : ℂ).re / π ∧ Real.arccos (a : ℂ).re / π ≤ 1 :=
  ⟨div_nonneg (arccos_nonneg _) pi_pos.le, (div_le_one pi_pos).2 (arccos_le_pi _)⟩

/-- The torus without the tuples of more than `d` coordinates minus one retracts onto its
`d`-skeleton. -/
theorem exists_retraction_torusSkeleton (n d : ℕ) :
    ∃ ρ : C({a : Fin n → Circle | {i | a i = Circle.exp π}.ncard ≤ d}, torusSkeleton n d),
      ∀ a : {a : Fin n → Circle | {i | a i = Circle.exp π}.ncard ≤ d},
        (a : Fin n → Circle) ∈ torusSkeleton n d → (ρ a : Fin n → Circle) = a := by
  classical
  let B := {a : Fin n → Circle | {i | a i = Circle.exp π}.ncard ≤ d}
  have hlt : ∀ a : B, level d (a : Fin n → Circle) < 1 := fun a => by
    refine (Finset.inf'_lt_iff _).2
      ⟨Finset.univ.filter fun i => (a : Fin n → Circle) i = Circle.exp π, ?_, ?_⟩
    · have ha : {i | (a : Fin n → Circle) i = Circle.exp π}.ncard ≤ d := a.2
      simpa [← ncard_coe_finset] using ha
    refine (pi_norm_lt_iff one_pos).2 fun i => ?_
    split_ifs with hi
    · simp
    rw [Real.norm_eq_abs, abs_of_nonneg (arccos_div_pi_mem _).1]
    refine (arccos_div_pi_mem _).2.lt_of_ne fun he => hi ?_
    rw [div_eq_one_iff_eq pi_ne_zero] at he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hre := arccos_eq_pi.1 he
    have hnorm := Circle.normSq_coe ((a : Fin n → Circle) i)
    rw [Complex.normSq_apply] at hnorm
    apply Subtype.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  have hmem : ∀ a : Fin n → Circle, (fun i => shrink (level d a) (a i)) ∈ torusSkeleton n d := by
    intro a
    obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_inf' (⟨∅, by simp⟩ :
      (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ d).Nonempty) fun S =>
      ‖fun i => if i ∈ S then (0 : ℝ) else Real.arccos (a i : ℂ).re / π‖
    refine le_trans (ncard_le_ncard (t := (S : Set (Fin n))) (fun i hi => ?_) S.finite_toSet)
      (by simpa using hS)
    by_contra hiS
    refine hi (shrink_eq_one ?_)
    have := norm_le_pi_norm (fun j => if j ∈ S then (0 : ℝ) else Real.arccos (a j : ℂ).re / π) i
    rw [Finset.mem_coe] at hiS
    rw [if_neg hiS, Real.norm_eq_abs, abs_of_nonneg (arccos_div_pi_mem _).1] at this
    exact this.trans_eq he.symm
  refine ⟨⟨fun a => ⟨_, hmem a⟩, Continuous.subtype_mk (continuous_pi fun i =>
    continuous_shrink (continuous_level.comp continuous_subtype_val)
      ((continuous_apply i).comp continuous_subtype_val) (fun a => level_nonneg _) hlt) _⟩,
    fun a ha => ?_⟩
  have h0 : level d (a : Fin n → Circle) = 0 := by
    refine le_antisymm ((Finset.inf'_le _ (b := Finset.univ.filter fun i =>
      (a : Fin n → Circle) i ≠ 1) (by simpa [torusSkeleton, ← ncard_coe_finset] using ha)).trans ?_)
      (level_nonneg _)
    refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun i => ?_
    by_cases hi : (a : Fin n → Circle) i = 1 <;> simp [hi]
  funext i
  show shrink _ _ = _
  rw [h0, shrink_zero]

/-! ### The homotopy -/

/-- The translates which move a point of the image of a map of a space of dimension three to a
point with more than `d` coordinates odd multiples of `π` are nowhere dense for `3 ≤ d`. -/
private theorem exists_small_shift (hd : 3 ≤ d) {G : ℂ × ℝ → Fin n → ℝ} (hG : ContDiff ℝ 1 G)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : Fin n → ℝ, ‖c‖ < ε ∧
      ∀ q, {i | Circle.exp (G q i + c i) = Circle.exp π}.ncard ≤ d := by
  classical
  rcases le_or_gt n d with hnd | hnd
  · exact ⟨0, by simpa using hε, fun q => (ncard_le_card _).trans (by simpa using hnd)⟩
  let ι := {S : Finset (Fin n) // d < S.card} × (Fin n → ℤ)
  let Φ : ∀ j : ι, (ℂ × ℝ) × ({i // i ∉ j.1.1} → ℝ) → Fin n → ℝ := fun j qv i =>
    if h : i ∈ j.1.1 then π + j.2 i * (2 * π) - G qv.1 i else qv.2 ⟨i, h⟩
  have hdim : dimH (⋃ j, range (Φ j)) < (Module.finrank ℝ (Fin n → ℝ) : ℝ≥0∞) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun j => (ContDiff.dimH_range_le ?_).trans ?_)
      (show ((n - 1 : ℕ) : ℝ≥0∞) < _ by rw [Module.finrank_fin_fun]; exact_mod_cast (by omega))
    · refine contDiff_pi.2 fun i => ?_
      by_cases h : i ∈ j.1.1
      · simp only [Φ, dif_pos h]
        exact contDiff_const.sub ((contDiff_pi.1 hG i).comp contDiff_fst)
      · simp only [Φ, dif_neg h]
        exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
    · have h₁ := j.1.1.card_le_univ
      have h₂ := j.1.2
      simp only [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_fin] at h₁ ⊢
      exact_mod_cast (by omega)
  obtain ⟨c, hc, hcd⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hε⟩
  refine ⟨c, mem_ball_zero_iff.1 hcd, fun q => ?_⟩
  by_contra hq
  have hm : ∀ i, ∃ m : ℤ, Circle.exp (G q i + c i) = Circle.exp π →
      G q i + c i = π + m * (2 * π) := fun i => by
    by_cases h : Circle.exp (G q i + c i) = Circle.exp π
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hm
  refine hc (mem_iUnion.2 ⟨(⟨Finset.univ.filter fun i => Circle.exp (G q i + c i) = Circle.exp π,
    by simpa [← ncard_coe_finset] using hq⟩, m), (q, fun i => c i.1), funext fun i => ?_⟩)
  by_cases h : Circle.exp (G q i + c i) = Circle.exp π
  · simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos h]
    linarith [hm i h]
  · simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, dif_neg h]

/-- Maps of the two-sphere into the `d`-skeleton of the torus `(S¹)ⁿ` are null-homotopic when
`3 ≤ d` or `n ≤ d`. -/
theorem nullhomotopic_torusSkeleton (h : 3 ≤ d ∨ n ≤ d)
    (f : C(sphere (0 : ℂ × ℝ) 1, torusSkeleton n d)) : f.Nullhomotopic := by
  classical
  choose F hF using fun i =>
    exists_sphere_lift ⟨fun x => (f x : Fin n → Circle) i,
    (continuous_apply i).comp (continuous_subtype_val.comp f.continuous)⟩
  let L : C(sphere (0 : ℂ × ℝ) 1, Fin n → ℝ) := ContinuousMap.pi F
  -- the cone over the lift, moved into general position
  obtain ⟨c, G, hG, hclose, havoid⟩ : ∃ (c : Fin n → ℝ) (G : ℂ × ℝ → Fin n → ℝ), Continuous G ∧
      (∀ (x : sphere (0 : ℂ × ℝ) 1) i, |G x i + c i - F i x| < π) ∧
      ∀ q, {i | Circle.exp (G q i + c i) = Circle.exp π}.ncard ≤ d := by
    have hC := L.norm_coe_le_norm
    set C := ‖L‖
    have hx : ∀ q : ℂ × ℝ, q ≠ 0 → ‖q‖⁻¹ • q ∈ sphere (0 : ℂ × ℝ) 1 := fun q hq => by
      simp [norm_smul, norm_ne_zero_iff.2 hq]
    let cone : ℂ × ℝ → Fin n → ℝ := fun q =>
      if hq : q = 0 then 0 else ‖q‖ • L ⟨‖q‖⁻¹ • q, hx q hq⟩
    have hcone : Continuous cone := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      by_cases hq : q = 0
      · subst hq
        rw [ContinuousAt, show cone 0 = 0 by simp [cone]]
        refine squeeze_zero_norm (a := fun q => C * ‖q‖) (fun q => ?_) ?_
        swap
        · have : Continuous fun q : ℂ × ℝ => C * ‖q‖ := by fun_prop
          simpa using this.tendsto 0
        simp only [cone]
        split_ifs with hq
        · simp [hq]
        · rw [norm_smul, norm_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
      · refine ContinuousOn.continuousAt ?_ (isOpen_ne.mem_nhds hq)
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_norm.comp continuous_subtype_val).smul (L.continuous.comp
          (Continuous.subtype_mk ?_ fun q : {q : ℂ × ℝ | q ≠ 0} => hx q q.2))
          |>.congr fun q => by
            simp only [cone, Set.domRestrict_apply,
              dif_neg (show (q : ℂ × ℝ) ≠ 0 from q.2)]
            rfl
        exact ((continuous_norm.comp continuous_subtype_val).inv₀
          fun q : {q : ℂ × ℝ | q ≠ 0} => norm_ne_zero_iff.2 q.2).smul continuous_subtype_val
    obtain ⟨G, hG, hG', -⟩ := hcone.exists_contDiff_approx 1 (ε := fun _ => π / 2)
      continuous_const fun _ => half_pos pi_pos
    obtain ⟨c, hc, havoid⟩ : ∃ c : Fin n → ℝ, ‖c‖ < π / 2 ∧
        ∀ q, {i | Circle.exp (G q i + c i) = Circle.exp π}.ncard ≤ d := by
      rcases h with h | h
      · exact exists_small_shift h hG (half_pos pi_pos)
      · exact ⟨0, by simpa using pi_pos, fun q =>
          (ncard_le_card _).trans (by simpa using h)⟩
    refine ⟨c, G, hG.continuous, fun x i => ?_, havoid⟩
    have hcx : cone x = L x := by
      simp only [cone, dif_neg (ne_zero_of_mem_unit_sphere x), mem_sphere_zero_iff_norm.1 x.2,
        one_smul, inv_one]
    have h₁ := (dist_le_pi_dist (G x) (cone x) i).trans_lt (hG' x)
    rw [hcx, Real.dist_eq] at h₁
    change |G x i - F i x| < π / 2 at h₁
    have h₂ := (norm_le_pi_norm c i).trans_lt hc
    rw [Real.norm_eq_abs] at h₂
    calc |G x i + c i - F i x| = |(G x i - F i x) + c i| := by ring_nf
      _ ≤ |G x i - F i x| + |c i| := abs_add_le _ _
      _ < π := by linarith
  let B := {a : Fin n → Circle | {i | a i = Circle.exp π}.ncard ≤ d}
  -- from the map to the end of the cone, and along the cone to its vertex
  let H₁ : C(I × sphere (0 : ℂ × ℝ) 1, Fin n → Circle) := ⟨fun p i =>
    Circle.exp (F i p.2 + p.1 * (G p.2 i + c i - F i p.2)), by fun_prop⟩
  have hH₁ : ∀ p, H₁ p ∈ B := fun p => by
    refine le_trans (ncard_le_ncard (t := {i | (f p.2 : Fin n → Circle) i ≠ 1})
      (fun i hi hone => ?_) (toFinite _)) (f p.2).2
    have h0 : Circle.exp (F i p.2) = 1 := (hF i p.2).trans hone
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h0
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hi : Circle.exp _ = Circle.exp π)
    have hb : |(p.1 : ℝ) * (G p.2 i + c i - F i p.2)| < π := by
      rw [abs_mul, abs_of_nonneg p.1.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) p.1.2.2).trans_lt (hclose p.2 i)
    rw [show (p.1 : ℝ) * (G p.2 i + c i - F i p.2) = π * (1 + 2 * (k - m) : ℤ) by
      push_cast; linarith, abs_mul, abs_of_pos pi_pos] at hb
    have : |((1 + 2 * (k - m) : ℤ) : ℝ)| < 1 := by nlinarith [pi_pos]
    rw [← Int.cast_abs] at this
    have : |1 + 2 * (k - m)| < 1 := by exact_mod_cast this
    rw [Int.abs_lt_one_iff] at this
    omega
  let H₂ : C(I × sphere (0 : ℂ × ℝ) 1, Fin n → Circle) := ⟨fun p i =>
    Circle.exp (G ((1 - (p.1 : ℝ)) • (p.2 : ℂ × ℝ)) i + c i), by fun_prop⟩
  obtain ⟨ρ, hρ⟩ := exists_retraction_torusSkeleton n d
  let e₁ : C(sphere (0 : ℂ × ℝ) 1, torusSkeleton n d) :=
    ρ.comp ⟨fun x => ⟨fun i => Circle.exp (G x i + c i), havoid x⟩, by fun_prop⟩
  refine ⟨ρ ⟨fun i => Circle.exp (G 0 i + c i), havoid 0⟩, .trans (g := e₁) ⟨{
    toContinuousMap := ρ.comp ⟨fun p => ⟨H₁ p, hH₁ p⟩, by fun_prop⟩
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩ ⟨{
    toContinuousMap := ρ.comp ⟨fun p => ⟨H₂ p, havoid _⟩, by fun_prop⟩
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · have he : H₁ (0, x) = f x := funext fun i => by simpa [H₁] using hF i x
    apply Subtype.ext
    refine Eq.trans (hρ ⟨H₁ (0, x), hH₁ (0, x)⟩ ?_) he
    show H₁ (0, x) ∈ torusSkeleton n d
    rw [he]
    exact (f x).2
  · simp [e₁, H₁]
  · simp [e₁, H₂]
  · simp [H₂]

end FloerAnalysis
