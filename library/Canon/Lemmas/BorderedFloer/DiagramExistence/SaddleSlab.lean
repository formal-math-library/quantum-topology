/-
Slabs about the ascending discs of the saddles of a height flow.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Slabs of saddles

Let the zeros of a height flow between the levels `β < 0` and `0` be saddles at one height.  A
thin box about each saddle, carried up by the flow from the cylinder around its contracting axis,
is a slab: a disc times an interval which meets the level zero in the rim, is never left forwards
below that level, and is left backwards through one of its two faces, the ascending disc
excepted.

## Main definitions

* `Sutured.axialPoint`: a point of space by a coordinate and the plane part.
* `Sutured.IsSaddleTube`: boxes thin enough for the construction.
* `Sutured.saddleSlab`: the slabs.

## Main results

* `Sutured.IsSaddleTube.saddleSlab_injective`: slabs are embedded and disjoint.
* `Sutured.IsSaddleTube.exists_slab_eq_flow`: they are not left forwards.
* `Sutured.IsSaddleTube.exists_flow_face_eq`: backwards they are left through the faces.
* `Sutured.IsSaddleTube.exists_slab_eq_of_tendsto`: they hold the ascending discs.
* `Sutured.IsSaddleTube.isOpen_image_saddleSlab`: their open parts are open.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real

noncomputable section

namespace Sutured

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of space with the coordinate `k` equal to `σ` and the two others given by `u`. -/
def axialPoint (k : Fin 3) (σ : ℝ) (u : E2) : E3 :=
  WithLp.toLp 2 (k.insertNth σ fun i => u i)

/-- The coordinates of a point of space other than `k`. -/
def planePart (k : Fin 3) (x : E3) : E2 :=
  WithLp.toLp 2 fun i => x (k.succAbove i)

@[simp]
theorem axialPoint_apply_self (k : Fin 3) (σ : ℝ) (u : E2) : axialPoint k σ u k = σ := by
  simp [axialPoint]

@[simp]
theorem axialPoint_apply_succAbove (k : Fin 3) (σ : ℝ) (u : E2) (i : Fin 2) :
    axialPoint k σ u (k.succAbove i) = u i := by
  simp [axialPoint]

@[simp]
theorem planePart_axialPoint (k : Fin 3) (σ : ℝ) (u : E2) : planePart k (axialPoint k σ u) = u :=
  PiLp.ext fun i => by simp [planePart]

/-- A point is given by its coordinate and its plane part. -/
theorem axialPoint_planePart (k : Fin 3) (x : E3) : axialPoint k (x k) (planePart k x) = x := by
  refine PiLp.ext fun i => ?_
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i <;> simp [planePart]

/-- The two parts determine and are determined by the point. -/
theorem axialPoint_inj {k : Fin 3} {σ σ' : ℝ} {u u' : E2} :
    axialPoint k σ u = axialPoint k σ' u' ↔ σ = σ' ∧ u = u' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa using congrArg (fun x : E3 => x k) h
  · simpa using congrArg (planePart k) h

@[fun_prop]
theorem continuous_axialPoint (k : Fin 3) :
    Continuous fun p : ℝ × E2 => axialPoint k p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finInsertNth (A := fun _ => ℝ) k continuous_fst
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_snd))

@[fun_prop]
theorem continuous_planePart (k : Fin 3) : Continuous (planePart k) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ (k.succAbove i))

@[simp]
theorem planePart_zero (k : Fin 3) : planePart k 0 = 0 :=
  PiLp.ext fun i => by simp [planePart]

@[simp]
theorem axialPoint_zero (k : Fin 3) : axialPoint k 0 0 = 0 := by
  simpa using axialPoint_planePart k (0 : E3)

/-- The linear saddle acts on the two parts. -/
theorem saddleFlow_axialPoint (k : Fin 3) (t σ : ℝ) (u : E2) :
    saddleFlow k t (axialPoint k σ u) = axialPoint k (exp (-t) * σ) (exp t • u) := by
  refine PiLp.ext fun i => ?_
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i <;>
    simp [saddleFlow_apply, saddleSign, Fin.succAbove_ne]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {m : ℕ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {β c : ℝ}
  {p : Fin m → M} {k : Fin m → Fin 3} {Φ : Fin m → OpenPartialHomeomorph M E3} {r η : ℝ}

/-- A point of a slab: a point of the closed disc and one of the interval. -/
abbrev SlabPoint := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The point of the chart of the saddle `i` with the given parts. -/
def saddleBoxPoint (k : Fin m → Fin 3) (Φ : Fin m → OpenPartialHomeomorph M E3) (i : Fin m) (σ : ℝ)
    (u : E2) : M :=
  (Φ i).symm (axialPoint (k i) σ u)

/-- The zeros between the levels `β` and `0` are the saddles `p i` of height `c`, and the boxes
of half height `2 * η` and radius `r` in their charts lie between the levels, with their sides
above the saddles and met only once by orbits. -/
structure IsSaddleTube (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (Θ : ℝ → M → M) (β c : ℝ)
    (p : Fin m → M) (k : Fin m → Fin 3) (Φ : Fin m → OpenPartialHomeomorph M E3) (r η : ℝ) :
    Prop where
  /-- The flow. -/
  flow : IsHeightFlow v g Θ
  /-- The saddle charts. -/
  chart : ∀ i, IsSaddleChart v (p i) (k i) (Φ i)
  /-- The saddles are different. -/
  injective : Injective p
  /-- There are no other zeros. -/
  zeros : ∀ q, g q ∈ Icc β 0 → v q = 0 → q ∈ range p
  /-- The common height. -/
  height : ∀ i, g (p i) = c
  /-- The saddles are above the lower level. -/
  lower_lt : β < c
  /-- The saddles are below the level zero. -/
  neg : c < 0
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The thickness is positive. -/
  thickness_pos : 0 < η
  /-- The boxes lie in the charts and between the levels. -/
  box : ∀ i σ u, |σ| ≤ 2 * η → ‖u‖ ≤ r → axialPoint (k i) σ u ∈ (Φ i).target ∧
    g (saddleBoxPoint k Φ i σ u) ∈ Ioo β 0
  /-- The sides lie above the saddles. -/
  side_gt : ∀ i σ u, |σ| ≤ 2 * η → ‖u‖ = r → c < g (saddleBoxPoint k Φ i σ u)
  /-- An orbit meets the sides once. -/
  side_inj : ∀ i j σ σ' u u', |σ| ≤ 2 * η → ‖u‖ = r → |σ'| ≤ 2 * η → ‖u'‖ = r →
    levelPoint g Θ 0 (saddleBoxPoint k Φ i σ u) = levelPoint g Θ 0 (saddleBoxPoint k Φ j σ' u') →
    i = j ∧ σ = σ' ∧ u = u'

/-- The point of the side through whose orbit a point of a slab passes. -/
def sidePoint (k : Fin m → Fin 3) (Φ : Fin m → OpenPartialHomeomorph M E3) (r η : ℝ) (i : Fin m)
    (w : SlabPoint) : M :=
  saddleBoxPoint k Φ i (2 * ‖(w.1 : E2)‖ * (w.2 * η)) ((r / ‖(w.1 : E2)‖) • (w.1 : E2))

/-- The height reached on the orbit of `q` at the parameter `L`: linear in the box up to `1`, then
interpolated up to the level zero at `2`. -/
def sideHeight (g : M → ℝ) (Θ : ℝ → M → M) (q : M) (L : ℝ) : ℝ :=
  if L ≤ 1 then g (Θ (log L) q) else (2 - L) * g q

/-- The slab of a saddle: in the middle a box of the chart, outside it the orbits of the side
carried to the level zero. -/
def saddleSlab (g : M → ℝ) (Θ : ℝ → M → M) (k : Fin m → Fin 3)
    (Φ : Fin m → OpenPartialHomeomorph M E3) (r η : ℝ) (i : Fin m) (w : SlabPoint) : M :=
  if ‖(w.1 : E2)‖ ≤ 1 / 2 then saddleBoxPoint k Φ i (w.2 * η) ((2 * r) • (w.1 : E2))
  else levelPoint g Θ ((2 - 2 * ‖(w.1 : E2)‖) * g (sidePoint k Φ r η i w)) (sidePoint k Φ r η i w)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The axis of a slab is the axis of the box. -/
theorem saddleSlab_axis (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) = 0) :
    saddleSlab g Θ k Φ r η i w = saddleBoxPoint k Φ i (w.2 * η) 0 := by
  simp [saddleSlab, hw]

namespace IsSaddleTube

variable (h : IsSaddleTube v g Θ β c p k Φ r η)

include h

/-- A point of a box other than the saddle is not a zero. -/
theorem field_saddlePoint {i : Fin m} {σ : ℝ} {u : E2} (hσ : |σ| ≤ 2 * η) (hu : ‖u‖ ≤ r)
    (hne : σ ≠ 0 ∨ u ≠ 0) : v (saddleBoxPoint k Φ i σ u) ≠ 0 := by
  have ht := (h.box i σ u hσ hu).1
  refine (h.chart i).field_ne_zero ((Φ i).map_target ht) fun e => ?_
  rw [saddleBoxPoint, (Φ i).right_inv ht, ← axialPoint_zero (k i), axialPoint_inj] at e
  exact hne.elim (fun h' => h' e.1) fun h' => h' e.2

/-- The saddle is the centre of its box. -/
theorem saddleBoxPoint_zero (i : Fin m) : saddleBoxPoint k Φ i 0 0 = p i := by
  rw [saddleBoxPoint, axialPoint_zero, (h.chart i).symm_zero]

/-- The zeros are at the height of the saddles. -/
theorem height_eq_of_field {q : M} (hg : g q ∈ Icc β 0) (hv : v q = 0) : g q = c := by
  obtain ⟨i, rfl⟩ := h.zeros q hg hv
  exact h.height i

/-- An orbit crossing the level zero above the saddles is not a zero. -/
theorem field_ne_zero_of_gt {q : M} (hlo : c < g q) (hhi : g q ≤ 0) : v q ≠ 0 := fun hv =>
  hlo.ne' (h.height_eq_of_field ⟨(h.lower_lt.trans hlo).le, hhi⟩ hv)

variable [T2Space M]


/-- A saddle is a zero. -/
theorem field_saddle (i : Fin m) : v (p i) = 0 := by
  by_contra hne
  have h0 := (h.chart i).zero_mem_target
  have hfix : ∀ x : E3, x = 0 → saddleFlow (k i) 1 x = x := fun x hx =>
    PiLp.ext fun l => by simp [saddleFlow, hx]
  have h1 := (h.chart i).flow_symm h.flow (x := 0) (t := 1) fun s _ => by
    rw [show saddleFlow (k i) s 0 = 0 from PiLp.ext fun l => by simp [saddleFlow]]; exact h0
  rw [hfix 0 rfl, (h.chart i).symm_zero] at h1
  have h2 := h.flow.strictMono_height hne (zero_lt_one' ℝ)
  simp only [h1, h.flow.map_zero, lt_self_iff_false] at h2

/-- An orbit follows the linear saddle inside a box. -/
theorem flow_saddlePoint {i : Fin m} {σ t : ℝ} {u : E2} (hσ : |σ| ≤ 2 * η) (hu : ‖u‖ ≤ r)
    (hσ' : exp (-t) * |σ| ≤ 2 * η) (hu' : exp t * ‖u‖ ≤ r) :
    Θ t (saddleBoxPoint k Φ i σ u) = saddleBoxPoint k Φ i (exp (-t) * σ) (exp t • u) := by
  rw [saddleBoxPoint, saddleBoxPoint, ← saddleFlow_axialPoint]
  refine (h.chart i).flow_symm h.flow fun s hs => ?_
  rw [saddleFlow_axialPoint]
  refine (h.box i _ _ ?_ ?_).1
  · rw [abs_mul, abs_exp]
    rcases mem_uIcc.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans (mul_le_of_le_one_left (abs_nonneg σ) (exp_le_one_iff.2 (by linarith))) hσ
    · exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (abs_nonneg σ)) hσ'
  · rw [norm_smul, norm_eq_abs, abs_exp]
    rcases mem_uIcc.1 hs with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 h2) (norm_nonneg u)) hu'
    · exact le_trans (mul_le_of_le_one_left (norm_nonneg u) (exp_le_one_iff.2 h2)) hu

/-- The axis of a box runs into the saddle. -/
theorem tendsto_atTop_axis {i : Fin m} {σ : ℝ} (hσ : |σ| ≤ 2 * η) :
    Tendsto (fun t => Θ t (saddleBoxPoint k Φ i σ 0)) atTop (𝓝 (p i)) := by
  have h2 : Tendsto (fun t : ℝ => saddleBoxPoint k Φ i (exp (-t) * σ) 0) atTop (𝓝 (p i)) := by
    rw [← h.saddleBoxPoint_zero i]
    refine ((Φ i).continuousAt_symm ((h.box i 0 0 (by simp [h.thickness_pos.le])
      (by simp [h.radius_pos.le])).1)).tendsto.comp ?_
    refine ((continuous_axialPoint (k i)).comp (continuous_id.prodMk continuous_const)).tendsto'
      0 _ rfl |>.comp ?_
    simpa using (tendsto_exp_neg_atTop_nhds_zero).mul_const σ
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [h.flow_saddlePoint hσ (by simp [h.radius_pos.le]) ?_ (by simp [h.radius_pos.le]), smul_zero]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg σ) (exp_le_one_iff.2 (by linarith))) hσ

/-- The expanding plane of a box comes from the saddle. -/
theorem tendsto_atBot_plane {i : Fin m} {u : E2} (hu : ‖u‖ ≤ r) :
    Tendsto (fun t => Θ t (saddleBoxPoint k Φ i 0 u)) atBot (𝓝 (p i)) := by
  have h2 : Tendsto (fun t : ℝ => saddleBoxPoint k Φ i 0 (exp t • u)) atBot (𝓝 (p i)) := by
    rw [← h.saddleBoxPoint_zero i]
    refine ((Φ i).continuousAt_symm ((h.box i 0 0 (by simp [h.thickness_pos.le])
      (by simp [h.radius_pos.le])).1)).tendsto.comp ?_
    refine ((continuous_axialPoint (k i)).comp (continuous_const.prodMk continuous_id)).tendsto'
      0 _ rfl |>.comp ?_
    simpa using tendsto_exp_atBot.smul_const u
  refine h2.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  rw [h.flow_saddlePoint (by simp [h.thickness_pos.le]) hu (by simp [h.thickness_pos.le]) ?_,
    mul_zero]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg u) (exp_le_one_iff.2 ht)) hu

/-- An orbit that comes from a saddle is above it. -/
theorem le_of_tendsto_atBot {q : M} {i : Fin m}
    (hq : Tendsto (fun t => Θ t q) atBot (𝓝 (p i))) (t : ℝ) : c ≤ g (Θ t q) :=
  h.height i ▸ (h.flow.monotone_height q).le_of_tendsto
    ((h.flow.contMDiff_height.continuous.tendsto _).comp hq) t

variable [CompactSpace M]

/-- Above the saddles every level up to zero is reached. -/
theorem exists_time {q : M} {b : ℝ} (hlo : c < g q) (hhi : g q ≤ 0) (hb : b ∈ Icc (g q) 0) :
    ∃ t, g (Θ t q) = b :=
  h.flow.exists_time_of_slab (lo := g q) (hi := 0)
    (fun _ hx hv => (hlo.trans_le hx.1).ne' (h.height_eq_of_field
      ⟨(h.lower_lt.trans hlo).le.trans hx.1, hx.2⟩ hv))
    ⟨le_rfl, hhi⟩ hb

omit [T2Space M] [CompactSpace M] in
/-- A point off the axis has its side point on the side. -/
theorem side_bounds {w : SlabPoint} (hw : (w.1 : E2) ≠ 0) :
    |2 * ‖(w.1 : E2)‖ * (w.2 * η)| ≤ 2 * η ∧ ‖(r / ‖(w.1 : E2)‖) • (w.1 : E2)‖ = r := by
  have hn := norm_pos_iff.2 hw
  have hz := mem_closedBall_zero_iff.1 w.1.2
  have hs := abs_le.2 ⟨w.2.2.1, w.2.2.2⟩
  have hη := h.thickness_pos
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, abs_norm, abs_of_pos hη]
    calc 2 * ‖(w.1 : E2)‖ * (|(w.2 : ℝ)| * η) ≤ 2 * 1 * (1 * η) := by gcongr
      _ = 2 * η := by ring
  · rw [norm_smul, norm_eq_abs, abs_of_pos (div_pos h.radius_pos hn), div_mul_cancel₀ _ hn.ne']

omit [T2Space M] [CompactSpace M] in
/-- The height of a side point. -/
theorem side_mem (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) ≠ 0) :
    g (sidePoint k Φ r η i w) ∈ Ioo c 0 :=
  ⟨h.side_gt i _ _ (h.side_bounds hw).1 (h.side_bounds hw).2,
    (h.box i _ _ (h.side_bounds hw).1 (h.side_bounds hw).2.le).2.2⟩

omit [T2Space M] [CompactSpace M] in
/-- A side point is not a zero. -/
theorem field_side (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) ≠ 0) :
    v (sidePoint k Φ r η i w) ≠ 0 :=
  h.field_ne_zero_of_gt (h.side_mem i hw).1 (h.side_mem i hw).2.le

omit [T2Space M] [CompactSpace M] in
/-- The lid parameter lies in its box. -/
theorem lid_bounds {w : SlabPoint} (hw : ‖(w.1 : E2)‖ ≤ 1 / 2) :
    |(w.2 : ℝ) * η| ≤ 2 * η ∧ ‖(2 * r) • (w.1 : E2)‖ ≤ r := by
  have hs := abs_le.2 ⟨w.2.2.1, w.2.2.2⟩
  have hη := h.thickness_pos
  have hr := h.radius_pos
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos hη]; nlinarith
  · rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity)]; nlinarith

omit [CompactSpace M] in
/-- In the middle a slab is the orbit of the side run backwards. -/
theorem saddleSlab_eq_flow (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) ≠ 0)
    (hw2 : ‖(w.1 : E2)‖ ≤ 1 / 2) :
    saddleSlab g Θ k Φ r η i w = Θ (log (2 * ‖(w.1 : E2)‖)) (sidePoint k Φ r η i w) := by
  have hn := norm_pos_iff.2 hw
  have he : exp (log (2 * ‖(w.1 : E2)‖)) = 2 * ‖(w.1 : E2)‖ := exp_log (by positivity)
  have h1 : exp (-log (2 * ‖(w.1 : E2)‖)) * (2 * ‖(w.1 : E2)‖ * (w.2 * η)) = w.2 * η := by
    rw [exp_neg, he]; field_simp
  have h2 : exp (log (2 * ‖(w.1 : E2)‖)) • ((r / ‖(w.1 : E2)‖) • (w.1 : E2)) =
      (2 * r) • (w.1 : E2) := by
    rw [he, smul_smul]; congr 1; field_simp
  rw [saddleSlab, if_pos hw2, sidePoint, h.flow_saddlePoint (h.side_bounds hw).1
    (h.side_bounds hw).2.le ?_ ?_, h1, h2]
  · rw [exp_neg, he, abs_mul _ (↑w.2 * η), abs_of_pos (by positivity : 0 < 2 * ‖(w.1 : E2)‖),
      inv_mul_cancel_left₀ (by positivity)]
    exact (h.lid_bounds hw2).1
  · rw [(h.side_bounds hw).2, he]
    exact mul_le_of_le_one_left h.radius_pos.le (by linarith)

/-- Off the axis a slab point is given by its height on the orbit of its side point. -/
theorem saddleSlab_eq_levelPoint (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) ≠ 0) :
    (∃ t, g (Θ t (sidePoint k Φ r η i w)) =
      sideHeight g Θ (sidePoint k Φ r η i w) (2 * ‖(w.1 : E2)‖)) ∧
    saddleSlab g Θ k Φ r η i w = levelPoint g Θ
      (sideHeight g Θ (sidePoint k Φ r η i w) (2 * ‖(w.1 : E2)‖)) (sidePoint k Φ r η i w) := by
  set q := sidePoint k Φ r η i w with hq
  by_cases hw2 : ‖(w.1 : E2)‖ ≤ 1 / 2
  · have hs : sideHeight g Θ q (2 * ‖(w.1 : E2)‖) = g (Θ (log (2 * ‖(w.1 : E2)‖)) q) :=
      if_pos (by linarith)
    refine ⟨⟨_, hs.symm⟩, ?_⟩
    rw [h.saddleSlab_eq_flow i hw hw2, ← hq, levelPoint,
      h.flow.levelTime_eq (h.field_side i hw) hs.symm]
  · have hs : sideHeight g Θ q (2 * ‖(w.1 : E2)‖) = (2 - 2 * ‖(w.1 : E2)‖) * g q :=
      if_neg (by linarith)
    refine ⟨h.exists_time (h.side_mem i hw).1 (h.side_mem i hw).2.le ?_,
      by rw [saddleSlab, if_neg hw2, hs]⟩
    rw [hs]
    have hz := mem_closedBall_zero_iff.1 w.1.2
    constructor <;> nlinarith [(h.side_mem i hw).2, not_le.1 hw2]

omit [CompactSpace M] in
/-- The height grows with the parameter. -/
theorem strictMonoOn_sideHeight {q : M} (hq : v q ≠ 0) (hg : g q < 0) :
    StrictMonoOn (sideHeight g Θ q) (Ioc 0 2) := by
  intro a ha b hb hab
  simp only [sideHeight]
  split_ifs with h1 h2 h3
  · exact h.flow.strictMono_height hq (log_lt_log ha.1 hab)
  · have := (h.flow.strictMono_height hq).monotone (log_nonpos ha.1.le h1)
    simp only [h.flow.map_zero] at this
    nlinarith [not_le.1 h2]
  · linarith [not_le.1 h1]
  · nlinarith

omit [T2Space M] [CompactSpace M] in
/-- The height is continuous in the parameter. -/
theorem continuousOn_sideHeight (q : M) : ContinuousOn (sideHeight g Θ q) (Ioc 0 2) := by
  refine ContinuousOn.if (fun a ha => ?_) ?_ ?_
  · obtain rfl : a = 1 := by simpa using frontier_le_subset_eq continuous_id continuous_const ha.2
    norm_num [h.flow.map_zero]
  · exact (h.flow.contMDiff_height.continuous.comp (h.flow.continuous_orbit q)).comp_continuousOn
      (continuousOn_log.mono fun a ha => ha.1.1.ne')
  · fun_prop

/-- A slab lies between the levels and meets the level zero in its rim. -/
theorem saddleSlab_height (i : Fin m) (w : SlabPoint) :
    g (saddleSlab g Θ k Φ r η i w) ∈ Ioc β 0 ∧
      (g (saddleSlab g Θ k Φ r η i w) = 0 ↔ ‖(w.1 : E2)‖ = 1) := by
  have hz := mem_closedBall_zero_iff.1 w.1.2
  rcases le_or_gt ‖(w.1 : E2)‖ (1 / 2) with hw2 | hw2
  · have hb : g (saddleSlab g Θ k Φ r η i w) ∈ Ioo β 0 := by
      rw [saddleSlab, if_pos hw2]
      exact (h.box i _ _ (h.lid_bounds hw2).1 (h.lid_bounds hw2).2).2
    exact ⟨⟨hb.1, hb.2.le⟩, ⟨fun e => absurd e hb.2.ne, fun e => absurd e (by linarith)⟩⟩
  · have hw : (w.1 : E2) ≠ 0 := fun e => by rw [e, norm_zero] at hw2; linarith
    obtain ⟨hex, he⟩ := h.saddleSlab_eq_levelPoint i hw
    obtain ⟨h1, h2⟩ := h.side_mem i hw
    rw [he, IsHeightFlow.height_levelPoint hex, sideHeight, if_neg (by linarith)]
    refine ⟨⟨?_, by nlinarith⟩, ⟨fun e => ?_, fun e => by rw [e]; ring⟩⟩
    · nlinarith [h.lower_lt]
    · rcases mul_eq_zero.1 e with e | e <;> linarith

/-- Off the axis a slab point reaches the level zero, with the crossing of its side point. -/
theorem saddleSlab_crossing (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) ≠ 0) :
    (∃ t, g (Θ t (saddleSlab g Θ k Φ r η i w)) = 0) ∧
      levelPoint g Θ 0 (saddleSlab g Θ k Φ r η i w) =
        levelPoint g Θ 0 (sidePoint k Φ r η i w) := by
  obtain ⟨-, he⟩ := h.saddleSlab_eq_levelPoint i hw
  have h0 := h.exists_time (h.side_mem i hw).1 (h.side_mem i hw).2.le
    (b := 0) ⟨(h.side_mem i hw).2.le, le_rfl⟩
  rw [he]
  refine ⟨?_, h.flow.levelPoint_levelPoint (h.field_side i hw) h0 _⟩
  obtain ⟨t, ht⟩ := h0
  exact ⟨t - levelTime g Θ _ _, by rw [levelPoint, ← h.flow.map_add, sub_add_cancel]; exact ht⟩

omit [CompactSpace M] in
/-- The axis never reaches the level zero. -/
theorem not_exists_time_axis {i : Fin m} {σ : ℝ} (hσ : |σ| ≤ 2 * η) :
    ¬∃ t, g (Θ t (saddleBoxPoint k Φ i σ 0)) = 0 := by
  rintro ⟨t, ht⟩
  have := (h.flow.monotone_height (saddleBoxPoint k Φ i σ 0)).ge_of_tendsto
    ((h.flow.contMDiff_height.continuous.tendsto _).comp (h.tendsto_atTop_axis hσ)) t
  rw [ht, h.height] at this
  linarith [h.neg]

omit [T2Space M] [CompactSpace M] in
/-- The axis parameter lies in its box. -/
theorem axis_bounds (w : SlabPoint) : |(w.2 : ℝ) * η| ≤ 2 * η := by
  rw [abs_mul, abs_of_pos h.thickness_pos]
  nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, h.thickness_pos]

/-- **Slabs are embedded and disjoint.** -/
theorem saddleSlab_injective {i j : Fin m} {w w' : SlabPoint}
    (he : saddleSlab g Θ k Φ r η i w = saddleSlab g Θ k Φ r η j w') : i = j ∧ w = w' := by
  have hη := h.thickness_pos.ne'
  have hr := h.radius_pos
  have axis : ∀ {i j : Fin m} {w w' : SlabPoint}, (w.1 : E2) = 0 →
      saddleSlab g Θ k Φ r η i w = saddleSlab g Θ k Φ r η j w' → (w'.1 : E2) = 0 := by
    intro i j w w' hw he
    by_contra hw'
    have h1 := (h.saddleSlab_crossing j hw').1
    rw [← he, saddleSlab_axis i hw] at h1
    exact h.not_exists_time_axis (h.axis_bounds w) h1
  by_cases hw : (w.1 : E2) = 0
  · have hw' := axis hw he
    rw [saddleSlab_axis i hw, saddleSlab_axis j hw'] at he
    obtain rfl : i = j := h.injective (tendsto_nhds_unique (h.tendsto_atTop_axis (h.axis_bounds w))
      (he ▸ h.tendsto_atTop_axis (h.axis_bounds w')))
    have h1 := congrArg (Φ i) he
    rw [saddleBoxPoint, saddleBoxPoint,
      (Φ i).right_inv (h.box i _ _ (h.axis_bounds w) (by simp [hr.le])).1,
      (Φ i).right_inv (h.box i _ _ (h.axis_bounds w') (by simp [hr.le])).1, axialPoint_inj] at h1
    exact ⟨rfl, Prod.ext (Subtype.ext (hw.trans hw'.symm))
      (Subtype.ext (mul_right_cancel₀ hη h1.1))⟩
  have hw' : (w'.1 : E2) ≠ 0 := fun e => hw (axis e he.symm)
  have h1 := congrArg (levelPoint g Θ 0) he
  rw [(h.saddleSlab_crossing i hw).2, (h.saddleSlab_crossing j hw').2] at h1
  obtain ⟨rfl, hσ, hu⟩ := h.side_inj i j _ _ _ _ (h.side_bounds hw).1 (h.side_bounds hw).2
    (h.side_bounds hw').1 (h.side_bounds hw').2 h1
  have hQ : sidePoint k Φ r η i w = sidePoint k Φ r η i w' := by rw [sidePoint, sidePoint, hσ, hu]
  obtain ⟨hex, hs⟩ := h.saddleSlab_eq_levelPoint i hw
  obtain ⟨hex', hs'⟩ := h.saddleSlab_eq_levelPoint i hw'
  have h2 := congrArg g he
  rw [hs, hs', IsHeightFlow.height_levelPoint hex, IsHeightFlow.height_levelPoint hex', ← hQ] at h2
  have hn := norm_pos_iff.2 hw
  have hn' := norm_pos_iff.2 hw'
  have h3 := (h.strictMonoOn_sideHeight (h.field_side i hw) (h.side_mem i hw).2).injOn
    (⟨by positivity, by linarith [mem_closedBall_zero_iff.1 w.1.2]⟩)
    (⟨by positivity, by linarith [mem_closedBall_zero_iff.1 w'.1.2]⟩) h2
  have h4 : ‖(w.1 : E2)‖ = ‖(w'.1 : E2)‖ := by linarith
  rw [h4] at hu hσ
  have hu' := smul_right_injective E2 (div_pos hr hn').ne' hu
  refine ⟨rfl, Prod.ext (Subtype.ext hu') (Subtype.ext ?_)⟩
  exact mul_right_cancel₀ hη (mul_left_cancel₀ (by positivity) hσ)

/-- The slabs are continuous. -/
theorem continuous_saddleSlab (i : Fin m) : Continuous (saddleSlab g Θ k Φ r η i) := by
  have hn : Continuous fun w : SlabPoint => ‖(w.1 : E2)‖ := by fun_prop
  set S : Set SlabPoint := {w | 1 / 2 ≤ ‖(w.1 : E2)‖}
  have hS : ∀ w ∈ S, (w.1 : E2) ≠ 0 := fun w hw e => by
    rw [mem_ofPred_eq, e, norm_zero] at hw; linarith
  refine continuous_if_le hn continuous_const ?_ ?_ fun w hw => ?_
  · exact (Φ i).continuousOn_symm.comp
      (((continuous_axialPoint (k i)).comp (by fun_prop : Continuous fun w : SlabPoint =>
        ((w.2 : ℝ) * η, (2 * r) • (w.1 : E2)))).continuousOn)
      fun w hw => (h.box i _ _ (h.lid_bounds hw).1 (h.lid_bounds hw).2).1
  · have hp : ContinuousOn (fun w : SlabPoint => axialPoint (k i)
        (2 * ‖(w.1 : E2)‖ * (w.2 * η)) ((r / ‖(w.1 : E2)‖) • (w.1 : E2))) S :=
      (continuous_axialPoint (k i)).comp_continuousOn (ContinuousOn.prodMk (by fun_prop)
        ((continuousOn_const.div hn.continuousOn fun w hw => norm_ne_zero_iff.2 (hS w hw)).smul
          (by fun_prop)))
    have hQ : ContinuousOn (sidePoint k Φ r η i) S :=
      (Φ i).continuousOn_symm.comp hp fun w hw =>
        (h.box i _ _ (h.side_bounds (hS w hw)).1 (h.side_bounds (hS w hw)).2.le).1
    intro w hw
    have hw0 := hS w hw
    have hb : (2 - 2 * ‖(w.1 : E2)‖) * g (sidePoint k Φ r η i w) ∈
        Icc (g (sidePoint k Φ r η i w)) 0 := by
      have := mem_closedBall_zero_iff.1 w.1.2
      constructor <;> nlinarith [(h.side_mem i hw0).2, mem_ofPred_eq.mp hw]
    have h2 : ContinuousAt (fun y : ℝ × M => levelPoint g Θ y.1 y.2)
        ((2 - 2 * ‖(w.1 : E2)‖) * g (sidePoint k Φ r η i w), sidePoint k Φ r η i w) :=
      h.flow.continuous_flow.continuousAt.comp ((h.flow.continuousAt_levelTime₂
        (h.field_side i hw0) (h.exists_time (h.side_mem i hw0).1 (h.side_mem i hw0).2.le hb)).prodMk
          continuousAt_snd)
    exact h2.comp_continuousWithinAt (f := fun w : SlabPoint =>
      ((2 - 2 * ‖(w.1 : E2)‖) * g (sidePoint k Φ r η i w), sidePoint k Φ r η i w))
      (((by fun_prop : Continuous fun w : SlabPoint => 2 - 2 * ‖(w.1 : E2)‖).continuousWithinAt.mul
        (h.flow.contMDiff_height.continuous.continuousAt.comp_continuousWithinAt (hQ w hw))).prodMk
          (hQ w hw))
  · have hw0 : (w.1 : E2) ≠ 0 := fun e => by rw [e, norm_zero] at hw; linarith
    have h1 : saddleBoxPoint k Φ i (w.2 * η) ((2 * r) • (w.1 : E2)) = sidePoint k Φ r η i w := by
      rw [sidePoint, hw]; norm_num; congr 2; ring
    have h2 : (2 - 2 * ‖(w.1 : E2)‖) * g (sidePoint k Φ r η i w) = g (sidePoint k Φ r η i w) := by
      rw [hw]; ring
    rw [h1, h2, h.flow.levelPoint_self (h.field_side i hw0) rfl]

/-- The slabs are closed embeddings. -/
theorem isEmbedding_saddleSlab (i : Fin m) :
    Topology.IsEmbedding (saddleSlab g Θ k Φ r η i) :=
  ((h.continuous_saddleSlab i).isClosedEmbedding fun _ _ e =>
    (h.saddleSlab_injective e).2).isEmbedding

/-- The images of different slabs are disjoint. -/
theorem disjoint_saddleSlab :
    Pairwise (Disjoint on fun i => range (saddleSlab g Θ k Φ r η i)) := fun _ _ hij =>
  disjoint_left.2 fun _ ⟨_, hw⟩ ⟨_, hw'⟩ => hij (h.saddleSlab_injective (hw.trans hw'.symm)).1

/-- The points of a slab on the orbit of a point off the axis, by the parameter. -/
theorem exists_slab_on_orbit (i : Fin m) {w : SlabPoint} (hw : (w.1 : E2) ≠ 0) {L : ℝ}
    (hL : L ∈ Ioc (0 : ℝ) 2) (hσ : |2 * ‖(w.1 : E2)‖ * w.2| ≤ L) :
    ∃ w' : SlabPoint, (w'.2 : ℝ) = 2 * ‖(w.1 : E2)‖ * w.2 / L ∧
      saddleSlab g Θ k Φ r η i w' = levelPoint g Θ
        (sideHeight g Θ (sidePoint k Φ r η i w) L) (sidePoint k Φ r η i w) := by
  have hn := norm_pos_iff.2 hw
  set w' : SlabPoint := (⟨(L / (2 * ‖(w.1 : E2)‖)) • (w.1 : E2), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_eq_abs, abs_of_pos (div_pos hL.1 (by positivity))]
      field_simp
      linarith [hL.2])⟩,
    ⟨2 * ‖(w.1 : E2)‖ * w.2 / L, abs_le.1 (by rw [abs_div, abs_of_pos hL.1, div_le_one hL.1]
                                              exact hσ)⟩)
  have hn' : 2 * ‖(w'.1 : E2)‖ = L := by
    show 2 * ‖(L / (2 * ‖(w.1 : E2)‖)) • (w.1 : E2)‖ = L
    rw [norm_smul, norm_eq_abs, abs_of_pos (div_pos hL.1 (by positivity))]
    field_simp
  have hw' : (w'.1 : E2) ≠ 0 := smul_ne_zero (div_pos hL.1 (by positivity)).ne' hw
  have hQ : sidePoint k Φ r η i w' = sidePoint k Φ r η i w := by
    rw [sidePoint, sidePoint]
    congr 1
    · rw [hn']
      show L * (2 * ‖(w.1 : E2)‖ * w.2 / L * η) = _
      field_simp [hL.1.ne']
    · show (r / ‖(w'.1 : E2)‖) • ((L / (2 * ‖(w.1 : E2)‖)) • (w.1 : E2)) = _
      rw [smul_smul, show ‖(w'.1 : E2)‖ = L / 2 by linarith]
      congr 1
      field_simp [hL.1.ne']
  refine ⟨w', rfl, ?_⟩
  rw [(h.saddleSlab_eq_levelPoint i hw').2, hQ, hn']

/-- **Below the level zero a slab is not left forwards.** -/
theorem exists_slab_eq_flow (i : Fin m) (w : SlabPoint) {t : ℝ} (ht : 0 ≤ t)
    (h0 : g (Θ t (saddleSlab g Θ k Φ r η i w)) ≤ 0) :
    ∃ w' : SlabPoint, saddleSlab g Θ k Φ r η i w' = Θ t (saddleSlab g Θ k Φ r η i w) ∧
      ((w.2 : ℝ) = 0 → (w'.2 : ℝ) = 0) ∧ (0 < t → |(w'.2 : ℝ)| < 1) := by
  have hs := abs_le.2 ⟨w.2.2.1, w.2.2.2⟩
  have hη := h.thickness_pos
  by_cases hw : (w.1 : E2) = 0
  · have haxis : ∀ σ, saddleSlab g Θ k Φ r η i (w.1, σ) = saddleBoxPoint k Φ i ((σ : ℝ) * η) 0 :=
      fun σ => saddleSlab_axis i hw
    refine ⟨(w.1, ⟨exp (-t) * w.2, abs_le.1 ?_⟩), ?_, fun e => by simp [e], fun h1 => ?_⟩
    · rw [abs_mul, abs_exp]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by linarith))).trans hs
    · refine (haxis _).trans ?_
      rw [saddleSlab_axis i hw,
        h.flow_saddlePoint (h.axis_bounds w) (by simp [h.radius_pos.le]) ?_
          (by simp [h.radius_pos.le]), smul_zero, mul_assoc]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by linarith))).trans
        (h.axis_bounds w)
    · show |exp (-t) * (w.2 : ℝ)| < 1
      rw [abs_mul, abs_exp]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le hs)
        (exp_lt_one_iff.2 (by linarith))
  obtain ⟨hex, hx⟩ := h.saddleSlab_eq_levelPoint i hw
  set q := sidePoint k Φ r η i w
  set x := saddleSlab g Θ k Φ r η i w
  have hn := norm_pos_iff.2 hw
  have hgx : g x = sideHeight g Θ q (2 * ‖(w.1 : E2)‖) := by
    rw [hx, IsHeightFlow.height_levelPoint hex]
  have hxv : v x ≠ 0 := by rw [hx]; exact h.flow.field_flow_ne_zero (h.field_side i hw) _
  have hle : g x ≤ g (Θ t x) := by simpa [h.flow.map_zero] using h.flow.monotone_height x ht
  have hw1 := mem_closedBall_zero_iff.1 w.1.2
  have hIcc : Icc (2 * ‖(w.1 : E2)‖) 2 ⊆ Ioc 0 2 := fun a ha =>
    ⟨lt_of_lt_of_le (by positivity) ha.1, ha.2⟩
  obtain ⟨L, hL, hLh⟩ : ∃ L ∈ Icc (2 * ‖(w.1 : E2)‖) 2, sideHeight g Θ q L = g (Θ t x) :=
    intermediate_value_Icc (by linarith) ((h.continuousOn_sideHeight q).mono hIcc)
      ⟨hgx ▸ hle, by simpa [sideHeight] using h0⟩
  obtain ⟨w', hw', hwx⟩ := h.exists_slab_on_orbit i hw (hIcc hL) (by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ‖(w.1 : E2)‖)]
    exact (mul_le_of_le_one_right (by positivity) hs).trans hL.1)
  refine ⟨w', ?_, fun e => by simp [hw', e], fun h1 => ?_⟩
  · have hex' : ∃ s, g (Θ s q) = g (Θ t x) :=
      ⟨t + levelTime g Θ (sideHeight g Θ q (2 * ‖(w.1 : E2)‖)) q, by
        rw [h.flow.map_add, hx]; rfl⟩
    rw [hwx, hLh]
    conv_rhs => rw [← h.flow.levelPoint_self (h.flow.field_flow_ne_zero hxv t) rfl]
    rw [h.flow.levelPoint_flow hxv ⟨t, rfl⟩, hx,
      h.flow.levelPoint_levelPoint (h.field_side i hw) (hx ▸ hex')]
  · have hlt : g x < g (Θ t x) := by
      simpa [h.flow.map_zero] using h.flow.strictMono_height hxv h1
    have hne : 2 * ‖(w.1 : E2)‖ < L := lt_of_le_of_ne hL.1 fun e => by
      rw [← e, ← hgx] at hLh; exact hlt.ne hLh
    rw [hw', abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * ‖(w.1 : E2)‖),
      abs_of_pos (hIcc hL).1, div_lt_one (hIcc hL).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hs) hne

/-- **Backwards a slab is left through a face, off the ascending disc.** -/
theorem exists_flow_face_eq (i : Fin m) {w : SlabPoint} (hs0 : (w.2 : ℝ) ≠ 0) :
    ∃ t, 0 ≤ t ∧ ∃ w' : SlabPoint, |(w'.2 : ℝ)| = 1 ∧
      saddleSlab g Θ k Φ r η i w' = Θ (-t) (saddleSlab g Θ k Φ r η i w) := by
  have hs := abs_le.2 ⟨w.2.2.1, w.2.2.2⟩
  have hpos := abs_pos.2 hs0
  by_cases hw : (w.1 : E2) = 0
  · have haxis : ∀ σ, saddleSlab g Θ k Φ r η i (w.1, σ) = saddleBoxPoint k Φ i ((σ : ℝ) * η) 0 :=
      fun σ => saddleSlab_axis i hw
    refine ⟨-log |(w.2 : ℝ)|, neg_nonneg.2 (log_nonpos hpos.le hs),
      (w.1, ⟨(w.2 : ℝ) / abs (w.2 : ℝ), abs_le.1 (by rw [abs_div, abs_abs, div_self hpos.ne'])⟩),
      by show abs ((w.2 : ℝ) / abs (w.2 : ℝ)) = 1; rw [abs_div, abs_abs, div_self hpos.ne'], ?_⟩
    rw [neg_neg]
    refine (haxis _).trans ?_
    rw [saddleSlab_axis i hw,
      h.flow_saddlePoint (h.axis_bounds w) (by simp [h.radius_pos.le]) ?_
        (by simp [h.radius_pos.le]), smul_zero, exp_neg, exp_log hpos]
    · congr 1; ring
    · rw [exp_neg, exp_log hpos, abs_mul, abs_of_pos h.thickness_pos,
        inv_mul_cancel_left₀ hpos.ne']
      linarith [h.thickness_pos]
  set q := sidePoint k Φ r η i w
  obtain ⟨hex, hx⟩ := h.saddleSlab_eq_levelPoint i hw
  have hw1 := mem_closedBall_zero_iff.1 w.1.2
  have hn := norm_pos_iff.2 hw
  set L := 2 * ‖(w.1 : E2)‖ * |(w.2 : ℝ)| with hLdef
  have hL : L ∈ Ioc (0 : ℝ) 2 := ⟨by positivity, by nlinarith⟩
  obtain ⟨w', hw', hwx⟩ := h.exists_slab_on_orbit i hw hL (by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ‖(w.1 : E2)‖)])
  have hmono := (h.strictMonoOn_sideHeight (h.field_side i hw) (h.side_mem i hw).2).monotoneOn hL
    ⟨by positivity, by linarith⟩ (mul_le_of_le_one_right (by positivity) hs)
  -- the orbit reaches the face
  have hex' : ∃ s, g (Θ s q) = sideHeight g Θ q L := by
    by_cases h1 : L ≤ 1
    · exact ⟨log L, by simp [sideHeight, h1]⟩
    · refine h.exists_time (h.side_mem i hw).1 (h.side_mem i hw).2.le ?_
      rw [sideHeight, if_neg h1]
      constructor <;> nlinarith [(h.side_mem i hw).2, hL.2, not_le.1 h1]
  refine ⟨levelTime g Θ (sideHeight g Θ q (2 * ‖(w.1 : E2)‖)) q -
    levelTime g Θ (sideHeight g Θ q L) q, sub_nonneg.2 ?_, w', ?_, ?_⟩
  · refine (h.flow.strictMono_height (h.field_side i hw)).le_iff_le.1 ?_
    show g (Θ _ q) ≤ g (Θ _ q)
    rw [IsHeightFlow.apply_levelTime hex', IsHeightFlow.apply_levelTime hex]
    exact hmono
  · rw [hw', abs_div, abs_of_pos hL.1, abs_mul, abs_of_pos (by positivity : 0 < 2 * ‖(w.1 : E2)‖),
      div_self hL.1.ne']
  · rw [hwx, hx, levelPoint, levelPoint, ← h.flow.map_add]
    congr 1
    ring

/-- The ascending disc comes from the saddle. -/
theorem tendsto_atBot_slab (i : Fin m) {w : SlabPoint} (hs : (w.2 : ℝ) = 0) :
    Tendsto (fun t => Θ t (saddleSlab g Θ k Φ r η i w)) atBot (𝓝 (p i)) := by
  by_cases hw : (w.1 : E2) = 0
  · rw [saddleSlab_axis i hw, hs, zero_mul, h.saddleBoxPoint_zero]
    simp [h.flow.flow_of_eq_zero (h.field_saddle i)]
  obtain ⟨-, hx⟩ := h.saddleSlab_eq_levelPoint i hw
  have hQ : sidePoint k Φ r η i w =
      saddleBoxPoint k Φ i 0 ((r / ‖(w.1 : E2)‖) • (w.1 : E2)) := by simp [sidePoint, hs]
  have h1 : Tendsto (fun t => Θ t (sidePoint k Φ r η i w)) atBot (𝓝 (p i)) :=
    hQ ▸ h.tendsto_atBot_plane (h.side_bounds hw).2.le
  rw [hx, levelPoint]
  simpa [comp_def, h.flow.map_add] using
    h1.comp (tendsto_atBot_add_const_right atBot _ tendsto_id)

/-- **The ascending discs lie in the slabs.** -/
theorem exists_slab_eq_of_tendsto (i : Fin m) {q : M} (hq : g q ≤ 0)
    (hlim : Tendsto (fun t => Θ t q) atBot (𝓝 (p i))) :
    ∃ w : SlabPoint, (w.2 : ℝ) = 0 ∧ saddleSlab g Θ k Φ r η i w = q := by
  have hev : ∀ᶠ t in atBot, Θ t q ∈ (Φ i).source ∧ ‖Φ i (Θ t q)‖ < r ∧
      ‖planePart (k i) (Φ i (Θ t q))‖ < r := by
    have h1 : Tendsto (fun t => Φ i (Θ t q)) atBot (𝓝 0) :=
      (h.chart i).apply_eq_zero ▸ ((Φ i).continuousAt (h.chart i).mem).tendsto.comp hlim
    have h2 := (((continuous_planePart (k i)).tendsto 0).comp h1).norm
    simp only [planePart_zero, norm_zero] at h2
    exact (hlim.eventually ((Φ i).open_source.mem_nhds (h.chart i).mem)).and
      ((h1.norm.eventually (eventually_lt_nhds (by simpa using h.radius_pos))).and
        (h2.eventually (eventually_lt_nhds h.radius_pos)))
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hev.and (eventually_le_atBot (0 : ℝ)))
  obtain ⟨⟨hsrc, -, hu⟩, hT0⟩ := hT T le_rfl
  set x := Φ i (Θ T q) with hx
  have hxk : x (k i) = 0 := (h.chart i).apply_eq_zero_of_backward h.flow
    (fun t ht => (hT t ht).1.1) fun t ht => (hT t ht).1.2.1.le
  have hr := h.radius_pos
  have hz : ‖(2 * r)⁻¹ • planePart (k i) x‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  set w : SlabPoint := (⟨(2 * r)⁻¹ • planePart (k i) x,
    mem_closedBall_zero_iff.2 (by linarith)⟩, ⟨0, by norm_num⟩)
  have hw : saddleSlab g Θ k Φ r η i w = Θ T q := by
    rw [saddleSlab, if_pos hz]
    show saddleBoxPoint k Φ i ((0 : ℝ) * η) ((2 * r) • (2 * r)⁻¹ • planePart (k i) x) = _
    rw [zero_mul, smul_inv_smul₀ (by positivity), saddleBoxPoint, ← hxk, axialPoint_planePart,
      (Φ i).left_inv hsrc]
  obtain ⟨w', hw', h0, -⟩ := h.exists_slab_eq_flow i w (neg_nonneg.2 hT0)
    (by rw [hw, h.flow.flow_neg_flow]; exact hq)
  exact ⟨w', h0 rfl, by rw [hw', hw, h.flow.flow_neg_flow]⟩

omit [CompactSpace M] in
/-- An orbit that runs into a saddle meets its axis. -/
theorem exists_axis_eq_of_tendsto (i : Fin m) {q : M} (hq : v q ≠ 0)
    (hlim : Tendsto (fun t => Θ t q) atTop (𝓝 (p i))) :
    ∃ t, ∃ w : SlabPoint, (w.1 : E2) = 0 ∧ (w.2 : ℝ) ≠ 0 ∧
      saddleSlab g Θ k Φ r η i w = Θ t q := by
  set x : ℝ → E3 := fun t => Φ i (Θ t q)
  have h1 : Tendsto x atTop (𝓝 0) :=
    (h.chart i).apply_eq_zero ▸ ((Φ i).continuousAt (h.chart i).mem).tendsto.comp hlim
  have h2 : ∀ᶠ t in atTop, Θ t q ∈ (Φ i).source ∧ |x t (k i)| < η :=
    (hlim.eventually ((Φ i).open_source.mem_nhds (h.chart i).mem)).and
      ((((PiLp.continuous_apply 2 _ (k i)).tendsto 0).comp h1).abs.eventually
        (eventually_lt_nhds (by simpa using h.thickness_pos)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 h2
  have hzero : planePart (k i) (x T) = 0 := by
    refine PiLp.ext fun l => ?_
    have h3 : Tendsto (fun t : ℝ => exp (t - T) * x T ((k i).succAbove l)) atTop (𝓝 0) := by
      refine (((PiLp.continuous_apply 2 _ ((k i).succAbove l)).tendsto 0).comp h1).congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      show x t ((k i).succAbove l) = _
      simp only [x]
      rw [(h.chart i).apply_flow h.flow ht fun u hu => (hT u hu.1).1, saddleFlow_apply]
      simp [saddleSign, Fin.succAbove_ne]
    by_contra hne
    have h4 : Tendsto (fun t : ℝ => exp (t - T) * |x T ((k i).succAbove l)|) atTop (𝓝 0) := by
      simpa [abs_mul] using h3.abs
    refine not_tendsto_atTop_of_tendsto_nhds h4 ?_
    exact (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr
      (fun t => by simp [sub_eq_add_neg]) |>.atTop_mul_const
        (abs_pos.2 (by simpa [planePart] using hne))
  refine ⟨T, (⟨0, by simp⟩, ⟨x T (k i) / η, abs_le.1 ?_⟩), rfl, div_ne_zero ?_ h.thickness_pos.ne',
    ?_⟩
  · rw [abs_div, abs_of_pos h.thickness_pos, div_le_one h.thickness_pos]
    exact (hT T le_rfl).2.le
  · intro e
    have hx0 : x T = 0 := by
      rw [← axialPoint_planePart (k i) (x T), hzero, e, axialPoint_zero]
    have hTp : Θ T q = p i := by
      rw [← (Φ i).left_inv (hT T le_rfl).1, show Φ i (Θ T q) = 0 from hx0, (h.chart i).symm_zero]
    exact h.flow.field_flow_ne_zero hq T (hTp ▸ h.field_saddle i)
  · rw [saddleSlab_axis i (w := (⟨0, by simp⟩, _)) rfl, saddleBoxPoint]
    show (Φ i).symm (axialPoint (k i) (x T (k i) / η * η) 0) = _
    rw [div_mul_cancel₀ _ h.thickness_pos.ne', ← hzero, axialPoint_planePart,
      (Φ i).left_inv (hT T le_rfl).1]

/-- **The open parts of the slabs are open.** -/
theorem isOpen_image_saddleSlab (i : Fin m) :
    IsOpen (saddleSlab g Θ k Φ r η i '' {w | ‖(w.1 : E2)‖ < 1 ∧ |(w.2 : ℝ)| < 1}) := by
  set N : Set (E2 × ℝ) := ball 0 1 ×ˢ Ioo (-1 : ℝ) 1
  have hN : IsOpen N := isOpen_ball.prod isOpen_Ioo
  let f : N → SlabPoint := fun y =>
    (⟨y.1.1, ball_subset_closedBall y.2.1⟩, ⟨y.1.2, Ioo_subset_Icc_self y.2.2⟩)
  have hf : Continuous f := by fun_prop
  have hfi : Injective f := fun a b e => Subtype.ext (Prod.ext (congrArg (fun w => (w.1 : E2)) e)
    (congrArg (fun w => (w.2 : ℝ)) e))
  have hrange : range f = {w | ‖(w.1 : E2)‖ < 1 ∧ |(w.2 : ℝ)| < 1} := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨mem_ball_zero_iff.1 y.2.1, abs_lt.2 y.2.2⟩
    · exact fun hw => ⟨⟨((w.1 : E2), (w.2 : ℝ)), mem_ball_zero_iff.2 hw.1, abs_lt.1 hw.2⟩, rfl⟩
  rw [← hrange, ← range_comp]
  refine (Brouwer.isOpenMap_of_continuous_of_injective (E := E2 × ℝ) (F := E3) (by simp)
    (H := EuclideanHalfSpace 3) (ι := fun y => y.1) continuous_subtype_val Subtype.val_injective
    (fun y => ?_) (fun q => ⟨chartAt (EuclideanHalfSpace 3) q, mem_chart_source _ q⟩)
    ((h.continuous_saddleSlab i).comp hf)
    (fun a b e => hfi (h.saddleSlab_injective e).2)).isOpen_range
  have : Nonempty N := ⟨y⟩
  exact ⟨hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

end IsSaddleTube

end Sutured
