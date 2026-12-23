/-
A row of clasps as a framed tangle and as a bottom-top tangle in the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Tube

/-!
# The tangle of a row of clasps

The tubes of a row of clasps make it a bottom-top tangle in the cube, and their cores with their
first disc directions a framed tangle in a box of width and height two, without closed components,
which is a surgery presentation of it.

## Main definitions

* `FiniteTypeFoundations.claspCore`, `claspFrame`: the cores and their framings, in the cube.
* `FiniteTypeFoundations.claspBottomTop g`: the row of `g` clasps as a bottom-top tangle.

## Main results

* `FiniteTypeFoundations.exists_claspTangle`: the framed tangle, with its arcs and framings.
* `FiniteTypeFoundations.isSurgeryPresentation_claspBottomTop`: it presents `claspBottomTop g`.
-/

open Set Real Topology
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

open Clasp

variable {g : ℕ}

/-- The core of a component of a row of clasps. -/
def claspCore (a : ArcIndex g g) (t : ℝ) : Space :=
  claspTube a (t, 0)

/-- The framing of a component of a row of clasps: horizontal, across the plane of its hook. -/
def claspFrame (a : ArcIndex g g) (t : ℝ) : Space :=
  !₂[2 / ((g : ℝ) + 1) * (discScale (hookParam t) * sin (Clasp.angle a (hookParam t))),
    -(discScale (hookParam t) * cos (Clasp.angle a (hookParam t))), 0]

theorem claspTube_real (a : ArcIndex g g) (t s : ℝ) :
    claspTube a (t, (s : ℂ)) = claspCore a t + (s / 12) • claspFrame a t := by
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [claspCore, claspFrame, claspTube, handlePoint, hookSize] <;>
    field_simp <;> ring

theorem contDiff_claspCore (a : ArcIndex g g) : ContDiff ℝ ∞ (claspCore a) :=
  (contDiff_claspTube a).comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_claspFrame (a : ArcIndex g g) : ContDiff ℝ ∞ (claspFrame a) := by
  have hT : ContDiff ℝ ∞ fun t : ℝ => hookParam t := by unfold hookParam; fun_prop
  have hD := contDiff_discScale.comp hT
  have hA := (contDiff_angle a).comp hT
  simp only [Function.comp_def] at hD hA
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [claspFrame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

theorem claspFrame_end (a : ArcIndex g g) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    claspFrame a t = !₂[0, -1, 0] := by
  have h6 : |hookParam t| = 6 := by rcases ht with rfl | rfl <;> norm_num [hookParam]
  have ho : outward (hookParam t) = 1 := outward_of_ge (by
    rw [hookRise_eq (by rw [h6]; norm_num), h6]; norm_num)
  simp [claspFrame, Clasp.angle, discScale, ho]
  norm_num

theorem isTubeAlong_claspTube (a : ArcIndex g g) (s : Set ℝ) :
    IsTubeAlong (claspCore a) (claspFrame a) s (claspTube a) := by
  refine ⟨contDiff_claspTube a, fun t _ => ⟨rfl, 1 / 12, 0, by norm_num, ?_⟩⟩
  rw [zero_smul, add_zero]
  have hline : HasDerivAt (fun x : ℝ => claspTube a (t, (x : ℂ)))
      (fderiv ℝ (claspTube a) (t, 0) (0, 1)) 0 := by
    have h := ((contDiff_claspTube a).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt
    exact h.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk Complex.ofRealCLM.hasDerivAt) (by simp)
  refine hline.unique ?_
  simp only [claspTube_real]
  simpa using (((hasDerivAt_id (0 : ℝ)).div_const 12).smul_const (claspFrame a t)).const_add
    (claspCore a t)

namespace Clasp

theorem deriv_hookSide_nonneg (T : ℝ) : 0 ≤ deriv hookSide T :=
  monotone_hookSide.deriv_nonneg

theorem deriv_hookSide_zero_pos : 0 < deriv hookSide 0 := by
  have h : HasDerivAt hookSide (2 * (deriv smoothTransition (1 / 2) * (1 / 2))) 0 := by
    have e : ((fun T : ℝ => (T + 1) / 2) 0) = 1 / 2 := by norm_num
    have h1 : HasDerivAt (fun T : ℝ => (T + 1) / 2) (1 / 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
    have h2 : HasDerivAt smoothTransition (deriv smoothTransition (1 / 2)) (1 / 2) :=
      (smoothTransition.contDiff (n := 1).differentiable one_ne_zero _).hasDerivAt
    exact ((h2.comp_of_eq 0 h1 e.symm).const_mul 2).sub_const 1
  rw [h.deriv]
  linarith [deriv_smoothTransition_pos (t := 1 / 2) (by norm_num) (by norm_num)]

/-- The height along a hook is stationary only at its lowest point. -/
theorem exists_hasDerivAt_hookHeight {T l : ℝ} (hl : l ∈ Ioc (0 : ℝ) (1 / 3)) (hT : T ≠ 0) :
    ∃ k ≠ 0, HasDerivAt (fun T => hookHeight T l) k T := by
  have hC : HasDerivAt hookSide (deriv hookSide T) T :=
    (contDiff_hookSide.differentiable (by simp) T).hasDerivAt
  have hR : HasDerivAt hookRise (hookSide T + T * deriv hookSide T) T := by
    exact (((hasDerivAt_id T).mul hC).sub_const 1).congr_deriv (by simp)
  have hs : HasDerivAt smoothTransition (deriv smoothTransition (hookRise T)) (hookRise T) :=
    (smoothTransition.contDiff (n := 1).differentiable one_ne_zero _).hasDerivAt
  have hm := ((hs.comp T hR).const_mul (1 / 3 - l)).const_add l
  have h := (hR.mul hm).const_mul (3 / 5)
  have hne : hookSide T + T * deriv hookSide T ≠ 0 := by
    have hd := deriv_hookSide_nonneg T
    rcases lt_or_gt_of_ne hT with h | h
    · have : hookSide T < 0 := by
        rcases le_or_gt T (-1) with h' | h'
        · rw [hookSide_of_le h']; norm_num
        · exact hookSide_zero ▸ hookSide_lt h'.le zero_le_one h
      nlinarith
    · have : 0 < hookSide T := by
        rcases le_or_gt 1 T with h' | h'
        · rw [hookSide_of_ge h']; norm_num
        · exact hookSide_zero ▸ hookSide_lt (by norm_num) h'.le h
      nlinarith
  have hpos : 0 ≤ hookRise T * deriv smoothTransition (hookRise T) := by
    rcases le_or_gt 0 (hookRise T) with h0 | h0
    · exact mul_nonneg h0 smoothTransition.monotone.deriv_nonneg
    · have e : smoothTransition =ᶠ[𝓝 (hookRise T)] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with y hy
        exact smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [e.deriv_eq, deriv_const, mul_zero]
  refine ⟨_, ?_, h⟩
  have hS := smoothTransition.nonneg (hookRise T)
  have hS' := smoothTransition.le_one (hookRise T)
  have hP : 0 < l + (1 / 3 - l) * smoothTransition (hookRise T) +
      (1 / 3 - l) * (hookRise T * deriv smoothTransition (hookRise T)) := by
    nlinarith [hl.1, hl.2]
  intro e
  have : (hookSide T + T * deriv hookSide T) * (l + (1 / 3 - l) * smoothTransition (hookRise T) +
      (1 / 3 - l) * (hookRise T * deriv smoothTransition (hookRise T))) = 0 := by
    simp only [Function.comp_apply] at e
    linear_combination (5 / 3) * e
  rcases mul_eq_zero.1 this with h | h
  exacts [hne h, hP.ne' h]

end Clasp

/-- The velocity of a core: vertical unless at the lowest point of the hook, and there horizontal
along the plane of the hook. -/
theorem deriv_claspCore (a : ArcIndex g g) (t : ℝ) :
    (hookParam t ≠ 0 → deriv (claspCore a) t 2 ≠ 0) ∧
    (hookParam t = 0 → ∃ k : ℝ, k ≠ 0 ∧
      deriv (claspCore a) t 0 = 2 / ((g : ℝ) + 1) * (k * cos (Clasp.angle a (hookParam t))) ∧
      deriv (claspCore a) t 1 = k * sin (Clasp.angle a (hookParam t))) := by
  have hd : HasDerivAt (claspCore a) (deriv (claspCore a) t) t :=
    ((contDiff_claspCore a).differentiable (by simp) t).hasDerivAt
  have hc : ∀ i, HasDerivAt (fun x => claspCore a x i) (deriv (claspCore a) t i) t := fun i => by
    simpa [Function.comp_def] using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ i).comp_hasDerivAt t hd
  have hp : HasDerivAt hookParam 12 t := by
    have h := (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul 6
    norm_num at h
    exact h
  have hs0 : faceSign a ≠ 0 := fun h => by simpa [h] using abs_faceSign a
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · obtain ⟨k, hk, hH⟩ := exists_hasDerivAt_hookHeight (l := 1 / 4) ⟨by norm_num, by norm_num⟩ hT
    have h2 : HasDerivAt (fun x => claspCore a x 2) (faceSign a * (k * 12)) t :=
      ((hH.comp t hp).const_mul (faceSign a)).congr_of_eventuallyEq (.of_forall fun x => by
        simp [claspCore, claspTube, handlePoint, hookSize])
    rw [(hc 2).unique h2]
    exact mul_ne_zero hs0 (mul_ne_zero hk (by norm_num))
  · set θ := Clasp.angle a (hookParam t) with hθ
    have hev : ∀ᶠ x in 𝓝 t, Clasp.angle a (hookParam x) = θ := by
      have hR : hookRise (hookParam t) < 2 := by rw [hT, hookRise]; norm_num
      filter_upwards [((contDiff_hookRise.continuous.comp' (show Continuous hookParam by
        unfold hookParam; fun_prop)).continuousAt (x := t)).eventually_lt_const hR] with x hx
      rw [hθ, Clasp.angle, Clasp.angle, outward_of_le (le_of_lt hx), outward_of_le hR.le]
    have hC : HasDerivAt (fun x => faceSign a * (1 / 4 * hookSide (hookParam x)))
        (faceSign a * (1 / 4 * (deriv hookSide 0 * 12))) t :=
      ((((contDiff_hookSide.differentiable (by simp) 0).hasDerivAt).comp_of_eq t hp hT.symm).const_mul
        (1 / 4)).const_mul (faceSign a)
    refine ⟨faceSign a * (1 / 4 * (deriv hookSide 0 * 12)), mul_ne_zero hs0 (mul_ne_zero
      (by norm_num) (mul_ne_zero deriv_hookSide_zero_pos.ne' (by norm_num))), ?_, ?_⟩
    · refine (hc 0).unique ?_
      refine ((((hC.mul_const (cos θ)).const_mul (2 / ((g : ℝ) + 1))).add_const
        (2 * (((pair a : ℕ) : ℝ) + 1) / ((g : ℝ) + 1) - 1))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x hx
      have hg : (g : ℝ) + 1 ≠ 0 := by positivity
      simp [claspCore, claspTube, handlePoint, hookSize, hx]
      field_simp
      ring
    · refine (hc 1).unique ((hC.mul_const (sin θ)).congr_of_eventuallyEq ?_)
      filter_upwards [hev] with x hx
      simp [claspCore, claspTube, handlePoint, hookSize, hx]

theorem deriv_claspCore_ne_zero (a : ArcIndex g g) (t : ℝ) : deriv (claspCore a) t ≠ 0 := by
  intro h
  obtain ⟨h2, h01⟩ := deriv_claspCore a t
  by_cases hT : hookParam t = 0
  · obtain ⟨k, hk, e0, e1⟩ := h01 hT
    simp [h, hk, show (g : ℝ) + 1 ≠ 0 by positivity] at e0 e1
    have := sin_sq_add_cos_sq (Clasp.angle a (hookParam t))
    rw [e0, e1] at this
    norm_num at this
  · exact h2 hT (by simp [h])

theorem claspFrame_not_tangent (a : ArcIndex g g) (t c : ℝ) :
    claspFrame a t ≠ c • deriv (claspCore a) t := by
  intro h
  have hd : discScale (hookParam t) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (discScale_mem (hookParam t)).1)
  have hsc := sin_sq_add_cos_sq (Clasp.angle a (hookParam t))
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  have h0 := congrArg (fun q : Space => q 0) h
  have h1 := congrArg (fun q : Space => q 1) h
  have h2 := congrArg (fun q : Space => q 2) h
  simp [claspFrame] at h0 h1 h2
  obtain ⟨hz, h01⟩ := deriv_claspCore a t
  have key : discScale (hookParam t) = 0 := by
    rcases h2 with rfl | h2
    · simp [hd, hg] at h0 h1
      rw [h0, h1] at hsc
      norm_num at hsc
    · obtain ⟨k, -, e0, e1⟩ := h01 (by by_contra hT; exact hz hT h2)
      rw [e0] at h0
      rw [e1] at h1
      field_simp at h0
      linear_combination sin (Clasp.angle a (hookParam t)) * h0 / 1 -
        cos (Clasp.angle a (hookParam t)) * h1 - discScale (hookParam t) * hsc
  exact hd key

/-- **The framed tangle of a row of clasps**, in the box of width and height two. -/
theorem exists_claspTangle (g : ℕ) : ∃ S : FramedTangleB (g + g) 0,
    AreTubesOf S (claspTube (g := g)) (fun j => j.elim0) ∧ S.width = 2 ∧ S.height = 2 ∧
      ∀ a, S.arc (finSumFinEquiv a) = (fun t => Knot.coords3 (claspCore a t) + (1, 0, 1)) ∧
        S.arcFrame (finSumFinEquiv a) = fun t => Knot.coords3 (claspFrame a t) := by
  obtain ⟨S, hS, -, -, hw, hh, hS'⟩ := exists_framedTangle_of_tubes (k := 0) claspCore claspFrame
    (fun j => j.elim0) (fun j => j.elim0) (claspTube (g := g)) (fun j => j.elim0)
    contDiff_claspCore contDiff_claspFrame (fun j => j.elim0) (fun j => j.elim0)
    (fun a t _ => deriv_claspCore_ne_zero a t) (fun j => j.elim0)
    (fun a t _ => claspFrame_not_tangent a t) (fun j => j.elim0)
    (fun a => claspFrame_end a (.inl rfl)) (fun a => claspFrame_end a (.inr rfl))
    (fun j => j.elim0) (fun j => j.elim0) (fun a => isTubeAlong_claspTube a _) (fun j => j.elim0)
    (fun a w hw => ⟨claspTube_zero a (hw.trans (by norm_num)),
      claspTube_one a (hw.trans (by norm_num))⟩)
    (fun a t ht w hw => claspTube_mem_openCube a ht hw) (fun j => j.elim0)
    (injOn_claspTube.mono fun p hp => hp.2) (fun p _ => p.1.elim0) (fun _ j => j.elim0)
  exact ⟨S, hS, hw, hh, hS'⟩

theorem claspTube_mem_standardCube (a : ArcIndex g g) (p : TubeDomain) :
    claspTube a ((p.1 : ℝ), (p.2 : ℂ)) ∈ standardCube := by
  have hw := mem_closedBall_zero_iff.1 p.2.2
  rcases eq_or_ne (p.1 : ℝ) 0 with h | h
  · rw [h, claspTube_zero a (hw.trans (by norm_num))]
    exact (mem_modelSurface_zero.1 (endPoint a false p.2).2).1
  rcases eq_or_ne (p.1 : ℝ) 1 with h' | h'
  · rw [h', claspTube_one a (hw.trans (by norm_num))]
    exact (mem_modelSurface_zero.1 (endPoint a true p.2).2).1
  obtain ⟨h0, h1, h2⟩ := claspTube_mem_openCube a
    ⟨p.1.2.1.lt_of_ne h.symm, p.1.2.2.lt_of_ne h'⟩ hw
  exact ⟨h0.le, h1.le, h2.le⟩

/-- A row of `g` clasps in the cube, as a bottom-top tangle. -/
def claspBottomTop (g : ℕ) : BottomTopTangle g g where
  toCobordism := cubeCobordism
  tube a := ⟨fun p => ⟨_, claspTube_mem_standardCube a p⟩,
    ((contDiff_claspTube a).continuous.comp (by fun_prop :
      Continuous fun p : TubeDomain => (((p.1 : ℝ), (p.2 : ℂ)) : ℝ × ℂ))).subtype_mk _⟩
  isEmbedding_tube := by
    have : T2Space cubeCobordism.carrier := cubeCobordism.isTopologicalManifold.t2Space
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_prod_of_discrete_left.2 fun a => ((contDiff_claspTube a).continuous.comp
        (by fun_prop : Continuous fun p : TubeDomain =>
          (((p.1 : ℝ), (p.2 : ℂ)) : ℝ × ℂ))).subtype_mk _
    · rintro ⟨a, t, w⟩ ⟨b, s, v⟩ e
      have h := injOn_claspTube (g := g) (x₁ := (a, (t : ℝ), (w : ℂ)))
        (x₂ := (b, (s : ℝ), (v : ℂ))) (mem_closedBall_zero_iff.1 w.2 : _)
        (mem_closedBall_zero_iff.1 v.2 : _) (congrArg Subtype.val e)
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, ht, hw⟩ := h
      exact Prod.ext rfl (Prod.ext (Subtype.ext ht) (Subtype.ext hw))
  tube_zero a w := Subtype.ext
    (claspTube_zero a ((mem_closedBall_zero_iff.1 w.2).trans (by norm_num)))
  tube_one a w := Subtype.ext
    (claspTube_one a ((mem_closedBall_zero_iff.1 w.2).trans (by norm_num)))
  tube_notMem a t w h0 h1 h := by
    refine (mem_boundary_standardCube _).1 h ?_
    exact claspTube_mem_openCube a
      ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
        t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩ (mem_closedBall_zero_iff.1 w.2)

/-- A framed tangle with the tubes of a row of clasps presents it. -/
theorem isSurgeryPresentation_claspBottomTop {S : FramedTangleB (g + g) 0}
    (hS : AreTubesOf S (claspTube (g := g)) fun j => j.elim0) :
    IsSurgeryOn S (claspBottomTop g) := by
  refine ⟨_, _, hS, ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩,
    fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a p e => Subtype.ext e, fun q j => j.elim0⟩
  exact Set.eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
    ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

end FiniteTypeFoundations

end
