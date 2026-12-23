/-
Families of links whose changes are three graphs in a disc of the shadow.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# Three graphs in a disc

A family of links rests outside a disc of the shadow.  Over the disc it has three runs: in affine
coordinates two standing ones are graphs over the first, of `β + G` above and of `β` below, and
the moving one is a graph over the second coordinate, above or below both.  So the standing runs
cross at the zeros of `G`, and where the moving run is upright it crosses them at its abscissa.

## Main definitions

* `FloerLinks.Sweep.crossCoord`: the coordinates of the shadow.
* `FloerLinks.Sweep.IsCrossBox`: such families.
* `FloerLinks.Sweep.IsBoxRegular`: simple zeros, off an upright moving run.

## Main results

* `FloerLinks.Sweep.IsCrossBox.exists_projection`: regular positions have regular shadows.
* `FloerLinks.Sweep.IsCrossBox.isDouble_zero`: zeros of `G` lie under crossings.
* `FloerLinks.Sweep.IsCrossBox.isDouble_static`: the double points outside are kept.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open Diagram (vertProj SameParam PlaneDiagram)
open Diagram.PlaneDiagram (OnArc InArc)
open FloerLinks.MoveStep (OnArcs InArcs)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The coordinates of the shadow of a point, about the point `o` of the plane. -/
def crossCoord (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) (p : Space) : ℝ × ℝ := T (vertProj p - o)

/-- Points of one shadow have one box point, and conversely. -/
theorem boxPoint_eq_iff {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane} {p q : Space} :
    crossCoord T o p = crossCoord T o q ↔ vertProj p = vertProj q := by
  simp [crossCoord]

/-- The velocity of the box point. -/
theorem hasDerivAt_boxPoint (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) {γ : ℝ → Space} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => crossCoord T o (γ s)) (T (vertProj (deriv γ t))) t := by
  have h : HasDerivAt (fun s => vertProj (γ s) - o) (vertProj (deriv γ t)) t :=
    (Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).sub_const o
  exact T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

variable {n : ℕ} {V : Type*}

/-- The family rests outside the disc and has over it the three runs: above `y = β x + G v x`,
below `y = β x`, and moving `x = E v y`, on the side `s` of the height. -/
structure IsCrossBox (Q : V → Link (𝓡 3) Space n) (I : Fin 3 → Fin n) (lo hi : Fin 3 → ℝ)
    (ctr : Plane) (R : ℝ) (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) (β : ℝ → ℝ) (G E : V → ℝ → ℝ)
    (s : ℝ) : Prop where
  /-- The runs are intervals. -/
  lt : ∀ q, lo q < hi q
  /-- They are shorter than a turn. -/
  short : ∀ q, hi q < lo q + 2 * Real.pi
  /-- They share no point. -/
  disjoint : ∀ q q' j θ, OnArc (I q) (lo q) (hi q) j θ → OnArc (I q') (lo q') (hi q') j θ → q = q'
  /-- The coordinates keep the orientation. -/
  orient : ∀ a b : Plane, 0 < Diagram.planeDet a b ↔
    0 < (T a).1 * (T b).2 - (T a).2 * (T b).1
  /-- They are what lies over the closed disc. -/
  closed_iff : ∀ v j θ, dist (vertProj (Q v j θ)) ctr ≤ R ↔ OnArcs I lo hi j θ
  /-- Their insides are what lies over the open disc. -/
  open_iff : ∀ v j θ, dist (vertProj (Q v j θ)) ctr < R ↔ InArcs I lo hi j θ
  /-- Outside nothing moves. -/
  static : ∀ v w j θ, ¬ InArcs I lo hi j θ → ⇑(Q v) j =ᶠ[𝓝 θ] ⇑(Q w) j
  /-- The gap is smooth. -/
  smooth_gap : ∀ v, ContDiff ℝ ∞ (G v)
  /-- The lower graph is smooth. -/
  smooth_base : ContDiff ℝ ∞ β
  /-- The moving graph is smooth. -/
  smooth_moving : ∀ v, ContDiff ℝ ∞ (E v)
  /-- The standing runs go forward. -/
  forward : ∀ v q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q),
    0 < (T (vertProj (deriv (Q v (I q)) θ))).1
  /-- Their abscissas do not move. -/
  abscissa : ∀ v w q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q),
    (crossCoord T o (Q v (I q) θ)).1 = (crossCoord T o (Q w (I q) θ)).1
  /-- The moving run goes down if it is above, up if below. -/
  moving : ∀ v, ∀ θ ∈ Icc (lo 2) (hi 2), s * (T (vertProj (deriv (Q v (I 2)) θ))).2 < 0
  /-- The upper run is the sum. -/
  upper : ∀ v, ∀ θ ∈ Icc (lo 0) (hi 0), (crossCoord T o (Q v (I 0) θ)).2 =
    β (crossCoord T o (Q v (I 0) θ)).1 + G v (crossCoord T o (Q v (I 0) θ)).1
  /-- The lower run is the base. -/
  lower : ∀ v, ∀ θ ∈ Icc (lo 1) (hi 1), (crossCoord T o (Q v (I 1) θ)).2 =
    β (crossCoord T o (Q v (I 1) θ)).1
  /-- The moving run is the third graph. -/
  third : ∀ v, ∀ θ ∈ Icc (lo 2) (hi 2), (crossCoord T o (Q v (I 2) θ)).1 =
    E v (crossCoord T o (Q v (I 2) θ)).2
  /-- The upper run is above the lower one. -/
  height : ∀ v, ∀ θ ∈ Icc (lo 0) (hi 0), ∀ η ∈ Icc (lo 1) (hi 1),
    Q v (I 1) η 2 < Q v (I 0) θ 2
  /-- The moving run is on the side `s` of both. -/
  height_moving : ∀ v q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q), ∀ η ∈ Icc (lo 2) (hi 2),
    0 < s * (Q v (I 2) η 2 - Q v (I q) θ 2)

/-- The zeros of the gap are simple, and where the moving run meets the standing ones it is
upright at the abscissa `e`, at which the gap does not vanish. -/
structure IsBoxRegular (β G E : ℝ → ℝ) (e : ℝ) : Prop where
  /-- The zeros are simple. -/
  simple : ∀ x, G x = 0 → deriv G x ≠ 0
  /-- The moving run is upright where it meets the others. -/
  band : ∀ x y, x = E y → (y = β x + G x ∨ y = β x) → x = e ∧ deriv E y = 0
  /-- No crossing is on it. -/
  off : G e ≠ 0

namespace IsCrossBox

variable {Q : V → Link (𝓡 3) Space n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {ctr : Plane}
  {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane} {β : ℝ → ℝ} {G E : V → ℝ → ℝ} {s : ℝ}
  (h : IsCrossBox Q I lo hi ctr R T o β G E s) {v w : V}

omit h in
/-- A point of an open run has a parameter in its interval with the same velocity. -/
theorem exists_inside (Q : V → Link (𝓡 3) Space n) {j : Fin n} {θ : ℝ} (v : V)
    (hj : InArcs I lo hi j θ) : ∃ q, ∃ u ∈ Ioo (lo q) (hi q), j = I q ∧
      SameParam j (I q) θ u ∧ Q v j θ = Q v (I q) u ∧ deriv (Q v j) θ = deriv (Q v (I q)) u := by
  obtain ⟨q, rfl, k, hk⟩ := hj
  refine ⟨q, _, hk, rfl, ⟨rfl, -k, by push_cast; ring⟩, (((Q v).periodic _).int_mul k θ).symm, ?_⟩
  conv_lhs => rw [← funext (((Q v).periodic (I q)).int_mul k), deriv_comp_add_const]

/-- The derivatives of the coordinates along a run. -/
theorem hasDerivAt_box (Q : V → Link (𝓡 3) Space n) (I : Fin 3 → Fin n) (T : Plane ≃L[ℝ] ℝ × ℝ)
    (o : Plane) (v : V) (q : Fin 3) (θ : ℝ) :
    HasDerivAt (fun u => (crossCoord T o (Q v (I q) u)).1)
        (T (vertProj (deriv (Q v (I q)) θ))).1 θ ∧
      HasDerivAt (fun u => (crossCoord T o (Q v (I q) u)).2)
        (T (vertProj (deriv (Q v (I q)) θ))).2 θ := by
  have hd := hasDerivAt_boxPoint T o (((Q v).contDiff (I q)).differentiable (by simp) θ)
  exact ⟨hd.fst, hd.snd⟩

include h

/-- The velocity of the upper run. -/
theorem deriv_upper {θ : ℝ} (hθ : θ ∈ Ioo (lo 0) (hi 0)) :
    (T (vertProj (deriv (Q v (I 0)) θ))).2 =
      (deriv β (crossCoord T o (Q v (I 0) θ)).1 + deriv (G v) (crossCoord T o (Q v (I 0) θ)).1) *
        (T (vertProj (deriv (Q v (I 0)) θ))).1 := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_box Q I T o v 0 θ
  have hb := ((h.smooth_base.differentiable (by simp) _).hasDerivAt.add
    ((h.smooth_gap v).differentiable (by simp) _).hasDerivAt).comp θ h₁
  exact h₂.unique (hb.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hθ)
    fun u hu => h.upper v u (Ioo_subset_Icc_self hu)))

/-- The velocity of the lower run. -/
theorem deriv_lower {θ : ℝ} (hθ : θ ∈ Ioo (lo 1) (hi 1)) :
    (T (vertProj (deriv (Q v (I 1)) θ))).2 =
      deriv β (crossCoord T o (Q v (I 1) θ)).1 * (T (vertProj (deriv (Q v (I 1)) θ))).1 := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_box Q I T o v 1 θ
  exact h₂.unique (((h.smooth_base.differentiable (by simp) _).hasDerivAt.comp θ h₁
    ).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hθ)
      fun u hu => h.lower v u (Ioo_subset_Icc_self hu)))

/-- The velocity of the moving run. -/
theorem deriv_third {θ : ℝ} (hθ : θ ∈ Ioo (lo 2) (hi 2)) :
    (T (vertProj (deriv (Q v (I 2)) θ))).1 =
      deriv (E v) (crossCoord T o (Q v (I 2) θ)).2 * (T (vertProj (deriv (Q v (I 2)) θ))).2 := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_box Q I T o v 2 θ
  exact h₁.unique ((((h.smooth_moving v).differentiable (by simp) _).hasDerivAt.comp θ h₂
    ).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hθ)
      fun u hu => h.third v u (Ioo_subset_Icc_self hu)))

/-- Every run moves in the shadow. -/
theorem velocity_ne_zero {q : Fin 3} {θ : ℝ} (hθ : θ ∈ Icc (lo q) (hi q)) :
    vertProj (deriv (Q v (I q)) θ) ≠ 0 := fun h0 => by
  rcases eq_or_ne q 2 with rfl | hq
  · have := h.moving v θ hθ
    simp [h0] at this
  · have := h.forward v q hq θ hθ
    simp [h0] at this

/-- A run does not meet itself in the shadow. -/
theorem injOn_box (v : V) (q : Fin 3) :
    InjOn (fun u => crossCoord T o (Q v (I q) u)) (Icc (lo q) (hi q)) := by
  intro x hx y hy e
  rcases eq_or_ne q 2 with rfl | hq
  · have hm : StrictAntiOn (fun u => s * (crossCoord T o (Q v (I 2) u)).2) (Icc (lo 2) (hi 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u _ =>
        ((hasDerivAt_box Q I T o v 2 u).2.const_mul s).continuousAt.continuousWithinAt)
        fun u hu => ?_
      rw [interior_Icc] at hu
      rw [((hasDerivAt_box Q I T o v 2 u).2.const_mul s).deriv]
      exact h.moving v u (Ioo_subset_Icc_self hu)
    exact hm.injOn hx hy (congrArg (fun p => s * p.2) e)
  · have hm : StrictMonoOn (fun u => (crossCoord T o (Q v (I q) u)).1) (Icc (lo q) (hi q)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u _ =>
        (hasDerivAt_box Q I T o v q u).1.continuousAt.continuousWithinAt) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_box Q I T o v q u).1.deriv]
      exact h.forward v q hq u (Ioo_subset_Icc_self hu)
    exact hm.injOn hx hy (congrArg Prod.fst e)

/-- Outside, position and velocity do not change. -/
theorem static_eq {j : Fin n} {θ : ℝ} (hj : ¬ InArcs I lo hi j θ) (v w : V) :
    Q v j θ = Q w j θ ∧ deriv (Q v j) θ = deriv (Q w j) θ :=
  ⟨(h.static v w j θ hj).eq_of_nhds, (h.static v w j θ hj).deriv_eq⟩

/-- Points of one shadow are both inside or both outside. -/
theorem inside_iff_of_eq {j l : Fin n} {θ η : ℝ}
    (e : vertProj (Q v j θ) = vertProj (Q v l η)) :
    InArcs I lo hi j θ ↔ InArcs I lo hi l η := by
  rw [← h.open_iff v, ← h.open_iff v, e]

variable {e : ℝ} (hreg : IsBoxRegular β (G v) (E v) e)

/-- **Crossings inside** are zeros of the gap or upright crossings of the moving run. -/
theorem inside_cases (hreg : IsBoxRegular β (G v) (E v) e) {q q' : Fin 3} {x y : ℝ}
    (hx : x ∈ Icc (lo q) (hi q)) (hy : y ∈ Icc (lo q') (hi q')) (hlt : q < q')
    (he : crossCoord T o (Q v (I q) x) = crossCoord T o (Q v (I q') y)) :
    (q = 0 ∧ q' = 1 ∧ G v (crossCoord T o (Q v (I q) x)).1 = 0) ∨
      (q' = 2 ∧ (crossCoord T o (Q v (I q) x)).1 = e ∧
        deriv (E v) (crossCoord T o (Q v (I q') y)).2 = 0) := by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 he
  have key : q' = 2 → q ≠ 2 := fun h2 hq => by subst hq h2; exact lt_irrefl _ hlt
  by_cases hq' : q' = 2
  · subst hq'
    right
    have hg : (crossCoord T o (Q v (I q) x)).2 = β (crossCoord T o (Q v (I q) x)).1 +
        G v (crossCoord T o (Q v (I q) x)).1 ∨
        (crossCoord T o (Q v (I q) x)).2 = β (crossCoord T o (Q v (I q) x)).1 := by
      fin_cases q
      · exact .inl (h.upper v x hx)
      · exact .inr (h.lower v x hx)
      · exact absurd rfl (key rfl)
    have ht := h.third v y hy
    rw [← e₁, ← e₂] at ht
    obtain ⟨h₁, h₂⟩ := hreg.band _ _ ht hg
    exact ⟨rfl, h₁, e₂ ▸ h₂⟩
  · left
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ q' = 1 := by
      revert hlt hq'
      fin_cases q <;> fin_cases q' <;> decide
    refine ⟨rfl, rfl, ?_⟩
    have hu := h.upper v x hx
    rw [e₂, h.lower v y hy, ← e₁] at hu
    linarith

include hreg in
/-- Runs that meet cross transversally. -/
theorem inside_transversal {q q' : Fin 3} {x y : ℝ} (hx : x ∈ Ioo (lo q) (hi q))
    (hy : y ∈ Ioo (lo q') (hi q')) (hlt : q < q')
    (he : crossCoord T o (Q v (I q) x) = crossCoord T o (Q v (I q') y)) :
    (T (vertProj (deriv (Q v (I q)) x))).1 * (T (vertProj (deriv (Q v (I q')) y))).2 -
      (T (vertProj (deriv (Q v (I q)) x))).2 * (T (vertProj (deriv (Q v (I q')) y))).1 ≠ 0 := by
  rcases h.inside_cases hreg (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hlt he with
    ⟨rfl, rfl, hz⟩ | ⟨rfl, hxe, hE⟩
  · have hne := hreg.simple _ hz
    have f₀ := (h.forward v 0 (by decide) x (Ioo_subset_Icc_self hx)).ne'
    have f₁ := (h.forward v 1 (by decide) y (Ioo_subset_Icc_self hy)).ne'
    rw [h.deriv_upper hx, h.deriv_lower hy, ← congrArg Prod.fst he]
    intro h0
    refine mul_ne_zero (mul_ne_zero f₀ f₁) hne ?_
    linear_combination -h0
  · have hq : q ≠ 2 := hlt.ne
    have f₀ := (h.forward v q hq x (Ioo_subset_Icc_self hx)).ne'
    have m := h.moving v y (Ioo_subset_Icc_self hy)
    rw [h.deriv_third hy, hE, zero_mul, mul_zero, sub_zero]
    exact mul_ne_zero f₀ fun h0 => by simp [h0] at m

/-- **A regular position has a regular shadow**, if one position has one outside. -/
theorem exists_projection (hw : ∃ P : PlaneDiagram n, P.IsProjectionOf (Q w))
    (hreg : IsBoxRegular β (G v) (E v) e) : ∃ P : PlaneDiagram n, P.IsProjectionOf (Q v) := by
  obtain ⟨P, hP⟩ := hw
  have hPfun : ∀ j, ⇑P j = fun u => vertProj (Q w j u) := fun j => funext (hP.1 j)
  have hPd : ∀ j u, deriv (P j) u = vertProj (deriv (Q w j) u) := fun j u => by
    rw [hPfun, Diagram.deriv_vertProj_comp (((Q w).contDiff j).differentiable (by simp) u)]
  refine ⟨_, PlaneDiagram.isProjectionOf_ofLink (Q v) (fun j t => ?_) (fun j l x y hxy hne => ?_)
    (fun j l m x y z h₁ h₂ => ?_)⟩
  · by_cases hj : InArcs I lo hi j t
    · obtain ⟨q, u, hu, -, -, -, hd⟩ := exists_inside Q v hj
      rw [hd]
      exact h.velocity_ne_zero (Ioo_subset_Icc_self hu)
    · rw [(h.static_eq hj v w).2, ← hPd]
      exact P.deriv_ne_zero j t
  · by_cases hj : InArcs I lo hi j x
    · obtain ⟨q, a, ha, -, sa, ea, da⟩ := exists_inside Q v hj
      obtain ⟨q', b, hb, -, sb, eb, db⟩ := exists_inside Q v ((h.inside_iff_of_eq hxy).1 hj)
      rw [ea, eb, ← boxPoint_eq_iff (T := T) (o := o)] at hxy
      rw [da, db, LinearIndependent.pair_iff]
      intro c d hcd
      have hne' : q ≠ q' := fun hq => by
        subst hq
        have := h.injOn_box v q (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hxy
        exact hne (this ▸ sa |>.trans sb.symm)
      have hdet : (T (vertProj (deriv (Q v (I q)) a))).1 *
          (T (vertProj (deriv (Q v (I q')) b))).2 - (T (vertProj (deriv (Q v (I q)) a))).2 *
          (T (vertProj (deriv (Q v (I q')) b))).1 ≠ 0 := by
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · exact h.inside_transversal hreg ha hb hlt hxy
        · exact fun h0 => h.inside_transversal hreg hb ha hlt hxy.symm (by linear_combination -h0)
      have hT := congrArg T hcd
      simp only [map_add, map_smul, map_zero] at hT
      obtain ⟨t₁, t₂⟩ := Prod.ext_iff.1 hT
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero] at t₁ t₂
      constructor
      · refine (mul_eq_zero.1 (?_ : c * _ = 0)).resolve_right hdet
        linear_combination (T (vertProj (deriv (Q v (I q')) b))).2 * t₁ -
          (T (vertProj (deriv (Q v (I q')) b))).1 * t₂
      · refine (mul_eq_zero.1 (?_ : d * _ = 0)).resolve_right hdet
        linear_combination (T (vertProj (deriv (Q v (I q)) a))).1 * t₂ -
          (T (vertProj (deriv (Q v (I q)) a))).2 * t₁
    · have hl := mt (h.inside_iff_of_eq hxy).2 hj
      rw [(h.static_eq hj v w).2, (h.static_eq hl v w).2, ← hPd, ← hPd]
      rw [(h.static_eq hj v w).1, (h.static_eq hl v w).1, ← hP.1, ← hP.1] at hxy
      exact P.transversal hxy hne
  · by_cases hj : InArcs I lo hi j x
    · have hl := (h.inside_iff_of_eq h₁).1 hj
      obtain ⟨q, a, ha, -, sa, ea, -⟩ := exists_inside Q v hj
      obtain ⟨q', b, hb, -, sb, eb, -⟩ := exists_inside Q v hl
      obtain ⟨q'', c, hc, -, sc, ec, -⟩ := exists_inside Q v ((h.inside_iff_of_eq h₂).1 hl)
      rw [ea, eb, ← boxPoint_eq_iff (T := T) (o := o)] at h₁
      rw [eb, ec, ← boxPoint_eq_iff (T := T) (o := o)] at h₂
      have same : ∀ {q : Fin 3} {j l : Fin n} {x y a b : ℝ}, a ∈ Ioo (lo q) (hi q) →
          b ∈ Ioo (lo q) (hi q) → crossCoord T o (Q v (I q) a) = crossCoord T o (Q v (I q) b) →
          SameParam j (I q) x a → SameParam l (I q) y b → SameParam j l x y :=
        fun ha hb e sa sb => (h.injOn_box v _ (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) e
          ▸ sa).trans sb.symm
      by_cases e₁ : q = q'
      · subst e₁; exact .inl (same ha hb h₁ sa sb)
      by_cases e₂ : q' = q''
      · subst e₂; exact .inr (.inl (same hb hc h₂ sb sc))
      by_cases e₃ : q = q''
      · subst e₃; exact .inr (.inr (same ha hc (h₁.trans h₂) sa sc))
      -- the three runs at one point
      exfalso
      have hall : ∀ p, ∃ u ∈ Ioo (lo p) (hi p),
          crossCoord T o (Q v (I p) u) = crossCoord T o (Q v (I q') b) := by
        intro p
        have hp : p = q ∨ p = q' ∨ p = q'' := by
          revert e₁ e₂ e₃
          fin_cases q <;> fin_cases q' <;> fin_cases q'' <;> fin_cases p <;> decide
        rcases hp with rfl | rfl | rfl
        exacts [⟨a, ha, h₁⟩, ⟨b, hb, rfl⟩, ⟨c, hc, h₂.symm⟩]
      obtain ⟨u₀, hu₀, p₀⟩ := hall 0
      obtain ⟨u₁, hu₁, p₁⟩ := hall 1
      obtain ⟨u₂, hu₂, p₂⟩ := hall 2
      rcases h.inside_cases hreg (Ioo_subset_Icc_self hu₀) (Ioo_subset_Icc_self hu₁) (by decide)
        (p₀.trans p₁.symm) with ⟨-, -, hz⟩ | ⟨h', -⟩
      · rcases h.inside_cases hreg (Ioo_subset_Icc_self hu₀) (Ioo_subset_Icc_self hu₂) (by decide)
          (p₀.trans p₂.symm) with ⟨-, h', -⟩ | ⟨-, hxe, -⟩
        · exact absurd h' (by decide)
        · exact hreg.off (hxe ▸ hz)
      · exact absurd h' (by decide)
    · have hl := mt (h.inside_iff_of_eq h₁).2 hj
      have hm := mt (h.inside_iff_of_eq h₂).2 hl
      rw [(h.static_eq hj v w).1, (h.static_eq hl v w).1, ← hP.1, ← hP.1] at h₁
      rw [(h.static_eq hl v w).1, (h.static_eq hm v w).1, ← hP.1, ← hP.1] at h₂
      exact P.no_triple h₁ h₂

/-- **Zeros of the gap lie under crossings.** -/
theorem isDouble_zero {x y : ℝ} (hx : x ∈ Icc (lo 0) (hi 0)) (hy : y ∈ Icc (lo 1) (hi 1))
    (e₁ : (crossCoord T o (Q v (I 0) x)).1 = (crossCoord T o (Q v (I 1) y)).1)
    (hz : G v (crossCoord T o (Q v (I 0) x)).1 = 0) :
    IsDouble (Q v) (Q v (I 0) x) ∧ IsDouble (Q v) (Q v (I 1) y) := by
  have e₂ : crossCoord T o (Q v (I 0) x) = crossCoord T o (Q v (I 1) y) := by
    refine Prod.ext e₁ ?_
    rw [h.upper v x hx, h.lower v y hy, hz, add_zero, e₁]
  have ep : planeProj (Q v (I 0) x) = planeProj (Q v (I 1) y) := by
    have e := boxPoint_eq_iff.1 e₂
    have c₀ := congrArg (fun p : Plane => p 0) e
    have c₁ := congrArg (fun p : Plane => p 1) e
    simp [vertProj] at c₀ c₁
    simp [planeProj, c₀, c₁]
  have hne : Q v (I 0) x ≠ Q v (I 1) y := fun e =>
    (h.height v x hx y hy).ne (congrArg (fun p : Space => p 2) e.symm)
  exact ⟨⟨mem_iUnion.2 ⟨_, x, rfl⟩, _, mem_iUnion.2 ⟨_, y, rfl⟩, hne.symm, ep.symm⟩,
    ⟨mem_iUnion.2 ⟨_, y, rfl⟩, _, mem_iUnion.2 ⟨_, x, rfl⟩, hne, ep⟩⟩

/-- **The double points outside are kept.** -/
theorem isDouble_static {j : Fin n} {θ : ℝ} (hj : ¬ InArcs I lo hi j θ) (v w : V)
    (hd : IsDouble (Q v) (Q v j θ)) : IsDouble (Q w) (Q w j θ) := by
  obtain ⟨-, z, hz, hne, hp⟩ := hd
  obtain ⟨l, η, rfl⟩ := mem_iUnion.1 hz
  have hl : ¬ InArcs I lo hi l η := by
    have hv : vertProj (Q v l η) = vertProj (Q v j θ) := by
      simp only [planeProj, Prod.mk.injEq] at hp
      ext i
      fin_cases i <;> simp [vertProj, hp.1, hp.2]
    exact mt (h.inside_iff_of_eq hv).1 hj
  rw [(h.static_eq hj v w).1, (h.static_eq hl v w).1] at hne hp
  exact ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, _, mem_iUnion.2 ⟨l, η, rfl⟩, hne, hp⟩

end IsCrossBox

end FloerLinks.Sweep

end
