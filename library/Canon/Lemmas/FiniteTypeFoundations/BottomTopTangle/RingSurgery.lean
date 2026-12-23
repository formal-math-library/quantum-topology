/-
Surgery along the round ring with framing zero does not give a homology cube.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingCoord
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Zero surgery along the round ring

When a space is made of the cube without a tube around the round ring and of a solid torus whose
meridians go to the parallels of framing zero, the angle about the ring extends over the solid
torus; as it winds once around a meridian of the ring, the first homology of the space does not
vanish.

## Main results

* `FiniteTypeFoundations.not_subsingleton_of_ringSurgery`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The direction of a non-zero complex number. -/
def direction : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by simp [Submonoid.unitSphere, z.2]⟩
  continuous_toFun := (continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun z => by
      simp [z.2]).subtype_mk fun z => by simp [Submonoid.unitSphere, z.2]

theorem direction_exp_arg (z : {z : ℂ // z ≠ 0}) : Circle.exp (z : ℂ).arg = direction z := by
  refine Subtype.ext ?_
  have h : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simp [z.2]
  show (Circle.exp (z : ℂ).arg : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
  rw [Circle.coe_exp, eq_div_iff h, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

/-- Lifts of one map to the line differ by a constant. -/
theorem lift_sub_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, Circle.exp (f x) = Circle.exp (g x))
    (x y : X) : f x - g x = f y - g y :=
  Circle.isCoveringMap_exp.const_of_comp (hf.sub hg)
    (fun a b => by simp only [Pi.sub_apply, Circle.exp_sub, h, div_self']) x y

/-- Every map of the plane to the circle lifts to the line. -/
theorem exists_lift_plane (g : C(ℝ × ℝ, Circle)) :
    ∃ L : C(ℝ × ℝ, ℝ), ∀ p, Circle.exp (L p) = g p := by
  obtain ⟨e₀, he⟩ := (Function.LeftInverse.surjective Circle.exp_arg) (g (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g (0, 0) e₀ he
  exact ⟨L, congrFun hL⟩

/-- The quotient map of the plane onto the torus. -/
theorem isQuotientMap_expProd :
    IsQuotientMap (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) :=
  (Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap).isQuotientMap
    (Circle.exp.continuous.prodMap Circle.exp.continuous)
    ((Function.LeftInverse.surjective Circle.exp_arg).prodMap
      (Function.LeftInverse.surjective Circle.exp_arg))

/-- The tube `J` is one around the round ring with the framing zero, in the cube. -/
structure IsRingTube (J : ℝ × ℂ → Space) : Prop where
  continuous : Continuous J
  periodic : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → J (t + 1, w) = J (t, w)
  injOn : InjOn J {p | p.1 ∈ Ico (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 2}
  mem_cube : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → J (t, w) ∈ standardCube
  core : ∀ t, J (t, 0) = ringCore t
  front : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ t, J (t, (ε : ℂ)) 1 < 0

namespace IsRingTube

variable {J : ℝ × ℂ → Space} (hJ : IsRingTube J)
include hJ

theorem map_add_int (t : ℝ) (m : ℤ) {w : ℂ} (hw : ‖w‖ ≤ 2) : J (t + m, w) = J (t, w) := by
  simpa using (Function.Periodic.int_mul (f := fun s => J (s, w)) (fun s => hJ.periodic s w hw) m t)

theorem map_fract (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) : J (Int.fract t, w) = J (t, w) := by
  conv_rhs => rw [← Int.fract_add_floor t]
  exact (hJ.map_add_int _ _ hw).symm

theorem eq_of_eq {t t' : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2)
    (h : J (t, w) = J (t', w')) : Int.fract t = Int.fract t' ∧ w = w' := by
  rw [← hJ.map_fract t hw, ← hJ.map_fract t' hw'] at h
  exact Prod.mk.inj (hJ.injOn (x₁ := (Int.fract t, w)) (x₂ := (Int.fract t', w'))
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hw⟩
    ⟨⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩, hw'⟩ h)

theorem ringCoord_ne_zero {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 2) (h0 : w ≠ 0) :
    ringCoord (J (t, w)) ≠ 0 := fun h => by
  obtain ⟨s, hs⟩ := ringCoord_eq_zero h
  exact h0 (hJ.eq_of_eq hw (by simp) (hs.trans (hJ.core s).symm)).2

theorem isOpen_image : IsOpen (J '' {p | ‖p.2‖ < 1}) := by
  have hU : {p : ℝ × ℂ | ‖p.2‖ < 1} =
      ⋃ a : ℝ, Ioo (a - 1 / 2) (a + 1 / 2) ×ˢ ball (0 : ℂ) 1 := by
    ext ⟨t, w⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_ball_zero_iff, mem_Ioo]
    exact ⟨fun h => ⟨t, ⟨by linarith, by linarith⟩, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [hU, image_iUnion]
  refine isOpen_iUnion fun a => Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [Complex.finrank_real_complex]) (isOpen_Ioo.prod isOpen_ball) hJ.continuous.continuousOn
    ?_
  rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ h
  rw [mem_ball_zero_iff] at hw hw'
  obtain ⟨e, rfl⟩ := hJ.eq_of_eq (le_of_lt (hw.trans one_lt_two))
    (le_of_lt (hw'.trans one_lt_two)) h
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 e
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by rw [← hm]; linarith [ht.1, ht'.2]
    have h2 : (m : ℝ) < 1 := by rw [← hm]; linarith [ht.2, ht'.1]
    norm_cast at h1 h2
    omega
  subst hm0
  exact Prod.ext (sub_eq_zero.1 (by simpa using hm)) rfl

/-- The tube as a map of a solid torus. -/
theorem exists_torus :
    ∃ P : C(Circle × closedBall (0 : ℂ) 1, Space), Function.Injective P ∧
      ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), P (Circle.exp (2 * Real.pi * t), w) = J (t, (w : ℂ)) := by
  let F : Circle × closedBall (0 : ℂ) 1 → Space := fun p =>
    J ((p.1 : ℂ).arg / (2 * Real.pi), (p.2 : ℂ))
  have hF : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      F (Circle.exp (2 * Real.pi * t), w) = J (t, (w : ℂ)) := by
    intro t w
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
    show J _ = _
    rw [hm, show (2 * Real.pi * t + m * (2 * Real.pi)) / (2 * Real.pi) = t + (m : ℝ) by
      field_simp]
    exact hJ.map_add_int t m ((mem_closedBall_zero_iff.1 w.2).trans one_le_two)
  have hq : IsQuotientMap (Prod.map Circle.exp (id : closedBall (0 : ℂ) 1 → _)) :=
    (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (Circle.exp.continuous.prodMap continuous_id)
      ((Function.LeftInverse.surjective Circle.exp_arg).prodMap Function.surjective_id)
  refine ⟨⟨F, hq.continuous_iff.2 ?_⟩, ?_, hF⟩
  · have e : F ∘ Prod.map Circle.exp id =
        fun p : ℝ × closedBall (0 : ℂ) 1 => J (p.1 / (2 * Real.pi), (p.2 : ℂ)) := by
      funext p
      show F (Circle.exp p.1, p.2) = _
      rw [← hF (p.1 / (2 * Real.pi)) p.2]
      congr 2
      field_simp
    rw [e]
    exact hJ.continuous.comp ((continuous_fst.div_const _).prodMk
      (continuous_subtype_val.comp continuous_snd))
  · rintro ⟨u, w⟩ ⟨u', w'⟩ h
    obtain ⟨e, e'⟩ := hJ.eq_of_eq ((mem_closedBall_zero_iff.1 w.2).trans one_le_two)
      ((mem_closedBall_zero_iff.1 w'.2).trans one_le_two) h
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 e
    refine Prod.ext ?_ (Subtype.ext e')
    rw [← Circle.exp_arg u, ← Circle.exp_arg u', Circle.exp_eq_exp]
    refine ⟨m, ?_⟩
    field_simp at hm
    linarith

/-- The parallel does not wind about the ring. -/
theorem parallel_lift_eq {L : C(ℝ × ℝ, ℝ)}
    (hL : ∀ (t θ : ℝ) (h : ringCoord (J (t, Circle.exp θ)) ≠ 0),
      Circle.exp (L (t, θ)) = direction ⟨ringCoord (J (t, Circle.exp θ)), h⟩) :
    L (1, 0) = L (0, 0) := by
  obtain ⟨ε, hε, hfront⟩ := hJ.front
  let r : ℝ → ℂ := fun x => ((max ε (min 1 x) : ℝ) : ℂ)
  have hr : ∀ x, ‖r x‖ ≤ 1 ∧ r x ≠ 0 := fun x => by
    have h0 : 0 < max ε (min 1 x) := lt_max_of_lt_left hε.1
    refine ⟨?_, by simpa [r] using h0.ne'⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact max_le hε.2 (min_le_left _ _)
  have hne : ∀ p : ℝ × ℝ, ringCoord (J (p.1, r p.2)) ≠ 0 := fun p =>
    hJ.ringCoord_ne_zero ((hr p.2).1.trans one_le_two) (hr p.2).2
  let g : C(ℝ × ℝ, Circle) := direction.comp
    ⟨fun p => ⟨ringCoord (J (p.1, r p.2)), hne p⟩,
      ((continuous_ringCoord.comp (hJ.continuous.comp (continuous_fst.prodMk
        (by fun_prop)))).subtype_mk _)⟩
  obtain ⟨K, hK⟩ := exists_lift_plane g
  -- close to the ring the parallel stays in front
  have hre : ∀ t, 0 < (ringCoord (J (t, (ε : ℂ)))).re := fun t => by
    simpa [ringCoord] using hfront t
  have hrε : r ε = (ε : ℂ) := by simp [r, hε.2]
  have hcε : Continuous fun t => ringCoord (J (t, (ε : ℂ))) :=
    continuous_ringCoord.comp (hJ.continuous.comp (continuous_id.prodMk continuous_const))
  have harg : Continuous fun t => (ringCoord (J (t, (ε : ℂ)))).arg :=
    continuous_iff_continuousAt.2 fun t =>
      ((Complex.continuousAt_arg (Or.inl (hre t))).tendsto.comp (hcε.tendsto t) :)
  have hεper : J (1, (ε : ℂ)) = J (0, (ε : ℂ)) := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num]
    exact hJ.periodic 0 _ (by rw [← hrε]; exact (hr ε).1.trans one_le_two)
  have h1 : K (1, ε) = K (0, ε) := by
    have e := lift_sub_eq (f := fun t => K (t, ε)) (by fun_prop) harg (fun t => by
      rw [hK, direction_exp_arg ⟨_, fun h => by simpa [h] using hre t⟩]
      refine congrArg direction (Subtype.ext ?_)
      show ringCoord (J (t, r ε)) = _
      rw [hrε]) 1 0
    simp only [hεper] at e
    linarith
  have h2 : K (1, 1) = K (0, 1) := by
    have hx : ∀ x, J (1, r x) = J (0, r x) := fun x => by
      rw [show (1 : ℝ) = 0 + 1 by norm_num]
      exact hJ.periodic 0 _ ((hr x).1.trans one_le_two)
    have e := lift_sub_eq (f := fun x => K (1, x)) (g := fun x => K (0, x)) (by fun_prop)
      (by fun_prop) (fun x => by
        rw [hK, hK]
        exact congrArg direction (Subtype.ext (congrArg ringCoord (hx x)))) 1 ε
    linarith
  have hr1 : r 1 = (Circle.exp 0 : ℂ) := by simp [r, max_eq_right hε.2]
  have e := lift_sub_eq (f := fun t => L (t, 0)) (g := fun t => K (t, 1)) (by fun_prop)
    (by fun_prop) (fun t => by
      rw [hK, hL t 0 (hJ.ringCoord_ne_zero (by simp) (by simp))]
      refine congrArg direction (Subtype.ext ?_)
      show ringCoord _ = ringCoord (J (t, r 1))
      rw [hr1]) 1 0
  linarith

/-- The angle about the ring on the boundary of the tube is a function of the angle around the
tube times the exponential of a real function. -/
theorem exists_boundary_angle :
    ∃ (a : C(Circle, Circle)) (Δ : C(Circle × Circle, ℝ)),
      ∀ (t θ : ℝ) (h : ringCoord (J (t, Circle.exp θ)) ≠ 0),
        a (Circle.exp θ) * Circle.exp (Δ (Circle.exp θ, Circle.exp (2 * Real.pi * t))) =
          direction ⟨ringCoord (J (t, Circle.exp θ)), h⟩ := by
  have hne : ∀ (t : ℝ) (z : Circle), ringCoord (J (t, z)) ≠ 0 := fun t z =>
    hJ.ringCoord_ne_zero (by rw [Circle.norm_coe]; norm_num) (Circle.coe_ne_zero z)
  let a : C(Circle, Circle) := direction.comp ⟨fun z => ⟨ringCoord (J (0, z)), hne 0 z⟩,
    (continuous_ringCoord.comp (hJ.continuous.comp
      (continuous_const.prodMk continuous_subtype_val))).subtype_mk _⟩
  let g : C(ℝ × ℝ, Circle) := direction.comp
    ⟨fun p => ⟨ringCoord (J (p.1, Circle.exp p.2)), hne _ _⟩,
      (continuous_ringCoord.comp (hJ.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))))).subtype_mk _⟩
  obtain ⟨L, hL⟩ := exists_lift_plane g
  have h10 : L (1, 0) = L (0, 0) := hJ.parallel_lift_eq fun t θ _ => hL (t, θ)
  have htper : ∀ t θ, L (t + 1, θ) = L (t, θ) := by
    intro t θ
    have e := lift_sub_eq (f := fun p : ℝ × ℝ => L (p.1 + 1, p.2)) (g := fun p => L p)
      (by fun_prop) L.continuous (fun p => by
        rw [hL, hL]
        exact congrArg direction (Subtype.ext (congrArg ringCoord
          (hJ.periodic p.1 _ (by rw [Circle.norm_coe]; norm_num))))) (t, θ) (0, 0)
    simp only [zero_add, h10, sub_self] at e
    linarith
  -- the part of the angle which depends on the position along the tube
  let δ : ℝ × ℝ → ℝ := fun p => L p - L (0, p.2)
  have hθper : ∀ t θ, δ (t, θ + 2 * Real.pi) = δ (t, θ) := by
    intro t θ
    have e := lift_sub_eq (f := fun p : ℝ × ℝ => L (p.1, p.2 + 2 * Real.pi)) (g := fun p => L p)
      (by fun_prop) L.continuous (fun p => by
        rw [hL, hL]
        exact congrArg direction (Subtype.ext (congrArg (fun z : Circle => ringCoord (J (p.1, z)))
          (Circle.periodic_exp p.2)))) (t, θ) (0, θ)
    simp only [δ]
    linarith
  have hδ : ∀ (t θ : ℝ) (m n : ℤ), δ (t + m, θ + n * (2 * Real.pi)) = δ (t, θ) := by
    intro t θ m n
    have h1 : ∀ s, δ (t + m, s) = δ (t, s) := fun s => by
      simpa [δ] using Function.Periodic.int_mul (f := fun x => L (x, s)) (fun x => htper x s) m t
    rw [h1]
    exact Function.Periodic.int_mul (f := fun x => δ (t, x)) (hθper t) n θ
  let Δ : Circle × Circle → ℝ := fun q => δ ((q.2 : ℂ).arg / (2 * Real.pi), (q.1 : ℂ).arg)
  have hΔ : ∀ t θ, Δ (Circle.exp θ, Circle.exp (2 * Real.pi * t)) = δ (t, θ) := by
    intro t θ
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
    show δ _ = _
    rw [hn, hm, show (2 * Real.pi * t + m * (2 * Real.pi)) / (2 * Real.pi) = t + (m : ℝ) by
      field_simp]
    exact hδ t θ m n
  have hc : Continuous Δ := isQuotientMap_expProd.continuous_iff.2 (by
    have e : Δ ∘ Prod.map Circle.exp Circle.exp =
        fun p : ℝ × ℝ => δ (p.2 / (2 * Real.pi), p.1) := by
      funext p
      rw [← hΔ]
      show Δ (Circle.exp p.1, Circle.exp p.2) = _
      congr 3
      field_simp
    rw [e]
    fun_prop)
  refine ⟨a, ⟨Δ, hc⟩, fun t θ _ => ?_⟩
  show a _ * Circle.exp (Δ _) = _
  rw [hΔ, Circle.exp_sub, hL, hL]
  exact mul_div_cancel (g (0, θ)) (g (t, θ))

end IsRingTube

variable {B : Type} [TopologicalSpace B] [T2Space B] {J : ℝ × ℂ → Space}

/-- The angle about the ring extends over the result of zero surgery. -/
theorem exists_angle_extension (hJ : IsRingTube J)
    (h : C(↥(standardCube \ J '' {p | ‖p.2‖ < 1}), B))
    (ν : C(Circle × closedBall (0 : ℂ) 1, B)) (hh : Function.Injective h)
    (hν : Function.Injective ν) (hcov : range h ∪ range ν = univ)
    (hmeet : ∀ q p, h q = ν p → ‖(p.2 : ℂ)‖ = 1)
    (hglue : ∀ (q : ↥(standardCube \ J '' {p | ‖p.2‖ < 1})) (t θ : ℝ), (q : Space) = J (t, (Circle.exp θ : ℂ)) → h q = ν (Circle.exp θ,
      ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)) :
    ∃ F : C(B, Circle), ∀ (q : ↥(standardCube \ J '' {p | ‖p.2‖ < 1}))
      (hq : ringCoord (q : Space) ≠ 0), F (h q) = direction ⟨ringCoord (q : Space), hq⟩ := by
  classical
  obtain ⟨a, Δ, hΔ⟩ := hJ.exists_boundary_angle
  let inc : Circle × Circle → Circle × closedBall (0 : ℂ) 1 := fun q =>
    (q.1, ⟨q.2, by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)
  have hinc : IsClosedEmbedding inc := Continuous.isClosedEmbedding
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
    fun q q' e => Prod.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => x.1) e)
      (Subtype.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) e))
  obtain ⟨D, hD⟩ := Δ.exists_extension hinc
  let ext : C(Circle × closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun p => a p.1 * Circle.exp (D p),
      (a.continuous.comp continuous_fst).mul (Circle.exp.continuous.comp D.continuous)⟩
  have hE : ∀ q : ↥(standardCube \ J '' {p | ‖p.2‖ < 1}), ringCoord (q : Space) ≠ 0 := fun q e => by
    obtain ⟨s, hs⟩ := ringCoord_eq_zero e
    exact q.2.2 ⟨(s, 0), by simp, (hJ.core s).trans hs.symm⟩
  let φ : C(↥(standardCube \ J '' {p | ‖p.2‖ < 1}), Circle) := direction.comp
    ⟨fun q => ⟨ringCoord (q : Space), hE q⟩,
      (continuous_ringCoord.comp continuous_subtype_val).subtype_mk _⟩
  have : CompactSpace ↥(standardCube \ J '' {p | ‖p.2‖ < 1}) :=
    isCompact_iff_compactSpace.1 ((isCompact_iff_compactSpace.2 compactSpace_standardCube).diff hJ.isOpen_image)
  have hcl : IsClosedEmbedding h := h.continuous.isClosedEmbedding hh
  have hcν : IsClosedEmbedding ν := ν.continuous.isClosedEmbedding hν
  let F : B → Circle := Function.extend ν ext (Function.extend h φ fun _ => 1)
  have hFν : ∀ p, F (ν p) = ext p := fun p => hν.extend_apply _ _ _
  have hFh : ∀ q, F (h q) = φ q := fun q => by
    by_cases hq : ∃ p, ν p = h q
    · obtain ⟨⟨z, w⟩, hp⟩ := hq
      have hw : ‖(w : ℂ)‖ = 1 := hmeet q _ hp.symm
      obtain ⟨θ, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg z
      obtain ⟨s, hs⟩ := Function.LeftInverse.surjective Circle.exp_arg
        (⟨w, mem_sphere_zero_iff_norm.2 hw⟩ : Circle)
      have hw' : (Circle.exp (2 * Real.pi * (s / (2 * Real.pi))) : ℂ) = w := by
        rw [show 2 * Real.pi * (s / (2 * Real.pi)) = s by field_simp, hs]
      have hmem : J (s / (2 * Real.pi), (Circle.exp θ : ℂ)) ∈
          standardCube \ J '' {p | ‖p.2‖ < 1} := by
        refine ⟨hJ.mem_cube _ _ (by rw [Circle.norm_coe]; norm_num), ?_⟩
        rintro ⟨⟨t, v⟩, hv, e⟩
        have := (hJ.eq_of_eq (le_of_lt (hv.trans one_lt_two))
          (by rw [Circle.norm_coe]; norm_num) e).2
        subst this
        simp at hv
      obtain rfl : q = ⟨_, hmem⟩ := hh (hp.symm.trans (by
        rw [hglue ⟨_, hmem⟩ _ θ rfl]
        exact congrArg ν (Prod.ext rfl (Subtype.ext hw'.symm))))
      rw [← hp, hFν]
      show a _ * Circle.exp (D (Circle.exp θ, w)) = _
      rw [show ((Circle.exp θ, w) : Circle × closedBall (0 : ℂ) 1) =
        inc (Circle.exp θ, Circle.exp (2 * Real.pi * (s / (2 * Real.pi)))) from
          Prod.ext rfl (Subtype.ext hw'.symm),
        show D (inc _) = Δ _ from DFunLike.congr_fun hD _]
      exact hΔ _ _ (hE ⟨_, hmem⟩)
    · show Function.extend ν ext _ (h q) = _
      rw [Function.extend_apply' _ _ _ hq]
      exact hh.extend_apply _ _ _
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl.isClosed_range hcν.isClosed_range
    · rw [continuousOn_iff_continuous_domRestrict, show (range h).domRestrict F =
        φ ∘ hcl.isEmbedding.toHomeomorph.symm from funext fun p => ?_]
      · exact φ.continuous.comp hcl.isEmbedding.toHomeomorph.symm.continuous
      · obtain ⟨q, rfl⟩ := hcl.isEmbedding.toHomeomorph.surjective p
        rw [Function.comp_apply, Homeomorph.symm_apply_apply]
        exact hFh q
    · rw [continuousOn_iff_continuous_domRestrict, show (range ν).domRestrict F =
        ext ∘ hcν.isEmbedding.toHomeomorph.symm from funext fun p => ?_]
      · exact ext.continuous.comp hcν.isEmbedding.toHomeomorph.symm.continuous
      · obtain ⟨q, rfl⟩ := hcν.isEmbedding.toHomeomorph.surjective p
        rw [Function.comp_apply, Homeomorph.symm_apply_apply]
        exact hFν q
  exact ⟨⟨F, hFc⟩, fun q _ => hFh q⟩

/-- **Zero surgery along the round ring gives no homology cube.** -/
theorem not_subsingleton_of_ringSurgery (hJ : IsRingTube J)
    (h : C(↥(standardCube \ J '' {p | ‖p.2‖ < 1}), B))
    (ν : C(Circle × closedBall (0 : ℂ) 1, B)) (hh : Function.Injective h)
    (hν : Function.Injective ν) (hcov : range h ∪ range ν = univ)
    (hmeet : ∀ q p, h q = ν p → ‖(p.2 : ℂ)‖ = 1)
    (hglue : ∀ (q : ↥(standardCube \ J '' {p | ‖p.2‖ < 1})) (t θ : ℝ), (q : Space) = J (t, (Circle.exp θ : ℂ)) → h q = ν (Circle.exp θ,
      ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)) :
    ¬ Subsingleton (firstHomology B) := by
  classical
  intro hB
  obtain ⟨F, hF⟩ := exists_angle_extension hJ h ν hh hν hcov hmeet hglue
  obtain ⟨P, hPinj, hP⟩ := hJ.exists_torus
  have hPA : ∀ x, x ∈ range P ↔ ∃ t, ∃ w : closedBall (0 : ℂ) 1, x = J (t, (w : ℂ)) := by
    intro x
    constructor
    · rintro ⟨⟨u, w⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u
      exact ⟨s / (2 * Real.pi), w, by rw [← hP]; congr 2; field_simp⟩
    · rintro ⟨t, w, rfl⟩
      exact ⟨_, hP t w⟩
  let O : Set Space := J '' {p | ‖p.2‖ < 1}
  let U : Set Space := {q | q ∈ standardCube ∧ ringCoord q ≠ 0}
  have hcP : IsClosedEmbedding P := P.continuous.isClosedEmbedding hPinj
  -- pushing the punctured tube out, the modulus of its disc coordinate moving linearly
  let shrink : ↥I × (Circle × closedBall (0 : ℂ) 1) → ℂ := fun p =>
    ((1 - (p.1 : ℝ) + (p.1 : ℝ) * ‖(p.2.2 : ℂ)‖⁻¹ : ℝ) : ℂ) * (p.2.2 : ℂ)
  have hshrink : ∀ p, ‖shrink p‖ ≤ 1 := fun p => by
    have hw : ‖(p.2.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2.2
    have h0 := norm_nonneg (p.2.2 : ℂ)
    obtain ⟨a0, a1⟩ := p.1.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (add_nonneg (sub_nonneg.2 a1) (mul_nonneg a0 (inv_nonneg.2 h0))), add_mul, mul_assoc]
    rcases h0.eq_or_lt with hz | hz
    · rw [← hz]
      simp
    · rw [inv_mul_cancel₀ hz.ne']
      nlinarith
  let Q : ↥I × (Circle × closedBall (0 : ℂ) 1) → Space := fun p =>
    P (p.2.1, ⟨shrink p, mem_closedBall_zero_iff.2 (hshrink p)⟩)
  let H : ↥I × Space → Space := fun q => Function.extend P (fun p => Q (q.1, p)) id q.2
  have hHP : ∀ s p, H (s, P p) = Q (s, p) := fun s p => hPinj.extend_apply _ _ _
  have hHout : ∀ s x, x ∉ O → H (s, x) = x := fun s x hx => by
    by_cases hr : x ∈ range P
    · obtain ⟨⟨u, w⟩, rfl⟩ := hr
      rw [hHP]
      have hw : ‖(w : ℂ)‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 w.2) (not_lt.1 fun hlt => hx ?_)
        obtain ⟨t, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u
        refine ⟨(t / (2 * Real.pi), (w : ℂ)), hlt, ?_⟩
        rw [← hP]
        congr 2
        field_simp
      refine congrArg P (Prod.ext rfl (Subtype.ext ?_))
      simp [shrink, hw]
    · exact Function.extend_apply' _ _ _ hr
  have hmaps : ∀ s, ∀ x ∈ U, H (s, x) ∈ U ∧ ((s : ℝ) = 1 → H (s, x) ∉ O) := by
    intro s x hx
    by_cases hr : x ∈ range P
    · obtain ⟨⟨u, w⟩, rfl⟩ := hr
      rw [hHP]
      obtain ⟨t, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u
      have eP : ∀ v : closedBall (0 : ℂ) 1,
          P (Circle.exp t, v) = J (t / (2 * Real.pi), (v : ℂ)) := fun v => by
        rw [← hP]; congr 2; field_simp
      have hw0 : (w : ℂ) ≠ 0 := fun e => hx.2 (by
        rw [eP, e, hJ.core]; exact ringCoord_ringCore _)
      have hpos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 hw0
      have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
      have hsum : 0 < 1 - (s : ℝ) + (s : ℝ) * ‖(w : ℂ)‖⁻¹ := by
        rcases s.2.2.lt_or_eq with hlt | heq
        · linarith [mul_nonneg s.2.1 (inv_nonneg.2 hpos.le)]
        · rw [heq]; simpa using inv_pos.2 hpos
      have hle : ‖shrink (s, Circle.exp t, w)‖ ≤ 2 := (hshrink _).trans one_le_two
      refine ⟨⟨?_, ?_⟩, fun hs1 => ?_⟩
      · show P _ ∈ standardCube
        rw [eP]
        exact hJ.mem_cube _ _ hle
      · show ringCoord (P _) ≠ 0
        rw [eP]
        exact hJ.ringCoord_ne_zero hle (mul_ne_zero (Complex.ofReal_ne_zero.2 hsum.ne') hw0)
      · show P _ ∉ O
        rw [eP]
        rintro ⟨⟨t', v⟩, hv, e⟩
        have hv' : v = shrink (s, Circle.exp t, w) :=
          (hJ.eq_of_eq (le_of_lt (hv.trans one_lt_two)) hle e).2
        have : ‖shrink (s, Circle.exp t, w)‖ = 1 := by
          simp [shrink, hs1, hpos.ne']
        rw [mem_ofPred_eq, hv'] at hv
        linarith
    · have hO : x ∉ O := fun ⟨⟨t, v⟩, hv, e⟩ =>
        hr ((hPA x).2 ⟨t, ⟨v, mem_closedBall_zero_iff.2 hv.le⟩, e.symm⟩)
      rw [hHout s x hO]
      exact ⟨hx, fun _ => hO⟩
  have hs : ContinuousOn H (univ ×ˢ (range P ∩ U)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let v : ↥((univ : Set ↥I) ×ˢ (range P ∩ U)) → ↥I × (Circle × closedBall (0 : ℂ) 1) := fun x =>
      (x.1.1, hcP.isEmbedding.toHomeomorph.symm ⟨x.1.2, x.2.2.1⟩)
    have hv : Continuous v := (continuous_fst.comp continuous_subtype_val).prodMk
      (hcP.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    have hPv : ∀ x, P (v x).2 = x.1.2 := fun x =>
      congrArg Subtype.val (hcP.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hv0 : ∀ x, ((v x).2.2 : ℂ) ≠ 0 := fun x e => x.2.2.2.2 (by
      obtain ⟨t, ht⟩ := Function.LeftInverse.surjective Circle.exp_arg (v x).2.1
      have hz : (v x).2 = (Circle.exp (2 * Real.pi * (t / (2 * Real.pi))), (v x).2.2) :=
        Prod.ext (by rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp, ht]) rfl
      rw [← hPv x, hz, hP, e, hJ.core]
      exact ringCoord_ringCore _)
    have hw : Continuous fun x => ((v x).2.2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hv))
    have hsc : Continuous fun x => shrink (v x) :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub
        (continuous_subtype_val.comp (continuous_fst.comp hv))).add
          ((continuous_subtype_val.comp (continuous_fst.comp hv)).mul
            (hw.norm.inv₀ fun x => norm_ne_zero_iff.2 (hv0 x))))).mul hw
    have hQ : Continuous fun x => Q (v x) :=
      P.continuous.comp ((continuous_fst.comp (continuous_snd.comp hv)).prodMk (hsc.subtype_mk _))
    exact hQ.congr fun x => ((congrArg (fun y => H (x.1.1, y)) (hPv x).symm).trans (hHP _ _)).symm
  have ht : ContinuousOn H (univ ×ˢ Oᶜ) :=
    continuous_snd.continuousOn.congr fun x hx => hHout x.1 x.2 hx.2
  have hHc : ContinuousOn H (univ ×ˢ U) := by
    intro x hx
    have h1 : ContinuousWithinAt H (univ ×ˢ (range P ∩ U)) x := by
      by_cases hr : x.2 ∈ range P
      · exact hs x ⟨hx.1, hr, hx.2⟩
      · exact continuousWithinAt_of_notMem_closure fun hc => hr (closure_minimal
          (fun y hy => hy.2.1) (hcP.isClosed_range.preimage continuous_snd) hc)
    have h2 : ContinuousWithinAt H (univ ×ˢ Oᶜ) x := by
      by_cases hr : x.2 ∈ O
      · exact continuousWithinAt_of_notMem_closure fun hc => closure_minimal
          (fun y hy => hy.2) (hJ.isOpen_image.isClosed_compl.preimage continuous_snd) hc hr
      · exact ht x ⟨hx.1, hr⟩
    refine (h1.union h2).mono fun y hy => ?_
    by_cases hr : y.2 ∈ O
    · obtain ⟨⟨t, w⟩, hw, e⟩ := hr
      exact Or.inl ⟨hy.1, (hPA _).2 ⟨t, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩, e.symm⟩, hy.2⟩
    · exact Or.inr ⟨hy.1, hr⟩
  let G : C(↥I × ↥U, ↥U) :=
    ⟨fun p => ⟨H (p.1, p.2.1), (hmaps p.1 _ p.2.2).1⟩,
      (hHc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun p => ⟨mem_univ _, p.2.2⟩).subtype_mk _⟩
  let φ : C(↥U, Circle) := direction.comp ⟨fun q => ⟨ringCoord q, q.2.2⟩,
    (continuous_ringCoord.comp continuous_subtype_val).subtype_mk _⟩
  let R : C(↥U, ↥(standardCube \ O)) :=
    ⟨fun x => ⟨H (1, x.1), ((hmaps 1 _ x.2).1).1, (hmaps 1 _ x.2).2 rfl⟩,
      (hHc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x => ⟨mem_univ _, x.2⟩).subtype_mk _⟩
  have hhom : φ.Homotopic (F.comp (h.comp R)) := by
    refine ⟨⟨φ.comp G, fun x => ?_, fun x => ?_⟩⟩
    · refine congrArg φ (Subtype.ext ?_)
      show H (0, x.1) = x.1
      by_cases hr : (x : Space) ∈ range P
      · obtain ⟨⟨u, w⟩, e⟩ := hr
        rw [← e, hHP]
        exact congrArg P (Prod.ext rfl (Subtype.ext (by simp [shrink])))
      · exact Function.extend_apply' _ _ _ hr
    · exact ((hF (R x) ((hmaps 1 _ x.2).1).2)).symm
  -- a small circle around the ring
  have hcoord : ∀ z : Circle,
      ringCoord !₂[1 / 2 + (z : ℂ).im / 4, -((z : ℂ).re / 4), 0] = (z : ℂ) / 4 := fun z => by
    have him := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
    simp only [ringCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (1 / 2 + (z : ℂ).im / 4) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 + (z : ℂ).im / 4) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    apply Complex.ext <;> simp
  let γ : C(Circle, ↥U) :=
    ⟨fun z => ⟨!₂[1 / 2 + (z : ℂ).im / 4, -((z : ℂ).re / 4), 0], by
      have him := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
      have hre := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
      refine ⟨⟨?_, ?_, by simp⟩, ?_⟩
      · simpa [abs_le] using (⟨by linarith, by linarith⟩ :
          -1 ≤ 1 / 2 + (z : ℂ).im / 4 ∧ 1 / 2 + (z : ℂ).im / 4 ≤ 1)
      · simp [abs_le]; constructor <;> linarith
      · rw [hcoord]; simp⟩, by fun_prop⟩
  have hφγ : φ.comp γ = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show ringCoord !₂[1 / 2 + (z : ℂ).im / 4, -((z : ℂ).re / 4), 0] /
      (‖ringCoord !₂[1 / 2 + (z : ℂ).im / 4, -((z : ℂ).re / 4), 0]‖ : ℂ) = z
    rw [hcoord]
    simp [Circle.norm_coe]
  have h0 : firstHomologyMap (φ.comp γ) (loopClassInt (Circle.loop 0 1)) = 0 := by
    have e : firstHomologyMap (φ.comp γ) = firstHomologyMap (F.comp ((h.comp R).comp γ)) :=
      SingularHomology.integralH1.map_eq_of_homotopic (hhom.comp (ContinuousMap.Homotopic.refl γ))
    rw [e]
    refine (SingularHomology.integralH1.map_comp_apply F ((h.comp R).comp γ) _).trans ?_
    exact (congrArg _ (Subsingleton.elim (α := firstHomology B) _ 0)).trans (map_zero _)
  rw [hφγ] at h0
  have h1 : loopClassInt (Circle.loop 0 1) = 0 := by
    rw [← h0]
    exact (LinearMap.congr_fun (SingularHomology.integralH1.map_id) _).symm
  simpa using mul_eq_zero_of_smul_loopClassInt_eq_zero (j := 1) (ContinuousMap.id Circle)
    (Circle.loop 0 1) rfl (fun _ => rfl) (by rw [h1]; exact zsmul_zero _)

end FiniteTypeFoundations

end
