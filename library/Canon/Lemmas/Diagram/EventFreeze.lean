/-
Freezing a smooth family of links in space at an event of its vertical projection.
-/
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Reidemeister.InscribedLink
import Canon.Lemmas.Diagram.DiscArcs
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Diagram.FamilyIsotopy
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp
import Canon.Lemmas.Reidemeister.Smooth.LocalTangency
import Canon.Lemmas.Diagram.PlaneDet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Freezing a family of links at an event of its projection

Let `F u` be a smooth family of systems of closed curves in `ℝ³` and let the vertical projection
of the link `F e` be in general position except over one point `x₀` of the plane (an event: a
cusp, a tangency or a triple point of the projection over `x₀`).  For two times `s`, `t` near `e`
and a function `χ` of the plane that is `1` near `x₀`, the hybrid

`τ ↦ F (s + (t - s) * χ (π (F e i τ))) i τ`

(`π` the vertical projection) is the link `F t` over the region where `χ = 1`, and the link `F s`
over the region where `χ = 0`.  This file shows that for `s`, `t` near `e`, the projection of
`F t` being in general position, the hybrid is a link whose projection is in general position,
and that it is joined to `F t` by the family of such links

`τ ↦ F (s + (t - s) * (χ (π (F e i τ)) + v * (1 - χ (π (F e i τ))))) i τ`, `0 ≤ v ≤ 1`.

## Main definitions and results

* `Diagram.freeze`: the family of curves above, as a function of `((s, t, v), τ)`.
* `Diagram.isGenericOn_freeze`: the projection of the frozen curves is in general position if it
  is so away from `x₀` and the projection of `F t` is in general position.
* `Diagram.eventually_freeze_injective`, `Diagram.eventually_freeze`: for `(s, t)` near `(e, e)`
  all the frozen curves, `0 ≤ v ≤ 1`, are links with projection in general position.
* `Diagram.exists_isProjectionOf_of_isGenericOn`: a system of closed curves in space that is a
  link with projection in general position is a link with a diagram.
* `Diagram.eventually_exists_freeze_family`: the frozen curves as a smooth family of links with
  plane diagrams, from the hybrid to `F t`.
* `Diagram.eventually_exists_hybrid`: the hybrid is a link with a plane diagram; its diagram is
  plane isotopic to the diagram of `F t` and has the overcrossings of the diagram of `F s` away
  from the event.
* `Diagram.IsEventTimeAt.isGenericOn`,
  `Diagram.IsEventTimeAt.exists_pos_forall_eq_of_mem_closedBall`: at an event time the curves are
  in general position away from the point of the event, which is their only double point in a
  disc round it.
* `Diagram.exists_hybrid_numberedIsotopic`: the hybrid link at an event time of a family of links.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

variable {n : ℕ} {F : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {e : ℝ}
  {χ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The family `F` of systems of closed curves in space, frozen at the time `e` by the function
`χ` of the plane: at the point `((s, t, v), τ)` the `i`-th curve is read at the time
`s + (t - s) * (χ x + v * (1 - χ x))`, where `x` is the vertical projection of the point
`F e i τ`.  For `v = 1` this is the system `F t`; for `v = 0` it is the hybrid that is `F t` over
the region where `χ = 1` and `F s` over the region where `χ = 0`. -/
def freeze (F : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin n) (z : (ℝ × ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  F (z.1.1 + (z.1.2.1 - z.1.1) *
    (χ (vertProj (F e i z.2)) + z.1.2.2 * (1 - χ (vertProj (F e i z.2))))) i z.2

/-- The frozen family at the two times `s = t = e` is the system `F e`. -/
theorem freeze_diag (i : Fin n) (v τ : ℝ) : freeze F e χ i ((e, e, v), τ) = F e i τ := by
  simp [freeze]

/-- The frozen family at `v = 1` is the system `F t`. -/
theorem freeze_one (i : Fin n) (s t τ : ℝ) : freeze F e χ i ((s, t, 1), τ) = F t i τ := by
  simp [freeze]

/-- The frozen family at `v = 0` is the hybrid of the systems `F s` and `F t`. -/
theorem freeze_zero (i : Fin n) (s t τ : ℝ) :
    freeze F e χ i ((s, t, 0), τ) = F (s + (t - s) * χ (vertProj (F e i τ))) i τ := by
  simp [freeze]

/-- Over the region where `χ = 1` the frozen family is the system `F t`. -/
theorem freeze_of_eq_one {i : Fin n} {τ : ℝ} (h : χ (vertProj (F e i τ)) = 1) (s t v : ℝ) :
    freeze F e χ i ((s, t, v), τ) = F t i τ := by
  simp [freeze, h]

/-- Over the region where `χ = 0` the hybrid is the system `F s`. -/
theorem freeze_zero_of_eq_zero {i : Fin n} {τ : ℝ} (h : χ (vertProj (F e i τ)) = 0) (s t : ℝ) :
    freeze F e χ i ((s, t, 0), τ) = F s i τ := by
  simp [freeze, h]

/-- The frozen family of a smooth family is smooth in all variables. -/
theorem contDiff_freeze (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hχ : ContDiff ℝ ∞ χ) (i : Fin n) : ContDiff ℝ ∞ (freeze F e χ i) := by
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => χ (vertProj (F e i z.2)) :=
    hχ.comp (vertProjL.contDiff.comp ((hF i).comp (contDiff_const.prodMk contDiff_snd)))
  have a1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1 := contDiff_fst.comp contDiff_fst
  have a2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have a3 : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  exact (hF i).comp
    ((a1.add ((a2.sub a1).mul (h1.add (a3.mul (contDiff_const.sub h1))))).prodMk contDiff_snd)

/-- The curves of the frozen family of a family of closed curves are closed. -/
theorem periodic_freeze (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) (i : Fin n)
    (a : ℝ × ℝ × ℝ) : Function.Periodic (fun x => freeze F e χ i (a, x)) (2 * Real.pi) := by
  intro x
  simp only [freeze]
  rw [hper e i x, hper _ i x]

/-- Near a point of the circles that the link `F e` carries over the open ball on which `χ = 1`,
the curves of the frozen family are the curves of the system `F t`. -/
theorem freeze_eventuallyEq {i : Fin n} (hcont : Continuous (F e i))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1) {τ : ℝ}
    (hτ : vertProj (F e i τ) ∈ Metric.ball x₀ ρ) (s t v : ℝ) :
    (fun x => freeze F e χ i ((s, t, v), x)) =ᶠ[𝓝 τ] F t i := by
  have hc : Continuous fun x => vertProj (F e i x) := vertProjL.continuous.comp hcont
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hτ)] with x hx
  exact freeze_of_eq_one (hχ1 _ hx) s t v

/-- The vertical projection of the frozen curves is in general position, if it is in general
position on the points of the circles that the link `F e` carries at distance at least `ρ / 2`
from `x₀`, the frozen curves are `ρ / 4`-close to `F e`, the function `χ` is `1` on the ball of
radius `ρ` round `x₀`, and the projection of the system `F t` is in general position. -/
theorem isGenericOn_freeze (hcont : ∀ i, Continuous (F e i)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1) {a : ℝ × ℝ × ℝ}
    (hclose : ∀ i τ, dist (vertProj (freeze F e χ i (a, τ))) (vertProj (F e i τ)) < ρ / 4)
    (hout : Reidemeister.IsGenericOn (2 * Real.pi) (fun i x => vertProj (freeze F e χ i (a, x)))
      fun i => {τ | ρ / 2 ≤ dist (vertProj (F e i τ)) x₀})
    (ht : Reidemeister.IsGenericOn (2 * Real.pi) (fun i x => vertProj (F a.2.1 i x))
      fun _ => univ) :
    Reidemeister.IsGenericOn (2 * Real.pi) (fun i x => vertProj (freeze F e χ i (a, x)))
      fun _ => univ := by
  have hin : ∀ i τ, dist (vertProj (freeze F e χ i (a, τ))) x₀ < 3 * ρ / 4 →
      vertProj (freeze F e χ i (a, τ)) = vertProj (F a.2.1 i τ) ∧
      deriv (fun x => vertProj (freeze F e χ i (a, x))) τ =
        deriv (fun x => vertProj (F a.2.1 i x)) τ := by
    intro i τ h
    have hτ : vertProj (F e i τ) ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball]
      have h1 := dist_triangle (vertProj (F e i τ)) (vertProj (freeze F e χ i (a, τ))) x₀
      have h2 := hclose i τ
      rw [dist_comm] at h2
      linarith
    have h1 := freeze_eventuallyEq (hcont i) hχ1 hτ a.1 a.2.1 a.2.2
    have h2 : (fun x => vertProj (freeze F e χ i (a, x))) =ᶠ[𝓝 τ]
        fun x => vertProj (F a.2.1 i x) := h1.fun_comp vertProj
    exact ⟨h2.eq_of_nhds, h2.deriv_eq⟩
  have hfar : ∀ i τ, ¬ dist (vertProj (freeze F e χ i (a, τ))) x₀ < 3 * ρ / 4 →
      ρ / 2 ≤ dist (vertProj (F e i τ)) x₀ := by
    intro i τ h
    have h1 := dist_triangle (vertProj (freeze F e χ i (a, τ))) (vertProj (F e i τ)) x₀
    have h2 := hclose i τ
    linarith
  refine ⟨fun i τ _ => ?_, fun i j σ _ τ _ hst hns => ?_, fun i j k σ _ τ _ υ _ h1 h2 => ?_⟩
  · by_cases h : dist (vertProj (freeze F e χ i (a, τ))) x₀ < 3 * ρ / 4
    · rw [(hin i τ h).2]
      exact ht.deriv_ne_zero i τ (mem_univ _)
    · exact hout.deriv_ne_zero i τ (hfar i τ h)
  · have hst' : vertProj (freeze F e χ i (a, σ)) = vertProj (freeze F e χ j (a, τ)) := hst
    by_cases h : dist (vertProj (freeze F e χ i (a, σ))) x₀ < 3 * ρ / 4
    · have h' : dist (vertProj (freeze F e χ j (a, τ))) x₀ < 3 * ρ / 4 := by rwa [← hst']
      obtain ⟨e1, e2⟩ := hin i σ h
      obtain ⟨e3, e4⟩ := hin j τ h'
      rw [e2, e4]
      exact ht.transversal i j σ (mem_univ _) τ (mem_univ _) (e1.symm.trans (hst'.trans e3)) hns
    · have h' : ¬ dist (vertProj (freeze F e χ j (a, τ))) x₀ < 3 * ρ / 4 := by rwa [← hst']
      exact hout.transversal i j σ (hfar i σ h) τ (hfar j τ h') hst hns
  · have h1' : vertProj (freeze F e χ i (a, σ)) = vertProj (freeze F e χ j (a, τ)) := h1
    have h2' : vertProj (freeze F e χ j (a, τ)) = vertProj (freeze F e χ k (a, υ)) := h2
    by_cases h : dist (vertProj (freeze F e χ i (a, σ))) x₀ < 3 * ρ / 4
    · have h' : dist (vertProj (freeze F e χ j (a, τ))) x₀ < 3 * ρ / 4 := by rwa [← h1']
      have h'' : dist (vertProj (freeze F e χ k (a, υ))) x₀ < 3 * ρ / 4 := by rwa [← h2']
      have e1 := (hin i σ h).1
      have e2 := (hin j τ h').1
      have e3 := (hin k υ h'').1
      exact ht.no_triple i j k σ (mem_univ _) τ (mem_univ _) υ (mem_univ _)
        (e1.symm.trans (h1'.trans e2)) (e2.symm.trans (h2'.trans e3))
    · have h' : ¬ dist (vertProj (freeze F e χ j (a, τ))) x₀ < 3 * ρ / 4 := by rwa [← h1']
      have h'' : ¬ dist (vertProj (freeze F e χ k (a, υ))) x₀ < 3 * ρ / 4 := by rwa [← h2']
      exact hout.no_triple i j k σ (hfar i σ h) τ (hfar j τ h') υ (hfar k υ h'') h1 h2

/-- A property of the points `(s, t, v)` that holds near every point `(e, e, v)`, `0 ≤ v ≤ 1`,
holds at all points `(s, t, v)`, `0 ≤ v ≤ 1`, with `(s, t)` near `(e, e)`. -/
theorem eventually_forall_mem_Icc_of_forall_eventually {P : ℝ × ℝ × ℝ → Prop} {e : ℝ}
    (h : ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ a in 𝓝 ((e, e, v) : ℝ × ℝ × ℝ), P a) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), ∀ v ∈ Icc (0 : ℝ) 1, P (p.1, p.2, v) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => ?_
  have hcont : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2) := by fun_prop
  exact (hcont.tendsto ((e, e), v)).eventually (h v hv)

/-- **Freezing at an event: the frozen curves are links.**  Let `F` be a smooth family of systems
of closed curves in space such that `F e` is a link, and let `χ` be a smooth function of the
plane.  Then for all `(s, t)` near `(e, e)` all the curve systems
`τ ↦ freeze F e χ i ((s, t, v), τ)`, `0 ≤ v ≤ 1`, are links. -/
theorem eventually_freeze_injective (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) (hχ : ContDiff ℝ ∞ χ)
    (hderiv : ∀ i τ, deriv (F e i) τ ≠ 0)
    (hinj : ∀ i j σ τ, F e i σ = F e j τ → SameParam i j σ τ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), ∀ v ∈ Icc (0 : ℝ) 1,
      (∀ i τ, deriv (fun x => freeze F e χ i ((p.1, p.2, v), x)) τ ≠ 0) ∧
      ∀ i j σ τ, freeze F e χ i ((p.1, p.2, v), σ) = freeze F e χ j ((p.1, p.2, v), τ) →
        SameParam i j σ τ := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hh : ∀ i, ContDiff ℝ 1 (freeze F e χ i) := fun i =>
    (contDiff_freeze hF hχ i).of_le (by simp)
  have hbase : ∀ (v : ℝ) i, (fun x => freeze F e χ i ((e, e, v), x)) = F e i := fun v i =>
    funext fun x => freeze_diag i v x
  have hA : ∀ v : ℝ, ∀ᶠ a in 𝓝 ((e, e, v) : ℝ × ℝ × ℝ),
      (∀ i, ∀ τ ∈ (univ : Set ℝ), deriv (fun x => freeze F e χ i (a, x)) τ ≠ 0) ∧
      ∀ i j, ∀ σ ∈ (univ : Set ℝ), ∀ τ ∈ (univ : Set ℝ),
        freeze F e χ i (a, σ) = freeze F e χ j (a, τ) →
          Reidemeister.SameParam (2 * Real.pi) i j σ τ := by
    intro v
    refine Reidemeister.eventually_injective_on hT hh (fun i a => periodic_freeze hper i a)
      (R := fun _ => univ) (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _) ?_ ?_
    · intro i τ _
      rw [hbase v i]
      exact hderiv i τ
    · intro i j σ _ τ _ hst
      rw [freeze_diag, freeze_diag] at hst
      exact hinj i j σ τ hst
  filter_upwards [eventually_forall_mem_Icc_of_forall_eventually fun v _ => hA v] with p hp v hv
  exact ⟨fun i τ => (hp v hv).1 i τ (mem_univ _),
    fun i j σ τ => (hp v hv).2 i j σ (mem_univ _) τ (mem_univ _)⟩

/-- **Freezing at an event: general position.**  Let `F` be a smooth family of systems of closed
curves in space such that the vertical projection of `F e` is in general position away from the
point `x₀` of the plane, and let `χ` be a smooth function of the plane that is `1` on a ball
round `x₀`.  Then for all `(s, t)` near `(e, e)` such that the projection of `F t` is in general
position, the projections of all the curve systems `τ ↦ freeze F e χ i ((s, t, v), τ)`,
`0 ≤ v ≤ 1`, are in general position. -/
theorem eventually_freeze (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1)
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F e i τ))
      fun i => {τ | vertProj (F e i τ) ≠ x₀}) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e),
      Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F p.2 i τ)) (fun _ => univ) →
      ∀ v ∈ Icc (0 : ℝ) 1, Reidemeister.IsGenericOn (2 * Real.pi)
        (fun i τ => vertProj (freeze F e χ i ((p.1, p.2, v), τ))) fun _ => univ := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcontF : ∀ i, Continuous (F e i) := fun i =>
    ((hF i).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hg : ∀ i, ContDiff ℝ 1 fun z => vertProj (freeze F e χ i z) := fun i =>
    vertProjL.contDiff.comp ((contDiff_freeze hF hχ i).of_le (by simp))
  have hperg : ∀ i a, Function.Periodic (fun x => vertProj (freeze F e χ i (a, x)))
      (2 * Real.pi) := fun i a x => congrArg vertProj (periodic_freeze hper i a x)
  have hR : ∀ i, IsClosed {τ | ρ / 2 ≤ dist (vertProj (F e i τ)) x₀} := fun i =>
    isClosed_le continuous_const ((vertProjL.continuous.comp (hcontF i)).dist continuous_const)
  have hRper : ∀ i τ (m : ℤ), τ ∈ {τ | ρ / 2 ≤ dist (vertProj (F e i τ)) x₀} →
      τ - m * (2 * Real.pi) ∈ {τ | ρ / 2 ≤ dist (vertProj (F e i τ)) x₀} := by
    intro i τ m hτ
    show ρ / 2 ≤ dist (vertProj (F e i (τ - m * (2 * Real.pi)))) x₀
    rw [(hper e i).sub_int_mul_eq m]
    exact hτ
  have hB : ∀ v : ℝ, ∀ᶠ a in 𝓝 ((e, e, v) : ℝ × ℝ × ℝ),
      Reidemeister.IsGenericOn (2 * Real.pi) (fun i x => vertProj (freeze F e χ i (a, x)))
        fun i => {τ | ρ / 2 ≤ dist (vertProj (F e i τ)) x₀} := by
    intro v
    refine Reidemeister.eventually_isGenericOn hT hg hperg hR hRper ?_
    have hfun : (fun i x => vertProj (freeze F e χ i ((e, e, v), x))) =
        fun i τ => vertProj (F e i τ) := by
      funext i x
      rw [freeze_diag]
    rw [hfun]
    refine hgen.mono fun i τ hτ h0 => ?_
    have hτ' : ρ / 2 ≤ dist (vertProj (F e i τ)) x₀ := hτ
    rw [h0, dist_self] at hτ'
    linarith
  have hC : ∀ v : ℝ, ∀ᶠ a in 𝓝 ((e, e, v) : ℝ × ℝ × ℝ), ∀ i τ,
      dist (vertProj (freeze F e χ i (a, τ))) (vertProj (F e i τ)) < ρ / 4 := by
    intro v
    refine eventually_all.2 fun i => ?_
    have := Reidemeister.eventually_forall_dist_lt hT (hg i).continuous (hperg i) (e, e, v)
      (by positivity : 0 < ρ / 4)
    filter_upwards [this] with a ha τ
    have h := ha τ
    rwa [freeze_diag] at h
  have hK := eventually_forall_mem_Icc_of_forall_eventually fun v _ => (hB v).and (hC v)
  filter_upwards [hK] with p hp ht v hv
  exact isGenericOn_freeze hcontF hχ1 (hp v hv).2 (hp v hv).1 ht

/-- A crossing of the projection of the frozen curves at a point of the circles that the link
`F e` carries outside the open disc of radius `ρ` round `x₀` has its other point outside the
closed disc, for all parameters near `(e, e, v₀)`, if the projection of `F e` is immersed away from
`x₀` and has no double point on the circle of radius `ρ` round `x₀`. -/
theorem eventually_forall_lt_dist_of_freeze_eq
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ ∞ χ)
    (himm : ∀ i τ, vertProj (F e i τ) ≠ x₀ → deriv (fun t => vertProj (F e i t)) τ ≠ 0)
    (hcirc : ∀ i j σ τ, vertProj (F e i σ) = vertProj (F e j τ) → ¬ SameParam i j σ τ →
      dist (vertProj (F e i σ)) x₀ ≠ ρ) (v₀ : ℝ) :
    ∀ᶠ a in 𝓝 ((e, e, v₀) : ℝ × ℝ × ℝ), ∀ i j σ τ, ρ ≤ dist (vertProj (F e i σ)) x₀ →
      vertProj (freeze F e χ i (a, σ)) = vertProj (freeze F e χ j (a, τ)) →
      ¬ SameParam i j σ τ → ρ < dist (vertProj (F e j τ)) x₀ := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcontF : ∀ i, Continuous fun τ => vertProj (F e i τ) := fun i =>
    vertProjL.continuous.comp ((hF i).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hg : ∀ i, ContDiff ℝ 1 fun z => vertProj (freeze F e χ i z) := fun i =>
    vertProjL.contDiff.comp ((contDiff_freeze hF hχ i).of_le (by simp))
  have hperg : ∀ i a, Function.Periodic (fun x => vertProj (freeze F e χ i (a, x)))
      (2 * Real.pi) := fun i a x => congrArg vertProj (periodic_freeze hper i a x)
  have hpere : ∀ i τ (m : ℤ), vertProj (F e i (τ - m * (2 * Real.pi))) = vertProj (F e i τ) :=
    fun i τ m => congrArg vertProj ((hper e i).sub_int_mul_eq m)
  obtain ⟨r, hr, hloc⟩ := Reidemeister.exists_pos_eventually_dslope_ne_zero hT hg hperg
    (R := fun i => {τ | ρ ≤ dist (vertProj (F e i τ)) x₀}) (a₀ := (e, e, v₀))
    (fun i => isClosed_le continuous_const ((hcontF i).dist continuous_const))
    (fun i τ m hτ => by
      show ρ ≤ dist (vertProj (F e i (τ - m * (2 * Real.pi)))) x₀
      rw [hpere]
      exact hτ)
    (fun i τ hτ => by
      have hfun : (fun x => vertProj (freeze F e χ i ((e, e, v₀), x))) =
          fun τ => vertProj (F e i τ) := by
        funext x
        rw [freeze_diag]
      rw [hfun]
      refine himm i τ fun h0 => ?_
      have hτ' : ρ ≤ dist (vertProj (F e i τ)) x₀ := hτ
      rw [h0, dist_self] at hτ'
      linarith)
  have hfar : ∀ i j, ∀ᶠ a in 𝓝 ((e, e, v₀) : ℝ × ℝ × ℝ), ∀ σ τ υ : ℝ,
      ¬ (ρ ≤ dist (vertProj (F e i σ)) x₀ ∧ dist (vertProj (F e j τ)) x₀ ≤ ρ ∧
        vertProj (freeze F e χ i (a, σ)) = vertProj (freeze F e χ j (a, τ)) ∧
        Reidemeister.FarApart (2 * Real.pi) r i j σ τ) := by
    intro i j
    refine Reidemeister.eventually_forall_not_of_periodic hT
      (P := fun a σ τ _ => ρ ≤ dist (vertProj (F e i σ)) x₀ ∧
        dist (vertProj (F e j τ)) x₀ ≤ ρ ∧
        vertProj (freeze F e χ i (a, σ)) = vertProj (freeze F e χ j (a, τ)) ∧
        Reidemeister.FarApart (2 * Real.pi) r i j σ τ) ?_ ?_ ?_ (fun _ _ _ _ _ hP => hP) ?_
    · refine (isClosed_le continuous_const (((hcontF i).comp (by fun_prop :
          Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => p.2.1)).dist continuous_const)).inter
        ((isClosed_le (((hcontF j).comp (by fun_prop :
          Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => p.2.2.1)).dist continuous_const)
            continuous_const).inter
        ((isClosed_eq ((hg i).continuous.comp (by fun_prop :
          Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => (p.1, p.2.1)))
          ((hg j).continuous.comp (by fun_prop :
          Continuous fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => (p.1, p.2.2.1)))).inter
        ((Reidemeister.isClosed_setOf_farApart (2 * Real.pi) r i j).preimage
          (f := fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop))))
    · rintro a σ τ υ m ⟨h1, h2, h3, h4⟩
      refine ⟨by rw [hpere]; exact h1, h2, ((hperg i a).sub_int_mul_eq m).trans h3, ?_⟩
      simpa using h4.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by rw [hpere]; exact h2, h3.trans ((hperg j a).sub_int_mul_eq m).symm, ?_⟩
      simpa using h4.sub_int_mul 0 m
    · rintro σ τ υ ⟨h1, h2, h3, h4⟩
      rw [freeze_diag, freeze_diag] at h3
      refine hcirc i j σ τ h3 (h4.not_sameParam hr) (le_antisymm ?_ h1)
      rw [h3]
      exact h2
  filter_upwards [hloc, eventually_all.2 fun i => eventually_all.2 (hfar i)]
    with a ha1 ha2 i j σ τ hσ hst hns
  by_contra hle
  rw [not_lt] at hle
  exact ha2 i j σ τ 0 ⟨hσ, hle, hst, Reidemeister.farApart_of_forall_dslope_ne_zero
    (f := fun i x => vertProj (freeze F e χ i (a, x))) (fun i => hperg i a) (ha1 i σ hσ) hst hns⟩

/-- A system of smooth closed curves in space that is a link and whose vertical projection is in
general position is a link with a plane diagram. -/
theorem exists_isProjectionOf_of_isGenericOn {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hper : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hderiv : ∀ i τ, deriv (c i) τ ≠ 0) (hinj : ∀ i j σ τ, c i σ = c j τ → SameParam i j σ τ)
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (c i τ)) fun _ => univ) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n), (∀ i τ, L i τ = c i τ) ∧ D.IsProjectionOf L := by
  have hd : ∀ i τ, deriv (fun x => vertProj (c i x)) τ = vertProj (deriv (c i) τ) := fun i τ =>
    deriv_vertProj_comp ((hc i).differentiable (by simp) τ)
  have himm : ∀ i τ, vertProj (deriv (Knot.Link.ofContDiff c hc hper hderiv hinj i) τ) ≠ 0 := by
    intro i τ
    show vertProj (deriv (c i) τ) ≠ 0
    rw [← hd]
    exact hgen.deriv_ne_zero i τ (mem_univ _)
  have htrans : ∀ i j σ τ, vertProj (Knot.Link.ofContDiff c hc hper hderiv hinj i σ) =
      vertProj (Knot.Link.ofContDiff c hc hper hderiv hinj j τ) → ¬ SameParam i j σ τ →
      LinearIndependent ℝ ![vertProj (deriv (Knot.Link.ofContDiff c hc hper hderiv hinj i) σ),
        vertProj (deriv (Knot.Link.ofContDiff c hc hper hderiv hinj j) τ)] := by
    intro i j σ τ hst hns
    show LinearIndependent ℝ ![vertProj (deriv (c i) σ), vertProj (deriv (c j) τ)]
    rw [← hd, ← hd]
    exact linearIndependent_of_planeDet_ne_zero
      (hgen.transversal i j σ (mem_univ _) τ (mem_univ _) hst hns)
  have htriple : ∀ i j k σ τ υ, vertProj (Knot.Link.ofContDiff c hc hper hderiv hinj i σ) =
      vertProj (Knot.Link.ofContDiff c hc hper hderiv hinj j τ) →
      vertProj (Knot.Link.ofContDiff c hc hper hderiv hinj j τ) =
        vertProj (Knot.Link.ofContDiff c hc hper hderiv hinj k υ) →
      SameParam i j σ τ ∨ SameParam j k τ υ ∨ SameParam i k σ υ := fun i j k σ τ υ h1 h2 =>
    hgen.no_triple i j k σ (mem_univ _) τ (mem_univ _) υ (mem_univ _) h1 h2
  exact ⟨Knot.Link.ofContDiff c hc hper hderiv hinj, PlaneDiagram.ofLink _ himm htrans htriple,
    fun _ _ => rfl, PlaneDiagram.isProjectionOf_ofLink _ himm htrans htriple⟩

/-- The vertical projection of a system of curves that is a link with a plane diagram is in
general position. -/
theorem isGenericOn_of_isProjectionOf {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) (hL : ∀ i τ, L i τ = c i τ) :
    Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (c i τ)) fun _ => univ := by
  have hfun : (fun i τ => vertProj (c i τ)) = fun i τ => vertProj (L i τ) := by
    funext i τ
    rw [hL]
  rw [hfun]
  exact (Reidemeister.isGeneric_of_isProjectionOf hD).isGenericOn _

/-- **The hybrid link at an event and its family.**  Let `F` be a smooth family of systems of
closed curves in space such that `F e` is a link whose vertical projection is in general position
away from the point `x₀` of the plane, and let `χ` be a smooth function of the plane that is `1`
on a ball round `x₀`.  Then for all `(s, t)` near `(e, e)` such that the projection of `F t` is in
general position there is a smooth family `G w` of links with plane diagrams `D w`, consisting of
the frozen curves with `v` a smooth function of `w` that is `0` for `w ≤ 0` and `1` for `w ≥ 1`:
the link `G 0` is the hybrid of `F s` and `F t`, and the link `G 1` is `F t`. -/
theorem eventually_exists_freeze_family
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1)
    (hderiv : ∀ i τ, deriv (F e i) τ ≠ 0)
    (hinj : ∀ i j σ τ, F e i σ = F e j τ → SameParam i j σ τ)
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F e i τ))
      fun i => {τ | vertProj (F e i τ) ≠ x₀}) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e),
      Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F p.2 i τ)) (fun _ => univ) →
      ∃ (G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : ℝ → PlaneDiagram n), (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2) ∧
        (∀ w, (D w).IsProjectionOf (G w)) ∧
        (∀ w i τ, G w i τ = freeze F e χ i ((p.1, p.2, Real.smoothTransition w), τ)) ∧
        (∀ i τ, G 0 i τ = F (p.1 + (p.2 - p.1) * χ (vertProj (F e i τ))) i τ) ∧
        ∀ i τ, G 1 i τ = F p.2 i τ := by
  filter_upwards [eventually_freeze_injective hF hper hχ hderiv hinj,
    eventually_freeze hF hper hρ hχ hχ1 hgen] with p hp1 hp2 ht
  have key : ∀ w : ℝ, ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n) (D : PlaneDiagram n),
      (∀ i τ, L i τ = freeze F e χ i ((p.1, p.2, Real.smoothTransition w), τ)) ∧
        D.IsProjectionOf L := by
    intro w
    have hw : Real.smoothTransition w ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w⟩
    exact exists_isProjectionOf_of_isGenericOn
      (fun i => (contDiff_freeze hF hχ i).comp (contDiff_const.prodMk contDiff_id))
      (fun i => periodic_freeze hper i _) (hp1 _ hw).1 (hp1 _ hw).2 (hp2 ht _ hw)
  choose G D hG hD using key
  refine ⟨G, D, fun i => ?_, hD, hG, fun i τ => ?_, fun i τ => ?_⟩
  · have hfun : (fun q : ℝ × ℝ => G q.1 i q.2) = fun q : ℝ × ℝ =>
        freeze F e χ i ((p.1, p.2, Real.smoothTransition q.1), q.2) :=
      funext fun q => hG q.1 i q.2
    rw [hfun]
    exact (contDiff_freeze hF hχ i).comp ((contDiff_const.prodMk (contDiff_const.prodMk
      (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk contDiff_snd)
  · rw [hG, Real.smoothTransition.zero, freeze_zero]
  · rw [hG, Real.smoothTransition.one, freeze_one]

/-- The overcrossings of the diagram of the hybrid of `F s` and `F t` and of the diagram of `F s`
agree at the points of the circles that the link `F e` carries outside the open disc of radius `ρ`
round `x₀`, if `χ` vanishes outside this disc and, both for the hybrid and for `F s`, a crossing of
the projection at such a point has its other point outside the closed disc. -/
theorem isOver_iff_of_freeze {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hχ0 : ∀ y, y ∉ Metric.ball x₀ ρ → χ y = 0) {s t : ℝ}
    (h1 : ∀ i j σ τ, ρ ≤ dist (vertProj (F e i σ)) x₀ →
      vertProj (freeze F e χ i ((s, t, 0), σ)) = vertProj (freeze F e χ j ((s, t, 0), τ)) →
      ¬ SameParam i j σ τ → ρ < dist (vertProj (F e j τ)) x₀)
    (h2 : ∀ i j σ τ, ρ ≤ dist (vertProj (F e i σ)) x₀ →
      vertProj (freeze F e χ i ((s, s, 0), σ)) = vertProj (freeze F e χ j ((s, s, 0), τ)) →
      ¬ SameParam i j σ τ → ρ < dist (vertProj (F e j τ)) x₀)
    {G L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {H D : PlaneDiagram n} (hH : H.IsProjectionOf G)
    (hG : ∀ i τ, G i τ = F (s + (t - s) * χ (vertProj (F e i τ))) i τ)
    (hD : D.IsProjectionOf L) (hL : ∀ i τ, L i τ = F s i τ) {i : Fin n} {τ : ℝ}
    (hτ : vertProj (F e i τ) ∉ Metric.ball x₀ ρ) : H.IsOver i τ ↔ D.IsOver i τ := by
  have hρτ : ρ ≤ dist (vertProj (F e i τ)) x₀ := by
    rw [Metric.mem_ball, not_lt] at hτ
    exact hτ
  have hGL : ∀ j σ, ρ ≤ dist (vertProj (F e j σ)) x₀ → G j σ = L j σ := by
    intro j σ h
    rw [hG, hL, hχ0 _ (by rw [Metric.mem_ball, not_lt]; exact h), mul_zero, add_zero]
  have hfz : ∀ j σ, freeze F e χ j ((s, t, 0), σ) = G j σ := fun j σ => by
    rw [freeze_zero, hG]
  have hfs : ∀ j σ, freeze F e χ j ((s, s, 0), σ) = L j σ := fun j σ => by
    rw [freeze_zero, hL, sub_self, zero_mul, add_zero]
  constructor
  · intro ho
    obtain ⟨j, σ, hc, hns⟩ := H.isOver_crossing ho
    have hc' : vertProj (G i τ) = vertProj (G j σ) := by
      rw [← hH.1, ← hH.1]
      exact hc
    have hσ : ρ < dist (vertProj (F e j σ)) x₀ :=
      h1 i j τ σ hρτ (by rw [hfz, hfz]; exact hc') hns
    have e1 := hGL i τ hρτ
    have e2 := hGL j σ hσ.le
    have hcD : D i τ = D j σ := by
      rw [hD.1, hD.1, ← e1, ← e2]
      exact hc'
    have hlt := (hH.2 i j τ σ hc hns).1 ho
    rw [e1, e2] at hlt
    exact (hD.2 i j τ σ hcD hns).2 hlt
  · intro ho
    obtain ⟨j, σ, hc, hns⟩ := D.isOver_crossing ho
    have hc' : vertProj (L i τ) = vertProj (L j σ) := by
      rw [← hD.1, ← hD.1]
      exact hc
    have hσ : ρ < dist (vertProj (F e j σ)) x₀ :=
      h2 i j τ σ hρτ (by rw [hfs, hfs]; exact hc') hns
    have e1 := hGL i τ hρτ
    have e2 := hGL j σ hσ.le
    have hcH : H i τ = H j σ := by
      rw [hH.1, hH.1, e1, e2]
      exact hc'
    have hlt := (hD.2 i j τ σ hc hns).1 ho
    rw [← e1, ← e2] at hlt
    exact (hH.2 i j τ σ hcH hns).2 hlt

/-- **Freezing at an event: the hybrid link.**  Let `F` be a smooth family of systems of closed
curves in space such that `F e` is a link whose vertical projection is in general position away
from the point `x₀` of the plane and has no double point on the circle of radius `ρ` round `x₀`,
and let `χ` be a smooth function of the plane that is `1` on a ball round `x₀` and `0` outside the
open disc of radius `ρ` round `x₀`.  Then for all `(s, t)` near `(e, e)` the hybrid
`τ ↦ F (s + (t - s) * χ (π (F e i τ))) i τ` of `F s` and `F t` is a link `G`; if `F s` and `F t`
are links with plane diagrams `D` and `D'`, the link `G` has a plane diagram that is plane
isotopic to `D'` and has the overcrossings of `D` at the points of the circles that `F e` carries
outside the open disc. -/
theorem eventually_exists_hybrid (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {ρ₁ ρ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : 0 < ρ) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ x ∈ Metric.ball x₀ ρ₁, χ x = 1) (hχ0 : ∀ y, y ∉ Metric.ball x₀ ρ → χ y = 0)
    (hderiv : ∀ i τ, deriv (F e i) τ ≠ 0)
    (hinj : ∀ i j σ τ, F e i σ = F e j τ → SameParam i j σ τ)
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F e i τ))
      fun i => {τ | vertProj (F e i τ) ≠ x₀})
    (hcirc : ∀ i j σ τ, vertProj (F e i σ) = vertProj (F e j τ) → ¬ SameParam i j σ τ →
      dist (vertProj (F e i σ)) x₀ ≠ ρ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e),
      ∃ G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i τ, G i τ = F (p.1 + (p.2 - p.1) * χ (vertProj (F e i τ))) i τ) ∧
        ∀ (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (D D' : PlaneDiagram n), D.IsProjectionOf L → (∀ i τ, L i τ = F p.1 i τ) →
          D'.IsProjectionOf L' → (∀ i τ, L' i τ = F p.2 i τ) →
          ∃ H : PlaneDiagram n, H.IsProjectionOf G ∧ H.NumberedIsotopic D' ∧
            ∀ i τ, vertProj (F e i τ) ∉ Metric.ball x₀ ρ → (H.IsOver i τ ↔ D.IsOver i τ) := by
  have hmix := eventually_forall_lt_dist_of_freeze_eq hF hper hρ hχ
    (fun i τ h => hgen.deriv_ne_zero i τ h) hcirc 0
  have hc1 : Continuous fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
  have hc2 : Continuous fun p : ℝ × ℝ => ((p.1, p.1, 0) : ℝ × ℝ × ℝ) := by fun_prop
  filter_upwards [eventually_freeze_injective hF hper hχ hderiv hinj,
    eventually_exists_freeze_family hF hper hρ₁ hχ hχ1 hderiv hinj hgen,
    (hc1.tendsto (e, e)).eventually hmix, (hc2.tendsto (e, e)).eventually hmix]
    with p hp1 hp2 hm1 hm2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hform : ∀ i τ, freeze F e χ i ((p.1, p.2, 0), τ) =
      F (p.1 + (p.2 - p.1) * χ (vertProj (F e i τ))) i τ := fun i τ => freeze_zero i p.1 p.2 τ
  refine ⟨Knot.Link.ofContDiff (fun i τ => freeze F e χ i ((p.1, p.2, 0), τ))
    (fun i => (contDiff_freeze hF hχ i).comp (contDiff_const.prodMk contDiff_id))
    (fun i => periodic_freeze hper i _) (hp1 0 h0).1 (hp1 0 h0).2, hform, ?_⟩
  intro L L' D D' hD hL hD' hL'
  obtain ⟨G, DG, hGs, hDG, -, hG0, hG1⟩ := hp2 (isGenericOn_of_isProjectionOf hD' hL')
  have h01 : (DG 0).NumberedIsotopic (DG 1) :=
    numberedIsotopic_of_family G hGs zero_le_one DG fun u _ => hDG u
  have hGL : G 1 = L' := Knot.Link.ext fun i τ => (hG1 i τ).trans (hL' i τ).symm
  have hG0' : G 0 = Knot.Link.ofContDiff (fun i τ => freeze F e χ i ((p.1, p.2, 0), τ))
      (fun i => (contDiff_freeze hF hχ i).comp (contDiff_const.prodMk contDiff_id))
      (fun i => periodic_freeze hper i _) (hp1 0 h0).1 (hp1 0 h0).2 :=
    Knot.Link.ext fun i τ => (hG0 i τ).trans (hform i τ).symm
  have h1 := hDG 1
  rw [hGL] at h1
  rw [h1.diagram_eq hD'] at h01
  have h0' := hDG 0
  rw [hG0'] at h0'
  exact ⟨DG 0, h0', h01, fun i τ hτ => isOver_iff_of_freeze hχ0 hm1 hm2 h0' hform hD hL hτ⟩

/-- Closed curves take the same value at two parameter points that are the same point of the
circles. -/
theorem apply_eq_of_sameParam_of_periodic {E : Type*} {γ : Fin n → ℝ → E}
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : γ i s = γ j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs]
  exact (hper i).int_mul k t

/-- At an event time the curves are in general position away from the point of the event. -/
theorem IsEventTimeAt.isGenericOn {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hper : ∀ i, Function.Periodic (c e i) (2 * Real.pi))
    (he : IsEventTimeAt c e x) :
    Reidemeister.IsGenericOn (2 * Real.pi) (c e) fun i => {τ | c e i τ ≠ x} := by
  rcases he with ⟨i, t₀, h, hx⟩ | ⟨i, j, s, t, h, hx⟩ | ⟨i, j, k, s, t, r, h, hx⟩
  · refine ⟨fun j t ht h0 => ht ?_, fun j k s _ t _ hst hns => h.transversal j k s t hst hns,
      fun j k l s _ t _ r _ h1 h2 => h.no_triple j k l s t r h1 h2⟩
    rw [← hx]
    exact (apply_eq_of_sameParam_of_periodic hper (h.sameParam_of_deriv_eq_zero j t h0)).symm
  · refine ⟨fun k r _ => h.deriv_ne_zero k r, fun k l r hr r' _ hst hns h0 => hr ?_,
      fun k l m r _ r' _ r'' _ h1 h2 => h.no_triple k l m r r' r'' h1 h2⟩
    rcases h.sameParam_of_planeDet_eq_zero k l r r' hst hns h0 with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [← hx]
      exact (apply_eq_of_sameParam_of_periodic hper h1).symm
    · rw [← hx, h.eq]
      exact (apply_eq_of_sameParam_of_periodic hper h1).symm
  · refine ⟨fun l q _ => h.deriv_ne_zero l q,
      fun l m q _ q' _ hst hns => h.transversal l m q q' hst hns,
      fun l m o q hq q' _ q'' _ h1 h2 => ?_⟩
    by_contra hcon
    rw [not_or, not_or] at hcon
    exact hq ((h.eq_of_triple l m o q q' q'' h1 h2 hcon.1 hcon.2.1 hcon.2.2).trans hx)

/-- A curve of class `C¹` is injective near a point at which its velocity does not vanish. -/
theorem exists_pos_forall_eq_of_deriv_ne_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {γ : ℝ → V} (hγ : ContDiff ℝ 1 γ) {τ₀ : ℝ}
    (h : deriv γ τ₀ ≠ 0) :
    ∃ w > 0, ∀ a a', |a - τ₀| < w → |a' - τ₀| < w → γ a = γ a' → a = a' := by
  have hc : Continuous fun z : ℝ × ℝ × ℝ => dslope γ z.2.1 z.2.2 :=
    Reidemeister.continuous_dslope_of_contDiff (h := fun z : ℝ × ℝ => γ z.2)
      (hγ.comp contDiff_snd)
  have h0 : dslope γ ((0 : ℝ), τ₀, τ₀).2.1 ((0 : ℝ), τ₀, τ₀).2.2 ≠ 0 := by
    simpa using h
  obtain ⟨w, hw, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne h0)
  refine ⟨w, hw, fun a a' ha ha' heq => ?_⟩
  by_contra hne
  have hd : dslope γ a a' ≠ 0 := hball (y := ((0 : ℝ), a, a')) (by
    simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt hw (max_lt ha ha'))
  have key := sub_smul_dslope γ a a'
  rw [heq, sub_self, smul_eq_zero] at key
  rcases key with h1 | h1
  · exact hne (sub_eq_zero.1 h1).symm
  · exact hd h1

/-- Two plane curves of class `C¹` that cross transversally at a point have no other common
point near the two parameters of the crossing. -/
theorem exists_pos_forall_eq_of_planeDet_ne_zero {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂) {a₀ b₀ : ℝ} (h0 : γ₁ a₀ = γ₂ b₀)
    (hdet : planeDet (deriv γ₁ a₀) (deriv γ₂ b₀) ≠ 0) :
    ∃ w > 0, ∀ a b, |a - a₀| < w → |b - b₀| < w → γ₁ a = γ₂ b → a = a₀ ∧ b = b₀ := by
  have hc1 : Continuous fun z : ℝ × ℝ => dslope γ₁ a₀ z.1 :=
    (Reidemeister.continuous_dslope_of_contDiff (h := fun z : ℝ × ℝ => γ₁ z.2)
      (h₁.comp contDiff_snd)).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => ((0 : ℝ), a₀, z.1))
  have hc2 : Continuous fun z : ℝ × ℝ => dslope γ₂ b₀ z.2 :=
    (Reidemeister.continuous_dslope_of_contDiff (h := fun z : ℝ × ℝ => γ₂ z.2)
      (h₂.comp contDiff_snd)).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => ((0 : ℝ), b₀, z.2))
  have hcd : Continuous fun z : ℝ × ℝ => planeDet (dslope γ₁ a₀ z.1) (dslope γ₂ b₀ z.2) :=
    Reidemeister.continuous_planeDet_comp hc1 hc2
  have h00 : planeDet (dslope γ₁ a₀ (a₀, b₀).1) (dslope γ₂ b₀ (a₀, b₀).2) ≠ 0 := by
    simpa using hdet
  obtain ⟨w, hw, hball⟩ := Metric.eventually_nhds_iff.1 (hcd.continuousAt.eventually_ne h00)
  refine ⟨w, hw, fun a b ha hb heq => ?_⟩
  have hd : planeDet (dslope γ₁ a₀ a) (dslope γ₂ b₀ b) ≠ 0 := hball (y := (a, b)) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt ha hb)
  have e3 : (a - a₀) • dslope γ₁ a₀ a = (b - b₀) • dslope γ₂ b₀ b := by
    rw [sub_smul_dslope, sub_smul_dslope, heq, h0]
  have k1 : (a - a₀) * planeDet (dslope γ₁ a₀ a) (dslope γ₂ b₀ b) = 0 := by
    have := congrArg (fun z => planeDet z (dslope γ₂ b₀ b)) e3
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this
  have k2 : (b - b₀) * planeDet (dslope γ₁ a₀ a) (dslope γ₂ b₀ b) = 0 := by
    have := congrArg (fun z => planeDet (dslope γ₁ a₀ a) z) e3
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (-1 : ℝ) * this
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right hd),
    sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right hd)⟩

/-- A point of the plane through which finitely many branches of a system of closed curves pass
is the only double point of the system in a disc round it, if each branch is injective near its
parameter and two different branches have only this point in common near their parameters. -/
theorem exists_pos_forall_eq_of_branches {B : Type*} [Finite B]
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ∀ i, Continuous (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (x : EuclideanSpace ℝ (Fin 2))
    (κ : B → Fin n) (τ₀ : B → ℝ) (hx : ∀ i t, γ i t = x → ∃ b, SameParam (κ b) i (τ₀ b) t)
    (hself : ∀ b, ∃ w > 0, ∀ a a', |a - τ₀ b| < w → |a' - τ₀ b| < w →
      γ (κ b) a = γ (κ b) a' → a = a')
    (hpair : ∀ b b', b ≠ b' → ∃ w > 0, ∀ a a', |a - τ₀ b| < w → |a' - τ₀ b'| < w →
      γ (κ b) a = γ (κ b') a' → γ (κ b) a = x) :
    ∃ ρ₀ > 0, ∀ i j σ τ, γ i σ = γ j τ → ¬ SameParam i j σ τ →
      γ i σ ∈ Metric.closedBall x ρ₀ → γ i σ = x := by
  obtain ⟨w₁, hw₁, h1⟩ := Reidemeister.exists_pos_forall_of_finite
    (Q := fun (b : B) w => ∀ a a', |a - τ₀ b| < w → |a' - τ₀ b| < w →
      γ (κ b) a = γ (κ b) a' → a = a') fun b => by
        obtain ⟨w, hw, h⟩ := hself b
        exact ⟨w, hw, fun w' _ hle a a' ha ha' => h a a' (ha.trans_le hle) (ha'.trans_le hle)⟩
  obtain ⟨w₂, hw₂, h2⟩ := Reidemeister.exists_pos_forall_of_finite
    (Q := fun (p : B × B) w => p.1 ≠ p.2 → ∀ a a', |a - τ₀ p.1| < w → |a' - τ₀ p.2| < w →
      γ (κ p.1) a = γ (κ p.2) a' → γ (κ p.1) a = x) fun p => by
        by_cases hp : p.1 = p.2
        · exact ⟨1, one_pos, fun w' _ _ hne => absurd hp hne⟩
        · obtain ⟨w, hw, h⟩ := hpair p.1 p.2 hp
          exact ⟨w, hw, fun w' _ hle _ a a' ha ha' =>
            h a a' (ha.trans_le hle) (ha'.trans_le hle)⟩
  obtain ⟨R, hR, hnear⟩ := exists_pos_forall_mem_closedBall_near hγ hper x κ τ₀ hx
    (lt_min hw₁ hw₂)
  refine ⟨R, hR, fun i j σ τ heq hns hmem => ?_⟩
  obtain ⟨b, rfl, k, hk⟩ := hnear i σ hmem
  obtain ⟨b', rfl, k', hk'⟩ := hnear j τ (by rw [← heq]; exact hmem)
  have e1 : γ (κ b) (σ + k * (2 * Real.pi)) = γ (κ b) σ := (hper _).int_mul k σ
  have e2 : γ (κ b') (τ + k' * (2 * Real.pi)) = γ (κ b') τ := (hper _).int_mul k' τ
  have heq' : γ (κ b) (σ + k * (2 * Real.pi)) = γ (κ b') (τ + k' * (2 * Real.pi)) := by
    rw [e1, e2, heq]
  by_cases hbb : b = b'
  · subst hbb
    exfalso
    have := h1 b _ _ (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _)) heq'
    exact hns ⟨rfl, k' - k, by push_cast; linarith⟩
  · rw [← e1]
    exact h2 (b, b') hbb _ _ (hk.trans_le (min_le_right _ _)) (hk'.trans_le (min_le_right _ _))
      heq'

/-- At an event time, the point of the event is the only double point of the curves in a disc
round it. -/
theorem IsEventTimeAt.exists_pos_forall_eq_of_mem_closedBall
    {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ i, Function.Periodic (c e i) (2 * Real.pi)) (he : IsEventTimeAt c e x) :
    ∃ ρ₀ > 0, ∀ i j σ τ, c e i σ = c e j τ → ¬ SameParam i j σ τ →
      c e i σ ∈ Metric.closedBall x ρ₀ → c e i σ = x := by
  have hce : ∀ i, ContDiff ℝ 1 (c e i) := fun i =>
    ((hc i).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hcont : ∀ i, Continuous (c e i) := fun i => (hce i).continuous
  rcases he with ⟨i, t₀, h, hx⟩ | ⟨i, j, s, t, h, hx⟩ | ⟨i, j, k, s, t, r, h, hx⟩
  · -- a cusp: one branch, injective near the cusp
    obtain ⟨ρ, hρ, -, δ, hδ, σ, -, -, hinjOn, -⟩ :=
      Reidemeister.Smooth.exists_local_cusp (c := fun u => c u i) (hc i) h.deriv_eq_zero
        h.planeDet_time h.planeDet_cusp 1 one_pos
    have hI : InjOn (c e i) (Icc (t₀ - ρ) (t₀ + ρ)) :=
      hinjOn e (by simp) (by simpa using hδ)
    refine exists_pos_forall_eq_of_branches hcont hper x (fun _ : Unit => i) (fun _ => t₀)
      (fun j t hjt => ⟨(), ?_⟩) (fun _ => ⟨ρ, hρ, fun a a' ha ha' heq => ?_⟩)
      (fun b b' hbb => absurd (Subsingleton.elim b b') hbb)
    · by_contra hns
      have := h.transversal i j t₀ t (hx.trans hjt.symm) hns
      rw [h.deriv_eq_zero] at this
      exact this (by simp [planeDet])
    · exact hI ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩
        ⟨by linarith [(abs_lt.1 ha').1], by linarith [(abs_lt.1 ha').2]⟩ heq
  · -- a tangency: two branches with the tangency as their only common point
    obtain ⟨ρ, hρ, -, δ, -, σ, -, honly, -⟩ :=
      Reidemeister.Smooth.exists_local_tangency (c₁ := fun u => c u i) (c₂ := fun u => c u j)
        (hc i) (hc j) h.eq (h.deriv_ne_zero i s) (h.deriv_ne_zero j t) h.planeDet_eq_zero
        h.injective_fderiv 1 one_pos
    have hmem : ∀ {a a₀ : ℝ}, |a - a₀| < ρ → a ∈ Icc (a₀ - ρ) (a₀ + ρ) := fun ha =>
      ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩
    refine exists_pos_forall_eq_of_branches hcont hper x (fun b : Bool => cond b i j)
      (fun b => cond b s t) (fun l q hlq => ?_) (fun b => ?_) (fun b b' hbb => ?_)
    · rcases h.no_triple i j l s t q h.eq ((h.eq.symm.trans hx).trans hlq.symm) with h1 | h1 | h1
      · exact absurd h1 h.not_sameParam
      · exact ⟨false, h1⟩
      · exact ⟨true, h1⟩
    · cases b
      · exact exists_pos_forall_eq_of_deriv_ne_zero (hce j) (h.deriv_ne_zero j t)
      · exact exists_pos_forall_eq_of_deriv_ne_zero (hce i) (h.deriv_ne_zero i s)
    · cases b <;> cases b'
      · exact absurd rfl hbb
      · refine ⟨ρ, hρ, fun a a' ha ha' heq => ?_⟩
        obtain ⟨e1, e2⟩ := honly a' (hmem ha') a (hmem ha) heq.symm
        show c e j a = x
        rw [e2, ← h.eq, hx]
      · refine ⟨ρ, hρ, fun a a' ha ha' heq => ?_⟩
        obtain ⟨e1, e2⟩ := honly a (hmem ha) a' (hmem ha') heq
        show c e i a = x
        rw [e1, hx]
      · exact absurd rfl hbb
  · -- a triple point: three pairwise transversal branches
    have hxb : ∀ b : Fin 3, c e (![i, j, k] b) (![s, t, r] b) = x := by
      intro b
      fin_cases b
      · exact hx
      · exact h.eq₁₂.symm.trans hx
      · exact (h.eq₁₂.trans h.eq₂₃).symm.trans hx
    have hns : ∀ b b' : Fin 3, b ≠ b' →
        ¬ SameParam (![i, j, k] b) (![i, j, k] b') (![s, t, r] b) (![s, t, r] b') := by
      intro b b' hbb
      fin_cases b <;> fin_cases b'
      · exact absurd rfl hbb
      · exact h.not_sameParam₁₂
      · exact h.not_sameParam₁₃
      · exact fun h' => h.not_sameParam₁₂ h'.symm
      · exact absurd rfl hbb
      · exact h.not_sameParam₂₃
      · exact fun h' => h.not_sameParam₁₃ h'.symm
      · exact fun h' => h.not_sameParam₂₃ h'.symm
      · exact absurd rfl hbb
    refine exists_pos_forall_eq_of_branches hcont hper x ![i, j, k] ![s, t, r]
      (fun l q hlq => ?_) (fun b => exists_pos_forall_eq_of_deriv_ne_zero (hce _)
        (h.deriv_ne_zero _ _)) (fun b b' hbb => ?_)
    · rcases h.sameParam_of_eq l q (hlq.trans hx.symm) with h1 | h1 | h1
      · exact ⟨0, h1⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h1⟩
    · obtain ⟨w, hw, hw'⟩ := exists_pos_forall_eq_of_planeDet_ne_zero (hce (![i, j, k] b))
        (hce (![i, j, k] b')) ((hxb b).trans (hxb b').symm)
        (h.transversal _ _ _ _ ((hxb b).trans (hxb b').symm) (hns b b' hbb))
      refine ⟨w, hw, fun a a' ha ha' heq => ?_⟩
      rw [(hw' a a' ha ha' heq).1]
      exact hxb b

/-- **The hybrid link at an event time.**  Let `F` be a smooth family of links in space and let
`e` be an event time of its vertical projection, the event taking place at the point `x` of the
plane.  Then for every small `ρ > 0`, every bump function `χ` at `x` of radius `ρ` and all times
`s < e < t` close to `e`, the hybrid `τ ↦ F (s + (t - s) * χ (π (F e i τ))) i τ` of `F s` and
`F t` is a link `G`; and if `F s` and `F t` have plane diagrams `D` and `D'`, the link `G` has a
plane diagram that is plane isotopic to `D'` and has the overcrossings of `D` at the points of the
circles that `F e` carries outside the open disc of radius `ρ` round `x`. -/
theorem exists_hybrid_numberedIsotopic
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : IsEventTimeAt (fun u i t => vertProj (F u i t)) e x) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ x ρ → ∃ δ > 0, ∀ s t, e - δ < s → s < e →
      e < t → t < e + δ →
      ∃ G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i τ, G i τ = F (s + (t - s) * χ (vertProj (F e i τ))) i τ) ∧
        ∀ D D' : PlaneDiagram n, D.IsProjectionOf (F s) → D'.IsProjectionOf (F t) →
          ∃ H : PlaneDiagram n, H.IsProjectionOf G ∧ H.NumberedIsotopic D' ∧
            ∀ i τ, vertProj (F e i τ) ∉ Metric.ball x ρ → (H.IsOver i τ ↔ D.IsOver i τ) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProj (F p.1 i p.2) := fun i =>
    vertProjL.contDiff.comp (hF i)
  have hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi) := fun u i => (F u).periodic i
  have hperc : ∀ i, Function.Periodic (fun t => vertProj (F e i t)) (2 * Real.pi) := fun i t =>
    congrArg vertProj (hper e i t)
  obtain ⟨ρ₀, hρ₀, hdisc⟩ := he.exists_pos_forall_eq_of_mem_closedBall hc hperc
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ χ hχ => ?_⟩
  have hev := eventually_exists_hybrid (F := fun u i τ => F u i τ) (e := e) (χ := χ) hF hper
    (half_pos hρ) hρ hχ.contDiff
    (fun y hy => hχ.eq_one y (Metric.ball_subset_closedBall hy)) hχ.eq_zero
    (fun i τ => (F e).deriv_ne_zero i τ) (fun i j σ τ h => (F e).injective h)
    (he.isGenericOn hperc) (fun i j σ τ heq hns hd => by
      have hx := hdisc i j σ τ heq hns (by
        rw [Metric.mem_closedBall, hd]
        exact hρρ₀)
      rw [hx, dist_self] at hd
      exact hρ.ne hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun s t hs1 hs2 ht1 ht2 => ?_⟩
  obtain ⟨G, hG, hGD⟩ := hball (y := (s, t)) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩))
  exact ⟨G, hG, fun D D' hD hD' => hGD (F s) (F t) D D' hD (fun _ _ => rfl) hD' fun _ _ => rfl⟩

end Diagram
