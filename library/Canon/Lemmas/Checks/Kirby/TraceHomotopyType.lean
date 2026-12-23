/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kirby.ZeroTrace
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.ZeroTraceUnknot
import Mathlib.Analysis.Complex.Tietze

/-!
# The homotopy type of a knot trace

Beke and Hayden begin with the homotopy type of a 4-manifold built from one ball and 2-handles: a
knot trace has that of the 2-sphere, whatever the knot.  The homotopy type of `Kirby.Trace` does not
depend on the attaching maps: by Tietze's theorem a map of the ball carries one family of attaching
maps to the other, and the maps back and forth are homotopic to the identity along segments in the
ball.  For the unknot the trace is `S² × D²`.

## Main results

* `Checks.nonempty_homotopyEquiv_trace`: all families of disjoint solid tori give the same homotopy
  type.
* `Checks.nonempty_homotopyEquiv_of_isZeroTrace`: a 0-trace is homotopy equivalent to the 2-sphere.
-/

open scoped Manifold ContDiff unitInterval
open ContinuousMap Kirby Metric Set Topology

noncomputable section

namespace Checks

section Trace

variable {m : ℕ}
  {t t' : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The map of traces that is the identity on the handles, for a map of the ball that carries one
family of attaching maps to the other. -/
def traceMap (G : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hG : ∀ i p, G ⟨t i p, sphere_subset_closedBall (t i p).2⟩ =
      ⟨t' i p, sphere_subset_closedBall (t' i p).2⟩) : C(Trace t, Trace t') where
  toFun := Quot.lift (Sum.elim (fun x => Trace.ball t' (G x)) fun q => Trace.handle t' q.1 q.2) (by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    rw [Sum.elim_inl, Sum.elim_inr, hG]
    exact Trace.ball_tube t' i a b)
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sumElim.2 ⟨?_, ?_⟩)
    · exact (Trace.continuous_ball t').comp G.continuous
    · exact (Trace.continuous_mk t').comp continuous_inr

/-- If the map of the ball fixes the attaching maps, then the map of the trace is homotopic to the
identity: the segments in the ball are a homotopy that fixes the handles. -/
theorem traceMap_homotopic_id (G : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hG : ∀ i p, G ⟨t i p, sphere_subset_closedBall (t i p).2⟩ =
      ⟨t i p, sphere_subset_closedBall (t i p).2⟩) :
    (traceMap G hG).Homotopic (ContinuousMap.id (Trace t)) := by
  let F₁ : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 × I, Trace t) :=
    ⟨fun q => Trace.ball t ⟨AffineMap.lineMap (G q.1 : EuclideanSpace ℝ (Fin 4)) (q.1 : _)
      (q.2 : ℝ),
      (convex_closedBall _ _).lineMap_mem (G q.1).2 q.1.2 q.2.2⟩,
      (Trace.continuous_ball t).comp (Continuous.subtype_mk (by
        simp only [AffineMap.lineMap_apply_module]
        fun_prop) _)⟩
  let F₂ : C((Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) × I, Trace t) :=
    ⟨fun q => Trace.handle t q.1.1 q.1.2,
      ((Trace.continuous_mk t).comp continuous_inr).comp continuous_fst⟩
  let F : C(Trace t, C(I, Trace t)) :=
    ⟨Quot.lift (Sum.elim F₁.curry F₂.curry) (by
      rintro _ _ ⟨i, a, b, rfl, rfl⟩
      refine ContinuousMap.ext fun s => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, curry_apply, F₁, F₂, coe_mk, hG,
        AffineMap.lineMap_same_apply]
      exact Trace.ball_tube t i a b),
      continuous_quot_lift _ (F₁.curry.continuous.sumElim F₂.curry.continuous)⟩
  refine ⟨⟨F.uncurry.comp ⟨Prod.swap, continuous_swap⟩, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨x | q, rfl⟩ := Trace.surjective_mk t x
    · exact congrArg (Trace.ball t) (Subtype.ext (AffineMap.lineMap_apply_zero _ _))
    · rfl
  · obtain ⟨x | q, rfl⟩ := Trace.surjective_mk t x
    · exact congrArg (Trace.ball t) (Subtype.ext (AffineMap.lineMap_apply_one _ _))
    · rfl

/-- A map of the ball that carries one family of attaching maps to another. -/
theorem exists_map_ball (ht : ∀ i, Continuous (t i)) (ht' : ∀ i, Continuous (t' i))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    ∃ G : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ∀ i p, G ⟨t i p, sphere_subset_closedBall (t i p).2⟩ =
        ⟨t' i p, sphere_subset_closedBall (t' i p).2⟩ := by
  have hc : ∀ {u : Fin m → Circle × closedBall (0 : ℂ) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}, (∀ i, Continuous (u i)) →
      Continuous fun q : Fin m × Circle × closedBall (0 : ℂ) 1 =>
        (⟨u q.1 q.2, sphere_subset_closedBall (u q.1 q.2).2⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun hu =>
    (continuous_subtype_val.comp (continuous_prod_of_discrete_left.2 hu)).subtype_mk _
  have he : IsClosedEmbedding fun q : Fin m × Circle × closedBall (0 : ℂ) 1 =>
      (⟨t q.1 q.2, sphere_subset_closedBall (t q.1 q.2).2⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (hc ht).isClosedEmbedding fun p q h => by
      obtain ⟨h1, h2⟩ := hinj _ _ _ _ (Subtype.ext (Subtype.mk.inj h))
      exact Prod.ext h1 h2
  have := Metric.instTietzeExtensionClosedBall ℝ (0 : EuclideanSpace ℝ (Fin 4)) one_pos
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension he ⟨_, hc ht'⟩
  exact ⟨G, fun i p => DFunLike.congr_fun hG (i, p)⟩

/-- **The homotopy type of a trace does not depend on the attaching maps.** -/
theorem nonempty_homotopyEquiv_trace (ht : ∀ i, Continuous (t i)) (ht' : ∀ i, Continuous (t' i))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q)
    (hinj' : ∀ i j p q, t' i p = t' j q → i = j ∧ p = q) :
    Nonempty (Trace t ≃ₕ Trace t') := by
  obtain ⟨G, hG⟩ := exists_map_ball ht ht' hinj
  obtain ⟨G', hG'⟩ := exists_map_ball ht' ht hinj'
  have h : ∀ {u u' : Fin m → Circle × closedBall (0 : ℂ) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (F F' : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (hF : ∀ i p, F ⟨u i p, sphere_subset_closedBall (u i p).2⟩ =
        ⟨u' i p, sphere_subset_closedBall (u' i p).2⟩)
      (hF' : ∀ i p, F' ⟨u' i p, sphere_subset_closedBall (u' i p).2⟩ =
        ⟨u i p, sphere_subset_closedBall (u i p).2⟩),
      ((traceMap F' hF').comp (traceMap F hF)).Homotopic (ContinuousMap.id _) :=
    fun {u u'} F F' hF hF' => by
      convert traceMap_homotopic_id (t := u) (F'.comp F) fun i p => by
        rw [comp_apply, hF, hF'] using 1
      refine ContinuousMap.ext fun x => ?_
      obtain ⟨x | q, rfl⟩ := Trace.surjective_mk u x <;> rfl
  exact ⟨⟨traceMap G hG, traceMap G' hG', h G G' hG hG', h G' G hG' hG⟩⟩

end Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Manifold.Orientation J W}

/-- **The homotopy type of a knot trace** (Beke–Hayden, Example 1.3): the 0-trace of a knot is
homotopy equivalent to the 2-sphere. -/
theorem nonempty_homotopyEquiv_of_isZeroTrace (h : IsZeroTrace K W o) :
    Nonempty (W ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨-, T, -, φ, -⟩ := h
  obtain ⟨e⟩ := nonempty_homotopyEquiv_trace (t := attachingMap T)
    (t' := attachingMap (Knot.SphereTube.tube 0)) (continuous_attachingMap T)
    (continuous_attachingMap _) (attachingMap_injective T) (attachingMap_injective _)
  have : ContractibleSpace UnknotZeroTrace.Disc :=
    SeifertSurface.GreatCircleDisc.contractibleSpace_hemi
  obtain ⟨d⟩ := ContractibleSpace.hequiv_unit UnknotZeroTrace.Disc
  exact ⟨φ.symm.toHomotopyEquiv.trans (e.trans
    (UnknotZeroTrace.traceHomeomorph.toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.prodCongr (.refl _) d).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv)))⟩

end Checks
