/-
Meridians of an embedded graph of the other part of the library as meridians of a ribbon graph in a manifold.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.RibbonGraph.Meridian

/-!
# Meridians along an oriented strand of a ribbon graph

A meridian of an oriented curve in the sense of embedded graphs comes with a chart of space in
which the curve runs upwards along the axis.  When the velocities of the curve are tangent vectors
of a ribbon graph with a colour, the chart makes it a meridian of an edge of the graph of that colour.

## Main results

* `RibbonGraphB.InManifold.exists_isMeridian_of_isMeridianLoop`
-/

open CategoryTheory Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB.InManifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A curve that runs up the axis of a chart has for velocity a positive multiple of the upward
axis vector. -/
private theorem exists_velocity_eq {φ : E3 → M}
    (hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ 0) {a : ℝ → M} {s : ℝ → ℝ} (hs : StrictMono s)
    (hsc : Continuous s) (hax : ∀ z : ℝ, φ !₂[0, 0, z] = a (s z))
    (hne : mfderiv 𝓘(ℝ) (𝓡 3) a (s 0) (1 : ℝ) ≠ 0)
    (ha : MDifferentiableAt 𝓘(ℝ) (𝓡 3) a (s 0)) :
    ∃ c : ℝ, 0 < c ∧ (mfderiv 𝓘(ℝ) (𝓡 3) a (s 0) (1 : ℝ) : E3) =
      mfderiv (𝓡 3) (𝓡 3) φ 0 (!₂[0, 0, c] : E3) := by
  have hz : (!₂[0, 0, (0 : ℝ)] : E3) = 0 := by ext k; fin_cases k <;> simp
  have hφ0 : φ 0 = a (s 0) := (congrArg φ hz.symm).trans (hax 0)
  set b : ℝ → E3 := fun u => hloc.localInverse (a u)
  -- near the parameter the lift lies on the axis and climbs
  have hev : ∀ᶠ u in 𝓝 (s 0), ∃ z, s z = u ∧ b u = !₂[0, 0, z] := by
    have hl : ∀ᶠ z in 𝓝 (0 : ℝ), hloc.localInverse (φ !₂[0, 0, z]) = !₂[0, 0, z] :=
      Tendsto.eventually (Continuous.tendsto' (by fun_prop) 0 0 hz)
        hloc.localInverse_eventuallyEq_left
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hl
    filter_upwards [Ioo_mem_nhds (hs (show -δ < 0 by linarith)) (hs hδ)] with u hu
    obtain ⟨z, hz', rfl⟩ := intermediate_value_Ioo (a := -δ) (b := δ) (by linarith) hsc.continuousOn hu
    refine ⟨z, rfl, ?_⟩
    show hloc.localInverse (a (s z)) = _
    rw [← hax]
    exact hball z (by rw [Metric.mem_ball, dist_zero_right]; exact abs_lt.2 hz')
  have hinv : MDifferentiableAt (𝓡 3) (𝓡 3) hloc.localInverse (a (s 0)) :=
    hφ0 ▸ hloc.localInverse_mdifferentiableAt (by simp)
  have hbd : DifferentiableAt ℝ b (s 0) := (hinv.comp (s 0) ha).differentiableAt
  set w := deriv b (s 0)
  have hb : HasDerivAt b w (s 0) := hbd.hasDerivAt
  have hk : ∀ k : Fin 3, HasDerivAt (fun u => b u k) (w k) (s 0) := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (s 0) hb
  have hflat : ∀ k : Fin 3, k ≠ 2 → w k = 0 := fun k hk2 => by
    refine (hk k).unique ((hasDerivAt_const (s 0) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with u hu
    obtain ⟨z, -, hz'⟩ := hu
    rw [hz']
    fin_cases k <;> simp at hk2 ⊢
  have hw : w = !₂[0, 0, w 2] := by
    ext k
    fin_cases k <;> simp [hflat]
  have h0 : b (s 0) = 0 := by
    obtain ⟨z, hzs, hz'⟩ := hev.self_of_nhds
    rw [hz', hs.injective hzs, hz]
  have hnn : 0 ≤ w 2 := by
    refine ge_of_tendsto ((hk 2).tendsto_slope.mono_left
      (nhdsWithin_mono _ fun u (hu : u ∈ Ioi (s 0)) => ne_of_gt hu)) ?_
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with u hu (hlt : s 0 < u)
    obtain ⟨z, rfl, hz'⟩ := hu
    rw [slope_def_field, hz', h0]
    simpa using div_nonneg (hs.lt_iff_lt.1 hlt).le (sub_nonneg.2 hlt.le)
  have hab : a =ᶠ[𝓝 (s 0)] φ ∘ b := by
    filter_upwards [hev] with u hu
    obtain ⟨z, rfl, hz'⟩ := hu
    show a (s z) = φ (b (s z))
    rw [hz', hax]
  have hv : (mfderiv 𝓘(ℝ) (𝓡 3) a (s 0) (1 : ℝ) : E3) = mfderiv (𝓡 3) (𝓡 3) φ 0 w := by
    have hbm : HasMFDerivAt 𝓘(ℝ) (𝓡 3) b (s 0)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight w) :=
      hasMFDerivAt_iff_hasFDerivAt.2 hb.hasFDerivAt
    have hφm : HasMFDerivAt (𝓡 3) (𝓡 3) φ (b (s 0)) (mfderiv (𝓡 3) (𝓡 3) φ 0) := by
      rw [h0]
      exact (hloc.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [((hφm.comp (s 0) hbm).congr_of_eventuallyEq hab).mfderiv]
    show mfderiv (𝓡 3) (𝓡 3) φ 0 ((1 : ℝ) • w) = _
    rw [one_smul]
  refine ⟨w 2, hnn.lt_of_ne fun e => hne ?_, by rw [← hw]; exact hv⟩
  have : w = 0 := by rw [hw, ← e, hz]
  exact hv.trans ((congrArg _ this).trans (map_zero _))

/-- **Meridians of an embedded graph are meridians of the ribbon graph**: a meridian of the
oriented curve `a` in the complement of the points of `T` is a meridian of an edge of `T` of
colour `X` when the velocities of `a` are tangent vectors of `T` with that colour. -/
theorem exists_isMeridian_of_isMeridianLoop {T : InManifold C o} {X : C} {a : ℝ → M} {D : Set ℝ}
    {γ : C(Circle, ↥(T.support)ᶜ)} (hγ : Canon.IsMeridianLoop o.toOther T.support a D γ)
    (hD : D.OrdConnected) (ha : ∀ t ∈ interior D, MDifferentiableAt 𝓘(ℝ) (𝓡 3) a t)
    (hne : ∀ t ∈ interior D, mfderiv 𝓘(ℝ) (𝓡 3) a t (1 : ℝ) ≠ 0)
    (hstr : ∀ t ∈ interior D, ∃ ν : TangentSpace (𝓡 3) (a t),
      (⟨a t, mfderiv 𝓘(ℝ) (𝓡 3) a t (1 : ℝ), ν, X⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands) :
    ∃ e, T.IsEdge e X ∧ T.IsMeridian e γ := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have ht0 : s 0 ∈ interior D :=
    mem_interior.2 ⟨Ioo (s (-1)) (s 1),
      Ioo_subset_Icc_self.trans (hD.out (hsa _).1 (hsa _).1), isOpen_Ioo,
      hs (by norm_num), hs one_pos⟩
  have hφd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x =>
    (hloc x).mdifferentiableAt (by simp)
  have hor' : (Manifold.Orientation.euclidean 3).Preserves o φ := by
    rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean]
    exact hor
  obtain ⟨c, hc, hvel⟩ :=
    exists_velocity_eq (hloc 0) hs hsc (fun z => (hsa z).2) (hne _ ht0) (ha _ ht0)
  obtain ⟨ν, hν⟩ := hstr _ ht0
  obtain ⟨e, hmem, hedge⟩ := T.exists_isEdge_of_mem_strands hν
  have hof : ∀ p : ℝ × ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Skein.ofCoords3 p :=
    fun p => mdifferentiableAt_iff_differentiableAt.2 Skein.ofCoords3.differentiableAt
  have hcoord : ∀ x y z : ℝ, Skein.ofCoords3 (x, y, z) = !₂[x, y, z] := fun x y z =>
    Skein.ofCoords3_apply _
  have hβ0 : φ (Skein.ofCoords3 0) = a (s 0) := by
    refine Eq.trans ?_ (hsa 0).2
    congr 1
    rw [map_zero]
    ext k
    fin_cases k <;> simp
  refine ⟨e, hedge, univ, φ ∘ Skein.ofCoords3, isOpen_univ, fun _ _ => trivial,
    fun p _ => ((hloc _).contMDiffAt.comp p
      Skein.ofCoords3.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt,
    (hinj.comp RibbonGraphB.injective_ofCoords3).injOn,
    fun p _ => (hor' _).comp (RibbonGraphB.preserves_ofCoords3 p) (hφd _) (hof p),
    fun z _ hz => ?_, ?_, fun z => ?_⟩
  · rw [Function.comp_apply, hcoord, hK] at hz
    exact Complex.ext (by simpa using hz.1) (by simpa using hz.2)
  · have hd : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ Skein.ofCoords3) 0 (0, 0, c) : E3) =
        mfderiv 𝓘(ℝ) (𝓡 3) a (s 0) (1 : ℝ) := by
      rw [mfderiv_comp (0 : ℝ × ℝ × ℝ) (hφd _) (hof 0)]
      show (mfderiv (𝓡 3) (𝓡 3) φ (Skein.ofCoords3 0) _ : E3) = _
      rw [map_zero, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      exact (congrArg (mfderiv (𝓡 3) (𝓡 3) φ 0) (hcoord 0 0 c)).trans hvel.symm
    refine ⟨X, (0, 0, c), ?_⟩
    generalize mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ Skein.ofCoords3) 0 (0, 0, c) = v at hd ⊢
    generalize mfderiv 𝓘(ℝ) (𝓡 3) a (s 0) (1 : ℝ) = v' at hd hν
    have key : ∀ (x : M) (p q : E3), x = a (s 0) → p = v' → q = ν →
        (⟨x, p, q, X⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
      rintro x p q rfl rfl rfl
      exact hν
    exact ⟨ν, hedge, (show φ (Skein.ofCoords3 0) ∈ e from hβ0.symm ▸ hmem), hc,
      key _ v ν hβ0 hd rfl⟩
  · rw [hw, Function.comp_apply, hcoord]

end RibbonGraphB.InManifold
