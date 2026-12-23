import Canon.CategoryTheory.Tricategory.ProgressiveDiagram
import Canon.Lemmas.Tricategory.ProgressiveExamples
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Connected

/-!
# Tests of progressive 3d diagrams

The cube itself, a wall and an interior vertex are examples. Strata have the dimension they are
labelled with, meet the boundary only in the allowed directions and project regularly.
-/

namespace CategoryTheory.Progressive3dDiagram

open CubeSlab
open scoped Topology

noncomputable section

/-- The middle of the unit interval. -/
def mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem mid_ne_zero : mid ≠ 0 := fun h => by simpa [mid] using congrArg Subtype.val h

theorem mid_ne_one : mid ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [mid] at this

/-- The cube as a single 3-stratum is a progressive 3d diagram. -/
theorem exists_trivial :
    ∃ (D : Progressive3dDiagram) (i : D.ι), D.stratum i = Set.univ ∧ D.dim i = 3 :=
  ⟨ProgressiveModels.trivial, (), rfl, rfl⟩

/-- The plane `x = 1/2`, corners at the boundary of the cube included, is the surface of a
progressive 3d diagram. -/
theorem exists_wall :
    ∃ (D : Progressive3dDiagram) (i : D.ι), D.stratum i = {p | p 0 = mid} ∧ D.dim i = 2 :=
  ⟨ProgressiveModels.wall mid mid_ne_zero mid_ne_one, (1 : Fin 3), rfl, rfl⟩

/-- The centre of the cube is the vertex of a progressive 3d diagram. -/
theorem exists_point :
    ∃ (D : Progressive3dDiagram) (i : D.ι), D.stratum i = {fun _ => mid} ∧ D.dim i = 0 :=
  ⟨ProgressiveModels.point (fun _ => mid) fun _ => ⟨mid_ne_zero, mid_ne_one⟩, true, rfl, rfl⟩

/-- The vertical line `x = y = 1/2` on the plane `x = 1/2` is a line stratum of a progressive 3d
diagram. -/
theorem exists_seam : ∃ (D : Progressive3dDiagram) (i : D.ι),
    D.stratum i = {p | p 0 = mid ∧ p 1 = mid} ∧ D.dim i = 1 :=
  ⟨ProgressiveModels.seam mid mid_ne_zero mid_ne_one, (2 : Fin 5),
    Set.ext fun _ => ProgressiveModels.mem_seam_pi, rfl⟩

/-- A corner of the cube lies only in strata of top dimension: strata are transversal to the
faces. -/
theorem dim_corner {n : ℕ} (S : CubeStratification n) {i : S.ι} {p : Fin n → unitInterval}
    (hp : p ∈ S.stratum i) (hc : ∀ k, p k = 0 ∨ p k = 1) : S.dim i = n := by
  refine le_antisymm (S.dim_le i) (not_lt.1 fun hlt => ?_)
  obtain ⟨U, g, -, hpU, -, hsurj, -⟩ := S.exists_equation i p hp
  obtain ⟨v, hv, hv0⟩ := hsurj _ hpU fun _ => 1
  obtain rfl : v = 0 := funext fun k => hv0 k (hc k)
  rw [map_zero] at hv
  exact zero_ne_one (congrFun hv ⟨0, by omega⟩)

variable (D : Progressive3dDiagram)

/-- The differential of an equation of a stratum kills the velocities of curves in the stratum. -/
theorem fderiv_velocity {i : D.ι} {p : Fin 3 → unitInterval} {U : Set (Fin 3 → ℝ)}
    {g : (Fin 3 → ℝ) → Fin (3 - D.dim i) → ℝ}
    (hg : IsSubmanifoldEquation (D.stratum i) (D.dim i) p U g) {γ : ℝ → Fin 3 → ℝ}
    {v : Fin 3 → ℝ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = fun k => (p k : ℝ))
    (hs : ∀ᶠ t in 𝓝 0, ∃ q ∈ D.stratum i, (fun k => (q k : ℝ)) = γ t) :
    fderiv ℝ g (fun k => (p k : ℝ)) v = 0 := by
  obtain ⟨hU, hp, hd, -, hiff⟩ := hg
  have hU' : ∀ᶠ t in 𝓝 0, γ t ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (h0 ▸ hU.mem_nhds hp)
  refine fderiv_eq_zero_of_curve hU hp hd hγ h0 ?_
  filter_upwards [hs, hU'] with t ⟨q, hq, hqt⟩ htU
  rw [← hqt] at htU ⊢
  exact (hiff q htU).1 hq

/-- A curve in a surface has no velocity in the direction of `x` alone. -/
theorem surface_velocity {i : D.ι} (h : D.dim i = 2) {p : Fin 3 → unitInterval}
    (hp : p ∈ D.stratum i) {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = fun k => (p k : ℝ))
    (hs : ∀ᶠ t in 𝓝 0, ∃ q ∈ D.stratum i, (fun k => (q k : ℝ)) = γ t) (hy : v 1 = 0)
    (hz : v 2 = 0) : v = 0 := by
  obtain ⟨U, g, hg, hker⟩ := D.regular₂ i h p hp
  refine hker v (D.fderiv_velocity hg hγ h0 hs) fun k hk => ?_
  fin_cases k <;> simp [h] at hk ⊢ <;> assumption

/-- A curve in a line has no horizontal velocity. -/
theorem line_velocity {i : D.ι} (h : D.dim i = 1) {p : Fin 3 → unitInterval}
    (hp : p ∈ D.stratum i) {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = fun k => (p k : ℝ))
    (hs : ∀ᶠ t in 𝓝 0, ∃ q ∈ D.stratum i, (fun k => (q k : ℝ)) = γ t) (hz : v 2 = 0) :
    v = 0 := by
  obtain ⟨U, g, hg, hker⟩ := D.regular₁ i h p hp
  refine hker v (D.fderiv_velocity hg hγ h0 hs) fun k hk => ?_
  fin_cases k <;> simp [h] at hk ⊢ <;> assumption

/-- A curve through the centre that starts horizontally. -/
theorem hasDerivAt_sheetCurve :
    HasDerivAt (fun t : ℝ => ![1 / 2 + t, 1 / 2 + 32 * t ^ 3, 1 / 2]) ![1, 0, 0] 0 := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · simpa [one_div] using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
  · simpa using ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 32).const_add (1 / 2)
  · simpa using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)

/-- A smooth sheet on which the projection to `(y, z)` is a homeomorphism but has a critical line
is the surface of no progressive 3d diagram. -/
theorem not_exists_critical_sheet :
    ¬ ∃ (D : Progressive3dDiagram) (i : D.ι), D.dim i = 2 ∧
      ∀ p : Fin 3 → unitInterval, (p 1 : ℝ) = 1 / 2 + 32 * ((p 0 : ℝ) - 1 / 2) ^ 3 →
        p ∈ D.stratum i := by
  rintro ⟨D, i, h, hsheet⟩
  have h0 : (fun _ => mid) ∈ D.stratum i := hsheet _ (by norm_num [mid])
  have := D.surface_velocity h h0 hasDerivAt_sheetCurve
    (by funext k; fin_cases k <;> simp [mid]) ?_ rfl rfl
  · simpa using congrFun this 0
  filter_upwards [Icc_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  have h1 : t ^ 3 ≤ (1 / 4) ^ 3 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have h2 : -(1 / 4) ^ 3 ≤ t ^ 3 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  refine ⟨![⟨1 / 2 + t, by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨1 / 2 + 32 * t ^ 3, by linarith, by linarith⟩, mid], hsheet _ (by simp), ?_⟩
  funext k
  fin_cases k <;> simp [mid]

/-- A horizontal segment in the direction of `x` lies in no line stratum. -/
theorem not_exists_horizontal_line :
    ¬ ∃ (D : Progressive3dDiagram) (i : D.ι), D.dim i = 1 ∧
      ∀ p : Fin 3 → unitInterval, p 1 = mid → p 2 = mid → p ∈ D.stratum i := by
  rintro ⟨D, i, h, hline⟩
  have hd : HasDerivAt (fun t : ℝ => ![1 / 2 + t, 1 / 2, 1 / 2]) ![1, 0, 0] 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · simpa [one_div] using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
  have := D.line_velocity h (hline (fun _ => mid) rfl rfl) hd
    (by funext k; fin_cases k <;> simp [mid]) ?_ rfl
  · simpa using congrFun this 0
  filter_upwards [Icc_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  refine ⟨![⟨1 / 2 + t, by linarith [ht.1], by linarith [ht.2]⟩, mid, mid], hline _ rfl rfl, ?_⟩
  funext k
  fin_cases k <;> simp [mid]

/-- A stratum that fills the cube has dimension three. -/
theorem dim_eq_three_of_eq_univ {i : D.ι} (h : D.stratum i = Set.univ) : D.dim i = 3 := by
  refine le_antisymm (D.dim_le i) (not_lt.1 fun hlt => ?_)
  obtain ⟨U, g, hg⟩ := D.exists_equation i (fun _ => mid) (h ▸ trivial)
  obtain ⟨w, hw, -⟩ := hg.2.2.2.1 _ hg.2.1 (fun _ => 1)
  have h0 : fderiv ℝ g (fun k => (mid : ℝ)) w = 0 := by
    refine D.fderiv_velocity hg (γ := fun t k => 1 / 2 + t * w k)
      (hasDerivAt_pi.2 fun k => by
        simpa [one_div] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (w k)).const_add (1 / 2 : ℝ))
      (by funext k; simp [mid]) ?_
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, 1 / 2 + t * w k ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.eventually_all.2 fun k =>
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 (1 / 2)
          (by simp)).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hev] with t ht
    exact ⟨fun k => ⟨1 / 2 + t * w k, ht k⟩, h ▸ trivial, rfl⟩
  rw [h0] at hw
  exact zero_ne_one (congrFun hw ⟨0, by omega⟩)

/-- A vertex stratum is a single point. -/
theorem subsingleton_of_dim_eq_zero {i : D.ι} (h : D.dim i = 0) :
    (D.stratum i).Subsingleton := by
  have hdisc : DiscreteTopology (D.stratum i) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun p => ?_
    obtain ⟨U, g, hU, hp, hd, hsurj, hiff⟩ := D.exists_equation i p.1 p.2
    have hker : (fderiv ℝ g (fun k => (p.1 k : ℝ))).toLinearMap.ker = ⊥ := by
      have hs : Function.Surjective (fderiv ℝ g (fun k => (p.1 k : ℝ))) := fun w =>
        (hsurj _ hp w).imp fun _ h => h.1
      have hr : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (Fin (3 - D.dim i) → ℝ) := by
        simp [h]
      exact LinearMap.ker_eq_bot.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).2
        hs)
    obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ hker
    have hne := (((hd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      ).eventually_ne (c := 0) ⟨C, hC⟩
    rw [eventually_nhdsWithin_iff] at hne
    have hc : Continuous fun q : D.stratum i => fun k => ((q.1 k : ℝ)) :=
      continuous_pi fun k => continuous_subtype_val.comp
        ((continuous_apply k).comp continuous_subtype_val)
    rw [isOpen_iff_mem_nhds]
    rintro r rfl
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hne.and (hU.mem_nhds hp))] with q hq
    by_contra hqp
    exact hq.1 (fun he => hqp (Subtype.ext (funext fun k => Subtype.ext (congrFun he k))))
      ((hiff q.1 hq.2).1 q.2)
  have : PreconnectedSpace (D.stratum i) :=
    isPreconnected_iff_preconnectedSpace.1 (D.isConnected i).isPreconnected
  have := PreconnectedSpace.trivial_of_discrete (X := D.stratum i)
  exact Set.subsingleton_coe _ |>.1 this

/-- A progressive 3d diagram has finitely many vertices. -/
theorem finite_vertices : (D.ofDim 0).Finite := by
  have := D.finite
  exact Set.finite_iUnion fun i =>
    Set.finite_iUnion fun h => (D.subsingleton_of_dim_eq_zero h).finite

/-- A line ends in finitely many points, all of them vertices. -/
theorem line_frontier {i : D.ι} (h : D.dim i = 1) :
    closure (D.stratum i) \ D.stratum i ⊆ D.ofDim 0 ∧
      (closure (D.stratum i) \ D.stratum i).Finite := by
  have hsub : closure (D.stratum i) \ D.stratum i ⊆ D.ofDim 0 := by
    rintro p ⟨hp, hpi⟩
    obtain ⟨J, hJ, hlt⟩ := D.closure_eq i
    obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.1 (hJ ▸ hp)
    have := hlt j hj (fun e => hpi (e ▸ hpj))
    exact Set.mem_iUnion₂.2 ⟨j, by omega, hpj⟩
  exact ⟨hsub, D.finite_vertices.subset hsub⟩

/-- Vertices lie in the open cube. -/
theorem vertex_interior {i : D.ι} (h : D.dim i = 0) {p : Fin 3 → unitInterval}
    (hp : p ∈ D.stratum i) (k : Fin 3) : p k ≠ 0 ∧ p k ≠ 1 := by
  have hb := D.boundary i p hp
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨-, k', hk, -⟩ := hb.1 ⟨k, Or.inl h0⟩
    omega
  · obtain ⟨-, k', hk, -⟩ := hb.1 ⟨k, Or.inr h1⟩
    omega

/-- A surface does not reach the faces `x = 0` and `x = 1`. -/
theorem surface_x_interior {i : D.ι} (h : D.dim i = 2) {p : Fin 3 → unitInterval}
    (hp : p ∈ D.stratum i) : p 0 ≠ 0 ∧ p 0 ≠ 1 := by
  have hb := D.boundary i p hp
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · exact ((hb.1 ⟨0, Or.inl h0⟩).1 0 (by simp [h])).1 h0
  · exact ((hb.1 ⟨0, Or.inr h1⟩).1 0 (by simp [h])).2 h1

/-- A line does not reach the side faces `y = 0` and `y = 1`. -/
theorem line_y_interior {i : D.ι} (h : D.dim i = 1) {p : Fin 3 → unitInterval}
    (hp : p ∈ D.stratum i) : p 1 ≠ 0 ∧ p 1 ≠ 1 := by
  have hb := D.boundary i p hp
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · exact ((hb.1 ⟨1, Or.inl h0⟩).1 1 (by simp [h])).1 h0
  · exact ((hb.1 ⟨1, Or.inr h1⟩).1 1 (by simp [h])).2 h1

/-- The two sides of the plane `x = 1/2` are not one stratum. -/
theorem not_stratum_two_sided (i : D.ι) : D.stratum i ≠ {p | p 0 ≠ mid} := by
  intro h
  have hc : IsPreconnected ({mid}ᶜ : Set unitInterval) := by
    have := (D.isConnected i).isPreconnected.image (fun p => p 0) (continuous_apply 0).continuousOn
    rwa [h, show (fun p : Fin 3 → unitInterval => p 0) '' {p | p 0 ≠ mid} = {mid}ᶜ from
      Set.ext fun t => ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun ht => ⟨fun _ => t, ht, rfl⟩⟩] at this
  exact hc.Icc_subset (a := 0) (b := 1) (fun h => mid_ne_zero h.symm) (fun h => mid_ne_one h.symm)
    ⟨unitInterval.nonneg', unitInterval.le_one'⟩ rfl

end

end CategoryTheory.Progressive3dDiagram
