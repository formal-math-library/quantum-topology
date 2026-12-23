/-
Every marked surface can be glued at two marked points by every glueing map.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Lagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.OfGlueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Tube
import Canon.Lemmas.Manifold.InteriorChart

/-!
# The glued marked surface exists

For a marked surface, an ordered pair of its marked points and a glueing map there is a marked
surface with glueing data: the surface in which two discs about the points, turned by the glueing
map, are joined by a tube.

## Main results

* `BordismB.MarkedSurface.exists_disc_of_tangentMap`: discs with a given differential.
* `BordismB.MarkedSurface.exists_glueing_of_isGlueingMap`: the glued marked surface.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology
open FarTopology.ConformalBlocks.CurveGlueing
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- Every linear isomorphism of the plane onto the tangent plane of a surface at a point is the
differential at the centre of a disc about the point, in any neighbourhood of the point. -/
theorem exists_disc_of_tangentMap {M : Type*} [TopologicalSpace M] [ChartedSpace E₂ M]
    [IsManifold (𝓡 2) ∞ M] {x : M} {U : Set M} (hU : U ∈ 𝓝 x)
    (D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) x) :
    ∃ i : E₂ → M, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i ∧ Injective i ∧ (∀ y, i y ∈ U) ∧ i 0 = x ∧
      ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) i 0 v := by
  obtain ⟨e, hxe, he0, heU, het, hes, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡 2)
      (ContinuousLinearEquiv.refl ℝ E₂) (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) hU
  have hmem : ∀ y, y ∈ e.target := fun y => het ▸ mem_univ y
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e.symm := fun y =>
    ⟨{ toPartialEquiv := e.symm.toPartialEquiv
       open_source := e.open_target
       open_target := e.open_source
       contMDiffOn_toFun := hei.contMDiffOn
       contMDiffOn_invFun := hes }, hmem y, fun _ _ => rfl⟩
  have h0 : e.symm 0 = x := by rw [← he0, e.left_inv hxe]
  let B := ((hd 0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let L : E₂ ≃L[ℝ] E₂ := (D.trans (show TangentSpace (𝓡 2) x ≃ₗ[ℝ] E₂ from
    B.symm)).toContinuousLinearEquiv
  refine ⟨e.symm ∘ L, fun y => (L.toDiffeomorph.isLocalDiffeomorph y).comp (𝓡 2) M (hd _),
    fun y z h => L.injective (e.symm.injOn (hmem _) (hmem _) h),
    fun y => heU (e.map_target (hmem _)), by simpa using h0, fun v => ?_⟩
  rw [mfderiv_comp (I' := 𝓡 2) (0 : E₂) ((hd _).mdifferentiableAt (by simp))
    L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv, map_zero]
  exact (B.apply_symm_apply (D v)).symm

/-- Two discs whose differentials at the centres differ by a linear map which reverses the
orientation have opposite signs. -/
private theorem preservesAt_neg_of_map_eq_neg {M : Type*} [TopologicalSpace M] [ChartedSpace E₂ M]
    [IsManifold (𝓡 2) 1 M] {o : Orientation (𝓡 2) M} {x y : M} {i j : E₂ → M} (hi : i 0 = x)
    (hj : j 0 = y) {D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) i 0 v)
    {E : TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) y}
    (hE : _root_.Orientation.map _ E (o.toFun x) = -o.toFun y)
    (hDE : ∀ v, (D.trans E) v = mfderiv (𝓡 2) (𝓡 2) j 0 v)
    {w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂))}
    (h : (Orientation.ofModel (𝓡 2) w).PreservesAt o i 0) :
    (Orientation.ofModel (𝓡 2) w).PreservesAt (-o) j 0 := by
  subst hi hj
  obtain ⟨D', hD', hDo⟩ := h
  obtain rfl : D' = D := LinearEquiv.ext fun v => (hD' v).trans (hD v).symm
  exact ⟨D'.trans E, hDE, (Orientation.PreservesAt.reindex_map_trans D' E rfl rfl rfl _).trans
    ((congrArg (fun t => _root_.Orientation.reindex ℝ _ _ (_root_.Orientation.map _ E t))
      hDo).trans ((Orientation.reindex_finCongr_self _ _).trans hE))⟩

/-- **The glued marked surface exists**: for every marked surface, every ordered pair of two of its
marked points and every glueing map there is a marked surface with glueing data. -/
theorem exists_glueing_of_isGlueingMap (S : MarkedSurface) {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (hc : S.IsGlueingMap p q c) : ∃ S' : MarkedSurface, Nonempty (S.Glueing p q c S') := by
  classical
  obtain ⟨hpq, E, hE, hEo, hcpq⟩ := hc
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation fun h => hpq (Subtype.ext h)
  -- the discs, turned to the rays and to one another by the glueing map
  obtain ⟨θ₀, hθ₀⟩ := exists_planeRay_eq (show Module.RaySpace E₂ from S.ray p)
  obtain ⟨T, hT, -⟩ := exists_planeMap one_pos θ₀ (Or.inl rfl)
  let Dp : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier) := T.toLinearEquiv
  let Dq : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier) := Dp.trans E
  have hrp : Module.Ray.map Dp (planeRay 0) = S.ray p := by
    refine (rayMap_planeMap one_pos hT 0).trans ?_
    rw [mul_zero, zero_add, hθ₀]
  have hrq : Module.Ray.map Dq (planeRay 0) = S.ray q := by
    rw [rayMap_trans, hrp, ← hE, hcpq]
  obtain ⟨i₁, hi₁, hinj₁, hU₁, h₁, hd₁⟩ := exists_disc_of_tangentMap (hU.mem_nhds hpU) Dp
  obtain ⟨i₂, hi₂, hinj₂, hV₂, h₂, hd₂⟩ := exists_disc_of_tangentMap (hV.mem_nhds hqV) Dq
  let i : Bool → E₂ → S.surface.carrier := fun k => bif k then i₁ else i₂
  obtain ⟨w, hw⟩ := Orientation.exists_ofModel_preserves (by simp) hi₁ S.surface.orientation
  have hw₂ : (Orientation.ofModel (𝓡 2) w).PreservesAt (-S.surface.orientation) i₂ 0 :=
    preservesAt_neg_of_map_eq_neg h₁ h₂ hd₁ hEo hd₂ (hw 0)
  have hil : ∀ k x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (i k) x := by
    rintro (_ | _) x
    exacts [hi₂ x, hi₁ x]
  have hii : InjOn (fun z : Bool × E₂ => i z.1 z.2) (univ ×ˢ ball 0 2) := by
    rintro ⟨_ | _, x⟩ - ⟨_ | _, y⟩ - h
    · exact Prod.ext rfl (hinj₂ h)
    · exact (disjoint_left.1 hUV (hU₁ y) ((show i₂ x = i₁ y from h) ▸ hV₂ x)).elim
    · exact (disjoint_left.1 hUV (hU₁ x) ((show i₁ x = i₂ y from h) ▸ hV₂ y)).elim
    · exact Prod.ext rfl (hinj₁ h)
  obtain ⟨M, φ, ε, g, hg, hφ, hφi⟩ := exists_isCutAlong_of_discs S.surface (i := i) (w := w)
    (fun k x _ => hil k x) hii fun x hx => ⟨hw x,
      Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) isPreconnected_univ (fun y _ => hi₂ y) (mem_univ 0) hw₂
        (mem_univ x)⟩
  have h₁' : i true 0 = p := h₁
  have h₂' : i false 0 = q := h₂
  have hcE : c = Module.Ray.map (Dp.symm.trans Dq) := funext fun r => by
    rw [hE, show Dp.symm.trans Dq = E from LinearEquiv.ext fun v => by simp [Dq]]
  -- the marked points and their rays
  have hfin : {y | y ∉ φ '' sphere 0 1 ∧ g y ∈ S.points}.Finite :=
    Finite.of_injOn (t := (S.points : Set S.surface.carrier)) (fun y hy => hy.2)
      (hg.bijOn_collapse.injOn.mono fun y hy => hy.1) S.points.finite_toSet
  have hpts : ∀ y, y ∈ hfin.toFinset ↔ y ∉ φ '' sphere 0 1 ∧ g y ∈ S.points := fun y =>
    hfin.mem_toFinset
  let D : ∀ y : hfin.toFinset, TangentSpace (𝓡 2) (y : M.carrier) ≃ₗ[ℝ] TangentSpace (𝓡 2) (g y) :=
    fun y => ((hg.isLocalDiffeomorphAt_collapse y
      ((hpts y).1 y.2).1).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  -- the Lagrangian subgroup
  have hk : Continuous fun y => pinchMap (p : S.surface.carrier) q (g y) := by
    rw [← h₁', ← h₂']
    refine hg.continuous_pinch fun x hx => hφ ⟨x, ?_⟩
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
    norm_num
  have hL : ∀ x y, i true 0 = x → i false 0 = y →
      ∀ hk : Continuous fun z => pinchMap x y (g z), M.IsCupLagrangian
        ((S.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap x y))).map
          (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩)) := by
    rintro _ _ rfl rfl hk
    exact hg.isCupLagrangian_induced one_lt_two hφ hφi hk S.isIntegralLagrangian
  let S' : MarkedSurface := ⟨M, hfin.toFinset,
    fun y => Module.Ray.map (D y).symm (S.ray ⟨g y, ((hpts y).1 y.2).2⟩), _, hL _ _ h₁' h₂' hk⟩
  have hray : ∀ (y : S'.points) (x : S.points), g y = x →
      ∃ D : TangentSpace (𝓡 2) (y : S'.surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2) (x : S.surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) g y v) ∧ Module.Ray.map D (S'.ray y) = S.ray x := by
    rintro y ⟨_, hx⟩ rfl
    exact ⟨D y, fun v => rfl, by
      change Module.Ray.map (D y) (Module.Ray.map (D y).symm _) = _
      rw [← Module.Ray.map_symm, Equiv.apply_symm_apply]⟩
  obtain ⟨G, -⟩ := hg.exists_glueing_of (S := S) (S' := S') one_lt_two hφ hφi h₁' h₂' hd₁ hrp hd₂
    hrq hpts hray hk rfl
  rw [hcE]
  exact ⟨S', ⟨G⟩⟩

end MarkedSurface

end BordismB
