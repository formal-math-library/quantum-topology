/-
The smooth model of a filling along a slope of the boundary torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.TubeModel
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Manifold3.BoundarySlope
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing

/-!
# The smooth model of a filling with cyclic groups

A slope of the boundary torus goes to the meridians of a parametrisation by the torus that is
isotopic to a linear one, so may be taken smooth.  The smooth filling along that parametrisation
is a filling along the slope, so it is homeomorphic to any other.

## Main result

* `Manifold3.CyclicSurgery.exists_fillingModel`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Manifold3.CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The slices of a level-preserving homeomorphism are bijective. -/
private theorem bijective_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : I × X ≃ₜ I × Y) (hF : ∀ p, (F p).1 = p.1) (t : I) :
    Bijective fun x => (F (t, x)).2 := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have : F (t, x) = F (t, y) := Prod.ext ((hF _).trans (hF (t, y)).symm) h
    exact congrArg Prod.snd (F.injective this)
  · obtain ⟨⟨s, x⟩, hx⟩ := F.surjective (t, y)
    have hs : s = t := (hF (s, x)).symm.trans (congrArg Prod.fst hx)
    subst hs
    exact ⟨x, congrArg Prod.snd hx⟩

/-- **The smooth model of a filling with cyclic groups.** If a filling along the slope `r` has
cyclic groups, the manifold is the outside of a tube in a closed manifold with cyclic groups, the
parametrisation `ψ` takes the meridians to curves of slope `r`. -/
theorem exists_fillingModel (T : BoundaryTori M 1) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    {W₁ : Type} [TopologicalSpace W₁]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r.1 r.2) W₁)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W)
      (_ : IsManifold (𝓡 3) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
      (j : C(M, W)) (ν : Circle × ℂ → W) (ψ : (Circle × Circle) ≃ₜ (Circle × Circle)),
      IsTubeExterior j ν ∧ (∀ w, IsCyclic (FundamentalGroup W w)) ∧
      (∀ z u : Circle, j (T.torus 0 (ψ (z, u))) = ν (z, (u : ℂ))) ∧
      ∀ z : Circle, (⟨fun u => ψ (z, u), by fun_prop⟩ : C(Circle, Circle × Circle)).Homotopic
        ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.isManifold_boundary 3 M
  have hrange : range (T.torus 0) = (𝓡∂ 3).boundary M := by
    rw [← T.iUnion_range]
    exact Subset.antisymm (subset_iUnion (fun i => range (T.torus i)) 0)
      (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
  let rT : Circle × Circle ≃ₜ range (T.torus 0) := (T.isEmbedding 0).toHomeomorph
  let tT : Circle × Circle ≃ₜ (𝓡∂ 3).boundary M := rT.trans (Homeomorph.setCongr hrange)
  obtain ⟨α, β, hαβ⟩ := hr.symm
  let A : (Circle × Circle) ≃ₜ (Circle × Circle) := Canon.linearGluing r.2 r.1 α β hαβ
  have hA : ∀ u : Circle, A (1, u) = (u ^ r.1, u ^ r.2) := fun u => by
    simp [A, Canon.linearGluing]
  obtain ⟨f⟩ := Canon.exists_diffeomorph_surface_one
  obtain ⟨Φ, F, hF, hF0, hF1⟩ :=
    Canon.exists_diffeomorph_areIsotopic (f.symm.toHomeomorph.trans (A.trans tT))
  let e : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ (𝓡∂ 3).boundary M := f.trans Φ
  let ψ : (Circle × Circle) ≃ₜ (Circle × Circle) := e.toHomeomorph.trans tT.symm
  have hψ : ∀ p, T.torus 0 (ψ p) = (e p : M) := fun p =>
    congrArg Subtype.val (tT.apply_symm_apply (e p))
  -- the isotopy from the linear parametrisation to the smooth one
  let G : C(I × (Circle × Circle), Circle × Circle) :=
    ⟨fun q => tT.symm (F (q.1, f q.2)).2, by
      have := f.continuous
      fun_prop⟩
  have hG0 : ∀ p, G (0, p) = A p := fun p => by
    show tT.symm (F (0, f p)).2 = A p
    rw [hF0]
    simp
  have hG1 : ∀ p, G (1, p) = ψ p := fun p => by
    show tT.symm (F (1, f p)).2 = ψ p
    rw [hF1]
    rfl
  have hGb : ∀ t, Bijective fun p => G (t, p) := fun t =>
    tT.symm.bijective.comp ((bijective_slice F hF t).comp f.toEquiv.bijective)
  obtain ⟨W, tW, cW, mW, hT2, hK, j, ν, h, hjν⟩ := exists_tubeExterior e
  have hjψ : ∀ z u : Circle, j (T.torus 0 (ψ (z, u))) = ν (z, (u : ℂ)) := fun z u => by
    rw [hψ]
    exact hjν z u
  refine ⟨W, tW, cW, mW, hT2, hK, j, ν, ψ, h, ?_, hjψ, fun z => ?_⟩
  · -- the model is a filling along the slope
    let g : closedBall (0 : ℂ) 1 × Circle → W := fun q => ν (q.2, q.1)
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hg : IsClosedEmbedding g := (h.isOpenEmbedding.continuous.comp (by fun_prop)
      : Continuous g).isClosedEmbedding fun q q' hq => by
        have := h.isOpenEmbedding.injective hq
        rw [Prod.mk.injEq] at this
        exact Prod.ext (Subtype.ext this.2) this.1
    have hjT : j '' range (T.torus 0) = ν '' (univ ×ˢ sphere 0 1) := by
      rw [hrange, h.boundary_eq, image_preimage_eq_of_subset]
      rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact (h.tube_mem_range_iff z w).2 (mem_sphere_zero_iff_norm.1 hw).ge
    have hgr : range g = ν '' (univ ×ˢ closedBall 0 1) := by
      ext w
      exact ⟨fun ⟨q, hq⟩ => ⟨(q.2, q.1), ⟨trivial, q.1.2⟩, hq⟩,
        fun ⟨p, hp, hpw⟩ => ⟨(⟨p.2, hp.2⟩, p.1), hpw⟩⟩
    have hW : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ u => (e (1, u) : M)) W := by
      refine ⟨hW₁.1, hW₁.2.1, j, fun _ => g, j.continuous.isClosedEmbedding h.isEmbedding.injective,
        fun _ => hg, fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_,
        fun _ => ?_, fun _ u => (hjν 1 u).symm⟩
      · rw [iUnion_const, hgr, h.range_eq]
        exact eq_univ_of_forall fun w => (em _).symm.imp id fun hw =>
          image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hw
      · rw [hgr, hjT]
        refine Subset.antisymm ?_ (subset_inter ?_ ?_)
        · rintro _ ⟨⟨x, rfl⟩, hx⟩
          rw [← hjT, hrange]
          exact mem_image_of_mem j ((h.mem_boundary_iff x).2 hx)
        · rw [← hjT]
          exact image_subset_range _ _
        · exact image_mono (Set.prod_mono Subset.rfl sphere_subset_closedBall)
      · rw [hjT]
        ext w
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(q.2, q.1), ⟨trivial, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩
        · rintro ⟨p, ⟨-, hp⟩, rfl⟩
          exact ⟨(⟨p.2, sphere_subset_closedBall hp⟩, p.1), mem_sphere_zero_iff_norm.1 hp, rfl⟩
    let H : I × range (T.torus 0) → range (T.torus 0) := fun q =>
      rT (G (σ q.1, ψ.symm (rT.symm q.2)))
    have hW' : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ => T.curve 0 r.1 r.2) W := by
      refine hW.of_isotopy (fun _ => H) (fun _ => by fun_prop) (fun _ t => ?_) (fun _ x => ?_)
        fun _ u => ⟨rT (ψ (1, u)), hψ _, ?_⟩
      · exact rT.bijective.comp ((hGb (σ t)).comp (ψ.symm.bijective.comp rT.symm.bijective))
      · simp [H, hG1]
      · simp only [H, rT.symm_apply_apply, ψ.symm_apply_apply, unitInterval.symm_one, hG0, hA]
        rfl
    obtain ⟨θ⟩ := hW₁.nonempty_homeomorph hW'
    have : LocallyPathConnectedSpace M :=
      Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    obtain ⟨-, hpc, -⟩ := T.exists_fillingMap 0 hr hW'
    intro w
    have := MulEquiv.isCyclic (MulEquiv.ofBijective (FundamentalGroup.map θ x₁)
      (FundamentalGroup.map_homeomorph_bijective θ x₁)) |>.1 inferInstance
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (θ x₁) w)).isCyclic.1 this
  · -- the meridians have slope `r`
    let ι₁ : C(Circle, Circle × Circle) := ⟨fun u => (z, u), by fun_prop⟩
    let ι₀ : C(Circle, Circle × Circle) := ⟨fun u => (1, u), by fun_prop⟩
    obtain ⟨γ⟩ : Joined z 1 := PathConnectedSpace.joined z 1
    have hι : ι₁.Homotopic ι₀ :=
      ⟨{ toFun := fun q => (γ q.1, q.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun u => by simp [ι₁]
         map_one_left := fun u => by simp [ι₀] }⟩
    have hAψ : (ψ : C(Circle × Circle, Circle × Circle)).Homotopic
        (A : C(Circle × Circle, Circle × Circle)) :=
      ContinuousMap.Homotopic.symm
        ⟨{ toFun := G, map_zero_left := hG0, map_one_left := hG1 }⟩
    have hcurve : (A : C(Circle × Circle, Circle × Circle)).comp ι₀ =
        ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩ := ContinuousMap.ext hA
    exact hcurve ▸ hAψ.comp hι

end Manifold3.CyclicSurgery

end
