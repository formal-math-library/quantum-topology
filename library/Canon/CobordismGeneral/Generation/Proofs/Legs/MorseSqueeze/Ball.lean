import Canon.CobordismGeneral.Generation.Proofs.Legs.PointCoordinates

/-!
# Connected sets of a member in a ball of the coordinates

The points over the vectors of an open set are a neighbourhood, in their member, of each of them.
So a connected set of the member which contains the chosen point and none of the points over a
sphere in the domain of the coordinates lies over the open ball of that sphere.  Along the points
over vectors the derivatives of the times are times of tangent vectors.

## Main results

* `CobordismGeneral.Generation.IsPatchedAround.subset_image_ball`.
* `CobordismGeneral.Generation.IsPatchedAround.exists_tangent`.
-/

open Set Filter Function Metric Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType n)) m k a}
  {c : Canon.TopologicalSimplex a.len → Ambient n} (hσ : IsPatchedAround σ c)
include hσ

/-- The points over vectors move continuously. -/
theorem IsPatchedAround.continuousOn_coordPoint :
    ContinuousOn (coordPoint σ c) (coordDomain σ c) :=
  ((inclLinear n (pointBound σ)).continuous.comp_continuousOn
    hσ.isSmoothAlongFibres_coordPoint.continuousOn).congr fun _ hq ↦
      (inclLinear_projLinear_pointBound (hσ.coordPoint_spec hq).1).symm

/-- Along the points over vectors the derivatives of the times, from those of the chosen point,
are the times of tangent vectors. -/
theorem IsPatchedAround.exists_tangent {q : Coord n × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) (w : Coord n) :
    ∃ v ∈ verticalTangent σ.family.total (coordPoint σ c q, q.2),
      ∀ i, v.2 i = fibreDeriv (fun q ↦ (coordPoint σ c q).2 i - (c q.2).2 i) q w := by
  obtain ⟨N, dom, φ, h⟩ := hσ.exists_patch
  obtain ⟨V, θ, hV, hqV, hθ, hall⟩ := hσ.exists_local_inverse h hq
  obtain ⟨-, hd, he, -⟩ := hall q hqV
  refine ⟨inclLinear n N (fibreDeriv φ (θ q, q.2) (fibreDeriv θ q w)), ?_, fun i ↦ ?_⟩
  · rw [← he, ← inclPoint_eq (φ (θ q, q.2), q.2), h.verticalTangent_eq hd]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  have h₁ : HasFDerivAt (fun y ↦ φ (θ (y, q.2), q.2))
      ((fibreDeriv φ (θ q, q.2)).comp (fibreDeriv θ q)) q.1 :=
    HasFDerivAt.comp (g := fun x ↦ φ (x, q.2)) q.1 (h.smooth.hasFDerivAt hd)
      (hθ.hasFDerivAt hqV)
  set L : (Fin N → ℝ) × Coord n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hev : (fun y ↦ (coordPoint σ c (y, q.2)).2 i - (c q.2).2 i) =ᶠ[𝓝 q.1]
      fun y ↦ L (φ (θ (y, q.2), q.2)) - (c q.2).2 i := by
    filter_upwards [(hV.preimage (Continuous.prodMk_left q.2)).mem_nhds hqV] with y hy
    rw [← (hall (y, q.2) hy).2.2.1]
    rfl
  have h₂ : HasFDerivAt (fun y ↦ L (φ (θ (y, q.2), q.2)) - (c q.2).2 i)
      (L.comp ((fibreDeriv φ (θ q, q.2)).comp (fibreDeriv θ q))) q.1 :=
    (L.hasFDerivAt.comp q.1 h₁).sub_const _
  change _ = fderiv ℝ (fun y ↦ (coordPoint σ c (y, q.2)).2 i - (c q.2).2 i) q.1 w
  rw [hev.fderiv_eq, h₂.fderiv]
  rfl

/-- The points over a neighbourhood of a vector are a neighbourhood in the member. -/
theorem IsPatchedAround.image_mem_nhdsWithin {q : Coord n × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) {U : Set (Coord n)} (hU : U ∈ 𝓝 q.1) :
    (fun y ↦ coordPoint σ c (y, q.2)) '' U ∈
      𝓝[fibre σ.family.total q.2] coordPoint σ c q := by
  obtain ⟨N, dom, φ, h⟩ := hσ.exists_patch
  obtain ⟨V, θ, hV, hqV, hθ, hall⟩ := hσ.exists_local_inverse h hq
  obtain ⟨-, hd, he, hinj⟩ := hall q hqV
  have hU' : U ∩ {y | (y, q.2) ∈ V} ∈ 𝓝 q.1 :=
    inter_mem hU ((hV.preimage (Continuous.prodMk_left q.2)).mem_nhds hqV)
  have hmap := ((hθ.1 q hqV).hasStrictFDerivAt' (hθ.hasFDerivAt hqV) (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective
      (f := (fibreDeriv θ q).toLinearMap)).1 hinj))
  have himg : (fun y ↦ θ (y, q.2)) '' (U ∩ {y | (y, q.2) ∈ V}) ∈ 𝓝 (θ q) :=
    (show map (fun y ↦ θ (y, q.2)) (𝓝 q.1) = 𝓝 (θ q) from hmap) ▸ image_mem_map hU'
  have hO : {z : Coord n × Canon.TopologicalSimplex a.len |
      z.1 ∈ (fun y ↦ θ (y, q.2)) '' (U ∩ {y | (y, q.2) ∈ V})} ∈ 𝓝 (θ q, q.2) :=
    continuous_fst.continuousAt.preimage_mem_nhds himg
  have hev := h.eventually_exists σ.family.isBordismFamily_total hd hO
  rw [inclPoint_eq] at hev
  simp only [he] at hev
  have hc : ContinuousAt (fun e ↦ ((e, q.2) : Point n a.len)) (coordPoint σ c q) :=
    (Continuous.prodMk_left q.2).continuousAt
  filter_upwards [nhdsWithin_le_nhds (hc.eventually hev), self_mem_nhdsWithin] with e he' hem
  obtain ⟨⟨x, t⟩, ⟨⟨y, hy, hyx⟩, -⟩, hqe⟩ := he' hem
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨hqe, rfl⟩ := hqe
  refine ⟨y, hy.1, ?_⟩
  change coordPoint σ c (y, q.2) = e
  rw [← hqe, ← (hall (y, q.2) hy.2).2.2.1]
  exact congrArg (fun x ↦ inclLinear n N (φ (x, q.2))) hyx

/-- **A connected set of the member off a sphere lies over its ball.** -/
theorem IsPatchedAround.subset_image_ball {s : Canon.TopologicalSimplex a.len} {ρ : ℝ}
    (hρ : 0 < ρ) (hball : ∀ y ∈ closedBall (0 : Coord n) ρ, (y, s) ∈ coordDomain σ c)
    {A : Set (Ambient n)} (hA : IsPreconnected A) (hAm : A ⊆ fibre σ.family.total s)
    (hcA : c s ∈ A) (hsph : ∀ y : Coord n, ‖y‖ = ρ → coordPoint σ c (y, s) ∉ A) :
    A ⊆ (fun y ↦ coordPoint σ c (y, s)) '' ball 0 ρ := by
  set F := fun y ↦ coordPoint σ c (y, s)
  have hK : IsClosed (F '' closedBall 0 ρ) :=
    ((isCompact_closedBall 0 ρ).image_of_continuousOn (hσ.continuousOn_coordPoint.comp
      (continuous_id.prodMk continuous_const).continuousOn hball)).isClosed
  set U := interior (F '' ball 0 ρ ∪ Aᶜ)
  have hU : F '' ball 0 ρ ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (mem_nhdsWithin_iff_eventually.1
      (hσ.image_mem_nhdsWithin (q := (y, s)) (hball y (ball_subset_closedBall hy))
        (isOpen_ball.mem_nhds hy))) fun e he ↦ ?_)
    by_cases heA : e ∈ A
    · exact Or.inl (he (hAm heA))
    · exact Or.inr heA
  have hin : ∀ e ∈ A, e ∈ F '' closedBall 0 ρ → e ∈ F '' ball 0 ρ := by
    rintro _ heA ⟨y, hy, rfl⟩
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).lt_of_ne
      fun e ↦ hsph y e heA))
  intro e heA
  by_contra hne
  obtain ⟨e', he'A, he'U, he'K⟩ := hA U (F '' closedBall 0 ρ)ᶜ isOpen_interior hK.isOpen_compl
    (fun x hx ↦ (em (x ∈ F '' closedBall 0 ρ)).imp (fun h ↦ hU (hin x hx h)) id)
    ⟨c s, hcA, hU ⟨0, mem_ball_self hρ, hσ.coordPoint_zero s⟩⟩
    ⟨e, heA, fun h ↦ hne (hin e heA h)⟩
  exact he'K (image_mono ball_subset_closedBall ((interior_subset he'U).resolve_right
    (not_not_intro he'A)))

end CobordismGeneral.Generation
