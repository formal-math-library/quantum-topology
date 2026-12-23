/-
Closing up by 3-handles and a 4-handle keeps the fundamental group.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.HollowGroup
import Canon.Lemmas.FundamentalGroup.FlowCollar
import Canon.Models.InvarianceOfDomain.Final

/-!
# The closing piece and the fundamental group

A closed presented manifold is the union of a closed copy of the hollowed trace and of a closed
copy of a hollow ball, whose interiors are crossed inwards by a flow.  By invariance of domain
the frontier of the second copy is its boundary, which has the fundamental group of the hollow
ball, so the first copy has the fundamental group of the manifold.

## Main results

* `Kirby.bijective_map_of_closing`: the copy of the handlebody has the group of the manifold.
* `Kirby.Trace.pathConnectedSpace_hollow`: the hollowed trace is path connected.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {S : Set ℂ} {ε : ℝ} {ψ : hollowBall S ε → W}

/-- A point of the boundary of a hollow ball is not interior to a closed copy of the hollow ball
in a 4-manifold without boundary. -/
theorem notMem_interior_range_of_mem_hollowSphere (hS : IsDotConfiguration S ε)
    (hψ : IsClosedEmbedding ψ) (hb : I.boundary W = ∅) (hE : Module.finrank ℝ E = 4)
    {p : hollowBall S ε} (hp : (p : E4) ∈ hollowSphere S ε) :
    ψ p ∉ interior (range ψ) := by
  classical
  intro hint
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let L : E4 ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  set e := extChartAt I (ψ p)
  have hx : e (ψ p) ∈ interior (range I) := by
    rcases I.isInteriorPoint_or_isBoundaryPoint (ψ p) with h | h
    · exact h
    · exact ((eq_empty_iff_forall_notMem.1 hb) _ h).elim
  have htgt : interior e.target ∈ 𝓝 (e (ψ p)) := interior_mem_nhds.2 (by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx)]
    exact extChartAt_target_mem_nhdsWithin (I := I) (ψ p))
  let inv : W → E4 := fun w =>
    if h : w ∈ range ψ then (hψ.isEmbedding.toHomeomorph.symm ⟨w, h⟩ : E4) else 0
  have hinv : ∀ q, inv (ψ q) = q := fun q => by
    rw [show inv (ψ q) = (hψ.isEmbedding.toHomeomorph.symm ⟨ψ q, mem_range_self q⟩ : E4) from
      dif_pos (mem_range_self q)]
    exact congrArg Subtype.val (hψ.isEmbedding.toHomeomorph.symm_apply_apply q)
  have hinvc : ContinuousOn inv (range ψ) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hψ.isEmbedding.toHomeomorph.symm.continuous).congr fun w => by
      simp only [Function.comp_apply, domRestrict_apply, inv]
      rw [dif_pos w.2])
  obtain ⟨O, hOt, hO, hxO⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem htgt
    ((continuousAt_extChartAt_symm (I := I) (ψ p)).preimage_mem_nhds
      (isOpen_interior.mem_nhds (show e.symm (e (ψ p)) ∈ interior (range ψ) by
        rwa [e.left_inv (mem_extChartAt_source (ψ p))]))))
  let f : E4 → E4 := fun y => inv (e.symm (L y))
  have hmap : MapsTo (fun y => e.symm (L y)) (L ⁻¹' O) (range ψ) := fun y hy =>
    interior_subset (hOt hy).2
  have hfc : ContinuousOn f (L ⁻¹' O) := hinvc.comp
    ((continuousOn_extChartAt_symm (ψ p)).comp L.continuous.continuousOn
      fun y hy => interior_subset (hOt hy).1) hmap
  have hfi : InjOn f (L ⁻¹' O) := fun y hy z hz h => by
    obtain ⟨q, hq⟩ := hmap hy
    obtain ⟨q', hq'⟩ := hmap hz
    simp only [f, ← hq, ← hq', hinv] at h
    rw [Subtype.ext h] at hq
    exact L.injective (e.symm.injOn (by rw [e.symm_source]; exact interior_subset (hOt hy).1)
      (by rw [e.symm_source]; exact interior_subset (hOt hz).1) (hq.symm.trans hq'))
  have hopen : IsOpen (f '' (L ⁻¹' O)) := InvarianceOfDomain.invarianceOfDomain 4 E4 E4
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin _ f (hO.preimage L.continuous) hfc hfi
  have hsub : f '' (L ⁻¹' O) ⊆ hollowBall S ε := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq⟩ := hmap hy
    simp only [f, ← hq, hinv]
    exact q.2
  have hpint : (p : E4) ∈ interior (hollowBall S ε) := interior_maximal hsub hopen
    ⟨L.symm (e (ψ p)), by simpa using hxO, by
      simp only [f, L.apply_symm_apply, e.left_inv (mem_extChartAt_source (ψ p)), hinv]⟩
  rw [Straightening.interior_hollowBall hS.1 hS.2.1] at hpint
  rcases hp.2 with h | ⟨a, ha, h⟩
  exacts [hpint.1.ne h, (hpint.2 a ha).ne' h]

/-- **Closing up keeps the fundamental group.**  A closed copy of a path connected space and a
closed copy of a hollow ball that cover a 4-manifold without boundary and meet in the boundary of
the latter, which is a smooth copy up to the rounding of corners, give the first copy the
fundamental group of the manifold. -/
theorem bijective_map_of_closing {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {φ : X → W} (hφ : IsClosedEmbedding φ) (hS : IsDotConfiguration S ε)
    (hψ : IsClosedEmbedding ψ) (hun : range φ ∪ range ψ = univ)
    (hin : range φ ∩ range ψ = ψ '' {p | (p : E4) ∈ hollowSphere S ε})
    (hb : I.boundary W = ∅) (hE : Module.finrank ℝ E = 4)
    (hcopy : IsSmoothCopy I (range ψ) (hollowBall S ε)) (x : X) :
    Function.Bijective (FundamentalGroup.map ⟨φ, hφ.continuous⟩ x) := by
  obtain ⟨k, θ, -, -, -, hθ, hθ0, hθadd, hθC, -, -, -⟩ := hcopy
  set C := range ψ
  have hC : IsClosed C := hψ.isClosed_range
  have hA : (interior C)ᶜ = range φ := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw hwi => ?_
    · rcases (eq_univ_iff_forall.1 hun w) with h | h
      · exact h
      · have hfr : w ∈ closure Cᶜ := by rw [closure_compl]; exact hw
        refine closure_minimal (fun v hv => ?_) hφ.isClosed_range hfr
        exact (eq_univ_iff_forall.1 hun v).resolve_right hv
    · obtain ⟨p, hp, rfl⟩ := hin.subset ⟨hw, interior_subset hwi⟩
      exact notMem_interior_range_of_mem_hollowSphere hS hψ hb hE hp hwi
  have hB : frontier C = ψ '' {p | (p : E4) ∈ hollowSphere S ε} := by
    rw [hC.frontier_eq, sdiff_eq, hA, ← hin, inter_comm]
  have := hS.pathConnectedSpace_hollowBall
  have := hS.pathConnectedSpace_hollowSphere
  let g : C(hollowSphere S ε, W) := ⟨fun p => ψ (hollowSphereIncl S ε p),
    hψ.continuous.comp (hollowSphereIncl S ε).continuous⟩
  have hgr : range g = frontier C := by
    rw [hB]
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨hollowSphereIncl S ε p, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.1, hp⟩, rfl⟩
  have hge : IsEmbedding g := hψ.isEmbedding.comp (IsEmbedding.inclusion fun _ h => h.1)
  let eB : hollowSphere S ε ≃ₜ frontier C :=
    hge.toHomeomorph.trans (Homeomorph.setCongr hgr)
  let eC : hollowBall S ε ≃ₜ C := hψ.isEmbedding.toHomeomorph
  let p₀ : hollowSphere S ε := Classical.choice (PathConnectedSpace.nonempty)
  have hBC : Function.Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion hC.frontier_subset) (eB p₀)) := by
    have hsurj := (FundamentalGroup.map_homeomorph_bijective eB p₀)
    refine (Function.Bijective.of_comp_iff _ hsurj).1 ?_
    have heq : (FundamentalGroup.map (ContinuousMap.inclusion hC.frontier_subset) (eB p₀) ∘
        FundamentalGroup.map ⟨eB, eB.continuous⟩ p₀) =
        FundamentalGroup.map ⟨eC, eC.continuous⟩ (hollowSphereIncl S ε p₀) ∘
          FundamentalGroup.map (hollowSphereIncl S ε) p₀ := funext fun q => by
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      rfl
    exact heq ▸ (FundamentalGroup.map_homeomorph_bijective eC _).comp
      (bijective_map_hollowSphereIncl hS p₀)
  have hkey := FundamentalGroup.bijective_map_compl_interior_of_flow hθ.continuous hθ0 hθadd hC
    hθC (hA ▸ isPathConnected_range hφ.continuous)
    (isPathConnected_range hψ.continuous) (hgr ▸ isPathConnected_range g.continuous)
    (eB p₀).2 hBC
  let eA : X ≃ₜ ↥(interior C)ᶜ :=
    hφ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hA.symm)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ = (eB p₀ : W) := hA.subset (eB p₀).2.2
  have hx₀' : eA x₀ = ⟨_, (eB p₀).2.2⟩ := Subtype.ext hx₀
  have h₀ : Function.Bijective (FundamentalGroup.map ⟨φ, hφ.continuous⟩ x₀) := by
    rw [← hx₀'] at hkey
    have heq : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(interior C)ᶜ, W)) (eA x₀) ∘ FundamentalGroup.map ⟨eA, eA.continuous⟩ x₀) =
        FundamentalGroup.map ⟨φ, hφ.continuous⟩ x₀ := funext fun q => by
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      rfl
    exact heq ▸ hkey.comp (FundamentalGroup.map_homeomorph_bijective eA x₀)
  let γ := PathConnectedSpace.somePath x₀ x
  refine (Function.Bijective.of_comp_iff _
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).bijective).1 ?_
  rw [show FundamentalGroup.map ⟨φ, hφ.continuous⟩ x ∘
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map hφ.continuous) ∘
        FundamentalGroup.map ⟨φ, hφ.continuous⟩ x₀ from funext fun q =>
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ γ q]
  exact (MulEquiv.bijective _).comp h₀

/-- If the attaching maps take their values in a path connected hollow ball, the hollowed trace
is path connected. -/
theorem Trace.pathConnectedSpace_hollow {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : E4) 1) (S : Set ℂ) (ε : ℝ)
    (ht : ∀ i p, ((t i p : sphere (0 : E4) 1) : E4) ∈ hollowBall S ε)
    [PathConnectedSpace (hollowBall S ε)] : PathConnectedSpace (Trace.hollow t S ε) := by
  let b : C(hollowBall S ε, closedBall (0 : E4) 1) :=
    ⟨fun p => ⟨p.1, mem_closedBall_zero_iff.2 p.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨p₀⟩ := PathConnectedSpace.nonempty (X := hollowBall S ε)
  refine isPathConnected_iff_pathConnectedSpace.1
    ⟨ball t (b p₀), fun p hp => (ball_injective t hp) ▸ p₀.2, fun {x} hx => ?_⟩
  have hball : ∀ p : hollowBall S ε, JoinedIn (Trace.hollow t S ε) (ball t (b p₀)) (ball t (b p)) :=
    fun p => ⟨(PathConnectedSpace.somePath p₀ p).map ((continuous_ball t).comp b.continuous),
      fun u q hq => (ball_injective t hq) ▸ ((PathConnectedSpace.somePath p₀ p) u).2⟩
  rw [hollow_eq_image t S ε ht] at hx
  obtain ⟨_, (⟨p, hp, rfl⟩ | ⟨⟨i, q⟩, rfl⟩), rfl⟩ := hx
  · exact hball ⟨p.1, hp⟩
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  let q₀ : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    (SolidTorusExtension.circleToDisc (1 : Circle), ⟨0, by simp⟩)
  let γ := (PathConnectedSpace.somePath q₀ q).map (continuous_handle t i)
  refine (hball ⟨t i (1, ⟨0, by simp⟩), ht i _⟩).trans ?_
  refine ⟨γ.cast (ball_tube t i 1 _) rfl, fun u => ?_⟩
  rw [hollow_eq_image t S ε ht]
  exact ⟨Sum.inr (i, _), Or.inr ⟨_, rfl⟩, rfl⟩

end Kirby

end
