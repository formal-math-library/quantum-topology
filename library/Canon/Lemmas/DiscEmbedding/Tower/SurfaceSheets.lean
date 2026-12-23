/-
Surfaces under coverings with simply connected preimages.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.DiscEmbedding.Tower.FirstStageSheets

/-!
# Surfaces and coverings

Storeys are not flat at their double points, but they are covered by surfaces.  In dimension above
three a path is pushed off such a set rel ends, and its lift keeps the end; so a negligible one
leaves a simply connected preimage simply connected.

## Main results

* `DiscEmbedding.isSimplyConnected_preimage_diff_of_isSurfaceCovered`.
-/

open Set Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {E : Type*} [TopologicalSpace E] {p : E → M}

/-- **Surfaces and coverings**: removing a negligible closed set covered by surfaces from an open
set of interior points with simply connected preimage leaves the preimage simply connected. -/
theorem isSimplyConnected_preimage_diff_of_isSurfaceCovered (hp : IsCoveringMap p)
    (hdim : 3 < finrank ℝ EM) {W S : Set M} (hW : IsOpen W) (hWi : W ⊆ J.interior M)
    (hs : IsSimplyConnected (p ⁻¹' W)) (hS : IsClosed S) (hSs : IsSurfaceCovered J S)
    (h : IsNegligible W S) : IsSimplyConnected (p ⁻¹' (W \ S)) := by
  refine isSimplyConnected_preimage_diff_of_isPathConnected hp hs ?_ h
  obtain ⟨T, _, hO, hu, hsub⟩ := hSs.exists_family
  obtain ⟨e, he⟩ := hs.isPathConnected.nonempty
  obtain ⟨V, hVW, -, hyV, hsc, hpc⟩ := exists_simplyConnected_nhd_diff_surfaces hdim hO hu hsub
    (hWi he) (hW.mem_nhds he)
  obtain ⟨z, hzV, hzS⟩ := hpc.nonempty
  -- a point upstairs over the nearby point
  obtain ⟨ρ, hρ⟩ := hsc.isPathConnected.joinedIn (p e) hyV z hzV
  set e₀ : E := hp.liftPath ρ.toContinuousMap e ρ.source 1
  have he₀ : p e₀ = z := (congr_fun (hp.liftPath_lifts _ e ρ.source) 1).trans ρ.target
  refine isPathConnected_iff.2
    ⟨⟨e₀, show p e₀ ∈ W \ S from he₀ ▸ ⟨hVW hzV, hzS⟩⟩, fun a ha b hb => ?_⟩
  obtain ⟨γ, hγ⟩ := hs.isPathConnected.joinedIn a ha.1 b hb.1
  let P : Path (⟨p a, ha.1⟩ : ↥W) ⟨p b, hb.1⟩ :=
    { toFun := fun t => ⟨p (γ t), hγ t⟩
      continuous_toFun := (hp.continuous.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  obtain ⟨Q, hQ, hPQ⟩ := exists_homotopic_off_surfaces hdim hO hu hS hsub hW (fun x hx => hWi hx)
    (a := ⟨p a, ha.1⟩) (b := ⟨p b, hb.1⟩) ha.2 hb.2 P
  set g : C(unitInterval, M) := (Q.map continuous_subtype_val).toContinuousMap
  have hg0 : g 0 = p a := (Q.map continuous_subtype_val).source
  have hlift : ∀ t, p (hp.liftPath g a hg0 t) = (Q t : M) := fun t =>
    congr_fun (hp.liftPath_lifts g a hg0) t
  have hend : hp.liftPath g a hg0 1 = b := by
    have hh := hPQ.symm.map ⟨Subtype.val, continuous_subtype_val⟩
    rw [hp.liftPath_apply_one_eq_of_homotopicRel hh a hg0 (by simp [P])]
    have h1 : hp.liftPath (P.map continuous_subtype_val).toContinuousMap a (by simp [P]) =
        γ.toContinuousMap :=
      ((hp.eq_liftPath_iff' (γ_0 := by simp [P])).2 ⟨funext fun t => rfl, γ.source⟩).symm
    exact (congrArg (· 1) h1).trans γ.target
  exact ⟨{ toFun := hp.liftPath g a hg0
           continuous_toFun := map_continuous _
           source' := hp.liftPath_zero g a hg0
           target' := hend }, fun t => show p _ ∈ W \ S from hlift t ▸ ⟨(Q t).2, hQ t⟩⟩

end DiscEmbedding
