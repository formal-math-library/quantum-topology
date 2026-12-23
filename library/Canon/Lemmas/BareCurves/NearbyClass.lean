/-
The class and the components of the bare maps near a given one.
-/
import Canon.Lemmas.BareCurves.CurveCount.Near
import Canon.Lemmas.BareCurves.NearCurves
import Canon.Lemmas.BareCurves.UniqueWeight

/-!
# The class and the components of nearby maps

## Main results

* `BareCurves.eventually_iUnion_connectedComponent_eq`: nearby maps go to the same components of the
  target.
* `BareCurves.eventually_hasClass`: the class of a bare map is locally constant.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Nearby maps go to the same components of the target. -/
theorem eventually_iUnion_connectedComponent_eq {X : Type} [TopologicalSpace X]
    [LocallyConnectedSpace X] {L : Set X} (u : BareMap L) (P : Finset u.carrier) :
    ∀ᶠ q in u.exactApproach P,
      ⋃ p, connectedComponent (q.1.toFun p) = ⋃ p, connectedComponent (u.toFun p) := by
  set Z := ⋃ p, connectedComponent (u.toFun p) with hZ
  have hZo : IsOpen Z := (isClopen_iUnion_connectedComponent u.toFun).isOpen
  have h1 := eventually_forall_approach (T := Unit) (t := ()) (u := u) (R := fun q => q.2 ∈ Z)
    (fun p => continuousAt_snd.eventually (hZo.mem_nhds
      (mem_iUnion.2 ⟨p, mem_connectedComponent⟩))) P
  rw [nhds_discrete, pure_prod, eventually_map] at h1
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨A, hA⟩ := exists_finset_connectedComponent (S := u.carrier)
  have h2 (p : u.carrier) : ∃ q ∉ P, q ∈ connectedComponent p := by
    have := u.neBot_punctured p
    obtain ⟨q, hq, hq'⟩ := (infinite_of_mem_nhds p
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)).exists_notMem_finset P
    exact ⟨q, hq', hq⟩
  choose f hf hf' using h2
  have h3 : ∀ᶠ q in u.exactApproach P, ∀ p ∈ A,
      q.1.toFun (q.2 (f p)) ∈ connectedComponent (u.toFun (f p)) :=
    (A.eventually_all).2 fun p _ => (tendsto_apply_approach u (hf p)).eventually
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  filter_upwards [h1, h3] with q h4 h5
  refine Subset.antisymm (iUnion_subset fun p => ?_) (iUnion_subset fun p => ?_)
  · obtain ⟨p', hp'⟩ := mem_iUnion.1 (h4 p)
    rw [← connectedComponent_eq hp']
    exact subset_iUnion (fun p => connectedComponent (u.toFun p)) p'
  · obtain ⟨p', hp', hpA⟩ := hA p
    have h6 : u.toFun (f p') ∈ connectedComponent (u.toFun p) := by
      have h7 : f p' ∈ connectedComponent p := by
        rw [connectedComponent_eq hp']
        exact hf' p'
      exact u.continuous_toFun.image_connectedComponent_subset p (mem_image_of_mem _ h7)
    rw [connectedComponent_eq h6, connectedComponent_eq (h5 p' hpA)]
    exact subset_iUnion (fun p => connectedComponent (q.1.toFun p)) _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T4Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- The class of a bare map is locally constant. -/
theorem eventually_hasClass (hi : IsClosedEmbedding i)
    (u : BareMap (range i)) (P : Finset u.carrier) : ∀ᶠ q in nearly σ J u P, ∀ A,
      HasClass (range i) q.1.toFun A ↔ HasClass (range i) u.toFun A := by
  obtain ⟨W, hW, hPW, U, hU, huU, h⟩ :=
    exists_hasClass_of_isCloseOff E (EuclideanSpace ℝ (Fin 3)) hi u P
  filter_upwards [mem_inf_of_left ((hasBasis_approach u P).mem_of_mem (i := (W, U))
    ⟨⟨hW, hPW⟩, hU, huU⟩)] with q hq A
  refine ⟨h q.1 q.2 hq A, fun hA => ?_⟩
  obtain ⟨B, hB, -⟩ := existsUnique_hasClass q.1.continuous_toFun q.1.mapsTo_boundary
  rwa [(existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique hA (h q.1 q.2 hq B hB)]

end BareCurves
