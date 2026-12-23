/-
The curve of a rigid current is no cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCurveEnds
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ActionInequality

/-!
# The curve of a rigid current

A rigid current has index one, so its curve is no cylinder over a closed orbit. It does not contain
an end of such a cylinder, as holomorphic curves with a common piece have the same image.

## Main results

* `EmbeddedContact.RigidCurrent.image_graphCurve_ne`
* `EmbeddedContact.RigidCurrent.exists_notMem_image_graphCurve`
-/

open FarFloer.Taubes Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {ι : Type*}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ}
  {l : List ℝ} {p m : Set M →₀ ℕ}

/-- **The curve of a rigid current is no cylinder** over a closed orbit. -/
theorem RigidCurrent.image_graphCurve_ne (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hJ : IsRegularStructure α J)
    (hα' : IsContactForm o α') (hX : IsTamedStructure α' X)
    (C : RigidCurrent d α' X E T B η l p m) (O : Set M) : C.graphCurve.image ≠ univ ×ˢ O := by
  intro h
  obtain ⟨p', m', h1, hp, hm⟩ := C.exists_hasEnds_graphCurve hα' hX
  have h2 := h1.unique
    (C.isTamedCurve.hasEnds_of_image_eq hα' hX (C.isTamedCurve.mem_reebOrbits hα' h) h)
  obtain ⟨u, P, N, q, hu, hu0, hPN, -, -, -, -, -, hp', hm'⟩ :=
    C.hasECHIndex.exists_eq_add hα hn he hJ.one_le
  have hJ' := hJ.isCompatibleStructure
  have h3 : m = p := hm.trans ((congrArg (· + C.rest) (h2.2.trans h2.1.symm)).trans hp.symm)
  refine hu0 (((hu.isTamedCurve hα hJ').action_le_of_hasEnds hα
    (isTamedStructure_complexStructure hα hJ') hPN).2
      (congrArg _ (add_right_cancel (hm'.symm.trans (h3.trans hp')))))

/-- The curve of a rigid current does not contain an end of a cylinder over a closed orbit. -/
theorem RigidCurrent.exists_notMem_image_graphCurve (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsRegularStructure α J) (hα' : IsContactForm o α') (hX : IsTamedStructure α' X)
    (C : RigidCurrent d α' X E T B η l p m) {O : Set M} (hO : O ∈ reebOrbits α') (ς : ℤˣ) (S : ℝ) :
    ∃ s, S < s ∧ ∃ y ∈ O, ((ς : ℤ) * s, y) ∉ C.graphCurve.image := by
  by_contra! h
  obtain ⟨w, hw, hwO, -⟩ := exists_isTamedCurve_cylinder hα' hX hO
  have hς : ((ς : ℤ) : ℝ) * (ς : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ς
  obtain ⟨γ, T, -, rfl⟩ := hO
  obtain ⟨z, hz, hz'⟩ : ((ς : ℤ) * (S + 1), γ 0) ∈ w.image :=
    hwO ▸ ⟨mem_univ _, mem_range_self 0⟩
  refine C.image_graphCurve_ne hα hn he hJ hα' hX (range γ) ((hw.image_eq_of_eventually
    hX.toIsInvariantStructure C.isTamedCurve hz ?_).symm.trans hwO)
  have h1 : ContinuousAt (fun y => ((ς : ℤ) : ℝ) * (w.map y).1) z :=
    (hw.continuousAt hz).fst.const_mul _
  have h2 : S < (ς : ℤ) * (w.map z).1 := by
    rw [hz', ← mul_assoc, hς]
    linarith
  filter_upwards [h1.eventually_const_lt h2, hw.isOpen_interior.eventually_mem hz] with y h2 h3
  have h4 := h _ h2 (w.map y).2 (hwO.subset (mem_image_of_mem w.map h3)).2
  rwa [← mul_assoc, hς, one_mul] at h4

end EmbeddedContact
