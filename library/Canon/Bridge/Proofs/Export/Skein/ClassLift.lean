/-
Tangles over simple multicurves: existence, and the effect of the heights.
-/
import Canon.Bridge.Proofs.Export.Skein.IrreducibleTangle
import Canon.Bridge.Proofs.Export.Skein.SimpleDiagramClass
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Export.Skein.BoundaryPush.General

/-!
# Tangles over a simple multicurve

On a compact surface with marked points on the boundary there is a tangle over every simple
multicurve in general position, and so every class of simple multicurves has a lift.  The classes
of two tangles over the same multicurve in Muller's skein algebra differ by a power of the square
root of the parameter.

## Main results

* `Export.exists_isClassLift`: every class of simple multicurves has a lift.
* `Export.IsSimpleDiagramTangle.exists_mk_eq_smul_mk`: two tangles over the same curves.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves

section Curves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  {n : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A model of a surface with marked points on the boundary, with the inclusions of its marked
points. -/
lemma exists_model_inclusion (o : Manifold.Orientation (𝓡∂ 2) S) (U : TopologicalSpace.Opens S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) :
    ∃ (M : Canon.MarkedSurface) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S),
      Φ '' (M.punctured : Set M.carrier) = U ∧ M.BoundaryMarked ∧
      IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation) o
        (M.punctured : Set M.carrier)ᶜ (U : Set S)ᶜ Φ ∧
      IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id := by
  obtain ⟨M, Φ, -, himg, hM, hj, -, -⟩ := Canon.MarkedSurface.exists_model o U hfin hb
  refine ⟨M, Φ, himg, hM, hj, ?_⟩
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  rw [hc]
  exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
    fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- **There is a tangle over every simple multicurve in general position.** -/
theorem IsDiagramCurves.exists_isSimpleDiagramTangle (hc : IsDiagramCurves c)
    (o : Manifold.Orientation (𝓡∂ 2) S) (hfin : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) :
    ∃ T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ,
      IsSimpleDiagramTangle T (fun i => (c i).loop) fun i => (c i).toFun := by
  obtain ⟨M, Φ, himg, hM, hj, hid⟩ := exists_model_inclusion o U hfin hb
  have hP : ∀ p, Φ p ∈ (U : Set S)ᶜ ↔ p ∈ M.marked := fun p => by
    rw [mem_compl_iff, ← symm_notMem_marked_iff Φ himg, Φ.symm_apply_apply, not_not]
  obtain ⟨T, c', -, hT, hl, hc', -⟩ := exists_isSimpleDiagramTangle_of_isIrreducible hM Φ hP hj hid
    (1 : ℤˣ) (isIrreducible_pulledDiagram Φ himg hb hc)
  have hcc : c' = c := funext fun i => markedCurve_ext ((hl i).trans (Bool.not_not _))
    fun t ht => by
      refine (hc' i ?_).trans (Φ.apply_symm_apply _)
      rwa [hl, ← paramDomain_eq_domain, Bool.not_not] at ht
  exact ⟨T, by rwa [hcc] at hT⟩

/-- **Two tangles over the same simple multicurve** have classes that differ by a power of the
square root of the parameter. -/
theorem IsSimpleDiagramTangle.exists_mk_eq_smul_mk {T T' : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ}
    {loop : Fin n → Bool} {x : Fin n → ℝ → S} (h : IsSimpleDiagramTangle T loop x)
    (h' : IsSimpleDiagramTangle T' loop x) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) {k : Type*} [CommRing k]
    (v : kˣ) : ∃ z : ℤ, MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T =
      ((v ^ z : kˣ) : k) • MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T' := by
  obtain ⟨M, Φ, himg, hM, hj, hid⟩ := exists_model_inclusion o U hfin hb
  obtain ⟨c, rfl, rfl, hc⟩ := h.exists_curves
  obtain ⟨_, z, hz⟩ := h.exists_eq_smul_liftValue hc hb hM Φ himg o hj hid v
  obtain ⟨_, z', hz'⟩ := h'.exists_eq_smul_liftValue hc hb hM Φ himg o hj hid v
  refine ⟨z - z', ?_⟩
  rw [hz, hz', smul_smul, ← Units.val_mul, ← zpow_add, sub_add_cancel]

end Curves

/-- **Every class of simple multicurves has a lift.** -/
theorem exists_isClassLift {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    (x : SimpleMulticurveClass (𝓡∂ 2) (U : Set S)ᶜ) :
    ∃ T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ, IsClassLift T x := by
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ),
      X = Finset.univ.val.map c := by
    induction X using Quotient.inductionOn with
    | h L => exact ⟨_, L.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  obtain ⟨c', hc', hcc'⟩ := exists_isDiagramCurves_homotopic hfin hb hX
  obtain ⟨T, hT⟩ := hc'.exists_isSimpleDiagramTangle o hfin hb
  exact ⟨T, n, c', hc'.simple, hT, Quot.sound
    (homotopicMulticurves_symm (homotopicMulticurves_of_equiv c c' (Equiv.refl _) hcc'))⟩

end Export

end
