/-
The vector of the skein of a coloured lollipop tree drawn below a row of holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.CurveClass
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureVector
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StatePicture
import Canon.Lemmas.Skein.StripGraph.StateClass
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel

/-!
# The vector of a drawn coloured tree

Every state of a coloured lollipop tree drawn below a row of holes has in the standard handlebody
the vector of the row of its loops over the stable tangle of the state, so the skein of the graph
has the combination of these vectors with the coefficients of the idempotents.

## Main results

* `Canon.BHMVPlanar.transferVector_eq_sum_rootState`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.Torus (planeManifoldOrientation)

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ}

/-- **The vector of a drawn coloured tree.** -/
theorem transferVector_eq_sum_rootState (o : Manifold.Orientation (𝓡 2) F)
    (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
    (hψ : IsOrientationPreserving o.toOther (planeManifoldOrientation.restrict (planarRegion g)) ψ)
    (hg : 1 ≤ g) {G : _root_.Skein.StripGraph F nV nE} {ends : Fin nE → Bool → Fin nV}
    {loop : Fin g → Fin nE} {slot : Fin nE → Bool → Fin 3} {rev : Fin nE → Bool}
    {X Y : Fin nV → ℝ} {η τ : ℝ} (hI : LollipopIncidence ends loop slot)
    (hrev : ∀ e b, G.ends e b = ends e (xor b (rev e))) {L R : EdgeTree nE g}
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (hLu : L.Upright slot) (hRu : R.Upright slot)
    (hrev₀ : rev L.label.1 = L.label.2)
    (hup : ∀ e, e ∉ range loop → e ≠ L.label.1 → slot e (rev e) ≠ 0)
    {π : Fin g ≃ Fin g} (hπ : L.leaves ++ R.leaves = List.ofFn π)
    (hd : IsTreeDrawing ends loop X Y η τ (fun e p => (ψ (G.strip e p) : ℝ × ℝ))
      (fun v => (fun x => (ψ x : ℝ × ℝ)) '' G.disc v) L R)
    (A : ℂˣ) {δ : ℂ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
    {σ : Fin nE → ℕ} (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * σ h.1 ≤ ∑ h2 ∈ G.halfEdges v, σ h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, σ h.1))
    {y : _root_.Skein.SkeinModule (_root_.Skein.thickenedOrientation o) ℂ A}
    (hy : G.IsColouredSkein o A σ y) :
    transferVector ψ o hψ A y = ∑ D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e),
      (∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) •
      rowVector A hδ0 (fun t => σ (loop (π t))) (EdgeTree.rootState δ loop σ D L R) := by
  have hψc : Continuous fun x : F => (ψ x : ℝ × ℝ) := continuous_subtype_val.comp ψ.continuous
  have hψi : Function.Injective fun x : F => (ψ x : ℝ × ℝ) :=
    Subtype.val_injective.comp ψ.injective
  obtain ⟨LD, hLD, rfl⟩ := hy
  rw [map_sum]
  subst hδA
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul]
  congr 1
  obtain ⟨C, Lk, M, c, hC, hLk, hP, hstate⟩ := exists_isPetalPicture_of_drawing hI hrev hL hR hLR
    hLu hRu hrev₀ hup hπ hd hψc hψi hadm heven
    (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) D
  obtain ⟨C', hC', hL'⟩ := hLD D
  rw [(WRT.homotopyInvariant o ℂ A).mk_eq_of_isState hC' hC hL' hLk,
    transferVector_mk_of_isPetalPicture o ψ hψ hg A rfl hP
      (by rw [hLk]; congr 1; exact (hψi.preimage_image C).symm), ← hstate]
  simp [rowVector, TL.stableClose_stableOf hδ0]

end Canon.BHMVPlanar

end
