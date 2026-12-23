/-
The bracelets of smooth laminations in the skein algebra of topological diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Lemmas.MarkedSurface.Basis.BraceletProducts
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Bracelets under the map of skein algebras

A ring homomorphism that sends the class of a smooth diagram to that of its points, moved by a
homeomorphism, sends every bracelet to a sum of bracelets, and every bracelet of one topological
curve with a smooth representative is the value at a bracelet.

## Main results

* `Canon.MarkedSurface.map_bracelet_mem_closure`;
* `Canon.MarkedSurface.exists_map_bracelet_eq_braceletFactor`.
-/

noncomputable section

open Set Polynomial

namespace Canon.MarkedSurface

variable {S : Type*} [TopologicalSpace S] {T : MarkedSurface} {h : T.carrier ≃ₜ S} {M : Set S}
  (hM : h '' (T.marked : Set T.carrier) = M)
  {Φ : ClassicalSkeinAlgebra T →+* _root_.MarkedSurface.SkeinAlgebra M}
  (hΦ : ∀ D : CurveDiagram T,
    Φ (ClassicalSkeinAlgebra.mk D) = _root_.MarkedSurface.SkeinAlgebra.mk M (h '' D.image))

include hM hΦ in
/-- The value at a bracelet is the product of the factors of the curves. -/
lemma map_bracelet_eq_prod (μ : IntegerLamination T) :
    Φ μ.bracelet =
      ∏ i, _root_.MarkedSurface.braceletFactor M (h '' μ.component i) (μ.weight i) := by
  rw [IntegerLamination.bracelet, IntegerLamination.classicalProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsingle : Φ (ClassicalSkeinAlgebra.mk (μ.single i)) =
      _root_.MarkedSurface.SkeinAlgebra.mk M (h '' μ.component i) := by
    rw [hΦ, CurveDiagram.single_image]
  have hiff : h '' μ.component i ∩ M = ∅ ↔ μ.isArc i = false := by
    rw [← hM, ← image_inter h.injective, image_eq_empty,
      CurveDiagram.component_inter_marked_eq_empty_iff]
  have hev : ∀ p : ℤ[X], Φ (aeval (ClassicalSkeinAlgebra.mk (μ.single i)) p) =
      aeval (_root_.MarkedSurface.SkeinAlgebra.mk M (h '' μ.component i)) p := fun p => by
    rw [← hsingle]
    exact (aeval_algHom_apply Φ.toIntAlgHom _ p).symm
  rw [hev, _root_.MarkedSurface.braceletFactor]
  cases hi : μ.isArc i
  · rw [cond_false, if_pos (hiff.2 hi)]
  · rw [cond_true, if_neg fun e => Bool.noConfusion (hi.symm.trans (hiff.1 e)), map_pow, aeval_X]

include hM hΦ in
/-- Bracelets go to sums of bracelets. -/
theorem map_bracelet_mem_closure (μ : IntegerLamination T) :
    Φ μ.bracelet ∈ AddSubmonoid.closure (_root_.MarkedSurface.bracelet M ''
      {ν | _root_.MarkedSurface.IsIntegerLamination M ν}) := by
  rw [map_bracelet_eq_prod hM hΦ]
  refine _root_.MarkedSurface.prod_braceletFactor_mem_closure Finset.univ _ _ (fun i _ => ?_)
    (fun i _ j _ hij => ?_) fun i _ => μ.weight_pos i
  · rw [← hM, ← image_sdiff h.injective]
    exact ⟨(μ.isIrreducible.isIrreducible_component i).image h,
      (CurveDiagram.isConnected_component_diff i).image h h.continuous.continuousOn⟩
  · rw [← hM, ← image_inter h.injective]
    exact image_mono (μ.isIrreducible.1.component_inter_subset hij)

include hM hΦ in
/-- The factor of a curve with a smooth representative is the value at a bracelet. -/
theorem exists_map_bracelet_eq_braceletFactor {C : Set S} {D : CurveDiagram T}
    (hn : D.numCurves = 1) (hD : D.IsCrossingless) (hC : h '' D.image = C)
    (hI : _root_.MarkedSurface.IsIrreducible M C) {a : ℕ} (ha : 0 < a) :
    ∃ μ : IntegerLamination T,
      Φ μ.bracelet = _root_.MarkedSurface.braceletFactor M C a := by
  have hI' : _root_.MarkedSurface.IsIrreducible (T.marked : Set T.carrier) D.image := by
    have := hI.image h.symm
    rw [← hM, ← hC] at this
    simpa [image_image] using this
  let μ : IntegerLamination T :=
    { toCurveDiagram := D
      isIrreducible := D.isIrreducible_of_image hn hD hI'
      weight := fun _ => a
      weight_pos := fun _ => ha
      not_isotopic := fun i j hij => absurd (Fin.ext (by have := i.2; have := j.2; omega)) hij }
  refine ⟨μ, ?_⟩
  rw [map_bracelet_eq_prod hM hΦ]
  let i₀ : Fin μ.numCurves := ⟨0, show 0 < D.numCurves by omega⟩
  have huniv : (Finset.univ : Finset (Fin μ.numCurves)) = {i₀} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ =>
      Fin.ext (show (j : ℕ) = 0 by have h1 : (j : ℕ) < D.numCurves := j.2; omega)⟩
  have himg : μ.component i₀ = D.image := by
    refine Subset.antisymm (subset_iUnion D.component i₀) (iUnion_subset fun j => ?_)
    obtain rfl : j = i₀ := Fin.ext (show (j : ℕ) = 0 by have := j.2; omega)
    exact subset_rfl
  rw [huniv, Finset.prod_singleton, himg, hC]

end Canon.MarkedSurface
