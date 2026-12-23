/-
Null skeins along embeddings, and links thickened inside given open sets.
-/
import Canon.Bridge.Proofs.Skein.Union
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic

/-!
# Null skeins along embeddings

An embedding of surfaces carries null skeins to null skeins, and the thickening of a framed link
may be taken inside any open set that holds the link.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

/-- A framed link has a thickening inside every open set that holds it. -/
theorem exists_linkClass_eq_subset (L : Canon.FramedLink I M) {U : Set M} (hU : IsOpen U)
    (hL : L.image ⊆ U) :
    ∃ K : FramedLink I M, (K : Set M) ⊆ U ∧
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K := by
  obtain ⟨b, hb⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hb.1
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hb.1.1 i).continuous) hb.1.2.1 hU
    (fun i s => hL (by rw [hb.core]; exact L.proj_band_mem_image i s))
  have hw : 0 < min ε δ := lt_min hε hδ
  have hfam := hthin _ hw (min_le_left _ _)
  exact ⟨⟨bandSet (thinBand (min ε δ) b), _, _, hfam, rfl⟩, hδU _ hw (min_le_right _ _),
    (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hw hfam _ rfl)⟩

end Skein.OtherBridge

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [Fact (finrank ℝ E = 2)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F'] [T2Space F']
  [Fact (finrank ℝ E' = 2)]
  {o : Canon.ManifoldOrientation I F} {o' : Canon.ManifoldOrientation J F'}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- An embedding of surfaces carries null skeins to null skeins. -/
theorem inducedMap_mem_nullSkeinIdeal {f : F → F'} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : Canon.IsOrientationPreserving o o' f) {x : Canon.SkeinAlgebra o R A}
    (hx : x ∈ Canon.QuantumRep.nullSkeinIdeal o R A) :
    Canon.SkeinAlgebra.inducedMap R A hf hinj ho x ∈ Canon.QuantumRep.nullSkeinIdeal o' R A :=
  (Canon.QuantumRep.mem_nullSkeinIdeal o' R A).2 fun G genera c hc e he hei heo => by
    rw [← Canon.SkeinAlgebra.map_map he hei heo hf hinj ho x]
    exact (Canon.QuantumRep.mem_nullSkeinIdeal o R A).1 hx G genera c hc _ _ _ _

end QuantumRep
