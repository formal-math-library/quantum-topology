/-
Isotopies and surgeries realised inside a manifold.
-/
import Canon.Lemmas.Clasper.TreeSurgery.FingerIsotopy

/-!
# Isotopies through a surgery

An isotopy which rests near the cores of a surgery is carried by its map to an isotopy.  Two maps
which realise the same surgery within a convex open set of a vector space differ, on a set whose
image leaves some room in the open set, by an isotopy supported in that open set.

## Main results

* `Clasper.IsSupportedExchange.exists_isotopy`: carrying an isotopy through a surgery.
* `Clasper.IsSupportedExchange.exists_isotopy_of_convex`: uniqueness up to isotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Clasper.IsSupportedExchange

section Carried

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M} {S : Set M}

/-- An isotopy whose support misses the cores of a surgery is carried by the map of the surgery
to an isotopy. -/
theorem exists_isotopy (h : IsSupportedExchange o κ ν f S)
    (ψ : SupportedIsotopy 𝓘(ℝ, E) M) (hψ : Disjoint ψ.support (GraphClasper.tubeCores κ)) :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, E) M, φ.support = f '' ψ.support ∧
      ∀ t p, p ∉ GraphClasper.tubeCores κ → φ.toFun t (f p) = f (ψ.toFun t p) := by
  obtain ⟨φ, hs, h1, -⟩ := ψ.exists_push (I := 𝓘(ℝ, E)) (j := f)
    (O := (GraphClasper.tubeCores κ)ᶜ) h.isClosed_cores.isOpen_compl
    (fun x _ => BoundarylessManifold.isInteriorPoint) h.exchange.1 h.exchange.2.1
    (fun x hx => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.exchange.2.2.1 x hx))
    (subset_compl_iff_disjoint_right.2 hψ)
  exact ⟨φ, hs, fun t p hp => h1 t p hp⟩

end Carried

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {o : Manifold.Orientation 𝓘(ℝ, E) E} {ι : Type*} {κ ν ν' : ι → ℝ × ℂ → E} {f f' : E → E}
  {S S' : Set E}

/-- Two maps which realise the same surgery within a convex open set `U` differ, on a set `L`
whose image leaves room near a point `c` of `U`, by an isotopy supported in `U`. -/
theorem exists_isotopy_of_convex (h : IsSupportedExchange o κ ν f S)
    (h' : IsSupportedExchange o κ ν' f' S') {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hS : S ⊆ U) (hS' : S' ⊆ U) {L : Set E} (hL : ∀ p ∈ L, p ∉ GraphClasper.tubeCores κ)
    {c : E} (hc : c ∈ U) {V : Set E} (hV : V ∈ 𝓝 c) (hVL : ∀ p ∈ L, f p ∉ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ U ∧
      ∀ p ∈ L, ψ.toFun 1 (f p) = f' p := by
  obtain ⟨g, hg⟩ := h.exchange.exists_diffeomorph h.isClosed_cores
    (fun x t w h0 hw => h.tube_notMem_cores x t w hw h0) h'.exchange
  have hgfix : ∀ p, p ∉ S ∪ S' → g p = p := by
    intro p hp
    rw [mem_union, not_or] at hp
    have := hg p fun hcore => hp.1 (h.cores_subset hcore)
    rwa [h.apply_of_notMem p hp.1, h'.apply_of_notMem p hp.2] at this
  obtain ⟨η, hηU, hη⟩ := SupportedIsotopy.exists_compress hU (hUc.starConvex hc)
    (h.isCompact.union h'.isCompact) (union_subset hS hS') hV
  obtain ⟨P, hPs, hP⟩ := TreeSurgery.exists_conjugationPath η g (h.isCompact.union h'.isCompact)
    (fun x _ => BoundarylessManifold.isInteriorPoint) hgfix
  refine ⟨P, hPs.trans (union_subset hηU (union_subset hS hS')), fun p hp => ?_⟩
  rw [hP (f p) fun hm => hVL p hp ?_, hg p (hL p hp)]
  simpa [η.right_inv] using hη _ hm

end Convex

end Clasper.IsSupportedExchange
