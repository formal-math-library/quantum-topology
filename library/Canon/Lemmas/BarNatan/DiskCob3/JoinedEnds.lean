/-
The ends that a curve in the disc joins.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic
import Canon.Lemmas.BarNatan.ArcPicture.Marks
import Canon.Lemmas.Jordan.ArcEnds
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Topology.FiniteClosedPieces

/-!
# The ends that a curve in the disc joins

Two ends of a curve in the disc are joined when they lie in one component of the curve.  Isomorphic
smoothings join the same ends.

## Main results

* `BarNatan.DiskCob3.mem_connectedComponentIn_iff_of_iso`: isomorphic smoothings join the same ends.
* `BarNatan.ArcPicture.IsRecord.mark_mem_connectedComponentIn`: the ends that the arcs of a picture
  join.
-/

open Set Metric CategoryTheory

namespace BarNatan

namespace DiskCob3

variable {B : Set ℂ} {S S' : DiskCob3 B} {p q : ℂ}

/-- A retract of a smoothing joins all ends that the smoothing joins. -/
theorem mem_connectedComponentIn_of_comp_eq_id {f : S ⟶ S'} {g : S' ⟶ S} (h : f ≫ g = 𝟙 S)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : q ∈ connectedComponentIn S'.curve p) :
    q ∈ connectedComponentIn S.curve p := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨D, hD, rfl⟩ := exists_eq_homMk g
  rw [homMk_comp_homMk, id_eq_homMk, homMk_eq_homMk, isotopic_iff] at h
  obtain ⟨e, he, h⟩ := h
  have hp' : p ∈ S'.curve := by
    by_contra hp'
    rw [connectedComponentIn_eq_empty hp'] at hpq
    exact hpq
  -- the middle level of the stack, moved into the curtain
  let φ : ℂ → ℂ := fun z => (e (z, 1 / 2)).1
  have hφ : Continuous φ := by fun_prop
  have hfix : ∀ z : ℂ, ‖z‖ = 1 → φ z = z := fun z hz =>
    congrArg Prod.fst (he _ fun h' => (mem_openCylinder.1 h').1.ne hz)
  have hsub : φ '' connectedComponentIn S'.curve p ⊆ S.curve := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ε, hε, h'⟩ := hD.exists_top
    have hz' : (z, 1 / 2) ∈ EmbeddedCob3.stack C D := EmbeddedCob3.mem_stack.2 (Or.inl
      ((h' z (2 * (1 / 2)) (by linarith) (by norm_num)).2 (connectedComponentIn_subset _ _ hz)))
    exact (h ▸ mem_image_of_mem e hz' : e (z, 1 / 2) ∈ EmbeddedCob3.curtain S.curve).1
  have := (isPreconnected_connectedComponentIn.image φ hφ.continuousOn).subset_connectedComponentIn
    ⟨p, mem_connectedComponentIn hp', hfix p hp⟩ hsub
  exact this ⟨q, hpq, hfix q hq⟩

/-- Isomorphic smoothings join the same ends. -/
theorem mem_connectedComponentIn_iff_of_iso (e : S ≅ S') (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    q ∈ connectedComponentIn S.curve p ↔ q ∈ connectedComponentIn S'.curve p :=
  ⟨mem_connectedComponentIn_of_comp_eq_id e.inv_hom_id hp hq,
    mem_connectedComponentIn_of_comp_eq_id e.hom_inv_id hp hq⟩

end DiskCob3

namespace ArcPicture

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}
  {c : PlanarArcCode ι ks k}

/-- The arcs of a picture join each marked point to its partner and to no other marked point. -/
theorem IsRecord.mark_mem_connectedComponentIn (h : P.IsRecord c) (x y : ArcEnd ι ks k) :
    P.mark y ∈ connectedComponentIn (⋃₀ P.arcs) (P.mark x) ↔
      y = x ∨ y = c.toArcDiagram.pair x := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨A, hA, hx⟩ := h.pair x
  have hJ : ∀ A ∈ P.arcs, IsClosed A ∧ IsPreconnected A := fun A hA => by
    rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
    · exact ⟨h.1.isCompact.isClosed, h.1.isPreconnected⟩
    · exact ⟨h.isCompact.isClosed, h.isPreconnected⟩
  rw [P.finite_arcs.connectedComponentIn_sUnion (fun A hA => (hJ A hA).1)
    (fun A hA => (hJ A hA).2) P.disjoint_arcs hA hx.left_mem]
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨A', hA', hy'⟩ := h.pair y
    obtain rfl : A' = A := P.disjoint_arcs.elim_set hA' hA _ hy'.left_mem hy
    exact (hy'.left_eq_or hx).imp (P.mark_injective ·) (P.mark_injective ·)
  · rintro (rfl | rfl)
    exacts [hx.left_mem, hx.right_mem]

end ArcPicture

end BarNatan
