/-
The seven disc types of each tetrahedron in the two parts of the library.
-/
import Canon.Bridge.Proofs.NormalSurface.Triangulation
import Canon.Lemmas.NormalSurface.DiscCut
import Canon.Other.Proofs.Manifold.NormalSurface

/-!
# Disc types in the two parts of the library

This library numbers the seven types of elementary discs of a tetrahedron and names the side of
type `k` by `NormalSurface.discCut`; the other part of the library takes the sides themselves as types.  The
two index sets of normal coordinates are in bijection.

## Main definitions

* `TriangulationB.discTypeEquiv`: the bijection.
-/

open Set

namespace NormalSurface

variable {n : ℕ}

/-- The side of a disc type is the image of the listed ranks under the increasing enumeration of
the tetrahedron. -/
theorem discCut_eq_map {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    discCut s k = (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k).map
      (s.orderEmbOfFin h).toEmbedding := by
  ext u
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · intro hu
    obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq h (discCut_subset s k hu)
    exact ⟨r, (orderEmbOfFin_mem_discCut s h k r).mp hu, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (orderEmbOfFin_mem_discCut s h k r).mpr hr

/-- The side of a disc type is one vertex, or two vertices with the least one of the tetrahedron
among them. -/
theorem discCut_card_cases {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    (discCut s k).card = 1 ∨
      ((discCut s k).card = 2 ∧ ∃ a ∈ discCut s k, ∀ b ∈ s, a ≤ b) := by
  have key : ∀ k : Fin 7, (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k).card = 1 ∨
      ((Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k).card = 2 ∧
        ((0 : Fin 4) : ℕ) ∈ cutRanks k) := by decide
  rw [discCut_eq_map h, Finset.card_map]
  refine (key k).imp id fun hk => ⟨hk.1, s.orderEmbOfFin h 0, ?_, fun b hb => ?_⟩
  · exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩)
  · obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq h hb
    exact (s.orderEmbOfFin h).le_iff_le.mpr (Fin.zero_le r)

/-- A disc type is determined by its side. -/
theorem discCut_injective {s : Finset (Fin n)} (h : s.card = 4) :
    Function.Injective (discCut s) :=
  fun k k' e => eq_of_separates_iff h fun u _ v _ => by rw [e]

/-- Every one-element subset of a tetrahedron, and every two-element one that contains the least
vertex, is the side of a disc type. -/
theorem exists_discCut_eq {s p : Finset (Fin n)} (h : s.card = 4) (hp : p ⊆ s)
    (hc : p.card = 1 ∨ (p.card = 2 ∧ ∃ a ∈ p, ∀ b ∈ s, a ≤ b)) : ∃ k, discCut s k = p := by
  classical
  let q : Finset (Fin 4) := Finset.univ.filter fun r => s.orderEmbOfFin h r ∈ p
  have hq : p = q.map (s.orderEmbOfFin h).toEmbedding := by
    ext u
    simp only [q, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun hu => ?_, fun ⟨r, hr, e⟩ => e ▸ hr⟩
    obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq h (hp hu)
    exact ⟨r, hu, rfl⟩
  have key : ∀ q : Finset (Fin 4), (q.card = 1 ∨ (q.card = 2 ∧ (0 : Fin 4) ∈ q)) →
      ∃ k : Fin 7, (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = q := by
    decide
  have hcard : q.card = p.card := by rw [hq, Finset.card_map]
  obtain ⟨k, hk⟩ := key q (by
    rw [hcard]
    refine hc.imp id fun ⟨h2, a, ha, hmin⟩ => ⟨h2, ?_⟩
    obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq h (hp ha)
    have hr : r ≤ 0 :=
      (s.orderEmbOfFin h).le_iff_le.mp (hmin _ (Finset.orderEmbOfFin_mem s h 0))
    rw [show r = 0 from le_antisymm hr (Fin.zero_le r)] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  exact ⟨k, by rw [discCut_eq_map h, hk, ← hq]⟩

end NormalSurface

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The numbered disc types of the tetrahedra are in bijection with the disc types of the other
part of the library, a number going to its side. -/
noncomputable def discTypeEquiv (T : TriangulationB X) (e : X ≃ₜ Y) :
    {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7 ≃
      (T.toOther e).NormalDiscType :=
  Equiv.ofBijective
    (fun i => ⟨(i.1.1, NormalSurface.discCut i.1.1 i.2),
      (mem_simplicesOfDim_toOther T e).mpr i.1.2, NormalSurface.discCut_subset _ _,
      NormalSurface.discCut_card_cases i.1.2.2 i.2⟩)
    ⟨by
      rintro ⟨⟨s, hs⟩, k⟩ ⟨⟨s', hs'⟩, k'⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Subtype.mk.inj h)
      subst h₁
      exact Prod.ext rfl (NormalSurface.discCut_injective hs.2 h₂),
    by
      rintro ⟨⟨s, p⟩, hs, hp, hc⟩
      obtain ⟨k, hk⟩ := NormalSurface.exists_discCut_eq
        ((mem_simplicesOfDim_toOther T e).mp hs).2 hp hc
      exact ⟨⟨⟨s, (mem_simplicesOfDim_toOther T e).mp hs⟩, k⟩,
        Subtype.ext (Prod.ext rfl hk)⟩⟩

/-- The side of a translated disc type. -/
@[simp]
theorem part_discTypeEquiv (T : TriangulationB X) (e : X ≃ₜ Y)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    (T.discTypeEquiv e i).part = NormalSurface.discCut i.1.1 i.2 :=
  rfl

end TriangulationB
