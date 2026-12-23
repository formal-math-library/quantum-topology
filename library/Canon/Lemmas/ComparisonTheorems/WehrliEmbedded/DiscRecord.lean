/-
Surfaces whose record is a family of disks.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscPieces
import Canon.Lemmas.FoamCategories.Kirby.DiskTorsionFree
import Canon.Lemmas.Surface.DiscClassification

/-!
# When the record of a surface is a family of disks

A surface with dots in the solid cylinder may fall apart into disks that carry no dot or one dot.
Whether it does so can be read off its record.

## Main result

* `ComparisonTheorems.WehrliEmbedded.Records.isDisks_iff`: **the components are disks with at most one
  dot.**
-/

open Set Metric Function BarNatan BarNatan.CylinderCobordism FurtherNotions

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {S D : Set (ℂ × ℝ)}

/-- **What `BarNatan.DottedCobordism.IsDisks` says of surfaces**: if `C` records the surface `S` in
the solid cylinder with the dots `D`, then `C` is a family of disks exactly when every connected
component of `S` is a disk on which there is at most one dot. -/
theorem Records.isDisks_iff {C : DottedCobordism X Y} (h : Records p γ γ' S D C) (hp : Injective p)
    (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S)
    (hD : D.Finite) : C.IsDisks ↔ ∀ K ∈ connectedComponentIn S '' S,
      Nonempty (K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧ (D ∩ K).encard ≤ 1 := by
  classical
  obtain ⟨P, hP⟩ := exists_areComponents hX hY hS hD
  have := ((finite_pieces_of_isNeatSurface hS.2.2.2.2.1 hS.2.2.1 hS.2.2.2.1).1).fintype
  rw [(hP.records_iff hX hY hS).1 h]
  have hdots : ∀ K : pieces S, (D ∩ K).encard ≤ 1 ↔ P.dots K ≤ 1 := fun K => by
    rw [(hP.hasGenusAndDots K).2, Nat.cast_le_one]
  constructor
  · rintro ⟨hc, hd⟩ K hK
    obtain ⟨x, hx⟩ : (⟨K, hK⟩ : pieces S) ∈ range P.piece := by
      by_contra hn
      rw [P.closed_record, Finset.sum_eq_zero_iff] at hc
      exact Multiset.singleton_ne_zero _ (hc _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩))
    have h1 := hP.isOfType hp hX hY hS ⟨K, hK⟩
    have h2 : P.ports (P.piece x) = FoamCat.diskCls x := Finset.ext fun y =>
      ⟨fun hy => Finset.mem_filter.2 ⟨Finset.mem_univ y, (hd x).1.2 y (P.mem_ports.1 hy).symm⟩,
        fun hy => P.mem_ports.2 (P.record.rel_of_onCircle (Finset.mem_filter.1 hy).2).symm⟩
    rw [← hx, h2, FoamCat.circleCount_diskCls, show P.genus (P.piece x) = 0 from (hd x).1.1] at h1
    refine ⟨?_, (hdots ⟨K, hK⟩).2 (hx ▸ (hd x).2)⟩
    rw [hx] at h1
    exact h1.nonempty_homeomorph_closedBall
  · intro h
    have hdisc : ∀ K : pieces S, P.genus K = 0 ∧ circleCount X Y (P.ports K) = 1 := fun K => by
      obtain ⟨⟨e⟩, -⟩ := h K K.2
      have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
        (nonempty_closedBall.2 zero_le_one)
      have := e.contractibleSpace
      exact hP.genus_eq_zero hp hX hY hS K
    refine ⟨?_, fun x => ⟨⟨(hdisc _).1, fun y hy => onCircle_of_circleCount_eq_one
      (hdisc (P.piece x)).2 (P.mem_ports.2 rfl) (P.mem_ports.2 hy.symm)⟩,
      (hdots (P.piece x)).1 (h _ (P.piece x).2).2⟩⟩
    rw [P.closed_record]
    refine Finset.sum_eq_zero fun K hK => absurd ?_ (Finset.mem_filter.1 hK).2
    by_contra hn
    have h1 : P.ports K = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      hn ⟨x, P.mem_ports.1 hx⟩
    have h2 := (hdisc K).2
    rw [h1] at h2
    simp [circleCount] at h2

end ComparisonTheorems.WehrliEmbedded
