/-
The saddle between the two smoothings of a crossing.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.Checks.AbstractCobordism.Composition
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The saddle at a crossing

The cobordism `BarNatan.crossingCob` between the two smoothings of a crossing stands for the
saddle: the surfaces with this record are the disks whose boundary is made of the two smoothings
and of the four vertical lines.

## Main result

* `Checks.AbstractCobordism.isRecord_crossingCob_iff`: the saddle is a disk.
-/

open Set Function

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {X Y : CompactOrientedCurve} {o b : Bool}

/-- The boundary of a cobordism between the two smoothings of a crossing is one circle. -/
theorem circleCount_crossing : ∀ o b : Bool,
    circleCount (crossingSmoothing o b) (crossingSmoothing o !b) Finset.univ = 1 := by
  decide

/-- The saddle is one surface of genus zero. -/
theorem crossingCob_not : ∀ o b : Bool, (∀ x y, (crossingCob o b !b).rel.r x y) ∧
    (∀ x, (crossingCob o b !b).genus x = 0) ∧ (crossingCob o b !b).closed = 0 := by
  decide

/-- **The saddle at a crossing.**  Among the cobordisms between the two smoothings of a crossing,
those with the record `BarNatan.crossingCob` are the connected ones of Euler characteristic one,
the disks. -/
theorem isRecord_crossingCob_iff {W : OpenClosedBordism X Y} {P : Drawing (crossingSmoothing o b) X}
    {Q : Drawing (crossingSmoothing o !b) Y} (h : HasSides W P Q) :
    IsRecord W P Q (crossingCob o b !b) ↔
      ConnectedSpace W.carrier ∧ AlgebraicTopology.eulerCharacteristic W.carrier = 1 := by
  classical
  obtain ⟨d, hd⟩ := (MarkedSurface.ofBordism W P Q.reverse).exists_hasDatum
  obtain ⟨C, hC, huniq⟩ := existsUnique_isRecord h
  have hdC := (hasSides_and_isRecord_iff hd).1 ⟨h, hC⟩
  obtain ⟨hrel, hgen, hcl⟩ := crossingCob_not o b
  have hiff : IsRecord W P Q (crossingCob o b !b) ↔ C = crossingCob o b !b :=
    ⟨fun h' => (huniq _ h').symm, fun e => e ▸ hC⟩
  rw [hiff]
  obtain ⟨e, A, -, -, -, -, -, hp⟩ := hd
  have hχ : (∀ p q : d.Comp, p = q) → ∀ q,
      AlgebraicTopology.eulerCharacteristic W.carrier = 1 - 2 * d.genus q := fun hs q => by
    have hu : (MarkedSurface.ofBordism W P Q.reverse).component (e q) = univ :=
      eq_univ_of_forall fun w => (e.symm_apply_eq.1 (hs _ q))
    have h1 := (hp q).2
    rw [hu, SurfaceDatum.eulerChar, boundaryCount_eq hdC.succ_eq hdC.windows_eq,
      Finset.filter_true_of_mem fun x _ => hs _ _, circleCount_crossing] at h1
    refine (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (Homeomorph.Set.univ W.carrier).symm).trans (h1.trans (by ring))
  constructor
  · rintro rfl
    have hr : ∀ p, p ∈ range (portComp d) := fun p => by
      by_contra hp
      have h1 := hdC.closed_eq (d.genus p)
      rw [hcl, Multiset.count_zero, eq_comm, Nat.card_eq_zero,
        or_iff_left (not_infinite_iff_finite.2 inferInstance)] at h1
      exact h1.elim ⟨p, hp, rfl⟩
    have hs : ∀ p q : d.Comp, p = q := fun p q => by
      obtain ⟨x, rfl⟩ := hr p
      obtain ⟨y, rfl⟩ := hr q
      exact (hdC.rel_iff x y).1 (hrel x y)
    refine ⟨?_, ?_⟩
    · refine connectedSpace_iff_connectedComponent.2 ⟨portPoint W P Q (.inl 0), ?_⟩
      refine eq_univ_of_forall fun w => ConnectedComponents.coe_eq_coe'.1 ?_
      exact e.symm.injective (hs _ _)
    · rw [hχ hs (portComp d (.inl 0)), hdC.genus_eq, hgen]
      rfl
  · rintro ⟨hW, h1⟩
    have : PreconnectedSpace (MarkedSurface.ofBordism W P Q.reverse).carrier :=
      hW.toPreconnectedSpace
    have hs : ∀ p q : d.Comp, p = q := fun p q => e.injective (Subsingleton.elim (e p) (e q))
    refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
    · exact iff_of_true ((hdC.rel_iff x y).2 (hs _ _)) (hrel x y)
    · have h2 := hχ hs (portComp d x)
      rw [hdC.genus_eq] at h2
      rw [hgen]
      omega
    · refine (Multiset.ext.2 fun g => (hdC.closed_eq g).trans ?_).trans hcl.symm
      rw [Multiset.count_zero, Nat.card_eq_zero]
      exact Or.inl ⟨fun ⟨p, hp, _⟩ => hp ⟨.inl 0, hs _ _⟩⟩

end Checks.AbstractCobordism
