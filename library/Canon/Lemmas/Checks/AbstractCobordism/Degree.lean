/-
The Euler characteristic of an abstract cobordism and of its record.
-/
import Canon.BarNatan.CobordismDegree
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.Checks.AbstractCobordism.Count
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.EulerParts

/-!
# The degree of an abstract cobordism

The Euler characteristic that Bar-Natan's record of an abstract cobordism has is that of the
surface.  So the degree of the record is the Euler characteristic of the surface minus half the
number of the boundary points.

## Main results

* `Checks.AbstractCobordism.eulerChar_eq_of_isRecord`: the Euler characteristic.
* `Checks.AbstractCobordism.deg_eq_of_isRecord`: the degree.
-/

open Set Function AlgebraicTopology

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {k : ℕ} {O O' : Smoothing k} {C : Cobordism O O'}

open Classical in
/-- The Euler characteristic of a record is the sum of those of the components of the datum. -/
theorem Describes.eulerChar_eq {d : Datum O O'} [Fintype d.Comp] (h : Describes C d) :
    C.eulerChar = ∑ p, d.eulerChar p := by
  have hcls : ∀ x, C.cls x = Finset.univ.filter fun y => portComp d y = portComp d x := fun x =>
    Finset.filter_congr fun y _ => (h.rel_iff x y).trans eq_comm
  have hclosed : C.closed = (Finset.univ.filter (· ∉ range (portComp d))).val.map d.genus := by
    refine Multiset.ext.2 fun g => ?_
    rw [h.closed_eq, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← Finset.filter_val, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun p _ => and_congr_right fun _ => eq_comm)
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ range (portComp d)), Cobordism.eulerChar,
    hclosed, Multiset.map_map]
  congr 1
  · symm
    refine Finset.sum_nbij (fun u => Finset.univ.filter fun y => portComp d y = u) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨x, rfl⟩ := (Finset.mem_filter.1 hu).2
      rw [← hcls]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    · intro u hu v _ huv
      obtain ⟨x, rfl⟩ := (Finset.mem_filter.1 hu).2
      have : x ∈ Finset.univ.filter fun y => portComp d y = portComp d x :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [show Finset.univ.filter (fun y => portComp d y = portComp d x) =
        Finset.univ.filter fun y => portComp d y = v from huv] at this
      exact (Finset.mem_filter.1 this).2
    · intro r hr
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨portComp d x, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, rfl⟩, (hcls x).symm⟩
    · intro u hu
      obtain ⟨x, rfl⟩ := (Finset.mem_filter.1 hu).2
      rw [← hcls, Cobordism.sup_genus_cls, SurfaceDatum.eulerChar,
        boundaryCount_eq h.succ_eq h.windows_eq, h.genus_eq, ← hcls]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h0 : (Finset.univ.filter fun x => portComp d x = p) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ hx => (Finset.mem_filter.1 hp).2 ⟨x, hx⟩
    rw [SurfaceDatum.eulerChar, boundaryCount_eq h.succ_eq h.windows_eq, h0]
    simp [circleCount]

variable {X Y : CompactOrientedCurve} {W : OpenClosedBordism X Y} {P : Drawing O X}
  {Q : Drawing O' Y}

/-- **The Euler characteristic of the record of a surface** is that of the surface. -/
theorem eulerChar_eq_of_isRecord (h : HasSides W P Q) (hC : IsRecord W P Q C) :
    C.eulerChar = eulerCharacteristic W.carrier := by
  classical
  obtain ⟨d, hd⟩ := (MarkedSurface.ofBordism W P Q.reverse).exists_hasDatum
  have := d.finite
  have := Fintype.ofFinite d.Comp
  rw [((hasSides_and_isRecord_iff hd).1 ⟨h, hC⟩).eulerChar_eq]
  obtain ⟨e, A, -, -, -, -, -, hp⟩ := hd
  have : Finite (ConnectedComponents W.carrier) := Finite.of_equiv _ e
  have hc (c : ConnectedComponents W.carrier) : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have key (p : d.Comp) : ∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {e p}) N := by
    let U : TopologicalSpace.Opens W.carrier := ⟨_, (hc (e p)).2⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 (hc _).1.isCompact
    exact exists_isHomologyFinite_of_compactSpace Manifold.quarterPlane U
  choose N hN using key
  refine (Finset.sum_congr rfl fun p _ => (hp p).2.symm).trans
    (eulerCharacteristic_eq_sum_of_parts (X := W.carrier)
      (fun p => ConnectedComponents.mk ⁻¹' {e p}) (fun p => (hc _).2)
      (fun p q hpq => disjoint_left.2 fun x hx hx' =>
        hpq (e.injective (hx.symm.trans hx')))
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨e.symm (ConnectedComponents.mk x),
        (e.apply_symm_apply _).symm⟩)
      fun p => (hN p).mono (Finset.le_sup (Finset.mem_univ p))).symm

/-- **The degree of the record of a surface** is the Euler characteristic of the surface minus half
the number of the boundary points. -/
theorem deg_eq_of_isRecord (h : HasSides W P Q) (hC : IsRecord W P Q C) :
    (C.deg : ℚ) = eulerCharacteristic W.carrier - k / 2 := by
  rw [Cobordism.deg, eulerChar_eq_of_isRecord h hC, Int.cast_sub, Int.cast_natCast,
    Nat.cast_div_charZero (even_iff_two_dvd.1 O.even), Nat.cast_ofNat]

end Checks.AbstractCobordism
