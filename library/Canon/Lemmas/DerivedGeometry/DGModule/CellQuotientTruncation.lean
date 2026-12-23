import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology

/-!
# Truncations of coherent modules are coherent

Let `L ⟶ K ⟶ P` be a quotient by cells such that `L` has no homology below a degree `c` and `P`
none from `c` on.  Then `L ⟶ K` is bijective on homology from `c` on and `K ⟶ P` surjective
below, so `L` and `P` are coherent as soon as `K` is.

## Main results

* `DerivedGeometry.DGModule.HasFiniteHomology.of_surjOn`: finite generation passes forward along
  maps that are surjective on homology;
* `DerivedGeometry.SemifreeModule.IsCellQuotient.isCoherent_of_homologyVanishes`: truncations of
  coherent modules are coherent.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

namespace DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N) {n : ℤ}

/-- Finite generation of homology passes forward along a map that is surjective on homology. -/
theorem HasFiniteHomology.of_surjOn
    (hsurj : ∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.toLinearMap x - y ∈ N.boundaries n)
    (hM : M.HasFiniteHomology n) : N.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := hM
  refine ⟨s.image f.toLinearMap, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact map_mem_cycles f (hs hx)
  obtain ⟨x, hx, hxy⟩ := hsurj y hy
  obtain ⟨c, hc, b, hb, e⟩ := AddSubgroup.mem_sup.1 (hgen hx)
  have hc' : f.toLinearMap c ∈ AddSubgroup.closure
      {y | ∃ a ∈ A.deg 0, A.d a = 0 ∧ ∃ x ∈ s.image f.toLinearMap, a • x = y} := by
    refine AddSubgroup.closure_induction (fun y hy => ?_) ?_ (fun _ _ _ _ hp hq => ?_)
      (fun _ _ hp => ?_) hc
    · obtain ⟨a, ha, hda, x, hx, rfl⟩ := hy
      exact AddSubgroup.subset_closure
        ⟨a, ha, hda, _, Finset.mem_image_of_mem _ hx, (map_smul _ _ _).symm⟩
    · exact (map_zero f.toLinearMap).symm ▸ zero_mem _
    · exact (map_add f.toLinearMap _ _).symm ▸ add_mem hp hq
    · exact (map_neg f.toLinearMap _).symm ▸ neg_mem hp
  refine AddSubgroup.mem_sup.2 ⟨_, hc', _,
    sub_mem (map_mem_boundaries f hb) hxy, ?_⟩
  rw [← e, map_add]
  abel

end DGModule

namespace SemifreeModule.IsCellQuotient

open DGModule (map_mem_cycles map_mem_boundaries)

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L K P : SemifreeModule A}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis} (hq : IsCellQuotient i q h e) {n : ℤ}

include hq

/-- The inclusion is surjective on homology where the quotient has none. -/
theorem exists_incl_sub_mem_boundaries (hP : P.toDGModule.HomologyVanishes n)
    {y : K.toDGModule.carrier} (hy : y ∈ K.toDGModule.cycles n) :
    ∃ x ∈ L.toDGModule.cycles n, i.toLinearMap x - y ∈ K.toDGModule.boundaries n := by
  obtain ⟨p, hp, hpy⟩ := hP (map_mem_cycles q hy)
  obtain ⟨w, hw, rfl⟩ := hq.exists_proj_eq hp
  obtain ⟨a, ha, hay⟩ := hq.exists_eq_incl_apply (n := n) (x := y - K.toDGModule.d w)
    (by rw [map_sub, q.map_d, hpy, sub_self]) (sub_mem hy.1 (by simpa using K.toDGModule.d_mem hw))
  refine ⟨a, ⟨ha, hq.incl_injective ?_⟩, -w, neg_mem hw, ?_⟩
  · show i.toLinearMap (L.toDGModule.d a) = i.toLinearMap 0
    rw [i.map_d, hay, map_sub, K.toDGModule.d_d, sub_zero, map_zero]
    exact hy.2
  · rw [map_neg, hay]
    abel

/-- The inclusion is injective on homology where the quotient has none one degree above. -/
theorem mem_boundaries_of_incl_mem (hP : P.toDGModule.HomologyVanishes (n + 1))
    {x : L.toDGModule.carrier} (hix : i.toLinearMap x ∈ K.toDGModule.boundaries n) :
    x ∈ L.toDGModule.boundaries n := by
  obtain ⟨w, hw, hwx⟩ := hix
  have hqw : q.toLinearMap w ∈ P.toDGModule.cycles (n + 1) := by
    refine ⟨q.map_mem hw, ?_⟩
    show P.toDGModule.d (q.toLinearMap w) = 0
    rw [← q.map_d, hwx]
    exact congrArg (fun f : L.toDGModule ⟶ P.toDGModule => f.toLinearMap x) hq.incl_comp_proj
  obtain ⟨p, hp, hpw⟩ := hP hqw
  obtain ⟨v, hv, rfl⟩ := hq.exists_proj_eq hp
  obtain ⟨b, hb, hbw⟩ := hq.exists_eq_incl_apply (n := n + 1) (x := w - K.toDGModule.d v)
    (by rw [map_sub, q.map_d, hpw, sub_self]) (sub_mem hw (by simpa using K.toDGModule.d_mem hv))
  refine ⟨b, hb, hq.incl_injective ?_⟩
  show i.toLinearMap (L.toDGModule.d b) = i.toLinearMap x
  rw [i.map_d, hbw, map_sub, K.toDGModule.d_d, sub_zero, hwx]

/-- The projection is surjective on homology where the submodule has none one degree below. -/
theorem exists_proj_sub_mem_boundaries (hL : L.toDGModule.HomologyVanishes (n - 1))
    {y : P.toDGModule.carrier} (hy : y ∈ P.toDGModule.cycles n) :
    ∃ x ∈ K.toDGModule.cycles n, q.toLinearMap x - y ∈ P.toDGModule.boundaries n := by
  obtain ⟨w, hw, rfl⟩ := hq.exists_proj_eq hy.1
  obtain ⟨a, ha, haw⟩ := hq.exists_eq_incl_apply (n := n - 1) (x := K.toDGModule.d w)
    ((q.map_d w).trans hy.2) (K.toDGModule.d_mem hw)
  have hda : L.toDGModule.d a = 0 := hq.incl_injective
    ((i.map_d a).trans ((congrArg _ haw).trans ((K.toDGModule.d_d w).trans (map_zero _).symm)))
  obtain ⟨b, hb, rfl⟩ := hL ⟨ha, hda⟩
  refine ⟨w - i.toLinearMap b,
    ⟨(K.toDGModule.deg n).sub_mem hw (i.map_mem (by simpa using hb)), ?_⟩, ?_⟩
  · show K.toDGModule.d (w - i.toLinearMap b) = 0
    rw [map_sub, ← i.map_d, haw, sub_self]
  · rw [map_sub, sub_sub_cancel_left]
    refine neg_mem ?_
    rw [show q.toLinearMap (i.toLinearMap b) = 0 from
      congrArg (fun f : L.toDGModule ⟶ P.toDGModule => f.toLinearMap b) hq.incl_comp_proj]
    exact zero_mem _

/-- Truncations have no homology in the degrees where the middle term has none. -/
theorem homologyVanishes_of_middle {c : ℤ}
    (hL : ∀ n, n < c → L.toDGModule.HomologyVanishes n)
    (hP : ∀ n, c ≤ n → P.toDGModule.HomologyVanishes n) (hK : K.toDGModule.HomologyVanishes n) :
    L.toDGModule.HomologyVanishes n ∧ P.toDGModule.HomologyVanishes n := by
  rcases lt_or_ge n c with h | h
  · refine ⟨hL n h, fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hq.exists_proj_sub_mem_boundaries (hL _ (by omega)) hy
    simpa using sub_mem (map_mem_boundaries q (hK hx)) hxy
  · exact ⟨hK.of_injOn i fun x _ hix => hq.mem_boundaries_of_incl_mem (hP _ (by omega)) hix,
      hP n h⟩

/-- **Truncations of coherent modules are coherent.** -/
theorem isCoherent_of_homologyVanishes {c : ℤ}
    (hL : ∀ n, n < c → L.toDGModule.HomologyVanishes n)
    (hP : ∀ n, c ≤ n → P.toDGModule.HomologyVanishes n) (hK : K.toDGModule.IsCoherent) :
    L.toDGModule.IsCoherent ∧ P.toDGModule.IsCoherent := by
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := hK
  have hzero : ∀ {M : DGModule A} {n : ℤ}, M.HomologyVanishes n → M.HasFiniteHomology n :=
    fun {M n} hM => ⟨∅, by simp, le_sup_of_le_right hM⟩
  refine ⟨⟨⟨c, b, fun n hn => ?_⟩, fun n => ?_⟩, ⟨⟨a, c, fun n hn => ?_⟩, fun n => ?_⟩⟩
  · rcases lt_or_ge n c with h | h
    · exact hL n h
    · exact (hq.homologyVanishes_of_middle hL hP (hab n (Or.inr (by omega)))).1
  · rcases lt_or_ge n c with h | h
    · exact hzero (hL n h)
    · exact (hfin n).of_bijOn i (fun y hy => hq.exists_incl_sub_mem_boundaries (hP n h) hy)
        fun x _ hix => hq.mem_boundaries_of_incl_mem (hP _ (by omega)) hix
  · rcases lt_or_ge n c with h | h
    · exact (hq.homologyVanishes_of_middle hL hP (hab n (Or.inl (by omega)))).2
    · exact hP n h
  · rcases lt_or_ge n c with h | h
    · exact (hfin n).of_surjOn q fun y hy =>
        hq.exists_proj_sub_mem_boundaries (hL _ (by omega)) hy
    · exact hzero (hP n h)

end SemifreeModule.IsCellQuotient

end DerivedGeometry
