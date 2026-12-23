import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy

/-!
# Exactness of homology on quotients by cells

Homology of degree zero is exact at the middle of a quotient by cells.

## Main results

* `DerivedGeometry.exact_homologyMap_cellQuotient`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open DGModule (homologyMap)

/-- Homology of degree zero is exact at the middle of a quotient by cells. -/
theorem exact_homologyMap_cellQuotient {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    {L K P : SemifreeModule R.obj} {i : L.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis}
    (hq : SemifreeModule.IsCellQuotient i q h e) :
    Function.Exact (homologyMap i) (homologyMap q) := by
  intro c
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hqm : homologyMap q (QuotientAddGroup.mk y) =
      QuotientAddGroup.mk ⟨q.toLinearMap y.1, DGModule.map_mem_cycles q y.2⟩ := rfl
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨p, hp, hpy⟩ := (DGModule.mk_eq_zero_iff _).1 (hqm.symm.trans hc)
    obtain ⟨w, hw, rfl⟩ := hq.exists_proj_eq hp
    obtain ⟨a, ha, hay⟩ := hq.exists_eq_incl_apply (n := 0) (x := y.1 - K.toDGModule.d w)
      (by rw [map_sub, q.map_d, hpy, sub_self])
      (sub_mem y.2.1 (by simpa using K.toDGModule.d_mem hw))
    have hac : L.toDGModule.d a = 0 := hq.incl_injective (by
      show i.toLinearMap (L.toDGModule.d a) = i.toLinearMap 0
      rw [i.map_d, hay, map_sub, K.toDGModule.d_d, sub_zero, map_zero]
      exact y.2.2)
    have him : homologyMap i (QuotientAddGroup.mk ⟨a, ha, hac⟩) =
        QuotientAddGroup.mk ⟨i.toLinearMap a, DGModule.map_mem_cycles i ⟨ha, hac⟩⟩ := rfl
    refine ⟨QuotientAddGroup.mk ⟨a, ha, hac⟩, him.trans (sub_eq_zero.1 ?_)⟩
    refine (DGModule.mk_eq_zero_iff (⟨i.toLinearMap a, DGModule.map_mem_cycles i ⟨ha, hac⟩⟩ -
      y : K.toDGModule.cycles 0)).2 ⟨-w, neg_mem hw, ?_⟩
    show K.toDGModule.d (-w) = i.toLinearMap a - y.1
    rw [hay, map_neg]
    abel
  · rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    have hqi : homologyMap q (homologyMap i (QuotientAddGroup.mk a)) = QuotientAddGroup.mk
        ⟨q.toLinearMap (i.toLinearMap a.1),
          DGModule.map_mem_cycles q (DGModule.map_mem_cycles i a.2)⟩ := rfl
    rw [← ha, hqi]
    refine (DGModule.mk_eq_zero_iff _).2 ⟨0, zero_mem _, (map_zero _).trans ?_⟩
    exact (congrArg (fun f : L.toDGModule ⟶ P.toDGModule => f.toLinearMap a.1)
      hq.incl_comp_proj).symm

end DerivedGeometry
