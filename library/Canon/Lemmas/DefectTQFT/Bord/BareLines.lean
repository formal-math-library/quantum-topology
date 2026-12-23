/-
Lines without walls in labelled complexes of dimension three.
-/
import Canon.Lemmas.DefectTQFT.Bord.Framed
import Canon.Lemmas.DefectTQFT.SmoothSphere.SurfaceFrontier

/-!
# Lines without walls

The points of the lines without walls are seen in the strata near them, so homeomorphisms that keep
the labels keep them.  Near a vertex they are the rays over isolated points of the link.

## Main results

* `DefectTQFT.StratifiedComplex.isBareAt_iff`: the strata near such a point.
* `DefectTQFT.StratifiedComplex.isBareAt_apply_iff`: homeomorphisms.
* `DefectTQFT.StratifiedComplex.isBareAt_rayPoint_iff`: the rays.
-/

open Set Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {c : ℕ} {L : Fin 4 → Type u} {P Q : StratifiedComplex L c} {v : ℕ}

/-- Near a point there are no points of index `i` exactly if no simplex around it has this index. -/
theorem eventually_pointIndex_ne_iff {i : ℕ} {x : P.Space} : (∀ᶠ y in 𝓝 x, P.pointIndex y ≠ i) ↔
    ∀ t z, P.support x.1 ⊆ t → P.label t = some z → (z.1 : ℕ) ≠ i := by
  refine ⟨fun h t z ht hz hi => ?_, fun h => ?_⟩
  · have := mem_closure_of_support (B := {x | P.pointIndex x = i})
      (mem_faces.2 (by rw [hz]; rfl)) ht fun w hw => (pointIndex_eq (by rw [hw, hz])).trans hi
    obtain ⟨w, hw, hw'⟩ := (mem_closure_iff_frequently.1 this).and_eventually h |>.exists
    exact hw' hw
  · filter_upwards [eventually_support_subset x] with y hy
    obtain ⟨z, hz, e⟩ := exists_labelAt y
    exact e ▸ h _ _ hy hz

/-- The point `x` lies in a line, and near `x` there are no points of walls. -/
theorem isBareAt_iff {x : P.Space} :
    P.IsBareAt x ↔ P.pointIndex x = 1 ∧ ∀ᶠ y in 𝓝 x, P.pointIndex y ≠ 2 := by
  rw [eventually_pointIndex_ne_iff]
  exact ⟨fun ⟨y, hy, h1, h⟩ => ⟨(pointIndex_eq hy).trans h1, h⟩, fun ⟨h1, h⟩ =>
    let ⟨y, hy, e⟩ := exists_labelAt x
    ⟨y, hy, e.trans h1, h⟩⟩

/-- Homeomorphisms that keep the labels keep the lines without walls. -/
theorem isBareAt_apply_iff (h : P.Space ≃ₜ Q.Space) (hl : ∀ x, Q.labelAt (h x) = P.labelAt x)
    {x : P.Space} : Q.IsBareAt (h x) ↔ P.IsBareAt x := by
  have hi : ∀ x, Q.pointIndex (h x) = P.pointIndex x := fun x => by
    rw [pointIndex, pointIndex, hl]
  rw [isBareAt_iff, isBareAt_iff, hi, ← h.map_nhds_eq, eventually_map]
  simp only [hi]

/-- The lines without walls at a vertex are the rays over the points without walls of its link. -/
theorem isBareAt_rayPoint_iff {z : (P.link v).Space} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    P.IsBareAt (rayPoint z t) ↔ (P.link v).IsBareAt z := by
  have hs : P.support (rayPoint z t).1 = insert v ((P.link v).support z.1) :=
    support_ray z (lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm))
      (lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h))
  have hz := mem_faces_link.1 z.2.2.2.1
  refine exists_congr fun y => ?_
  rw [labelAt_rayPoint z h0 h1, hs]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h s w hsz hw => ?_,
    fun h s w hsz hw => ?_⟩
  · rw [label_link_of_mem (mem_faces.2 (by rw [hw]; rfl))] at hw
    exact h _ _ (Finset.insert_subset_insert v hsz) hw
  · have hv : v ∈ s := hsz (Finset.mem_insert_self _ _)
    have hsz' : (P.link v).support z.1 ⊆ s.erase v := fun a ha =>
      Finset.mem_erase.2 ⟨fun h => hz.1 (h ▸ ha), hsz (Finset.mem_insert_of_mem ha)⟩
    refine h (s.erase v) w hsz' ?_
    rw [label_link_of_mem (mem_faces_link.2 ⟨Finset.notMem_erase v s, hz.2.1.mono hsz', by
      rw [Finset.insert_erase hv]
      exact mem_faces.2 (by rw [hw]; rfl)⟩), Finset.insert_erase hv, hw]

/-- The points without walls of a complex of dimension two are vertices. -/
theorem exists_eq_single_of_isBareAt {X : StratifiedComplex L 1} {x : X.Space} (h : X.IsBareAt x) :
    ∃ b ∈ X.vertexFinset, x.1 = Pi.single b 1 := by
  obtain ⟨y, hy, h1, -⟩ := h
  have hc := X.card_le hy
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (le_antisymm (by omega)
    (Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)))
  exact ⟨b, subset_vertexFinset x.2.2.2.1 (hb ▸ Finset.mem_singleton_self b),
    eq_single_of_support_subset_singleton x hb.subset⟩

/-- There are finitely many points without walls in a complex of dimension two. -/
theorem finite_setOf_isBareAt (X : StratifiedComplex L 1) : {x | X.IsBareAt x}.Finite := by
  refine Finite.of_injOn (f := Subtype.val) (t := (fun b => Pi.single b (1 : ℝ)) '' X.vertexFinset)
    (fun x hx => ?_) Subtype.val_injective.injOn (X.vertexFinset.finite_toSet.image _)
  obtain ⟨b, hb, e⟩ := exists_eq_single_of_isBareAt hx
  exact ⟨b, hb, e.symm⟩

end DefectTQFT.StratifiedComplex
