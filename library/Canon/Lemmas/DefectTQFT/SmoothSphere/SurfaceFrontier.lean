/-
The strata of a decorated sphere and their closures.
-/
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.RTDefect.StarChart
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts
import Mathlib.Topology.Separation.Connected

/-!
# The strata of a decorated sphere

The points of a decorated sphere whose open simplices have one index are the points of its strata
of one dimension.  A component of them that meets the closure of another one lies in that closure.

## Main definition and results

* `DefectTQFT.StratifiedComplex.pointIndex`: the index of the stratum of a point.
* `DefectTQFT.StratifiedComplex.component_subset_closure`: the frontier condition.
-/

open Finset Filter FurtherNotions.RTDefect DefectTQFT.RTDefect Topology

universe u

noncomputable section

namespace DefectTQFT.StratifiedComplex

section General

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {S : StratifiedComplex L c}

/-- The index of the stratum of a point. -/
def pointIndex (S : StratifiedComplex L c) (x : S.Space) : ℕ :=
  (S.labelAt x).elim 0 fun y => y.1

/-- It is the index of the label. -/
theorem exists_labelAt (x : S.Space) : ∃ y, S.labelAt x = some y ∧ (y.1 : ℕ) = S.pointIndex x := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  exact ⟨y, hy, by rw [pointIndex, show S.labelAt x = some y from hy]; rfl⟩

/-- The index of a point with a given label. -/
theorem pointIndex_eq {x : S.Space} {y : Σ i, L i} (h : S.label (S.support x.1) = some y) :
    S.pointIndex x = y.1 := by
  rw [pointIndex, show S.labelAt x = some y from h]
  rfl

/-- The points in the strata of index `i` are those of index `i`. -/
theorem mem_indexSet_iff {x : S.Space} {i : ℕ} : x ∈ S.indexSet i ↔ S.pointIndex x = i :=
  ⟨fun ⟨_, hy, h⟩ => (pointIndex_eq hy).trans h, fun h =>
    let ⟨y, hy, h'⟩ := exists_labelAt x
    ⟨y, hy, h'.trans h⟩⟩

/-- The index grows along the faces of a simplex. -/
theorem pointIndex_le (hF : S.Frontier) {x y : S.Space} (h : S.support x.1 ⊆ S.support y.1) :
    S.pointIndex x ≤ S.pointIndex y := by
  obtain ⟨a, ha, ha'⟩ := exists_labelAt x
  obtain ⟨b, hb, hb'⟩ := exists_labelAt y
  rw [← ha', ← hb']
  rcases hF hb h ha with rfl | h
  · exact le_rfl
  · exact h.le

/-- Points of one index on a simplex and on one of its faces lie in one component. -/
theorem mem_component_iff {k : ℕ} {x z w : S.Space} (hzw : S.support z.1 ⊆ S.support w.1)
    (hz : S.pointIndex z = k) (hw : S.pointIndex w = k) :
    z ∈ connectedComponentIn {x | S.pointIndex x = k} x ↔
      w ∈ connectedComponentIn {x | S.pointIndex x = k} x := by
  have h : w ∈ connectedComponentIn {x | S.pointIndex x = k} z := by
    obtain ⟨γ, hγ, h₀, h₁, h⟩ := exists_segment_of_support_subset hzw
    refine (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, h₀⟩ ?_ ⟨1, h₁⟩
    rintro _ ⟨τ, rfl⟩
    by_cases hτ : τ = 0
    · rw [hτ, h₀]
      exact hz
    · rw [Set.mem_ofPred_eq, pointIndex, labelAt, h τ hτ]
      exact hw
  refine ⟨fun h' => connectedComponentIn_eq h' ▸ h, fun h' => ?_⟩
  rw [connectedComponentIn_eq h', ← connectedComponentIn_eq h]
  exact mem_connectedComponentIn hz

/-- A point on a face of a simplex whose open part lies in a set lies in its closure. -/
theorem mem_closure_of_support {B : Set S.Space} {x : S.Space} {t : Finset ℕ} (ht : t ∈ S.faces)
    (hx : S.support x.1 ⊆ t) (hB : ∀ w : S.Space, S.support w.1 = t → w ∈ B) : x ∈ closure B := by
  have h := closure_setOf_support (P := S) (F := {t}) (by simpa using ht)
  refine closure_mono (fun w hw => hB w (mem_singleton.1 hw)) (h.symm.subset ?_)
  exact mem_lowerFaces.2 ⟨nonempty_of_mem_faces x.2.2.2.1, t, mem_singleton_self t, hx⟩

end General

section Star

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- The indices of the points of a complex of dimension two. -/
theorem card_support_le (x : S.Space) :
    1 ≤ S.pointIndex x ∧ (S.support x.1).card ≤ S.pointIndex x ∧ S.pointIndex x ≤ 3 := by
  obtain ⟨y, hy, hy'⟩ := exists_labelAt x
  have h₁ := S.card_le hy
  have h₂ := card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
  have h₃ := y.1.isLt
  omega

/-- A property of the triangles at a vertex that changes at two edges at most belongs to a triangle
at each of these if it belongs to one at all. -/
theorem exists_triangle_at {v : ℕ} (C : CyclicOrder (S.link v)) {P : Finset ℕ → Prop} {c d : ℕ}
    (h : ∀ i, C.vertex (i + 1) ≠ c → C.vertex (i + 1) ≠ d →
      (P {v, C.vertex i, C.vertex (i + 1)} ↔ P {v, C.vertex (i + 1), C.vertex (i + 2)}))
    (hc : c ∈ (S.link v).vertices)
    (hP : ∃ t ∈ facesOf S 3, v ∈ t ∧ P t) : ∃ t ∈ facesOf S 3, {v, c} ⊆ t ∧ P t := by
  classical
  by_contra! hno
  let g : ℕ → ℤ := fun i => if P {v, C.vertex i, C.vertex (i + 1)} then 1 else 0
  have hgc (i : ℕ) (hi : C.vertex i = c ∨ C.vertex (i + 1) = c) : g i = 0 :=
    if_neg (hno _ (triangle_mem_facesOf C i) (by rcases hi with rfl | rfl <;> simp))
  have hg (i : ℕ) (hi : C.vertex (i + 1) ≠ d) : g (i + 1) - g i = 0 := by
    by_cases hi' : C.vertex (i + 1) = c
    · rw [hgc _ (.inl hi'), hgc _ (.inr hi'), sub_self]
    · simp only [g, h i hi' hi, sub_self]
  have hper : Function.Periodic g C.size := fun i => by
    have h₁ := C.periodic i
    have h₂ := C.periodic (i + 1)
    simp only [g, add_right_comm i C.size 1, h₁, h₂]
  have hsum := sum_range_sub g C.size
  rw [hper.eq, sub_self] at hsum
  have hzero (i : ℕ) (hi : i < C.size) : g (i + 1) - g i = 0 := by
    by_cases hid : C.vertex (i + 1) = d
    · rw [← hsum]
      refine (sum_eq_single_of_mem i (mem_range.2 hi) fun j hj hji => hg j fun hjd => hji ?_).symm
      have h := Nat.ModEq.add_right_cancel' 1 (C.vertex_eq_iff.1 (hjd.trans hid.symm))
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hj), Nat.mod_eq_of_lt hi] at h
    · exact hg i hid
  have hall (i : ℕ) (hi : i < C.size) : g i = g 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (sub_eq_zero.1 (hzero i (by omega))).trans (ih (by omega))
  obtain ⟨t, ht, hv, hPt⟩ := hP
  obtain ⟨i, rfl⟩ := exists_triangle C ht hv
  obtain ⟨j, hj⟩ := exists_vertex_eq C hc
  have h₁ := hall _ (Nat.mod_lt i C.size_pos)
  have h₂ := hall _ (Nat.mod_lt j C.size_pos)
  rw [hper.map_mod_nat] at h₁ h₂
  rw [hgc j (.inr hj)] at h₂
  rw [← h₂] at h₁
  exact one_ne_zero ((if_pos hPt).symm.trans h₁)

end Star

section Sphere

variable {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}

/-- Near a point in a wall the walls lie in the closure of every region that comes near the
point. -/
theorem eventually_mem_closure (hS : IsDefectSphere D.adjacency (i := 0) S) {a y : S.Space}
    (ha : S.pointIndex a = 2)
    (hay : a ∈ closure (connectedComponentIn {x | S.pointIndex x = 3} y)) :
    ∀ᶠ z in 𝓝 a, S.pointIndex z = 2 →
      z ∈ closure (connectedComponentIn {x | S.pointIndex x = 3} y) := by
  have hF := frontier_of_isModelledAt D.exists_isDefectSphere S hS.1
  have hC := isClosedFacets_of_isModelledAt D.exists_isDefectSphere S hS.1
  set B := connectedComponentIn {x | S.pointIndex x = 3} y with hB
  obtain ⟨b, hab, hb⟩ := mem_closure_iff_nhds.1 hay _ (eventually_support_subset a)
  have hb3 : b ∈ {x | S.pointIndex x = 3} := connectedComponentIn_subset _ y hb
  have hab : S.support a.1 ⊆ S.support b.1 := hab
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces a.2.2.2.1
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem a.2.2.2.1 hv)
  -- a triangle of the region
  obtain ⟨t, ht, hbt⟩ : ∃ t ∈ facesOf S 3, S.support b.1 ⊆ t := by
    rcases exists_support_subset C ((b.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ _).2 (hab hv)))
      with h | ⟨i, -, h, -⟩
    · exact ⟨_, triangle_mem_facesOf C 0, h.le.trans (by simp)⟩
    · exact ⟨_, triangle_mem_facesOf C i, h⟩
  have h3 {x w : S.Space} (hx : S.pointIndex x = 3) (h : S.support x.1 ⊆ S.support w.1) :
      S.pointIndex w = 3 :=
    le_antisymm (card_support_le w).2.2 (hx.symm.le.trans (pointIndex_le hF h))
  have hP {x w : S.Space} (hx : S.pointIndex x = 3) (h : S.support x.1 ⊆ S.support w.1) :
      (x ∈ B ↔ w ∈ B) := mem_component_iff h hx (h3 hx h)
  have hPt (w : S.Space) (hw : S.support w.1 = t) : w ∈ B := (hP hb3 (hw ▸ hbt)).1 hb
  filter_upwards [eventually_support_subset a] with z haz hz
  by_cases hza : S.support z.1 ⊆ t
  · exact mem_closure_of_support (mem_facesOf.1 ht).1 hza hPt
  have hz2 := (card_support_le z).2.1
  rw [hz] at hz2
  obtain ⟨e, he, het⟩ := not_subset.1 hza
  have hve : v ≠ e := fun h => het (h ▸ hbt (hab hv))
  have hzve : S.support z.1 = {v, e} := (eq_of_subset_of_card_le
    (insert_subset (haz hv) (singleton_subset_iff.2 he)) (by rwa [card_pair hve])).symm
  have hav : S.support a.1 = {v} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.2 hv) ?_).symm
    by_contra! h
    rw [card_singleton] at h
    exact hza ((eq_of_subset_of_card_le haz (by omega)) ▸ hab.trans hbt)
  obtain ⟨x, hx, hx'⟩ := exists_labelAt a
  rw [labelAt, hav] at hx
  rw [ha] at hx'
  obtain ⟨c, d, -, hcd, -⟩ := hC {v} x hx (by rw [card_singleton, hx'])
  have hco {i : ℕ} {w : S.Space} (hw : S.support w.1 = {v, i}) (hvi : v ≠ i)
      (hw2 : S.pointIndex w = 2) : i = c ∨ i = d := by
    obtain ⟨y, hy, hy'⟩ := exists_labelAt w
    rw [labelAt, hw] at hy
    have hxy := (hF hy (by simp) hx).resolve_right fun h => by
      rw [Fin.lt_def] at h
      omega
    exact (hcd i).1 ⟨by simpa using hvi.symm, by rw [pair_comm, hy, hx, hxy]⟩
  have key {i : ℕ} {s : Finset ℕ} {w : S.Space} (hw : S.support w.1 = {v, i})
      (hw3 : S.pointIndex w = 3) (hs : s ∈ facesOf S 3) (hi : {v, i} ⊆ s) :
      (∀ w : S.Space, S.support w.1 = s → w ∈ B) ↔ w ∈ B := by
    refine ⟨fun h => ?_, fun h w' hw' => (hP hw3 (by rwa [hw, hw'])).1 h⟩
    obtain ⟨w', hw'⟩ := exists_support_eq (mem_facesOf.1 hs).1
    exact (hP hw3 (by rwa [hw, hw'])).2 (h w' hw')
  -- the other wall at the vertex
  obtain ⟨f, hf⟩ : ∃ f, ∀ i, i = c ∨ i = d → i = e ∨ i = f := by
    rcases hco hzve hve hz with rfl | rfl
    exacts [⟨d, fun i => id⟩, ⟨c, fun i => Or.symm⟩]
  obtain ⟨s, hs, hes, hsP⟩ := exists_triangle_at C
    (P := fun s => ∀ w : S.Space, S.support w.1 = s → w ∈ B) (c := e) (d := f) (fun i hie hif => by
      have hne := ne_vertex C (i + 1)
      obtain ⟨w, hw⟩ := exists_support_eq (mem_faces_link.1 (C.vertex_mem (i + 1))).2.2
      have hw3 : S.pointIndex w = 3 := by
        have h₁ := pointIndex_le hF (x := a) (y := w) (by rw [hav, hw]; simp)
        have h₂ := (card_support_le w).2.2
        have h₃ : S.pointIndex w ≠ 2 := fun h =>
          (hf _ (hco hw hne h)).elim hie hif
        omega
      exact (key hw hw3 (triangle_mem_facesOf C i) (by intro; simp; tauto)).trans
        (key hw hw3 (triangle_mem_facesOf C (i + 1)) (by intro; simp; tauto)).symm)
    (mem_faces_link.2 ⟨by simpa using hve, by simp, hzve ▸ z.2.2.2.1⟩) ⟨t, ht, hbt (hab hv), hPt⟩
  exact mem_closure_of_support (mem_facesOf.1 hs).1 (hzve ▸ hes) hsP

/-- Points of index one are vertices. -/
theorem finite_pointIndex_eq_one : {x : S.Space | S.pointIndex x = 1}.Finite := by
  refine Set.Finite.of_injOn (f := fun x : S.Space => S.support x.1) (fun x _ => x.2.2.2.1)
    (fun x hx y hy h => ?_) S.finite_faces
  obtain ⟨v, hv⟩ := card_eq_one.1 (le_antisymm ((card_support_le x).2.1.trans hx.le)
    (card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)))
  rw [Subtype.ext_iff, eq_single_of_support_subset_singleton x hv.le,
    eq_single_of_support_subset_singleton y (h.symm.trans hv).le]

/-- **The frontier condition**: a component that meets the closure of another one lies in it. -/
theorem component_subset_closure (hS : IsDefectSphere D.adjacency (i := 0) S) {k l : ℕ}
    {x y : S.Space} (h : (connectedComponentIn {z | S.pointIndex z = k} x ∩
      closure (connectedComponentIn {z | S.pointIndex z = l} y)).Nonempty) :
    connectedComponentIn {z | S.pointIndex z = k} x ⊆
      closure (connectedComponentIn {z | S.pointIndex z = l} y) := by
  have hF := frontier_of_isModelledAt D.exists_isDefectSphere S hS.1
  obtain ⟨a, ha, hay⟩ := h
  have hak : a ∈ {z | S.pointIndex z = k} := connectedComponentIn_subset _ x ha
  obtain ⟨b, hab, hb⟩ := mem_closure_iff_nhds.1 hay _ (eventually_support_subset a)
  have hbl : b ∈ {z | S.pointIndex z = l} := connectedComponentIn_subset _ y hb
  have hab : S.support a.1 ⊆ S.support b.1 := hab
  have hkl := pointIndex_le hF hab
  rw [hak, hbl] at hkl
  rw [connectedComponentIn_eq ha]
  have hk := (card_support_le a).1
  have hl := (card_support_le b).2.2
  rw [hak] at hk
  rw [hbl] at hl
  rcases hkl.eq_or_lt with rfl | hkl
  · rw [connectedComponentIn_eq ((mem_component_iff hab hak hbl).2 hb)]
    exact subset_closure
  obtain rfl | ⟨rfl, rfl⟩ : k = 1 ∨ k = 2 ∧ l = 3 := by omega
  · intro z hz
    obtain rfl : z = a := by
      by_contra hza
      exact IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
        ⟨z, hz, a, mem_connectedComponentIn hak, hza⟩
        (finite_pointIndex_eq_one.subset (connectedComponentIn_subset _ _))
    exact hay
  · intro z hz
    by_contra hzc
    set B := connectedComponentIn {z | S.pointIndex z = 3} y
    have h2 {w : S.Space} (hw : w ∈ connectedComponentIn {z | S.pointIndex z = 2} a) :
        w ∈ {z | S.pointIndex z = 2} := connectedComponentIn_subset _ a hw
    obtain ⟨w, hw, hw₁, hw₂⟩ := (isPreconnected_connectedComponentIn (x := a)
      (F := {z | S.pointIndex z = 2})) (interior {w | S.pointIndex w = 2 → w ∈ closure B})
      (closure B)ᶜ isOpen_interior isClosed_closure.isOpen_compl (fun w hw => by
        by_cases h : w ∈ closure B
        · exact .inl (mem_interior_iff_mem_nhds.2 (eventually_mem_closure hS (h2 hw) h))
        · exact .inr h)
      ⟨a, mem_connectedComponentIn hak, mem_interior_iff_mem_nhds.2
        (eventually_mem_closure hS hak hay)⟩ ⟨z, hz, hzc⟩
    exact hw₂ (interior_subset hw₁ (h2 hw))

end Sphere

end DefectTQFT.StratifiedComplex

end
