/-
Edges of labelled complexes of dimension three that meet no wall.
-/
import Canon.Lemmas.DefectTQFT.Bord.BareLines
import Canon.Lemmas.DefectTQFT.Bord.Framed
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges

/-!
# Edges without walls

The lines without walls of a labelled complex of dimension three consist of vertices and of edges
without walls.  We follow homeomorphisms that are linear on such edges.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsBareEdge P a b`: an edge without walls joins `a` and `b`.

## Main results

* `DefectTQFT.StratifiedComplex.IsStandardAt.apply`: standard maps are linear on the edge.
* `DefectTQFT.StratifiedComplex.IsStandardAt.comp`: a map that rests on an edge and near its
  midpoint keeps a map standard.
-/

open Set Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ}

/-- The height of the midpoint of an edge. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem half_ne_zero : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

theorem half_ne_one : half ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

/-- The coordinates of a point add up to at most one. -/
theorem sum_apply_le_one {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} (x : P.Space)
    (s : Finset ℕ) : ∑ v ∈ s, x.1 v ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun v _ _ => x.2.1 v).trans_eq <|
    (Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun v _ hv => x.2.2.1 v hv).symm.trans
      x.2.2.2.2

/-- The other coordinates vanish on the edge from `a` to `b`. -/
theorem apply_eq_zero_of_add_eq_one {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    {x : P.Space} {a b j : ℕ} (hab : a ≠ b) (hx : x.1 a + x.1 b = 1) (hja : j ≠ a) (hjb : j ≠ b) :
    x.1 j = 0 :=
  eq_zero_of_add_eq_one x.2 hab hx (by simp [hja, hjb])

/-- The points of the open edge from `a` to `b`. -/
theorem support_eq_pair_iff {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {x : P.Space}
    {a b : ℕ} (hab : a ≠ b) :
    P.support x.1 = {a, b} ↔ x.1 a + x.1 b = 1 ∧ x.1 a ≠ 0 ∧ x.1 b ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, (ne_zero_iff_mem_support x a).2 (by simp [h]),
      (ne_zero_iff_mem_support x b).2 (by simp [h])⟩
    rw [← Finset.sum_pair hab, ← h]
    exact sum_eq_one P x (Finset.filter_subset _ _) subset_rfl
  · rintro ⟨h, ha, hb⟩
    ext j
    rw [← ne_zero_iff_mem_support, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hj => ?_, by rintro (rfl | rfl) <;> assumption⟩
    by_contra hn
    exact hj (apply_eq_zero_of_add_eq_one hab h (fun h => hn (.inl h)) fun h => hn (.inr h))

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} {a b a' b' : ℕ}

/-- The coordinates on the edge from `a` to `b`. -/
theorem rayPoint_apply_of_eq_single {z : (P.link a).Space} (hz : z.1 = Pi.single b 1) (t : I) :
    (rayPoint z t).1 b = t := by
  have hab : b ≠ a := fun h => by
    have := apply_eq_zero_of_link z
    rw [hz, h, Pi.single_eq_same] at this
    exact one_ne_zero this
  exact (ray_of_ne hab _ _).trans (by rw [hz, Pi.single_eq_same, mul_one])

/-- An edge that meets no wall joins the vertices `a` and `b`. -/
def IsBareEdge (P : StratifiedComplex L 0) (a b : ℕ) : Prop :=
  a ≠ b ∧ ∃ x : P.Space, P.support x.1 = {a, b} ∧ P.IsBareAt x

theorem IsBareEdge.symm (h : P.IsBareEdge a b) : P.IsBareEdge b a :=
  ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩

theorem IsBareEdge.isBareAt (h : P.IsBareEdge a b) {x : P.Space} (hx : P.support x.1 = {a, b}) :
    P.IsBareAt x := by
  obtain ⟨-, y, hy, hb⟩ := h
  rw [← hx] at hy
  unfold IsBareAt labelAt at *
  rwa [hy] at hb

/-- Edges without walls are the points without walls of the links. -/
theorem isBareEdge_iff : P.IsBareEdge a b ↔
    ∃ z : (P.link a).Space, z.1 = Pi.single b 1 ∧ (P.link a).IsBareAt z := by
  constructor
  · rintro ⟨hab, x, hx, hb⟩
    have ha : x.1 a ≠ 0 := (ne_zero_iff_mem_support x a).2 (by simp [hx])
    have hb' : x.1 b ≠ 0 := (ne_zero_iff_mem_support x b).2 (by simp [hx])
    obtain ⟨z, t, h0, h1, -, rfl⟩ := exists_rayPoint_eq x ((x.2.1 a).lt_of_ne' ha) fun h => by
      rw [val_eq_single_of_apply_eq_one h, Pi.single_eq_of_ne hab.symm] at hb'
      exact hb' rfl
    refine ⟨z, eq_single_of_support_subset_singleton z fun v hv => ?_,
      (isBareAt_rayPoint_iff h0 h1).1 hb⟩
    have hva : v ≠ a := fun h => (mem_faces_link.1 z.2.2.2.1).1 (h ▸ hv)
    have hs := (support_ray z (lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm))
      (lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h))).symm.trans hx
    have := hs.subset (Finset.mem_insert_of_mem hv)
    simpa [hva] using this
  · rintro ⟨z, hz, hb⟩
    have hab : a ≠ b := fun h => by
      have := apply_eq_zero_of_link z
      rw [hz, h, Pi.single_eq_same] at this
      exact one_ne_zero this
    refine ⟨hab, rayPoint z half, ?_, (isBareAt_rayPoint_iff half_ne_zero half_ne_one).2 hb⟩
    have hs : P.support (rayPoint z half).1 = _ :=
      support_ray z (by norm_num [half]) (by norm_num [half])
    rw [hs]
    congr 1
    ext v
    rw [← ne_zero_iff_mem_support, hz, Finset.mem_singleton]
    by_cases h : v = b <;> simp [h]

/-- The points of an edge without walls. -/
theorem IsBareEdge.exists_rayPoint_eq (h : P.IsBareEdge a b) {x : P.Space}
    (hx : x.1 a + x.1 b = 1) : ∃ (z : (P.link a).Space) (t : I), z.1 = Pi.single b 1 ∧
      (P.link a).IsBareAt z ∧ rayPoint z t = x ∧ (t : ℝ) = x.1 b := by
  obtain ⟨z, hz, hb⟩ := isBareEdge_iff.1 h
  refine ⟨z, ⟨x.1 b, x.2.1 b, apply_le_one x⟩, hz, hb, Subtype.ext (funext fun j => ?_), rfl⟩
  by_cases hja : j = a
  · rw [hja, rayPoint_apply_self]
    linarith
  · refine (ray_of_ne hja _ _).trans ?_
    rw [hz]
    by_cases hjb : j = b
    · simp [hjb]
    · rw [Pi.single_eq_of_ne hjb, mul_zero, apply_eq_zero_of_add_eq_one h.1 hx hja hjb]

/-- A standard map is linear on the edge. -/
theorem IsStandardAt.apply {g : P.Space → Q.Space} (h : IsStandardAt g a b a' b')
    (hab : P.IsBareEdge a b) {x : P.Space} (hx : x.1 a + x.1 b = 1) :
    (g x).1 a' = x.1 a ∧ (g x).1 b' = x.1 b := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨z, t, hz, -, rfl, ht⟩ := hab.exists_rayPoint_eq hx
  obtain ⟨h1, -, h2, -⟩ := hφ z hz
  rw [h2, rayPoint_apply_self, rayPoint_apply_self, rayPoint_apply_of_eq_single h1]
  exact ⟨rfl, ht⟩

/-- A map stays standard when a map that rests on the edge, and near its midpoint, is applied. -/
theorem IsStandardAt.comp {g : P.Space → Q.Space} (hg : Continuous g)
    (h : IsStandardAt g a b a' b') {T : Q.Space → Q.Space}
    (hT : ∀ y : Q.Space, y.1 a' + y.1 b' = 1 → T y = y)
    (hT' : ∀ y : Q.Space, y.1 a' = 1 / 2 → y.1 b' = 1 / 2 → ∀ᶠ y' in 𝓝 y, T y' = y') :
    IsStandardAt (fun x => T (g x)) a b a' b' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hφ z hz
  refine ⟨h1, h2, fun t => ?_, ?_⟩
  · show T (g (rayPoint z t)) = _
    rw [h3, hT _ (by rw [rayPoint_apply_self, rayPoint_apply_of_eq_single h1, sub_add_cancel])]
  · have h5 := ((hg.comp continuous_rayPoint).tendsto (z, half)).eventually <| hT' _
      (by
        show (g (rayPoint z half)).1 a' = _
        rw [h3, rayPoint_apply_self]
        norm_num [half])
      (by
        show (g (rayPoint z half)).1 b' = _
        rw [h3, rayPoint_apply_of_eq_single h1]
        rfl)
    filter_upwards [h4, h5] with q h6 h7
    exact Eq.trans h7 h6

end DefectTQFT.StratifiedComplex
