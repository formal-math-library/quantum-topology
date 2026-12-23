/-
The front side of walls in a complex that holds another.
-/
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.CompositeHalves
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallSides

/-!
# Walls in a larger complex

If a marking of one complex in another carries the star of a wall vertex onto the star of its
image, the model of the wall at the vertex is one at the image.  So near the wall the front side
of the first complex is that of the second; this holds in both halves of a composite of decorated
bordisms at the vertices off the glued end.

## Main results

* `FieldTheoryResults.RTDefect.WallModel.exists_transfer`: the model at the image.
* `FieldTheoryResults.RTDefect.eventually_markedPoint_mem_frontSet`: the front sides.
* `FieldTheoryResults.RTDefect.link_left_comp`, `FieldTheoryResults.RTDefect.link_right_comp`: stars in a composite.
-/

open Finset Topology Filter DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {L : Fin 4 → Type u} {c : ℕ} {P Q : StratifiedComplex L c} {v : ℕ} {y : L 2}
  {la lb : L 3} {f : ℕ → ℕ}

/-- **The model at the image of a vertex** whose star is carried onto that of its image: it has
the same height at corresponding points. -/
theorem WallModel.exists_transfer (M : WallModel P v y la lb) (hf : Set.InjOn f P.vertices)
    (hfs : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (hlab : Q.label {f v} = some ⟨2, y⟩)
    (hlink : Q.link (f v) = (P.link v).map f) :
    ∃ M' : WallModel Q (f v) y la lb, ∀ w : P.Space, 0 < w.1 v →
      M'.height (markedPoint hf hfs w) = M.height w := by
  classical
  have hv : v ∈ P.vertices :=
    mem_vertices_of_mem (mem_faces.2 (by rw [M.label]; rfl)) (mem_singleton_self v)
  have key : ∀ R : StratifiedComplex L (c + 1), R = (P.link v).map f → ∃ e : Iso (P.link v) R,
      ∀ x, (e.toHomeomorph x).1 = markPoint f (P.link v).vertexFinset x.1 := by
    rintro R rfl
    exact exists_iso_map _ (hf.mono vertices_link_subset)
  obtain ⟨e, he⟩ := key _ hlink
  let M' : WallModel Q (f v) y la lb :=
    { dim := M.dim
      dim_eq := M.dim_eq
      label := hlab
      sphere := M.sphere
      neg := M.neg
      pos := M.pos
      isTwoPoints := M.isTwoPoints
      sign := M.sign
      iso := e.symm.trans M.iso }
  refine ⟨M', fun w hw => ?_⟩
  have hwf : (markedPoint hf hfs w).1 (f v) = w.1 v := markedPoint_apply hf hfs w hv
  show M'.coord (markedPoint hf hfs w) 0 = M.coord w 0
  rcases (weight_le_one w).lt_or_eq with h1 | h1
  · have hbase : linkBase (markedPoint hf hfs w) (hwf.symm ▸ hw) (hwf.symm ▸ h1) =
        e.toHomeomorph (linkBase w hw h1) := by
      refine Subtype.ext (funext fun p => ?_)
      rw [he]
      have hsum : markPoint f (P.link v).vertexFinset (linkBase w hw h1).1 p =
          ∑ u ∈ P.vertexFinset.filter (f · = p), (linkBase w hw h1).1 u :=
        sum_subset (filter_subset_filter _ fun u hu =>
          StratifiedComplex.mem_vertexFinset.2 (vertices_link_subset
            (StratifiedComplex.mem_vertexFinset.1 hu)))
          fun u hu hu' => (linkBase w hw h1).2.2.1 u fun h =>
            hu' (mem_filter.2 ⟨h, (mem_filter.1 hu).2⟩)
      rw [hsum]
      show (if p = f v then 0 else
        (markedPoint hf hfs w).1 p / (1 - (markedPoint hf hfs w).1 (f v))) =
        ∑ u ∈ P.vertexFinset.filter (f · = p), if u = v then 0 else w.1 u / (1 - w.1 v)
      split_ifs with hp
      · refine (sum_eq_zero fun u hu => if_pos ?_).symm
        exact hf (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hu).1) hv
          ((mem_filter.1 hu).2.trans hp)
      · rw [hwf, show (markedPoint hf hfs w).1 p = ∑ u ∈ P.vertexFinset.filter (f · = p), w.1 u
          from rfl, sum_div]
        exact sum_congr rfl fun u hu => (if_neg fun h => hp (by rw [← (mem_filter.1 hu).2, h])).symm
    rw [M'.coord_of_lt (hwf.symm ▸ hw) (hwf.symm ▸ h1), M.coord_of_lt hw h1, hbase, hwf]
    show ((1 - w.1 v) • planeCoord M.dim M.neg M.pos
      (M.iso.toHomeomorph (e.toHomeomorph.symm (e.toHomeomorph (linkBase w hw h1)))).1) 0 = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · rw [M'.coord_of_eq_one (hwf.trans h1), M.coord_of_eq_one h1]

/-- **The front side in the larger complex**: near a point of a wall in the star of such a
vertex the marking carries front side to front side. -/
theorem eventually_markedPoint_mem_frontSet (hc : c ≤ 1) (hf : Set.InjOn f P.vertices)
    (hfs : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (M : WallModel P v y la lb)
    (hlab : Q.label {f v} = some ⟨2, y⟩) (hlink : Q.link (f v) = (P.link v).map f) {x : P.Space}
    (hx : 0 < x.1 v) (hxy : P.labelAt x = some ⟨2, y⟩) :
    ∀ᶠ w in 𝓝 x, markedPoint hf hfs w ∈ frontSet Q ↔ w ∈ frontSet P := by
  obtain ⟨M', hM'⟩ := M.exists_transfer hf hfs hlab hlink
  have hv : v ∈ P.vertices :=
    mem_vertices_of_mem (mem_faces.2 (by rw [M.label]; rfl)) (mem_singleton_self v)
  have hpos : ∀ w : P.Space, 0 < w.1 v → 0 < (markedPoint hf hfs w).1 (f v) := fun w hw => by
    rwa [markedPoint_apply hf hfs w hv]
  have hlab' : Q.labelAt (markedPoint hf hfs x) = some ⟨2, y⟩ :=
    (M'.height_eq_zero_iff (hpos x hx)).1
      ((hM' x hx).trans ((M.height_eq_zero_iff hx).2 hxy))
  filter_upwards [M.eventually_mem_frontSet_iff hc hx hxy,
    (continuous_markedPoint hf hfs).continuousAt.eventually
      (M'.eventually_mem_frontSet_iff hc (hpos x hx) hlab'),
    (isOpen_star v).mem_nhds hx] with w h1 h2 hw
  rw [h1, h2, hM' w hw]

section Composite

variable {D : DefectData.{u} 3} {M N K : DefectObj D} (W : DefectBordism M N)
  (V : DefectBordism N K)

/-- A vertex of the first bordism off the glued end has its star in the first bordism. -/
theorem link_left_comp {v : ℕ} (hv : v ∈ W.complex.vertices)
    (hne : v ∉ W.outMap '' N.complex.vertices) :
    (W.comp V).complex.link (3 * v) = (W.complex.link v).map (3 * ·) ∧
      (W.comp V).complex.label {3 * v} = W.complex.label {v} := by
  have hC : 3 * v ∉ ((Prebordism.prism N.complex).map
      (Prebordism.collarMap W.toPrebordism V.toPrebordism)).vertices := fun h => by
    obtain ⟨a, ha, e | e | e⟩ := Prebordism.mem_vertices_collar W.hasEnds V.hasEnds h
    · exact hne ⟨a, ha, (Nat.eq_of_mul_eq_mul_left (by norm_num) e).symm⟩
    · omega
    · omega
  have hV : 3 * v ∉ (V.complex.map (3 * · + 2)).vertices := fun h => by
    have := Prebordism.mod_of_mem_map_three_add_two h
    omega
  constructor
  · show (((W.complex.map (3 * ·)).union ((Prebordism.prism N.complex).map
      (Prebordism.collarMap W.toPrebordism V.toPrebordism))).union
        (V.complex.map (3 * · + 2))).link (3 * v) = _
    rw [link_union, link_union, link_eq_empty hC, link_eq_empty hV, StratifiedComplex.union_empty, StratifiedComplex.union_empty,
      link_map (Prebordism.injOn_three _) hv]
  · have hsub : Sub (W.complex.map (3 * ·)) (W.comp V).complex :=
      (Sub.union_left _ _).trans (Sub.union_left _ _)
    have hlab := label_map_image (P := W.complex) (f := (3 * ·)) (Prebordism.injOn_three _)
      (s := {v}) (singleton_subset_iff.2 (StratifiedComplex.mem_vertexFinset.2 hv))
    rw [image_singleton] at hlab
    rw [hsub.label_eq _ ((mem_faces_map (Prebordism.injOn_three _)).2
      ⟨{v}, hv, image_singleton _ _⟩), hlab]

/-- A vertex of the second bordism off the glued end has its star in the second bordism. -/
theorem link_right_comp {v : ℕ} (hv : v ∈ V.complex.vertices)
    (hne : v ∉ V.inMap '' N.complex.vertices) :
    (W.comp V).complex.link (3 * v + 2) = (V.complex.link v).map (3 * · + 2) ∧
      (W.comp V).complex.label {3 * v + 2} = V.complex.label {v} := by
  have hC : 3 * v + 2 ∉ ((Prebordism.prism N.complex).map
      (Prebordism.collarMap W.toPrebordism V.toPrebordism)).vertices := fun h => by
    obtain ⟨a, ha, e | e | e⟩ := Prebordism.mem_vertices_collar W.hasEnds V.hasEnds h
    · omega
    · omega
    · refine hne ⟨a, ha, ?_⟩
      change 3 * v + 2 = 3 * V.inMap a + 2 at e
      omega
  have hW : 3 * v + 2 ∉ (W.complex.map (3 * ·)).vertices := fun h => by
    have := Prebordism.mod_of_mem_map_three h
    omega
  have h := Prebordism.meet_right W.hasEnds V.hasEnds
  constructor
  · show (((W.complex.map (3 * ·)).union ((Prebordism.prism N.complex).map
      (Prebordism.collarMap W.toPrebordism V.toPrebordism))).union
        (V.complex.map (3 * · + 2))).link (3 * v + 2) = _
    rw [link_union, link_union, link_eq_empty hC, link_eq_empty hW, StratifiedComplex.union_empty, StratifiedComplex.empty_union,
      link_map (f := (3 * · + 2)) (Prebordism.injOn_three_add_two _) hv]
  · have hsub : Sub (V.complex.map (3 * · + 2)) (W.comp V).complex :=
      Sub.union_right h.label_eq h.orient_eq
    have hlab := label_map_image (P := V.complex) (f := (3 * · + 2))
      (Prebordism.injOn_three_add_two _)
      (s := {v}) (singleton_subset_iff.2 (StratifiedComplex.mem_vertexFinset.2 hv))
    rw [image_singleton] at hlab
    rw [hsub.label_eq _ ((mem_faces_map (Prebordism.injOn_three_add_two _)).2
      ⟨{v}, hv, image_singleton _ _⟩), hlab]

end Composite

end FieldTheoryResults.RTDefect

end
