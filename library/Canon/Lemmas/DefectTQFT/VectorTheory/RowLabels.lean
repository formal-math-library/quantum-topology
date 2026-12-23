import Canon.Lemmas.DefectTQFT.VectorTheory.DrawnNetworks

/-!
# The labels at the ends of a drawing

At the bottom and at the top of a drawing of an expression its ribbons end in the points of two
rows, where their labels are basis indices of these rows.

## Main definitions

* `RibbonDiagramB.VectorSpaces.rowPoints X t`: the points of a row at the height `t`, in order.

## Main results

* `RibbonDiagramB.VectorSpaces.exists_map_eq_flat`: the labels at a row are basis indices.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe u

noncomputable section

variable {k : Type u} [Field k]

namespace RibbonGraphB.Diagram

variable {A B : Boundary (FGModuleCat.{u} k)}

/-- The boundary points of a diagram lie on its ribbons. -/
theorem mem_points_of_mem_pts (D : Diagram A B) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × FGModuleCat.{u} k × Bool} (ha : a ∈ (if top then B else A).pts) :
    ((a.1.1, a.1.2, level top), Module.finrank k a.2.2.1) ∈ D.network.points := by
  obtain ⟨b, hb, hp⟩ := D.boundary_covered top a ha
  obtain ⟨top', a', ha', hcol, -, hv, -⟩ := D.free_end b hb
  have h := hv.symm.trans hp
  obtain rfl := level_inj (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)
  obtain rfl : a' = a := (if top' then B else A).position_injective a' ha' a ha
    (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
  rw [points_network]
  exact mem_iUnion.2 ⟨b.1, ⟨level b.2, level_mem b.2, hp⟩, 
    congrArg (fun V : FGModuleCat k => Module.finrank k V) hcol.symm⟩

/-- The points of the ribbons of a diagram at the bottom and at the top are its boundary points. -/
theorem exists_mem_pts (D : Diagram A B) {p : ℝ × ℝ × ℝ} (hp : p ∈ Prod.fst '' D.network.points)
    {top : Bool} (h : p.2.2 = level top) :
    ∃ a ∈ (if top then B else A).pts, p = (a.1.1, a.1.2, level top) := by
  rw [image_fst_points_network] at hp
  obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨e, he, rfl⟩ : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
    by_contra hn
    have := (D.strand_mem_openCube r s hs fun e he hse => hn ⟨e, he, hse⟩).2
    rw [h] at this
    cases top <;> simp [level] at this
  obtain ⟨top', a, ha, -, -, hv, -⟩ := D.free_end (r, e) he
  obtain rfl := level_inj (h.symm.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv))
  exact ⟨a, ha, hv⟩

end RibbonGraphB.Diagram

namespace RibbonDiagramB.VectorSpaces

/-- The points of a row at the height `t`, in order. -/
def rowPoints (X : Row k) (t : ℝ) : List (ℝ × ℝ × ℝ) :=
  (places X).map fun m => (1 / 2, (m.app (1 / 2, 1 / 2)).2, t)

theorem length_rowPoints (X : Row k) (t : ℝ) : (rowPoints X t).length = (ends X).length := by
  rw [rowPoints, List.length_map, length_places]

theorem mem_rowPoints_iff {X : Row k} {t : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ rowPoints X t ↔ ∃ a ∈ (boundary X).pts, p = (a.1.1, a.1.2, t) := by
  simp only [mem_boundary_pts_iff, rowPoints, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ⟨_, ⟨⟨i, length_places X ▸ hi⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩

theorem forall₂_flat : ∀ {X : Row k} (a : Index X),
    List.Forall₂ (fun i x => i < dim x) (flat a) (ends X)
  | .of _, i => .cons i.2 .nil
  | .unit, _ => .nil
  | .tensor _ _, a => List.rel_append (forall₂_flat a.1) (forall₂_flat a.2)

theorem exists_flat_eq : ∀ {X : Row k} {l : List ℕ},
    List.Forall₂ (fun i x => i < dim x) l (ends X) → ∃ a : Index X, flat a = l
  | .of _, _, .cons h .nil => ⟨⟨_, h⟩, rfl⟩
  | .unit, _, .nil => ⟨(), rfl⟩
  | .tensor X Y, l, h => by
    obtain ⟨a, ha⟩ := exists_flat_eq (List.forall₂_take_append _ _ _ h)
    obtain ⟨b, hb⟩ := exists_flat_eq (List.forall₂_drop_append _ _ _ h)
    exact ⟨(a, b), (congrArg₂ (· ++ ·) ha hb).trans (List.take_append_drop _ l)⟩

/-- **The labels at a row** are basis indices of the row. -/
theorem exists_map_eq_flat {F : Set ((ℝ × ℝ × ℝ) × ℕ)} {X : Row k} {t : ℝ}
    (hX : ∀ a ∈ (boundary X).pts, ((a.1.1, a.1.2, t), Module.finrank k a.2.2.1) ∈ F)
    {c : ℝ × ℝ × ℝ → ℕ} (hc : c ∈ DefectTQFT.labels F) :
    ∃ a : Index X, flat a = (rowPoints X t).map c := by
  refine exists_flat_eq (List.forall₂_iff_zip.2 ⟨?_, fun {i x} h => ?_⟩)
  · rw [List.length_map, length_rowPoints]
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [List.getElem_zip] at e
    have hj' : j < (ends X).length := (hj.trans_eq List.length_zip).trans_le (min_le_right _ _)
    have := hc.2.2 _ (hX _ ((mem_boundary_pts_iff X).2 ⟨⟨j, hj'⟩, rfl⟩))
    obtain rfl : _ = i := congrArg Prod.fst e
    obtain rfl : _ = x := congrArg Prod.snd e
    simp only [rowPoints, List.getElem_map]
    exact this

variable {X Y : Row k} (D : Diagram (boundary X) (boundary Y))

theorem mem_points_bottom : ∀ a ∈ (boundary X).pts,
    ((a.1.1, a.1.2, 0), Module.finrank k a.2.2.1) ∈ D.network.points := fun a ha => by
  have := D.mem_points_of_mem_pts (top := false) (a := a) ha
  rwa [level, if_neg Bool.false_ne_true] at this

theorem mem_points_top : ∀ a ∈ (boundary Y).pts,
    ((a.1.1, a.1.2, 1), Module.finrank k a.2.2.1) ∈ D.network.points := fun a ha => by
  have := D.mem_points_of_mem_pts (top := true) (a := a) ha
  rwa [level, if_pos rfl] at this

theorem mem_rowPoints_zero_iff {p : ℝ × ℝ × ℝ} :
    p ∈ rowPoints X 0 ↔ p ∈ Prod.fst '' D.network.points ∧ p.2.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_rowPoints_iff.1 h
    exact ⟨⟨_, mem_points_bottom D a ha, rfl⟩, rfl⟩
  · obtain ⟨a, ha, e⟩ := D.exists_mem_pts h.1 (top := false) (by simpa [level] using h.2)
    exact mem_rowPoints_iff.2 ⟨a, ha, by simpa [level] using e⟩

theorem mem_rowPoints_one_iff {p : ℝ × ℝ × ℝ} :
    p ∈ rowPoints Y 1 ↔ p ∈ Prod.fst '' D.network.points ∧ p.2.2 = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_rowPoints_iff.1 h
    exact ⟨⟨_, mem_points_top D a ha, rfl⟩, rfl⟩
  · obtain ⟨a, ha, e⟩ := D.exists_mem_pts h.1 (top := true) (by simpa [level] using h.2)
    exact mem_rowPoints_iff.2 ⟨a, ha, by simpa [level] using e⟩

end RibbonDiagramB.VectorSpaces

end
