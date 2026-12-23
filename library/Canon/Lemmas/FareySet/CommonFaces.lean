/-
Corners between two edges and the triangles that have both as sides.
-/
import Canon.Lemmas.FareySet.FaceSectors
import Canon.Lemmas.FareySet.SurfaceFeed

/-!
# Common triangles of two edges

The relations between flips concern two edges that are in no common triangle, and two edges that
are the diagonals of a pentagon formed by three triangles.  For a triangulation of a Farey set both
are conditions on the numbers of corners.

* `FareySet.IdealTriangulation.exists_surface_common_faces`: the conditions on the numbers of
  corners, said with the triangles of the surface.
-/

namespace FareySet.IdealTriangulation

variable {F ι : Type*} {side : F → Fin 3 → ι}

/-- The sides of a face on which two different edges lie are neighbours. -/
private theorem exists_corner_iff {i j : ι} (hij : i ≠ j) (f : F) :
    (∃ k, side f k = i ∧ side f (k + 2) = j) ∨ (∃ k, side f k = j ∧ side f (k + 2) = i) ↔
      (∃ k, side f k = i) ∧ ∃ l, side f l = j := by
  constructor
  · rintro (⟨k, hi, hj⟩ | ⟨k, hj, hi⟩)
    exacts [⟨⟨_, hi⟩, _, hj⟩, ⟨⟨_, hi⟩, _, hj⟩]
  · rintro ⟨⟨k, hi⟩, l, hj⟩
    have hkl : k ≠ l := fun h => hij (by rw [← hi, ← hj, h])
    have : ∀ k l : Fin 3, k ≠ l → l = k + 2 ∨ k = l + 2 := by decide
    rcases this k l hkl with rfl | rfl
    exacts [Or.inl ⟨k, hi, hj⟩, Or.inr ⟨l, hj, hi⟩]

/-- An edge without a corner between it and itself is at most one side of each face. -/
private theorem side_injective {i : ι} (hi : ¬ ∃ f k, side f k = i ∧ side f (k + 2) = i) {f : F}
    {k l : Fin 3} (hk : side f k = i) (hl : side f l = i) : k = l := by
  by_contra hkl
  have : ∀ k l : Fin 3, k ≠ l → l = k + 2 ∨ k = l + 2 := by decide
  rcases this k l hkl with rfl | rfl
  exacts [hi ⟨f, k, hk, hl⟩, hi ⟨f, l, hl, hk⟩]

/-- The corners between two edges that are not folded are counted by their common faces. -/
private theorem ncard_add_ncard [Finite F] {i j : ι} (hij : i ≠ j)
    (hi : ¬ ∃ f k, side f k = i ∧ side f (k + 2) = i)
    (hj : ¬ ∃ f k, side f k = j ∧ side f (k + 2) = j) :
    {c : F × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard +
      {c : F × Fin 3 | side c.1 c.2 = j ∧ side c.1 (c.2 + 2) = i}.ncard =
      {f | (∃ k, side f k = i) ∧ ∃ l, side f l = j}.ncard := by
  rw [← Set.ncard_union_eq]
  · refine Set.ncard_congr (fun c _ => c.1) ?_ ?_ ?_
    · rintro ⟨f, k⟩ h
      exact (exists_corner_iff hij f).mp (h.imp (fun h => ⟨k, h⟩) fun h => ⟨k, h⟩)
    · rintro ⟨f, k⟩ ⟨f', l⟩ h h' (rfl : f = f')
      have hne : ∀ k l : Fin 3, k = l + 2 → k + 2 ≠ l := by decide
      rcases h with h | h <;> rcases h' with h' | h'
      · exact congrArg (Prod.mk f) (side_injective hi h.1 h'.1)
      · exact (hne k l (side_injective hi h.1 h'.2) (side_injective hj h.2 h'.1)).elim
      · exact (hne k l (side_injective hj h.1 h'.2) (side_injective hi h.2 h'.1)).elim
      · exact congrArg (Prod.mk f) (side_injective hj h.1 h'.1)
    · intro f hf
      rcases (exists_corner_iff hij f).mpr hf with ⟨k, h⟩ | ⟨k, h⟩
      exacts [⟨(f, k), Or.inl h, rfl⟩, ⟨(f, k), Or.inr h, rfl⟩]
  · exact Set.disjoint_left.mpr fun c h h' => hij (h.1.symm.trans h'.1)

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X}

/-- **Corners and common triangles.**  Every ideal triangulation `T` on the Farey set is the lift of
an ideal triangulation `mu` of the surface such that, for any two different edges `i` and `j`,

* there is no corner between `i` and `j` exactly when no triangle of the surface has both as sides;
* if neither lies in the boundary, then they are not folded and have exactly one corner between
  them exactly when they are the diagonals of a pentagon formed by three different triangles: `i` is
  a side of the first and the second, and `j` is a side of the second and the third. -/
theorem exists_surface_common_faces (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (mu : Surface.IdealTriangulation S (Fin n) ι), T.IsGeometricLift mu ∧
      ∀ i j, i ≠ j →
        (T.cornerCount i j = 0 ∧ T.cornerCount j i = 0 ↔
          ¬ ∃ f, (∃ k, mu.side f k = i) ∧ ∃ l, mu.side f l = j) ∧
        (¬ mu.IsBoundaryEdge i → ¬ mu.IsBoundaryEdge j →
          (¬ T.IsFoldedEdge i ∧ ¬ T.IsFoldedEdge j ∧ T.cornerCount i j + T.cornerCount j i = 1 ↔
            ∃ f₁ f₂ f₃, f₁ ≠ f₂ ∧ f₂ ≠ f₃ ∧ f₁ ≠ f₃ ∧
              ((∃ k, mu.side f₁ k = i) ∧ ∃ k, mu.side f₂ k = i) ∧
              (∃ k, mu.side f₂ k = j) ∧ ∃ k, mu.side f₃ k = j)) := by
  obtain ⟨n, mu, hL, hc⟩ := T.exists_surface_adjacency_eq_sub
  replace hc := fun i j => (hc i j).1
  have hfold : ∀ i, T.IsFoldedEdge i ↔ ∃ f k, mu.side f k = i ∧ mu.side f (k + 2) = i := by
    intro i
    rw [isFoldedEdge_iff, hc, Ne, Set.ncard_eq_zero, ← Ne, ← Set.nonempty_iff_ne_empty]
    exact ⟨fun ⟨c, h⟩ => ⟨c.1, c.2, h⟩, fun ⟨f, k, h⟩ => ⟨(f, k), h⟩⟩
  -- an edge off the boundary that is not folded is a side of another face as well
  have hother : ∀ i, ¬ mu.IsBoundaryEdge i → ¬ T.IsFoldedEdge i → ∀ f k, mu.side f k = i →
      ∃ g, g ≠ f ∧ ∃ l, mu.side g l = i := by
    intro i hb hi f k h
    by_contra hno
    push Not at hno
    refine hb ⟨(f, k), h, ?_⟩
    rintro ⟨g, l⟩ hl
    obtain rfl : g = f := by
      by_contra hg
      exact hno g hg l hl
    rw [side_injective (fun h => hi ((hfold i).mpr h)) h hl]
  -- an edge that is a side of two different faces is a side of no other, and not folded
  have htwo : ∀ i f g, f ≠ g → (∃ k, mu.side f k = i) → (∃ k, mu.side g k = i) →
      (∀ h, (∃ k, mu.side h k = i) → h = f ∨ h = g) ∧ ¬ T.IsFoldedEdge i := by
    rintro i f g hfg ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨?_, ?_⟩
    · rintro h ⟨m, hm⟩
      rcases mu.side_le_two (f, k) (g, l) (h, m) (hk.trans hl.symm) (hl.trans hm.symm) with
        e | e | e
      · exact (hfg (congrArg Prod.fst e)).elim
      · exact Or.inr (congrArg Prod.fst e).symm
      · exact Or.inl (congrArg Prod.fst e).symm
    · rw [hfold]
      rintro ⟨h, m, hm, hm'⟩
      have hne : ∀ m : Fin 3, m ≠ m + 2 := by decide
      have key : ∀ f k, mu.side f k = i → f = h := by
        intro f k hk
        rcases mu.side_le_two (f, k) (h, m) (h, m + 2) (hk.trans hm.symm) (hm.trans hm'.symm) with
          e | e | e
        · exact congrArg Prod.fst e
        · exact (hne m (congrArg Prod.snd e)).elim
        · exact congrArg Prod.fst e
      exact hfg ((key f k hk).trans (key g l hl).symm)
  refine ⟨n, mu, hL, fun i j hij => ⟨?_, fun hbi hbj => ⟨?_, ?_⟩⟩⟩
  · rw [hc, hc, Set.ncard_eq_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem,
      Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro ⟨h, h'⟩ ⟨f, hf⟩
      rcases (exists_corner_iff hij f).mpr hf with ⟨k, hk⟩ | ⟨k, hk⟩
      exacts [h (f, k) hk, h' (f, k) hk]
    · intro h
      exact ⟨fun c hc => h ⟨c.1, (exists_corner_iff hij c.1).mp (Or.inl ⟨c.2, hc⟩)⟩,
        fun c hc => h ⟨c.1, (exists_corner_iff hij c.1).mp (Or.inr ⟨c.2, hc⟩)⟩⟩
  · rintro ⟨hi, hj, h1⟩
    rw [hc, hc, ncard_add_ncard hij (fun h => hi ((hfold i).mpr h))
      (fun h => hj ((hfold j).mpr h)), Set.ncard_eq_one] at h1
    obtain ⟨f, hf⟩ := h1
    have hmem : ∀ g, ((∃ k, mu.side g k = i) ∧ ∃ l, mu.side g l = j) → g = f := fun g hg => by
      have : g ∈ ({f} : Set (Fin n)) := hf ▸ hg
      exact this
    obtain ⟨⟨k, hk⟩, l, hl⟩ : (∃ k, mu.side f k = i) ∧ ∃ l, mu.side f l = j := by
      have : f ∈ {f | (∃ k, mu.side f k = i) ∧ ∃ l, mu.side f l = j} := hf ▸ rfl
      exact this
    obtain ⟨g, hg, hgi⟩ := hother i hbi hi f k hk
    obtain ⟨g', hg', hgj⟩ := hother j hbj hj f l hl
    exact ⟨g, f, g', hg, hg'.symm, fun e => hg (hmem g ⟨hgi, e ▸ hgj⟩), ⟨hgi, k, hk⟩, ⟨l, hl⟩, hgj⟩
  · rintro ⟨f₁, f₂, f₃, h12, h23, h13, ⟨hi1, hi2⟩, hj2, hj3⟩
    obtain ⟨hi, hfi⟩ := htwo i f₁ f₂ h12 hi1 hi2
    obtain ⟨hj, hfj⟩ := htwo j f₂ f₃ h23 hj2 hj3
    refine ⟨hfi, hfj, ?_⟩
    rw [hc, hc, ncard_add_ncard hij (fun h => hfi ((hfold i).mpr h))
      (fun h => hfj ((hfold j).mpr h)), Set.ncard_eq_one]
    refine ⟨f₂, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hi2, hj2⟩, ?_⟩⟩
    rintro f ⟨hfi', hfj'⟩
    rcases hi f hfi' with rfl | rfl
    · rcases hj f hfj' with rfl | rfl
      exacts [(h12 rfl).elim, (h13 rfl).elim]
    · rfl

end FareySet.IdealTriangulation
