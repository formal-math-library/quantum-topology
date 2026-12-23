/-
The vertices of the tetrahedra of a model ball, read among five.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Placement
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Stellar
import Mathlib.Analysis.Convex.Contractible

/-!
# Vertices read among five

Balls with five coordinates and balls of pillows give each tetrahedron a place that it misses, so
that glued faces, and corresponding free faces, have the same places at their vertices in their
order.  These balls are contractible.

## Main definitions

* `DefectTQFT.ModelBall.VertexReading`: places at the vertices of the tetrahedra.
* `DefectTQFT.ModelBall.pillowPlaces`: the places missed by the tetrahedra of a pillow.

## Main results

* `DefectTQFT.ModelBall.FiveCoordinates.vertexReading`,
  `DefectTQFT.ModelBall.PillowCoordinates.vertexReading`: the places.
* `DefectTQFT.ModelBall.FiveCoordinates.contractibleSpace`,
  `DefectTQFT.ModelBall.PillowCoordinates.contractibleSpace`: the balls are contractible.
-/

open Set Function CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.ModelBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n l : ℕ}

/-- Places missed by the tetrahedra of the systems of a ball under which glued faces, and
corresponding free faces, have the same places at their vertices. -/
structure VertexReading (M : ModelBall C ι n) (miss : ∀ i, Fin (M.system i).card → Fin 5) :
    Prop where
  glued : ∀ i a b, (M.system i).mate a = some b → ∀ x : Fin 3,
    (miss i a.1).succAbove (a.2.succAbove x) = (miss i b.1).succAbove (b.2.succAbove x)
  outer : ∀ i i' k (x : Fin 3),
    (miss i (M.outer i k).1).succAbove ((M.outer i k).2.succAbove x) =
      (miss i' (M.outer i' k).1).succAbove ((M.outer i' k).2.succAbove x)

/-- The places missed by the tetrahedra of the two systems of a pillow. -/
def pillowPlaces {M : ModelBall C Bool l} (split : Fin 3 ≃ Fin (M.system true).card) :
    ∀ i, Fin (M.system i).card → Fin 5
  | false => fun _ => 4
  | true => pillowMissing ∘ split.symm

/-- A point of an open face with three different coordinates. -/
theorem exists_generic_point :
    ∃ q : stdSimplex ℝ (Fin 3), Function.Injective (fun x => q x) ∧ ∀ x, 0 < q x := by
  let w : Fin 3 → ℝ := fun x => ((x : ℕ) + 1) / 6
  refine ⟨⟨w, fun x => by positivity, by simp [w, Fin.sum_univ_three]; norm_num⟩,
    fun x y e => ?_, fun x => by show 0 < w x; positivity⟩
  have e' : w x = w y := e
  have : ((x : ℕ) : ℝ) = (y : ℕ) := by simp only [w] at e'; linarith
  exact Fin.ext (Nat.cast_injective this)

/-- A point with three different positive coordinates shows the places at the vertices of its
face. -/
theorem places_eq_of_point_eq {m m' : Fin 5} {j j' : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (hq : Function.Injective (fun x => q x)) (hq0 : ∀ x, 0 < q x)
    (e : point m (stdSimplex.map j.succAbove q) = point m' (stdSimplex.map j'.succAbove q))
    (x : Fin 3) : m.succAbove (j.succAbove x) = m'.succAbove (j'.succAbove x) := by
  have hval : ∀ (m : Fin 5) (j : Fin 4) x,
      point m (stdSimplex.map j.succAbove q) (m.succAbove (j.succAbove x)) = q x := fun m j x =>
    (point_apply m _ _).trans (stdSimplex.map_succAbove_apply j q x)
  have h := (congrArg (fun z : stdSimplex ℝ (Fin 5) => z (m.succAbove (j.succAbove x))) e).symm.trans
    (hval m j x)
  rcases Fin.eq_self_or_eq_succAbove m' (m.succAbove (j.succAbove x)) with h₁ | ⟨i, h₁⟩ <;>
    simp only [h₁] at h ⊢
  · exact absurd ((point_apply_self m' _).symm.trans h) (hq0 x).ne
  · rw [point_apply] at h
    rcases Fin.eq_self_or_eq_succAbove j' i with rfl | ⟨x', rfl⟩
    · exact absurd ((stdSimplex.map_succAbove_apply_self _ _).symm.trans h) (hq0 x).ne
    · rw [show x' = x from hq ((stdSimplex.map_succAbove_apply j' q x').symm.trans h)]

/-- Maps with the same points of two faces show the places at their vertices. -/
theorem vertexReading_of_point_eq {M : ModelBall C ι n}
    {miss : ∀ i, Fin (M.system i).card → Fin 5}
    (hglued : ∀ i t t' y y', (M.system i).cell t y = (M.system i).cell t' y' →
      point (miss i t) y = point (miss i t') y')
    (houter : ∀ i i' t t' y y', (M.system i).cell t y = (M.system i').cell t' y' →
      ((M.system i).cell t y : ℝ × ℝ × ℝ) ∈ frontier M.space →
      point (miss i t) y = point (miss i' t') y') :
    M.VertexReading miss := by
  obtain ⟨q, hq, hq0⟩ := exists_generic_point
  refine ⟨fun i a b hab x => places_eq_of_point_eq hq hq0
    (hglued i _ _ _ _ ((M.system i).cell_face a b hab q)) x, fun i i' k x =>
    places_eq_of_point_eq hq hq0 (houter i i' _ _ _ _ (M.cell_outer i i' k q) ?_) x⟩
  refine ((M.system i).mem_boundary _ _ ?_).2
    ⟨(M.outer i k).2, stdSimplex.map_succAbove_apply_self _ _,
      (M.mate_eq_none_iff i _).2 ⟨k, rfl⟩⟩
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have key : ∀ a, stdSimplex.map (M.outer i k).2.succAbove q a = 0 → a = (M.outer i k).2 :=
    fun a ha => by
      rcases Fin.eq_self_or_eq_succAbove (M.outer i k).2 a with e | ⟨x, rfl⟩
      · exact e
      · exact absurd ((stdSimplex.map_succAbove_apply _ q x).symm.trans ha) (hq0 x).ne'
  rw [key a (Finset.mem_filter.1 ha).2, key b (Finset.mem_filter.1 hb).2]

/-- Balls with five coordinates have the places that their tetrahedra miss. -/
theorem FiveCoordinates.vertexReading {M : ModelBall C ι n}
    {miss : ∀ i, Fin (M.system i).card ↪ Fin 5} (h : M.FiveCoordinates miss) :
    M.VertexReading fun i => miss i :=
  vertexReading_of_point_eq (fun i t t' y y' => (h.cell_eq_iff i t t' y y').1)
    h.point_eq_of_frontier

/-- **A ball with five coordinates is contractible** when one of its systems leaves a place
to all tetrahedra. -/
theorem FiveCoordinates.contractibleSpace {M : ModelBall C ι n}
    {miss : ∀ i, Fin (M.system i).card ↪ Fin 5} (h : M.FiveCoordinates miss) (i : ι) {a : Fin 5}
    (ha : a ∉ range (miss i)) : ContractibleSpace M.space := by
  obtain ⟨c, hc, hcell⟩ := h.exists_coord i
  have : CompactSpace M.space := isCompact_iff_compactSpace.1 M.isCompact_space
  let f : M.space → Fin 5 → ℝ := fun x => c x
  have hf : Continuous f := continuous_subtype_val.comp c.continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp hc
  have hrange : range f = {x | x ∈ stdSimplex ℝ (Fin 5) ∧ ∃ t, x (miss i t) = 0} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, y, rfl⟩ := (M.system i).cell_surjective x
      refine ⟨(c _).2, t, ?_⟩
      show c ((M.system i).cell t y) (miss i t) = 0
      rw [hcell]
      exact point_apply_self _ _
    · rintro ⟨hz, t, ht⟩
      obtain ⟨y, hy⟩ := stdSimplex.exists_map_succAbove_eq (miss i t) ⟨z, hz⟩ ht
      exact ⟨(M.system i).cell t y, congrArg Subtype.val ((hcell t y).trans hy)⟩
  have hstar : StarConvex ℝ (Pi.single a 1) (range f) := by
    rw [hrange]
    rintro z ⟨hz, t, ht⟩ r s hr hs hrs
    refine ⟨convex_stdSimplex ℝ (Fin 5) (single_mem_stdSimplex ℝ a) hz hr hs hrs, t, ?_⟩
    have hne : miss i t ≠ a := fun e => ha ⟨t, e⟩
    simp [hne, ht]
  obtain ⟨x, hx⟩ := M.nonempty_space
  have := hstar.contractibleSpace ⟨f ⟨x, hx⟩, mem_range_self _⟩
  let e : M.space ≃ range f := Equiv.ofInjective f hfi
  exact ((hf.subtype_mk mem_range_self).homeoOfEquivCompactToT2 (f := e)).contractibleSpace

namespace PillowCoordinates

variable {M : ModelBall C Bool l} {plain : Fin (M.system false).card}
  {split : Fin 3 ≃ Fin (M.system true).card} (h : M.PillowCoordinates plain split)
include h

/-- The pillow has the places that its tetrahedra miss. -/
theorem vertexReading : M.VertexReading (pillowPlaces split) := by
  refine vertexReading_of_point_eq (fun i => ?_) fun i i' => ?_
  · cases i
    · intro t t' y y' e
      rw [h.eq_plain t, h.eq_plain t'] at e
      rw [h.plain_injective e]
      rfl
    · intro t t' y y' e
      obtain ⟨j, rfl⟩ := split.surjective t
      obtain ⟨j', rfl⟩ := split.surjective t'
      simpa [pillowPlaces] using ((h.cell_eq_iff j j' y y').1 e).1
  · cases i <;> cases i' <;> intro t t' y y' e hf
    · rw [h.eq_plain t, h.eq_plain t'] at e
      rw [h.plain_injective e]
      rfl
    · obtain ⟨j, rfl⟩ := split.surjective t'
      rw [h.eq_plain t] at e hf
      have hp := h.point_eq_of_frontier j y' y e.symm (e ▸ hf)
      simpa [pillowPlaces] using hp.symm
    · obtain ⟨j, rfl⟩ := split.surjective t
      rw [h.eq_plain t'] at e
      simpa [pillowPlaces] using h.point_eq_of_frontier j y y' e hf
    · obtain ⟨j, rfl⟩ := split.surjective t
      obtain ⟨j', rfl⟩ := split.surjective t'
      simpa [pillowPlaces] using ((h.cell_eq_iff j j' y y').1 e).1

/-- **A pillow is contractible**: it is the tetrahedron. -/
theorem contractibleSpace : ContractibleSpace M.space := by
  obtain ⟨ψ, hψ', hψ⟩ := h.exists_inverse
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) := (convex_stdSimplex ℝ (Fin 4)).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact Homeomorph.contractibleSpace
    { toFun := ψ
      invFun := (M.system false).cell plain
      left_inv := hψ
      right_inv := hψ'
      continuous_toFun := ψ.continuous
      continuous_invFun := ((M.system false).cell plain).continuous }

end PillowCoordinates

end DefectTQFT.ModelBall

end
