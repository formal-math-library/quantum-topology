/-
Colourings of a framed tangle that consists of two pieces.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Gluing

/-!
# Colourings of two pieces

A map between the points of two framed tangles that keeps the bases acts on the lifts of the bases,
so that colourings can be pulled back along it.  If a tangle is covered by two others in this way,
then its colourings are the pairs of colourings that agree where the two meet.

## Main definitions

* `FieldTheoryResults.FramedCurves.KeepsBases g M L`: the map `g` takes the points of `M` in the cube to
  points of `L`, with the same bases.
* `FieldTheoryResults.FramedCurves.KeepsBases.pull`: colourings are pulled back.

## Main results

* `FieldTheoryResults.FramedCurves.existsUnique_colouring_of_pieces`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b c d e f w : List Bool} {L : FramedCurves k a b} {M : FramedCurves k c d}
  {N : FramedCurves k e f} {S : Type*} [MulAction ℤˣ S]
  {g g' : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Two lifts at the same point differ by a sign. -/
theorem exists_smul_eq {y y' : lifts M} (h : y.1.1 = y'.1.1) : ∃ ε : ℤˣ, ε • y = y' := by
  have h1 : rotation (k + 2) y.1.2 = rotation (k + 2) y'.1.2 :=
    Subtype.ext (y.2.2.2.trans ((by rw [h]) : _ = _) |>.trans y'.2.2.2.symm)
  obtain ⟨ε, hε⟩ := (rotation_eq_one_iff_exists_spinSign (y'.1.2 * y.1.2⁻¹)).1 (by
    rw [map_mul, map_inv, h1, mul_inv_cancel])
  refine ⟨ε, Subtype.ext (Prod.ext h ?_)⟩
  show spinSign (k + 2) ε * y.1.2 = y'.1.2
  rw [hε, inv_mul_cancel_right]

/-- The map `g` takes the points of `M` in the cube to points of `L` in the cube, with the same
bases. -/
structure KeepsBases (g : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)))
    (M : FramedCurves k c d) (L : FramedCurves k a b) : Prop where
  continuous : Continuous g
  mem (x) (hx : x ∈ M.carrier) (hx' : x height ∈ Icc (0 : ℝ) 1) : g x ∈ L.carrier
  height_mem (x) (hx : x ∈ M.carrier) (hx' : x height ∈ Icc (0 : ℝ) 1) : g x height ∈ Icc (0 : ℝ) 1
  frameAt_eq (x) (hx : x ∈ M.carrier) (hx' : x height ∈ Icc (0 : ℝ) 1) :
    L.frameAt (g x) = M.frameAt x

namespace KeepsBases

variable (h : KeepsBases g M L)

/-- The map of the lifts. -/
def map (y : lifts M) : lifts L :=
  ⟨(g y.1.1, y.1.2), h.mem _ y.2.1 y.2.2.1, h.height_mem _ y.2.1 y.2.2.1, by
    rw [h.frameAt_eq _ y.2.1 y.2.2.1]
    exact y.2.2.2⟩

theorem continuous_map : Continuous h.map :=
  ((h.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _

/-- Colourings are pulled back. -/
def pull (C : Colouring L S) : Colouring M S where
  colour := C.colour ∘ h.map
  isLocallyConstant := C.isLocallyConstant.comp_continuous h.continuous_map
  colour_smul ε y := C.colour_smul ε (h.map y)

end KeepsBases

/-- **Colourings of two pieces.** -/
theorem existsUnique_colouring_of_pieces (h : KeepsBases g M L) (h' : KeepsBases g' N L)
    (hs : ∀ z, (∃ y, h.map y = z) ∨ ∃ y, h'.map y = z) {C : Colouring M S} {D : Colouring N S}
    (hC : ∀ y y', h.map y = h.map y' → C.colour y = C.colour y')
    (hD : ∀ y y', h'.map y = h'.map y' → D.colour y = D.colour y')
    (hCD : ∀ y y', h.map y = h'.map y' → C.colour y = D.colour y') :
    ∃! E : Colouring L S, h.pull E = C ∧ h'.pull E = D := by
  have key := existsUnique_colouring (X := lifts M ⊕ lifts N) (Φ := Sum.elim h.map h'.map)
    (u := Sum.elim C.colour D.colour) (h.continuous_map.sumElim h'.continuous_map) (fun z => ?_)
    (fun s => isOpen_sum_iff.2 ⟨C.isLocallyConstant s, D.isLocallyConstant s⟩) ?_
  · obtain ⟨E, hE, hu⟩ := key
    exact ⟨E, ⟨Colouring.ext (funext fun y => hE (.inl y)),
      Colouring.ext (funext fun y => hE (.inr y))⟩,
      fun E' hE' => hu E' (by
        rintro (y | y)
        · exact congrFun (congrArg Colouring.colour hE'.1) y
        · exact congrFun (congrArg Colouring.colour hE'.2) y)⟩
  · rcases hs z with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨1, .inl y, by rw [one_smul]; exact hy⟩
    · exact ⟨1, .inr y, by rw [one_smul]; exact hy⟩
  · rintro (y | y) (y' | y') ε hy
    · exact (hC y (ε • y') hy).trans (C.colour_smul ε y')
    · exact (hCD y (ε • y') hy).trans (D.colour_smul ε y')
    · exact (hCD (ε • y') y hy.symm).symm.trans (C.colour_smul ε y')
    · exact (hD y (ε • y') hy).trans (D.colour_smul ε y')

/-- The row of a piece is a row of the whole. -/
theorem IsRow.map (h : KeepsBases g M L) {t t' : ℝ} {l : List (lifts M)} (hl : IsRow M t w l)
    (hr : ∀ x, g x row = x row)
    (hL : ∀ x ∈ L.carrier, x height = t' ↔ ∃ y ∈ M.carrier, y height = t ∧ g y = x) :
    IsRow L t' w (l.map h.map) where
  map_eq := by
    rw [List.map_map]
    exact hl.map_eq
  pairwise := List.pairwise_map.2 (hl.pairwise.imp fun {y z} hyz => by
    show g y.1.1 row < g z.1.1 row
    rwa [hr, hr])
  mem_iff x hx := by
    rw [hL x hx]
    simp only [List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, hy, ht, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (hl.mem_iff y hy).1 ht
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1.1, z.2.1, (hl.mem_iff _ z.2.1).2 ⟨z, hz, rfl⟩, rfl⟩

theorem IsRow.length_eq {t : ℝ} {l : List (lifts M)} (h : IsRow M t w l) : l.length = w.length := by
  simpa using congrArg List.length h.map_eq

end FieldTheoryResults.FramedCurves
