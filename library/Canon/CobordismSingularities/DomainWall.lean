import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismProgram.DomainWall.Sides
import Canon.Lemmas.CobordismSingularities.LengthZero

/-!
# Domain walls as singularities

Manifolds with a domain wall are the manifolds with singularities of a datum of length one: two
labels in codimension zero, the two sides, and one kind of wall, whose link consists of one point
on each side.  They compare with the framed bordisms cut by a hypersurface
(`CobordismProgram.PBordFrWallGamma`), into which framed bordisms go on either side.

## Main definitions

* `CobordismSingularities.wallDatum n`: the datum of domain walls in dimension `n + 1`.
* `CobordismSingularities.wallSideInclusion n s`: the framed bordisms on the side `s` of a wall.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n : ℕ}

/-- The frame of the point of the side `s` in the link of a wall: that of the end of the
half-interval on the side `true`, and the same with the radial vector negated on `false`. -/
noncomputable def wallFrame (n : ℕ) (s : Bool) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearEquiv.piCongrRight fun d : Fin (n + 1) =>
    if s = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).trans
    ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
      (CobordismProgram.halfIntervalFrame n).repr.symm.toLinearEquiv)

/-- The side of the first and of the second point of the link of a wall. -/
def wallPointSide (β : Fin 2) : Bool := decide (β = 0)

/-- The two points of the link of a wall, the boxes of links of codimension one at the places
`0` and `1` of `ℝ^∞`, each with the label and the frame of its side. -/
noncomputable def wallPoints (n : ℕ) (β : Fin 2) : Set (StratumGraph (n + 1) 0 Bool 0) :=
  GraphInf.shift ((β : ℕ) : ℝ) '' (StrSimplex.box (linkIntervals (n + 1) 0)
    (WithTopology.toTopology ⊥ (wallPointSide β)) (wallFrame n (wallPointSide β))).graphInf

/-- The triples of one of the two points. -/
theorem mem_wallPoints {β : Fin 2} {z : StratumGraph (n + 1) 0 Bool 0} :
    z ∈ wallPoints n β ↔
      z.1.1.1 = shiftInf ((β : ℕ) : ℝ) 0 ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 1) 0) ∧
        z.1.2.1 = shiftInf 0 0 ∧
          z.2 = ⟨WithTopology.toTopology ⊥ (wallPointSide β),
            wallFrame n (wallPointSide β) z.1.2.2⟩ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
    exact ⟨congrArg (shiftInf ((β : ℕ) : ℝ)) h1, h2, congrArg (shiftInf (0 : ℝ)) h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(((0, z.1.1.2), (0, z.1.2.2)), z.2),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, h2, rfl, h4⟩,
      Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h3.symm rfl)) rfl⟩

/-- The two points are disjoint labelled framed bordisms. -/
theorem isStratum_wallPoints (n : ℕ) :
    IsStratum 0 (linkIntervals (n + 1) 0) (wallPoints n) := by
  refine (isStratum_zero_iff _ _).2 ⟨⟨0 + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
  · generalize hτ : StrSimplex.box (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := Trivial (WithDiscreteTopology Bool) (EuclideanSpace ℝ (Fin (n + 1))))
      (linkIntervals (n + 1) 0) (WithTopology.toTopology ⊥ (wallPointSide β))
      (wallFrame n (wallPointSide β)) = τ
    refine ⟨τ.shift ((β : ℕ) : ℝ), hτ ▸ rfl, ?_⟩
    rw [τ.graphInf_shift, wallPoints, hτ]
  refine Set.disjoint_left.2 ?_
  rintro y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  have h : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun w => w.1 0) e
  rw [(mem_wallPoints.1 hz).1, (mem_wallPoints.1 hz').1] at h
  exact hne (Fin.ext (Nat.cast_injective (R := ℝ) h).symm)

/-- The labels of the datum of domain walls. -/
abbrev wallLabels : Fin 2 → Type := Fin.cases Bool fun _ => PUnit

/-- The strata of the link of a wall. -/
noncomputable def wallLinks (n : ℕ) : ∀ (i : Fin 1) (_ : wallLabels i.succ)
    (j : Fin ((i : ℕ) + 1)), Set (StratumGraph (n + 1) j
      (wallLabels (j.castLE (Nat.succ_le_succ i.isLt.le))) 0)
  | ⟨0, _⟩, _, ⟨0, _⟩ => ⋃ β : Fin 2, wallPoints n β

/-- The framed singularity datum of length one of domain walls in dimension `n + 1`: the labels
`false` and `true`, the negative and the positive side, in codimension zero, and one label in
codimension one, whose link is two points: one labelled `true`, framed as the end of the standard
half-interval, and one labelled `false`, with the same frame except that the vector in the radial
direction is reversed.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the framed variation of Example 4.3.23, in dimension n + 1; true is +; the + point has the frame (∂₁, …, ∂ₙ, ∂₀) of the end of `CobordismProgram.halfInterval`, ∂₀ radial, the − point (∂₁, …, ∂ₙ, −∂₀); they sit at the places 0 and 1 of the first coordinate of ℝ^∞. -/
noncomputable def wallDatum (n : ℕ) : SingularityDatum (n + 1) 1 where
  length_le := Nat.succ_le_succ (Nat.zero_le n)
  Label := wallLabels
  link := wallLinks n
  isLink i x := by
    obtain rfl : i = 0 := Fin.eq_zero i
    have h := (isStratum_wallPoints n).gamma (m' := 1) ![0, 1, 1]
    refine ⟨⟨fun j => ?_, SingularityShape.hasCones_zero _ _ _⟩, fun j z hz => ?_⟩
    · have e : (fun b : Fin 1 => ⋃ β : Fin 2, ⋃ (_ : (![0, 1, 1] : Fin 3 → Fin 2) β.succ = b.succ),
          wallPoints n β) = fun _ => ⋃ β : Fin 2, wallPoints n β := funext fun b => by
        obtain rfl : b = 0 := Fin.eq_zero b
        refine Set.iUnion_congr fun β => ?_
        fin_cases β <;> simp
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      exact e ▸ h
    · obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
      refine ⟨fun d hd => absurd hd (Nat.not_lt_zero _), fun t _ ht => ?_⟩
      obtain ⟨h1, -, h3, h4⟩ := mem_wallPoints.1 hβ
      exact Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨h1, ht, h3, h4⟩⟩

/-- The framed bordisms as bordisms with a domain wall on one side of it, with empty wall: on the
negative side for `s = false`, the map `j₋`, and on the positive one for `s = true`, the map
`j₊`.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: a manifold on a side is moved off the wall to −1 or 1 in the first coordinate of ℝ^∞, its body coordinates following; true is +. -/
noncomputable def wallSideInclusion (n : ℕ) (s : Bool) :
    PBordFrGamma (n + 1) (n + 1) ⟶ CobordismProgram.PBordFrWallGamma n (n + 1) :=
  CobordismProgram.PBordFrWallGamma.sideInclusion n (n + 1) (if s then 1 else -1)
    (by cases s <;> norm_num)

end CobordismSingularities
