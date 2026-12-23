import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.ShiftPath

/-!
# Compressing the auxiliary coordinates of families of bordisms

The coordinatewise map `u ↦ u / √(1 + (c u)²)` is, for every real `c`, a smooth open embedding of
the line that fixes the origin; it is the identity for `c = 0` and takes values in `[-1, 1]` for
`c = 1`.  Applied over the extended simplex at the time `c = ExtSimplex.stepTime w s` it moves a
family of bordisms inside `ℝ^r × ℝ^d × |Δ^l|_e`, and the graph of a structure on it, to a family
over the same boxes with the same projection to the simplex.  This is the motion behind the
comparison of fibrewise bounded with uniformly bounded bordisms.

## Main definitions

* `CobordismLurie.Compression.scale c u`, `CobordismLurie.Compression.unscale c y`: the map and
  its inverse on the image; `CobordismLurie.Compression.slope c u`: its derivative.
* `CobordismLurie.Compression.total`, `ambient`, `inf`, `graph`: the induced maps of total spaces,
  of ambient vector spaces, of `ℝ^∞ × ℝ^d × |Δ^l|_e` and of graph spaces.
-/

open Bundle

namespace CobordismLurie.Compression

open HigherBord

variable {r d l m : ℕ}

/-- The compression of the line at the time `c`: `u ↦ u / √(1 + (c u)²)`. -/
noncomputable def scale (c u : ℝ) : ℝ :=
  u / √(1 + (c * u) ^ 2)

/-- The inverse of the compression at the time `c` on its image. -/
noncomputable def unscale (c y : ℝ) : ℝ :=
  y / √(1 - (c * y) ^ 2)

/-- The derivative in `u` of the compression at the time `c`. -/
noncomputable def slope (c u : ℝ) : ℝ :=
  ((√(1 + (c * u) ^ 2)) ^ 3)⁻¹

/-- The compression of `ℝ^r × ℝ^d × |Δ^l|_e` at the time with the values `w` at the vertices. -/
noncomputable def total (w : Fin (l + 1) → ℝ) (x : Total r d l) : Total r d l :=
  (fun i => scale (ExtSimplex.stepTime w x.2.2) (x.1 i), x.2)

/-- The moved first coordinates, extended to the ambient vector space. -/
noncomputable def ambient (w : Fin (l + 1) → ℝ) (e : Ambient r d l) : Fin r → ℝ :=
  fun i => scale (Real.smoothTransition (∑ j, e.2.2 j * w j)) (e.1 i)

/-- The compression of `ℝ^∞ × ℝ^d × |Δ^l|_e`. -/
noncomputable def inf (w : Fin (l + 1) → ℝ) (x : TotalInf d l) : TotalInf d l :=
  (fun i => scale (ExtSimplex.stepTime w x.2.2) (x.1 i), x.2)

variable {X : Type} {F : Type} {E : X → Type}

/-- The compression of the graph space: points move, vectors move by the derivative and values
stay. -/
noncomputable def graph (w : Fin (l + 1) → ℝ) (z : GraphInf F E d l) : GraphInf F E d l :=
  ((inf w z.1.1,
      (fun i => slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 i) * z.1.2.1 i, z.1.2.2)), z.2)

/-- The compression fixes the origin. -/
@[simp]
theorem scale_zero_right (c : ℝ) : scale c 0 = 0 := by simp [scale]

/-- The compression at time `0` is the identity. -/
@[simp]
theorem scale_zero_left (u : ℝ) : scale 0 u = u := by simp [scale]

/-- The derivative of the compression at time `0` is one. -/
@[simp]
theorem slope_zero_left (u : ℝ) : slope 0 u = 1 := by simp [slope]

/-- Compressing commutes with extending a vector by zero. -/
theorem toInf_total (w : Fin (l + 1) → ℝ) (x : Total r d l) :
    (total w x).toInf = inf w x.toInf := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [total, inf, Total.toInf, extendZero]
  split_ifs <;> simp

end CobordismLurie.Compression
